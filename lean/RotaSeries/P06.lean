module
public import RotaSeries.P06.Parallel

/-! # Rota's basis conjecture for three repeated bases

The main theorem is RotaSeries.P06.rota_three. The array version
permute_rows gives explicit row permutations. Neither theorem assumes
disjointness or that the members of a parallel class stay fixed.
-/
@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06

variable {α : Type*} {M : Matroid α} [M.Finite] {n : ℕ}

/-- A row is a set of entries. The output lists each row exactly once
and has a basis in every column. -/
theorem rota_three (hn : 0 < n) (hr : n = rank M)
    (R : Fin n → Set α) (hR : ∀ i, M.IsBase (R i))
    (h : (Set.range (fun i => classes M (R i))).ncard ≤ 3) :
    ∃ G : Fin n → Fin n → α,
      (∀ i, Set.BijOn (G i) Set.univ (R i)) ∧
      ∀ j, M.IsBase (Set.range (fun i => G i j)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨p,q,x,hpqx⟩ := representatives (fun i => classes M (R i)) h
  obtain ⟨a,b,c,e,ha,hb,hc⟩ := group_three (fun i => classes M (R i)) hpqx
  have he := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_sum, ← add_assoc] at he
  subst he
  let B := fun i => (M.ground_finite.subset (hR i).subset_ground).toFinset
  have hB (i) : (B i : Set α) = R i := Set.Finite.coe_toFinset _
  have hbases (i) : M.IsBase (B i : Set α) := (hB i).symm ▸ hR i
  obtain ⟨f,g,u,hf,hg,hu,hcols⟩ :=
    overlapping hr (hr ▸ hn) (hbases p) (hbases q) (hbases x)
  let U := Sum.elim f (Sum.elim g u)
  let F := U ∘ e.symm
  have rows (i : Fin (a+b+c)) :
      M.IsBase (Set.range (F i)) ∧ classes M (Set.range (F i)) = classes M (R i) := by
    obtain ⟨r,rfl⟩ := e.surjective i
    simp only [F,Function.comp_apply,Equiv.symm_apply_apply]
    rcases r with r|r|r
    · change M.IsBase (Set.range (f r)) ∧ classes M (Set.range (f r)) = _
      rw [← Set.image_univ,(hf r).image_eq,hB]
      exact ⟨hR p,(ha r).symm⟩
    · change M.IsBase (Set.range (g r)) ∧ classes M (Set.range (g r)) = _
      rw [← Set.image_univ,(hg r).image_eq,hB]
      exact ⟨hR q,(hb r).symm⟩
    · change M.IsBase (Set.range (u r)) ∧ classes M (Set.range (u r)) = _
      rw [← Set.image_univ,(hu r).image_eq,hB]
      exact ⟨hR x,(hc r).symm⟩
  have cols (j) : M.IsBase (Set.range (fun i => F i j)) := by
    change M.IsBase (Set.range ((fun r => U r j) ∘ e.symm))
    rw [e.symm.surjective.range_comp,Sum.range_eq,
      Sum.range_eq (α := Fin b) (β := Fin c), ← Set.union_assoc]
    exact hcols j
  have hcard : Fintype.card (Fin (a+b+c)) = rank M := (Fintype.card_fin _).trans hr
  choose G hg hgf using fun i =>
    restore_parallel hcard (rows i).1 (hR i) (rows i).2
  exact ⟨G,hg,fun j => (replace_parallel (g := fun i => G i j) hcard (cols j)
    (fun i => (hR i).subset_ground ((hg i).mapsTo (Set.mem_univ j)))
    (fun i => hgf i j)).1⟩

/-- Turn a bijective relisting of a row into an actual permutation of
its original positions. -/
lemma permutation_of_relisting {f g : Fin n → α}
    (hf : Function.Injective f) (hg : Set.BijOn g Set.univ (Set.range f)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, f (σ j) = g j := by
  have hf' : Set.BijOn f Set.univ (Set.range f) := by
    rw [← Set.image_univ]; exact hf.bijOn_image
  let e := Equiv.Set.univ (Fin n)
  let d := hg.equiv.trans hf'.equiv.symm
  refine ⟨(e.symm.trans d).trans e, fun j => ?_⟩
  exact congrArg Subtype.val (hf'.equiv.apply_symm_apply ((hg.equiv) (e.symm j)))

/-- Theorem 1.1 in array form. Each input row is a basis, so even
injectivity of the input listing follows from the rank assumption. -/
theorem permute_rows (hn : 0 < n) (hr : n = rank M)
    (A : Fin n → Fin n → α) (hA : ∀ i, M.IsBase (Set.range (A i)))
    (h : (Set.range (fun i => classes M (Set.range (A i)))).ncard ≤ 3) :
    ∃ σ : Fin n → Equiv.Perm (Fin n),
      ∀ j, M.IsBase (Set.range (fun i => A i (σ i j))) := by
  obtain ⟨G,hG,hcols⟩ := rota_three hn hr _ hA h
  have hi (i) : Function.Injective (A i) := by
    apply Set.injOn_univ.mp
    refine Set.injOn_of_ncard_image_eq ?_ Set.finite_univ
    rw [Set.image_univ,ncard_eq_rank_of_isBase (hA i),Set.ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_fin,hr]
  choose σ hσ using fun i => permutation_of_relisting (hi i) (hG i)
  refine ⟨σ,fun j => ?_⟩
  simp only [hσ]
  exact hcols j


end RotaSeries.P06
