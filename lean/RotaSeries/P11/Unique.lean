module
public import RotaSeries.P11.Defs
@[expose] public section

namespace RotaSeries.P11
open Set Finset
noncomputable section

variable {N : ℕ}

/-- Distinct adjacent symbols distinguish the block boundary. -/
lemma entry_ne_next (a : BlockSpec N) (p : ℕ) (hp : p+1 < a.q) :
    blockEntry a p ≠ blockEntry a (p+1) := by
  rcases a with ⟨kind, q, hq, hd, hE⟩
  change p + 1 < q at hp
  intro heq
  simp only [blockEntry] at heq
  cases kind
  · simp only [show p < q by omega, hp, ↓reduceDIte] at heq
    have := congrArg Fin.val (congrArg Prod.fst (Option.some.inj heq))
    dsimp at this; omega
  · obtain ⟨⟨m, hqm⟩, hq3⟩ := hE rfl
    have hs' : (q + 1) / 2 = m + 1 := by omega
    by_cases h1 : p < m + 1 <;> by_cases h2 : p + 1 < m + 1
    · simp only [hs', h1, h2, ↓reduceDIte] at heq
      have := congrArg Fin.val (congrArg Prod.fst (Option.some.inj heq)); dsimp at this; omega
    · simp only [hs', h1, h2, hp, ↓reduceDIte] at heq
      have := congrArg Fin.val (congrArg Prod.fst (Option.some.inj heq)); dsimp at this; omega
    · omega
    · simp only [hs', h1, h2, show p < q by omega, hp, ↓reduceDIte] at heq
      have := congrArg Fin.val (congrArg Prod.fst (Option.some.inj heq)); dsimp at this; omega
  · let s0 := q / 2
    by_cases h1 : p < s0 <;> by_cases h2 : p + 1 < s0
    · simp only [show q / 2 = s0 from rfl, h1, h2, ↓reduceDIte] at heq
      have := congrArg Fin.val (congrArg Prod.fst (Option.some.inj heq)); dsimp at this; omega
    · by_cases hm : p + 1 < q - s0
      · simp [show q / 2 = s0 from rfl, h1, h2, hm] at heq
      · simp only [show q / 2 = s0 from rfl, h1, h2, hm, hp, ↓reduceDIte] at heq
        have := congrArg Prod.snd (Option.some.inj heq); dsimp at this; norm_num at this
    · omega
    · by_cases hm1 : p < q - s0
      · have hm2 : ¬ (p + 1 < q - s0) := by omega
        simp [show q / 2 = s0 from rfl, h1, h2, hm1, hm2, hp] at heq
      · have hm2 : ¬ (p + 1 < q - s0) := by omega
        simp only [show q / 2 = s0 from rfl, h1, h2, hm1, hm2, show p < q by omega, hp, ↓reduceDIte] at heq
        have := congrArg Fin.val (congrArg Prod.fst (Option.some.inj heq)); dsimp at this; omega






lemma entry_eq_of_rows_eq (a : BlockSpec N) (i j : Fin N)
    (h : ∀ k, blockMatrix a i k = blockMatrix a j k) :
    blockEntry a (foldedPos a.q a.hq_pos i.val) =
      blockEntry a (foldedPos a.q a.hq_pos j.val) := by
  simp only [blockMatrix] at h
  generalize hA : blockEntry a (foldedPos a.q a.hq_pos i.val) = x at h ⊢
  generalize hB : blockEntry a (foldedPos a.q a.hq_pos j.val) = y at h ⊢
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      have h0 := h b.1; simp at h0
      rcases blockEntry_sign a _ b.1 b.2 hB with h | h <;> rw [h] at h0 <;> norm_num at h0
  | some c =>
    cases y with
    | none =>
      have h0 := h c.1; simp at h0
      rcases blockEntry_sign a _ c.1 c.2 hA with h | h <;> rw [h] at h0 <;> norm_num at h0
    | some b =>
      have h1 := h c.1; simp only [↓reduceIte] at h1
      by_cases hcb : c.1 = b.1
      · simp only [hcb, ↓reduceIte] at h1
        congr 1; exact Prod.ext hcb h1
      · simp only [hcb, ↓reduceIte] at h1
        rcases blockEntry_sign a _ c.1 c.2 hA with h | h <;> rw [h] at h1 <;> norm_num at h1

lemma qBound (a : BlockSpec N) : a.numVars ≤ a.q := by
  unfold BlockSpec.numVars
  split <;> omega

lemma prefix_value {V : Type*} [AddCommGroup V] [Module ℝ V] (a : BlockSpec N)
    (u : Fin a.numVars → V) (i : Fin N) (hi : i.val < a.numVars) :
    (∑ k, blockMatrix a i k • u k) = u ⟨i.val, hi⟩ := by
  have hiq := lt_of_lt_of_le hi (qBound a)
  simp only [blockMatrix, foldedPos_of_lt a.hq_pos hiq]
  have hbe : blockEntry a i.val = some (⟨i.val, hi⟩,1) := by
    rcases a with ⟨kind, q, hq, hd, hE⟩
    cases kind <;> dsimp only [BlockSpec.numVars] at hi <;> simp [blockEntry, hi]
  rw [hbe, Finset.sum_eq_single (⟨i.val,hi⟩ : Fin a.numVars)]
  · simp
  · intro l _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V]
lemma numVars_mono (hN : 0 < N) (a b : BlockSpec N)
    (heq : blockSpace V a ≤ blockSpace V b) : a.numVars ≤ b.numVars := by
  by_contra! hlt
  have hle := (qBound a).trans (Nat.le_of_dvd hN a.hq_dvd)
  obtain ⟨u,hu⟩ := exists_ne (0 : V)
  let v : Fin a.numVars → V := fun k => if k.val = b.numVars then u else 0
  let y : Fin N → V := fun i => ∑ k, blockMatrix a i k • v k
  have hy : y ∈ blockSpace V a := ⟨v,fun _ => rfl⟩
  obtain ⟨w,hw⟩ := heq hy
  have hz : ∀ j, w j = 0 := by
    intro j
    let i : Fin N := ⟨j.val, by omega⟩
    have h := hw i
    rw [prefix_value b w i j.isLt] at h
    change (∑ k, blockMatrix a i k • v k) = w j at h
    rw [prefix_value a v i (j.isLt.trans hlt)] at h
    exact h.symm.trans (if_neg j.isLt.ne)
  let i : Fin N := ⟨b.numVars, by omega⟩
  have h := hw i
  change (∑ k, blockMatrix a i k • v k) = _ at h
  rw [prefix_value a v i hlt] at h
  apply hu
  simpa [hz,v,i] using h

lemma q_mono (hN : 0 < N) (a b : BlockSpec N)
    (heq : blockSpace V b ≤ blockSpace V a) : b.q ≤ a.q := by
  by_contra! hlt
  have hb := Nat.le_of_dvd hN b.hq_dvd
  have ha := a.hq_pos
  let i : Fin N := ⟨a.q - 1, by omega⟩
  let j : Fin N := ⟨a.q, by omega⟩
  have hf : foldedPos a.q ha (a.q : ℤ) = a.q - 1 := by
    dsimp only [foldedPos]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [Int.toNat_natCast,lt_irrefl,↓reduceIte]
    omega
  have hfirst : ∀ x ∈ blockSpace V a, x i = x j := by
    rintro x ⟨u,hu⟩
    rw [hu i,hu j]
    apply Finset.sum_congr rfl
    intro k _
    have hfi : foldedPos a.q ha (i.val : ℤ) = a.q-1 :=
      foldedPos_of_lt ha (show i.val < a.q by dsimp [i]; omega)
    have hfj : foldedPos a.q ha (j.val : ℤ) = a.q-1 := hf
    simp only [blockMatrix,hfi,hfj]
  have hsecond : ∀ k, blockMatrix b i k = blockMatrix b j k := by
    intro k
    obtain ⟨u,hu⟩ := exists_ne (0 : V)
    let v : Fin b.numVars → V := fun l => if l=k then u else 0
    let y : Fin N → V := fun r => ∑ l, blockMatrix b r l • v l
    have hy : y ∈ blockSpace V b := ⟨v, fun _ => rfl⟩
    have e := hfirst y (heq hy)
    have hx : ∀ z : Fin N, y z = blockMatrix b z k • u := by
      intro z
      dsimp only [y]
      rw [Finset.sum_eq_single k]
      · simp [v]
      · intro l _ hl; simp [v,hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hx,hx] at e
    exact smul_left_injective ℝ hu e
  have h := entry_eq_of_rows_eq b i j hsecond
  rw [foldedPos_of_lt b.hq_pos (show i.val < b.q by dsimp [i]; omega),
    foldedPos_of_lt b.hq_pos (show j.val < b.q from hlt)] at h
  have hij : i.val + 1 = j.val := by dsimp [i,j]; omega
  exact entry_ne_next b i.val (by rw [hij]; exact hlt) (by rw [hij]; exact h)

lemma blockSpace_injective (hN : 0 < N) :
    Function.Injective (blockSpace V (N:=N)) := by
  intro a b h
  have hq := le_antisymm (q_mono hN b a h.le) (q_mono hN a b h.ge)
  have hs := le_antisymm (numVars_mono hN a b h.le) (numVars_mono hN b a h.ge)
  rcases a with ⟨x,m,hm,hd,hE⟩
  rcases b with ⟨y,n,hn,hd',hE'⟩
  dsimp only at hq
  subst n
  have odd1 : x = BlockKind.E → m % 2 = 1 ∧ m ≥ 3 :=
    fun hx => ⟨Nat.odd_iff.mp (hE hx).1,(hE hx).2⟩
  have odd2 : y = BlockKind.E → m % 2 = 1 ∧ m ≥ 3 :=
    fun hy => ⟨Nat.odd_iff.mp (hE' hy).1,(hE' hy).2⟩
  cases x <;> cases y <;> first | rfl | (simp only [BlockSpec.numVars] at hs; simp at odd1 odd2; omega)

end
end RotaSeries.P11
