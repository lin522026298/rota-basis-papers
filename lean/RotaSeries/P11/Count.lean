module

public import RotaSeries.P11.Defs

@[expose] public section

namespace RotaSeries.P11
open Set Finset
noncomputable section

/-! ## Section 6: Counting the Spaces (`2 τ(N) + τ(N_odd) - 1`) -/

/-- The odd part of a positive natural number `N`. -/
def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 = 0 then oddPart ((n + 1) / 2)
      else n + 1
termination_by n => n

lemma oddPart_odd {N : ℕ} (hN : 0 < N) : Odd (oddPart N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => omega
    | succ m =>
        rw [oddPart]
        split_ifs with hev
        · exact ih ((m + 1) / 2) (by omega) (by omega)
        · exact Nat.odd_iff.mpr (by omega)

lemma oddPart_dvd {N : ℕ} (hN : 0 < N) : oddPart N ∣ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => omega
    | succ m =>
        rw [oddPart]
        split_ifs with hev
        · have h1 := ih ((m + 1) / 2) (by omega) (by omega)
          have h2 : (m + 1) / 2 ∣ m + 1 := ⟨2, by omega⟩
          exact dvd_trans h1 h2
        · exact dvd_refl _

lemma dvd_oddPart_iff {N q : ℕ} (hN : 0 < N) : q ∣ oddPart N ↔ q ∣ N ∧ Odd q := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => omega
    | succ m =>
        rw [oddPart]
        split_ifs with hev
        · rw [ih ((m + 1) / 2) (by omega) (by omega)]
          have hm : m + 1 = 2 * ((m + 1) / 2) := by omega
          constructor
          · rintro ⟨hd, ho⟩
            exact ⟨dvd_trans hd ⟨2, by omega⟩, ho⟩
          · rintro ⟨hd, ho⟩
            refine ⟨?_, ho⟩
            have hcop : Nat.Coprime q 2 := Nat.coprime_two_right.mpr ho
            rw [hm] at hd
            exact hcop.dvd_of_dvd_mul_left hd
        · constructor
          · intro hd
            refine ⟨hd, ?_⟩
            have hoddN : Odd (m + 1) := Nat.odd_iff.mpr (by omega)
            rcases hd with ⟨c, hc⟩
            by_contra hnot
            rw [Nat.not_odd_iff_even] at hnot
            rcases hnot with ⟨k, hk⟩
            rcases hoddN with ⟨r, hr⟩
            rw [hk, add_mul] at hc
            omega
          · exact fun h => h.1

/-- Explicit finite set enumerating all `BlockSpec N` for `N ≥ 1`. -/
def allBlockSpecs (N : ℕ) (hN : 0 < N) : Finset (BlockSpec N) :=
  let divs := Nat.divisors N
  let Gs : Finset (BlockSpec N) := divs.attach.image (fun ⟨q, hq⟩ =>
    ⟨BlockKind.G, q, Nat.pos_of_mem_divisors hq, Nat.dvd_of_mem_divisors hq, fun h => by cases h⟩)
  let Os : Finset (BlockSpec N) := divs.attach.image (fun ⟨q, hq⟩ =>
    ⟨BlockKind.O, q, Nat.pos_of_mem_divisors hq, Nat.dvd_of_mem_divisors hq, fun h => by cases h⟩)
  let oddDivs := (Nat.divisors (oddPart N)).erase 1
  let Es : Finset (BlockSpec N) := oddDivs.attach.image (fun ⟨q, hq⟩ =>
    let hq_mem := Finset.mem_of_mem_erase hq
    let hq_ne1 := Finset.ne_of_mem_erase hq
    let ⟨hdvdN, hodd⟩ := (dvd_oddPart_iff hN).mp (Nat.dvd_of_mem_divisors hq_mem)
    let hq_pos := Nat.pos_of_mem_divisors hq_mem
    ⟨BlockKind.E, q, hq_pos, hdvdN, fun _ => ⟨hodd, by rcases hodd with ⟨m, hm⟩; omega⟩⟩)
  Gs ∪ Os ∪ Es

/-- **Counting Theorem (Section 3)**:
For every `N ≥ 1`, the number of common invariant subspaces of `P_N` is
`2 * τ(N) + τ(N_odd) - 1`. -/
theorem card_allBlockSpecs {N : ℕ} (hN : 0 < N) :
    (∀ spec : BlockSpec N, spec ∈ allBlockSpecs N hN) ∧
    (allBlockSpecs N hN).card = 2 * (Nat.divisors N).card + (Nat.divisors (oddPart N)).card - 1 := by
  classical
  have hodd_pos : 0 < oddPart N := by
    obtain ⟨k, hk⟩ := oddPart_odd hN; omega
  have h1_mem : 1 ∈ Nat.divisors (oddPart N) := Nat.mem_divisors.mpr ⟨one_dvd _, hodd_pos.ne'⟩
  constructor
  · intro spec
    simp only [allBlockSpecs, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    cases hk : spec.kind
    · left; left
      refine ⟨spec.q, Nat.mem_divisors.mpr ⟨spec.hq_dvd, hN.ne'⟩, ?_⟩
      cases spec; simp_all
    · right
      have ⟨hodd, h3⟩ := spec.hE_cond hk
      have hdvd_odd : spec.q ∣ oddPart N := (dvd_oddPart_iff hN).mpr ⟨spec.hq_dvd, hodd⟩
      refine ⟨spec.q, Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hdvd_odd, hodd_pos.ne'⟩⟩, ?_⟩
      cases spec; simp_all
    · left; right
      refine ⟨spec.q, Nat.mem_divisors.mpr ⟨spec.hq_dvd, hN.ne'⟩, ?_⟩
      cases spec; simp_all
  · dsimp only [allBlockSpecs]
    have hdj1 : Disjoint
        ((Nat.divisors N).attach.image (fun x =>
          (⟨BlockKind.G, x.1, Nat.pos_of_mem_divisors x.2, Nat.dvd_of_mem_divisors x.2, fun h => by cases h⟩ : BlockSpec N)))
        ((Nat.divisors N).attach.image (fun x =>
          (⟨BlockKind.O, x.1, Nat.pos_of_mem_divisors x.2, Nat.dvd_of_mem_divisors x.2, fun h => by cases h⟩ : BlockSpec N))) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact absurd (congrArg BlockSpec.kind hEq) (by intro hf; cases hf)
    have hdj2 : Disjoint
        (((Nat.divisors N).attach.image (fun x =>
          (⟨BlockKind.G, x.1, Nat.pos_of_mem_divisors x.2, Nat.dvd_of_mem_divisors x.2, fun h => by cases h⟩ : BlockSpec N))) ∪
         ((Nat.divisors N).attach.image (fun x =>
          (⟨BlockKind.O, x.1, Nat.pos_of_mem_divisors x.2, Nat.dvd_of_mem_divisors x.2, fun h => by cases h⟩ : BlockSpec N))))
        (((Nat.divisors (oddPart N)).erase 1).attach.image (fun x =>
          (⟨BlockKind.E, x.1, Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase x.2),
            ((dvd_oddPart_iff hN).mp (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase x.2))).1,
            fun _ => ⟨((dvd_oddPart_iff hN).mp (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase x.2))).2,
              by have hne := Finset.ne_of_mem_erase x.2
                 rcases ((dvd_oddPart_iff hN).mp (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase x.2))).2 with ⟨m, hm⟩
                 omega⟩⟩ : BlockSpec N))) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with hG | hO
      · rcases Finset.mem_image.mp hG with ⟨_, _, hEq⟩
        exact absurd (congrArg BlockSpec.kind hEq) (by intro hf; cases hf)
      · rcases Finset.mem_image.mp hO with ⟨_, _, hEq⟩
        exact absurd (congrArg BlockSpec.kind hEq) (by intro hf; cases hf)
    rw [Finset.card_union_of_disjoint hdj2, Finset.card_union_of_disjoint hdj1]
    have hcG : ((Nat.divisors N).attach.image (fun x =>
        (⟨BlockKind.G, x.1, Nat.pos_of_mem_divisors x.2, Nat.dvd_of_mem_divisors x.2, fun h => by cases h⟩ : BlockSpec N))).card =
        (Nat.divisors N).card := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg BlockSpec.q h)), Finset.card_attach]
    have hcO : ((Nat.divisors N).attach.image (fun x =>
        (⟨BlockKind.O, x.1, Nat.pos_of_mem_divisors x.2, Nat.dvd_of_mem_divisors x.2, fun h => by cases h⟩ : BlockSpec N))).card =
        (Nat.divisors N).card := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg BlockSpec.q h)), Finset.card_attach]
    have hcE : (((Nat.divisors (oddPart N)).erase 1).attach.image (fun x =>
        (⟨BlockKind.E, x.1, Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase x.2),
          ((dvd_oddPart_iff hN).mp (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase x.2))).1,
          fun _ => ⟨((dvd_oddPart_iff hN).mp (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase x.2))).2,
            by have hne := Finset.ne_of_mem_erase x.2
               rcases ((dvd_oddPart_iff hN).mp (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase x.2))).2 with ⟨m, hm⟩
               omega⟩⟩ : BlockSpec N))).card =
        (Nat.divisors (oddPart N)).card - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg BlockSpec.q h)),
        Finset.card_attach, Finset.card_erase_of_mem h1_mem]
    rw [hcG, hcO, hcE]
    have hpos_odd_divs : 1 ≤ (Nat.divisors (oddPart N)).card := Finset.card_pos.mpr ⟨1, h1_mem⟩
    omega

/-- Concrete check from Section 3: `P_6` has exactly 9 common invariant subspaces. -/
theorem card_P6_eq_nine : (allBlockSpecs 6 (by omega)).card = 9 := by
  rw [(card_allBlockSpecs (N := 6) (by omega)).2]
  have hodd : oddPart 6 = 3 := by rw [oddPart, if_pos (by decide)]; change oddPart 3 = _; rw [oddPart, if_neg (by decide)]
  rw [hodd]
  decide +kernel


end
end RotaSeries.P11
