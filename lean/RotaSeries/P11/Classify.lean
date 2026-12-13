module
public import RotaSeries.P11.Blocks
public import RotaSeries.P11.Unique
@[expose] public section
namespace RotaSeries.P11
open Set Finset
noncomputable section
set_option maxHeartbeats 5000000 in
theorem classification_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {N : ℕ} (hN : 0 < N) :
    ∀ U : Submodule ℝ (Fin N → V), IsCommonInvariant N U ↔ ∃ spec : BlockSpec N, U = blockSpace V spec := by
  classical
  intro U
  constructor
  · intro hU
    obtain ⟨s, Z, hZ_pat, hU_eq⟩ := lem_linear_is_signed_polydiagonal U hU
    have hInv : ColSpaceLaplacianInvariant N s Z :=
      (lem_linear_iff_laplacian_invariant Z hZ_pat).mp (hU_eq ▸ hU)
    by_cases hs0 : s = 0
    · -- Zero space = O_1!
      subst hs0
      let spec0 : BlockSpec N := ⟨BlockKind.O, 1, Nat.one_pos, one_dvd N, fun h => by cases h⟩
      refine ⟨spec0, ?_⟩
      rw [hU_eq, blockSpace]
      ext x
      simp only [patternSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq]
      have hnv : spec0.numVars = 0 := by simp [spec0, BlockSpec.numVars]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨fun k => Fin.elim0 (k.cast hnv), fun i => ?_⟩
        have h0 : x i = 0 := by simpa using ha i
        rw [h0]
        exact (Finset.sum_eq_zero fun k _ => (k.cast hnv).elim0).symm
      · rintro ⟨a, ha⟩
        refine ⟨Fin.elim0, fun i => ?_⟩
        have h0 : x i = 0 := by
          rw [ha i]
          exact Finset.sum_eq_zero fun k _ => (k.cast hnv).elim0
        simp [h0]
    · have hs : 0 < s := Nat.pos_of_ne_zero hs0
      obtain ⟨π, ε, B', hε_pm, hsN, hZ'_pref, hZ'_B', hturn⟩ := lem_turn hN hs Z hZ_pat hInv
      let Z' : Fin N → Fin s → ℝ := fun i k => ε k * Z i (π k)
      -- First note patternSubspace Z = patternSubspace Z'!
      have hsub_eq : patternSubspace (V := V) Z = patternSubspace (V := V) Z' := by
        have hε_sq : ∀ k, ε k * ε k = 1 := fun k => by rcases hε_pm k with h | h <;> rw [h] <;> norm_num
        ext x
        simp only [patternSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_setOf_eq]
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨fun k => ε k • a (π k), fun i => ?_⟩
          rw [ha i, ← Equiv.sum_comp π (fun k => Z i k • a k)]
          apply Finset.sum_congr rfl; intro k _
          simp only [Z', smul_smul]; rw [mul_comm (ε k) (Z i (π k)), mul_assoc, hε_sq k, mul_one]
        · rintro ⟨a, ha⟩
          refine ⟨fun k => ε (π.symm k) • a (π.symm k), fun i => ?_⟩
          rw [ha i, ← Equiv.sum_comp π (fun k => Z i k • (ε (π.symm k) • a (π.symm k)))]
          apply Finset.sum_congr rfl; intro k _
          simp only [Z', Equiv.symm_apply_apply, smul_smul]; ring_nf
      -- Extend Z' from the four turns to a BlockSpec!
      -- Helper: given a proposed (kind, q) with q ≥ 1, blockSeq's numVars = s, and B' = blockB,
      -- show Z' matches blockSeq on 0..N and q ∣ N!
      have hfinish : ∀ (kind : BlockKind) (q : ℕ) (hq : 0 < q) (hE : kind = BlockKind.E → Odd q ∧ 3 ≤ q)
          (hnum : BlockSpec.numVars (N := q) ⟨kind, q, hq, dvd_refl q, hE⟩ = s),
          (∀ k j, B' k j = blockB (N := q) ⟨kind, q, hq, dvd_refl q, hE⟩ (k.cast hnum.symm) (j.cast hnum.symm)) →
          ∃ spec : BlockSpec N, U = blockSpace V spec := by
        intro kind q hq hE hnum hB'_eq
        let specQ : BlockSpec q := ⟨kind, q, hq, dvd_refl q, hE⟩
        have hnumQ : specQ.numVars = s := hnum
        -- Compare z1(t) = extCoord Z' t (for -1 ≤ t ≤ N) with z2(t) = blockSeq specQ t (reindexed by hnumQ)!
        let z1 : ℤ → Fin s → ℝ := fun t k => extCoord hN (fun r => Z' r k) t
        let z2 : ℤ → Fin s → ℝ := fun t k => blockSeq specQ t (k.cast hnumQ.symm)
        -- z2 satisfies recurrence with B' for ALL t : ℤ!
        have hrec2 : ∀ t : ℤ, ∀ j : Fin s,
            z2 (t + 1) j = (∑ k : Fin s, z2 t k * B' k j) - z2 (t - 1) j := by
          intro t j
          have h := blockSeq_recurrence specQ t (j.cast hnumQ.symm)
          have hsum : ∑ k : Fin specQ.numVars, blockSeq specQ t k * blockB specQ k (j.cast hnumQ.symm) =
              ∑ k : Fin s, z2 t k * B' k j := by
            let e : Fin s ≃ Fin specQ.numVars := finCongr hnumQ.symm
            rw [← Equiv.sum_comp e]
            apply Finset.sum_congr rfl; intro k _
            simp only [e, finCongr_apply, z2, hB'_eq k j, specQ]
          dsimp only [z2]; linarith
        -- z1 agrees with z2 on all 0 ≤ t ≤ N by strong induction!
        have hz_eq : ∀ t : ℕ, t ≤ N → z1 (t : ℤ) = z2 (t : ℤ) := by
          intro t
          induction t using Nat.strong_induction_on with
          | _ t ih =>
            intro htN
            cases t with
            | zero =>
                ext k
                have h1 : z1 0 k = stdRow ⟨0, hs⟩ k := by
                  simp only [z1, extCoord, show ¬ ((0 : ℤ) < 0) by omega, show ¬ ((N : ℤ) ≤ 0) by omega, ↓reduceDIte]
                  exact congrFun (hZ'_pref ⟨0, hN⟩ hs) k
                have h2 : z2 0 k = stdRow ⟨0, hs⟩ k := by
                  simp only [z2, blockSeq, specQ, show foldedPos q hq (0 : ℤ) = 0 by simpa using foldedPos_of_lt (m:=0) hq hq, stdRow]
                  have hbe : blockEntry specQ 0 = some (⟨0, by rw [hnumQ]; exact hs⟩, 1) := by
                    dsimp only [specQ, BlockSpec.numVars] at hnumQ
                    simp only [blockEntry, specQ]
                    cases kind <;> simp only at hnumQ ⊢
                    · simp [hq]
                    · have : 0 < (q + 1) / 2 := by omega
                      simp [this]
                    · have : 0 < q / 2 := by omega
                      simp [this]
                  dsimp only [specQ] at hbe
                  rw [hbe]; simp [Fin.ext_iff]
                simpa using h1.trans h2.symm
            | succ m =>
                have hmN : m < N := by omega
                ext j
                have h1_lap := two_sub_pathLaplacian_eq hN (fun r => Z' r j) ⟨m, hmN⟩
                have h1_B := hZ'_B' ⟨m, hmN⟩ j
                have hrec1 : z1 ((m : ℤ) + 1) j = (∑ k, z1 (m : ℤ) k * B' k j) - z1 ((m : ℤ) - 1) j := by
                  have hzm : ∀ k, z1 (m : ℤ) k = Z' ⟨m, hmN⟩ k := fun k => by
                    simp only [z1, extCoord, show ¬ ((m : ℤ) < 0) by omega, show ¬ ((N : ℤ) ≤ m) by omega, ↓reduceDIte]
                    rfl
                  simp_rw [hzm]
                  dsimp only [z1]; linarith
                have h2 := hrec2 (m : ℤ) j
                have hm_eq := ih m (Nat.lt_succ_self m) (by omega)
                have hprev_eq : z1 ((m : ℤ) - 1) = z2 ((m : ℤ) - 1) := by
                  cases m with
                  | zero =>
                      have hz1 : z1 (-1) = z1 0 := by
                        ext k; simp only [z1, extCoord, show (-1 : ℤ) < 0 by omega,
                          show ¬ ((0 : ℤ) < 0) by omega, show ¬ ((N : ℤ) ≤ 0) by omega, ↓reduceDIte]; rfl
                      have hz2 : z2 (-1) = z2 0 := by
                        ext k; simp only [z2, blockSeq, specQ, foldedPos_neg_one, show foldedPos q hq (0 : ℤ) = 0 by simpa using foldedPos_of_lt (m:=0) hq hq]
                      simpa using hz1.trans (ih 0 (by omega) (Nat.zero_le N) |>.trans hz2.symm)
                  | succ r => simpa using ih r (by omega) (by omega)
                have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
                rw [hcast, hrec1, h2, hm_eq, hprev_eq]
        -- Deduce q ∣ N from the right-endpoint condition z2 N = z2 (N - 1)!
        have hq_dvd_N : q ∣ N := by
          by_cases hq1 : q = 1
          · rw [hq1]; exact one_dvd N
          · have hq2 : 2 ≤ q := by omega
            have hEqN : z2 (N : ℤ) = z2 ((N - 1 : ℕ) : ℤ) := by
              rw [← hz_eq N le_rfl, ← hz_eq (N - 1) (Nat.sub_le N 1)]
              ext k
              simp only [z1, extCoord, show ¬ ((N : ℤ) < 0) by omega, le_refl, ↓reduceDIte,
                show ¬ (((N - 1 : ℕ) : ℤ) < 0) by omega, show ¬ ((N : ℤ) ≤ ((N - 1 : ℕ) : ℤ)) by omega]
              rfl
            -- Look at r := N % (2q): if N is NOT a multiple of q, then r ≠ 0 and r ≠ q,
            -- so foldedPos q N and foldedPos q (N - 1) are two ADJACENT positions inside {0, ..., q-1}
            -- which have DISTINCT blockEntry values for q ≥ 2!
            by_contra hndvd
            let r := N % (2 * q)
            have hr_lt : r < 2 * q := Nat.mod_lt N (by omega)
            have hr_ne0 : r ≠ 0 := by
              intro h0; apply hndvd
              have : 2 * q ∣ N := Nat.dvd_of_mod_eq_zero h0
              exact dvd_trans (dvd_mul_left q 2) this
            have hr_neq : r ≠ q := by
              intro hq'
              apply hndvd
              have hdiv := Nat.div_add_mod N (2 * q)
              dsimp only [r] at hq'
              rw [hq'] at hdiv
              exact ⟨2 * (N / (2 * q)) + 1, by linarith⟩
            -- Compute p1 = foldedPos q (N - 1) and p2 = foldedPos q N: they are consecutive integers in [0, q-1]!
            have hp12 : (foldedPos q hq ((N - 1 : ℕ) : ℤ) + 1 = foldedPos q hq (N : ℤ)) ∨
                (foldedPos q hq (N : ℤ) + 1 = foldedPos q hq ((N - 1 : ℕ) : ℤ)) := by
              have hNmod : (N : ℤ) % (2 * q : ℤ) = (r : ℤ) := by exact_mod_cast rfl
              have hNm1mod : ((N - 1 : ℕ) : ℤ) % (2 * q : ℤ) = (r - 1 : ℕ) := by
                have h1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
                rw [h1]
                have hmod_eq : ((N : ℤ) - 1) % (2 * q : ℤ) = ((r : ℤ) - 1) % (2 * q : ℤ) := by
                  rw [Int.sub_emod, hNmod]
                  have heq : (r : ℤ) % (2 * q : ℤ) = r := Int.emod_eq_of_lt (by omega) (by omega)
                  symm; rw [Int.sub_emod (r : ℤ), heq]
                rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
                omega
              simp only [foldedPos, hNmod, hNm1mod]
              have ht1 : (r : ℤ).toNat = r := by omega
              have ht2 : ((r - 1 : ℕ) : ℤ).toNat = r - 1 := by omega
              rw [ht1, ht2]
              by_cases hrq : r < q
              · left; simp [hrq, show r - 1 < q by omega]; omega
              · right; simp [hrq, show ¬ (r - 1 < q) by omega]; omega
            -- Now check that NO two adjacent positions p, p + 1 < q have equal blockSeq rows!
            have hno_adj_eq : ∀ p : ℕ, p + 1 < q → blockEntry specQ p ≠ blockEntry specQ (p + 1) := by
              exact entry_ne_next specQ
            -- From hEqN, the two blockEntry values at foldedPos (N-1) and foldedPos N MUST be equal!
            have hbe_eq : blockEntry specQ (foldedPos q hq ((N - 1 : ℕ) : ℤ)) =
                blockEntry specQ (foldedPos q hq (N : ℤ)) := by
              have hrow_eq : ∀ k : Fin specQ.numVars,
                  blockSeq specQ ((N - 1 : ℕ) : ℤ) k = blockSeq specQ (N : ℤ) k := by
                intro k
                have := congrFun hEqN (k.cast hnumQ)
                simpa [z2] using this.symm
              simp only [blockSeq] at hrow_eq
              generalize hA : blockEntry specQ (foldedPos q hq ((N - 1 : ℕ) : ℤ)) = a at hrow_eq ⊢
              generalize hB : blockEntry specQ (foldedPos q hq (N : ℤ)) = b at hrow_eq ⊢
              cases a with
              | none =>
                  cases b with
                  | none => rfl
                  | some pb =>
                      have h0 := hrow_eq pb.1; simp at h0
                      have hpm := blockEntry_sign specQ _ pb.1 pb.2 hB
                      rcases hpm with h | h <;> rw [h] at h0 <;> norm_num at h0
              | some pa =>
                  cases b with
                  | none =>
                      have h0 := hrow_eq pa.1; simp at h0
                      have hpm := blockEntry_sign specQ _ pa.1 pa.2 hA
                      rcases hpm with h | h <;> rw [h] at h0 <;> norm_num at h0
                  | some pb =>
                      have hpmA := blockEntry_sign specQ _ pa.1 pa.2 hA
                      have h1 := hrow_eq pa.1; simp only [↓reduceIte] at h1
                      by_cases hab : pa.1 = pb.1
                      · simp only [hab, ↓reduceIte] at h1
                        congr 1; exact Prod.ext hab h1
                      · simp only [hab, ↓reduceIte] at h1
                        rcases hpmA with h | h <;> rw [h] at h1 <;> norm_num at h1
            rcases hp12 with hlt | hgt
            · have hbound : foldedPos q hq ((N - 1 : ℕ) : ℤ) + 1 < q := by
                rw [hlt]; exact foldedPos_lt q hq (N : ℤ)
              exact hno_adj_eq _ hbound (by rwa [hlt])
            · have hbound : foldedPos q hq (N : ℤ) + 1 < q := by
                rw [hgt]; exact foldedPos_lt q hq ((N - 1 : ℕ) : ℤ)
              exact hno_adj_eq _ hbound (by rw [hgt]; exact hbe_eq.symm)
        -- Build spec : BlockSpec N and conclude U = blockSpace V spec!
        let spec : BlockSpec N := ⟨kind, q, hq, hq_dvd_N, hE⟩
        refine ⟨spec, ?_⟩
        rw [hU_eq, hsub_eq, blockSpace]
        have hnum_spec : spec.numVars = s := hnum
        ext x
        simp only [patternSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq]
        have hZ_eq_blk : ∀ (i : Fin N) (k : Fin s), Z' i k = blockMatrix spec i (k.cast hnum_spec.symm) := by
          intro i k
          have hi := hz_eq i.val i.isLt.le
          have h1 := congrFun hi k
          have hlhs : z1 (i.val : ℤ) k = Z' i k := by
            simp only [z1, extCoord, show ¬ ((i.val : ℤ) < 0) by omega,
              show ¬ ((N : ℤ) ≤ i.val) by have := i.isLt; omega, ↓reduceDIte]
            rfl
          rw [hlhs] at h1
          have hmat : z2 (i.val : ℤ) k = blockMatrix spec i (k.cast hnum_spec.symm) := by
            simp only [z2, blockSeq, blockMatrix, specQ, spec]
            cases kind <;> simp only [blockEntry] <;> split_ifs <;> rfl
          exact h1.trans hmat
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨fun k => a (k.cast hnum_spec), fun i => ?_⟩
          rw [ha i]
          let e : Fin s ≃ Fin spec.numVars := finCongr hnum_spec.symm
          rw [← Equiv.sum_comp e]
          apply Finset.sum_congr rfl; intro k _
          have hcc : (k.cast hnum_spec.symm).cast hnum_spec = k := Fin.ext rfl
          simp only [e, finCongr_apply, hZ_eq_blk i k, hcc]
        · rintro ⟨a, ha⟩
          refine ⟨fun k => a (k.cast hnum_spec.symm), fun i => ?_⟩
          rw [ha i]
          let e : Fin s ≃ Fin spec.numVars := finCongr hnum_spec.symm
          rw [← Equiv.sum_comp e]
          apply Finset.sum_congr rfl; intro k _
          simp only [e, finCongr_apply, hZ_eq_blk i k]
      -- Helper computing B' k j directly from hZ'_pref and f!
      have hB'_val : ∀ (a b : Fin s),
          B' a b = (if a.val = 0 then (if b.val = 0 then 1 else 0) else (if b.val + 1 = a.val then 1 else 0)) +
                   (if a.val + 1 = s then extCoord hN (fun r => Z' r b) (s : ℤ)
                    else (if a.val + 1 = b.val then 1 else 0)) := by
        intro a b
        have h1 := two_sub_pathLaplacian_eq hN (fun r => Z' r b) ⟨a.val, by omega⟩
        have h2 := hZ'_B' ⟨a.val, by omega⟩ b
        have hsum : ∑ k : Fin s, Z' ⟨a.val, by omega⟩ k * B' k b = B' a b := by
          have hpre : Z' ⟨a.val, by omega⟩ = stdRow a := hZ'_pref ⟨a.val, by omega⟩ a.isLt
          rw [hpre, Finset.sum_eq_single a]
          · simp [stdRow]
          · intro k _ hk; simp [stdRow, hk]
          · intro h; exact absurd (Finset.mem_univ a) h
        have hprev : extCoord hN (fun r => Z' r b) ((a.val : ℤ) - 1) =
            if a.val = 0 then (if b.val = 0 then 1 else 0) else (if b.val + 1 = a.val then 1 else 0) := by
          by_cases ha0 : a.val = 0
          · simp only [ha0, Nat.cast_zero, zero_sub, ↓reduceIte, extCoord, show (-1 : ℤ) < 0 by omega, ↓reduceDIte]
            have hrow := congrFun (hZ'_pref ⟨0, hN⟩ hs) b
            simpa [stdRow, Fin.ext_iff] using hrow
          · simp only [ha0, ↓reduceIte, extCoord, show ¬ ((a.val : ℤ) - 1 < 0) by omega,
              show ¬ ((N : ℤ) ≤ (a.val : ℤ) - 1) by have := a.isLt; omega, ↓reduceDIte]
            have hidx : (⟨((a.val : ℤ) - 1).toNat, by omega⟩ : Fin N) = ⟨a.val - 1, by have := a.isLt; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
            have hrow := congrFun (hZ'_pref ⟨a.val - 1, by have := a.isLt; omega⟩ (by dsimp; have := a.isLt; omega)) b
            simp only [stdRow, Fin.ext_iff] at hrow
            dsimp only [Z']
            rw [hrow]; by_cases h : b.val + 1 = a.val <;> simp [h, show b.val = a.val - 1 ↔ b.val + 1 = a.val by omega]
        have hnext : extCoord hN (fun r => Z' r b) ((a.val : ℤ) + 1) =
            if a.val + 1 = s then extCoord hN (fun r => Z' r b) (s : ℤ)
            else (if a.val + 1 = b.val then 1 else 0) := by
          by_cases hal : a.val + 1 = s
          · simp only [hal, ↓reduceIte]; congr 1; omega
          · simp only [hal, ↓reduceIte, extCoord, show ¬ ((a.val : ℤ) + 1 < 0) by omega,
              show ¬ ((N : ℤ) ≤ (a.val : ℤ) + 1) by have := a.isLt; omega, ↓reduceDIte]
            have hidx : (⟨((a.val : ℤ) + 1).toNat, by have := a.isLt; omega⟩ : Fin N) =
                ⟨a.val + 1, by have := a.isLt; omega⟩ := Fin.ext (by simp)
            rw [hidx]
            have hrow := congrFun (hZ'_pref ⟨a.val + 1, by have := a.isLt; omega⟩ (by dsimp; have := a.isLt; omega)) b
            simp only [stdRow, Fin.ext_iff] at hrow
            dsimp only [Z']
            rw [hrow]; split_ifs <;> first | rfl | (exfalso; omega)
        change 2 * Z' ⟨a.val, by omega⟩ b - pathLaplacian N (fun r => Z' r b) ⟨a.val, by omega⟩ = ∑ k, Z' ⟨a.val, by omega⟩ k * B' k b at h2
        rw [hsum] at h2
        exact h2.symm.trans (h1.trans (congrArg₂ (· + ·) hprev hnext))
      -- Apply hfinish to each of the four turns!
      rcases hturn with hf_G | hf_Oeven | hf_Oodd | ⟨hs2, hf_E⟩
      · -- Turn 1: f = e_s ⇒ G_s!
        apply hfinish BlockKind.G s hs (fun h => by cases h) rfl
        intro a b
        rw [hB'_val a b]
        have hfb : extCoord hN (fun r => Z' r b) (s : ℤ) = if b.val = s - 1 then 1 else 0 := by
          have := congrFun hf_G b; simpa [stdRow, Fin.ext_iff] using this
        rw [hfb]
        simp only [blockB, BlockSpec.numVars, Fin.cast, show BlockKind.G ≠ BlockKind.E by decide, and_false, ↓reduceIte]
        have ha := a.isLt; have hb := b.isLt
        change _ = (if a.val+1=b.val then 1 else if b.val+1=a.val then 1
            else if a.val=b.val then (if a.val=0 then 1 else 0)+(if a.val+1=s then 1 else 0)
            else 0)
        split_ifs <;> first | rfl | (exfalso; omega) | norm_num
      · -- Turn 2: f = -e_s ⇒ O_{2s}!
        apply hfinish BlockKind.O (2 * s) (by omega) (fun h => by cases h) (by simp only [BlockSpec.numVars]; omega)
        intro a b
        rw [hB'_val a b]
        have hfb : extCoord hN (fun r => Z' r b) (s : ℤ) = if b.val = s - 1 then -1 else 0 := by
          have := congrFun hf_Oeven b
          simp only [Pi.neg_apply, stdRow, Fin.ext_iff] at this
          rw [this]; split_ifs <;> ring
        rw [hfb]
        simp only [blockB, BlockSpec.numVars, Fin.cast, show BlockKind.O ≠ BlockKind.E by decide, and_false, ↓reduceIte,
          show 2 * s / 2 = s by omega, show Even (2 * s) from ⟨s, by omega⟩]
        have ha := a.isLt; have hb := b.isLt
        try dsimp only [Fin.cast]
        split_ifs <;> first | rfl | (exfalso; omega) | norm_num
      · -- Turn 3: f = 0 ⇒ O_{2s + 1}!
        apply hfinish BlockKind.O (2 * s + 1) (by omega) (fun h => by cases h) (by simp only [BlockSpec.numVars]; omega)
        intro a b
        rw [hB'_val a b]
        have hfb : extCoord hN (fun r => Z' r b) (s : ℤ) = 0 := congrFun hf_Oodd b
        rw [hfb]
        have hnotev : ¬ Even (2 * s + 1) := by rintro ⟨m, hm⟩; omega
        simp only [blockB, BlockSpec.numVars, Fin.cast, show BlockKind.O ≠ BlockKind.E by decide, and_false, ↓reduceIte,
          show (2 * s + 1) / 2 = s by omega, hnotev]
        have ha := a.isLt; have hb := b.isLt
        try dsimp only [Fin.cast]
        split_ifs <;> first | rfl | (exfalso; omega) | norm_num
      · -- Turn 4: s ≥ 2, f = e_{s-1} ⇒ E_{2s - 1}!
        apply hfinish BlockKind.E (2 * s - 1) (by omega) (fun _ => ⟨⟨s - 1, by omega⟩, by omega⟩) (by simp only [BlockSpec.numVars]; omega)
        intro a b
        rw [hB'_val a b]
        have hfb : extCoord hN (fun r => Z' r b) (s : ℤ) = if b.val = s - 2 then 1 else 0 := by
          have := congrFun hf_E b; simpa [stdRow, Fin.ext_iff] using this
        rw [hfb]
        simp only [blockB, BlockSpec.numVars, Fin.cast,
          show (2 * s - 1 + 1) / 2 = s by omega, and_true]
        have ha := a.isLt; have hb := b.isLt
        try dsimp only [Fin.cast]
        split_ifs <;> first | rfl | (exfalso; omega) | norm_num
  · rintro ⟨spec, rfl⟩
    exact blockSpace_isCommonInvariant hN spec


/-- Every invariant subspace has exactly one normalized block description. -/
theorem thm_classification {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {N : ℕ} (hN : 0 < N) :
    (∀ U : Submodule ℝ (Fin N → V), IsCommonInvariant N U ↔ ∃ spec : BlockSpec N, U = blockSpace V spec) ∧
    (∀ spec₁ spec₂ : BlockSpec N, blockSpace V spec₁ = blockSpace V spec₂ → spec₁ = spec₂) :=
  ⟨classification_iff hN,fun _ _ h => blockSpace_injective hN h⟩

end
end RotaSeries.P11
