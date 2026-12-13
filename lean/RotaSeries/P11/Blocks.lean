module

public import RotaSeries.P11.Defs

@[expose] public section

namespace RotaSeries.P11
open Set Finset
noncomputable section

set_option maxHeartbeats 6000000 in
/-- Every `blockSeq spec` satisfies the second-order recurrence `z_{t-1} + z_{t+1} = z_t B_spec`
for all `t : ℤ`! -/
lemma blockSeq_recurrence {N : ℕ} (spec : BlockSpec N) (t : ℤ) (j : Fin spec.numVars) :
    blockSeq spec (t - 1) j + blockSeq spec (t + 1) j =
      ∑ k : Fin spec.numVars, blockSeq spec t k * blockB spec k j := by
  have hq := spec.hq_pos
  -- Reduce by 2q-periodicity and reflection to 0 ≤ r < q!
  have hsym_eq : ∀ u : ℤ, blockSeq spec (-1 - u) = blockSeq spec u := fun u => by
    ext k; simp only [blockSeq, foldedPos_reflect_zero]
  have hper_eq : ∀ u : ℤ, blockSeq spec (u + 2 * spec.q) = blockSeq spec u := fun u => by
    ext k; simp only [blockSeq, foldedPos, Int.add_emod_right]
  -- Let r = (t % (2q)).toNat ∈ [0, 2q). Since blockSeq only depends on r, replace t by r!
  let r : ℕ := (t % (2 * spec.q : ℤ)).toNat
  have hr_lt : r < 2 * spec.q := by
    have := Int.emod_lt_of_pos t (show (0 : ℤ) < 2 * spec.q by omega)
    have := Int.emod_nonneg t (show (2 * spec.q : ℤ) ≠ 0 by omega)
    omega
  have hmod_same : ∀ d : ℤ, blockSeq spec (t + d) = blockSeq spec ((r : ℤ) + d) := by
    intro d
    ext k
    simp only [blockSeq, foldedPos]
    have h1 : (t + d) % (2 * spec.q : ℤ) = ((r : ℤ) + d) % (2 * spec.q : ℤ) := by
      have hr_eq : (r : ℤ) = t % (2 * spec.q : ℤ) := by
        have := Int.emod_nonneg t (show (2 * spec.q : ℤ) ≠ 0 by omega)
        omega
      rw [hr_eq]
      symm; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    rw [h1]
  have hstep_r : ∀ p : ℕ, p < spec.q →
      blockSeq spec ((p : ℤ) - 1) j + blockSeq spec ((p : ℤ) + 1) j =
      ∑ k : Fin spec.numVars, blockSeq spec (p : ℤ) k * blockB spec k j := by
    intro p hp
    -- Compute foldedPos at p - 1, p, p + 1:
    have hfp_p : foldedPos spec.q hq (p : ℤ) = p := foldedPos_of_lt hq hp
    have hfp_prev : foldedPos spec.q hq ((p : ℤ) - 1) = if p = 0 then 0 else p - 1 := by
      by_cases hp0 : p = 0
      · subst hp0; simpa using foldedPos_neg_one spec.q hq
      · rw [if_neg hp0]
        have : (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) := by omega
        rw [this]; exact foldedPos_of_lt hq (by omega)
    have hfp_next : foldedPos spec.q hq ((p : ℤ) + 1) = if p + 1 < spec.q then p + 1 else spec.q - 1 := by
      by_cases hpl : p + 1 < spec.q
      · rw [if_pos hpl]
        have : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
        rw [this]; exact foldedPos_of_lt hq hpl
      · rw [if_neg hpl]
        have hp_eq : p + 1 = spec.q := by omega
        have h1 : (p : ℤ) + 1 = (spec.q : ℤ) := by omega
        rw [h1]
        dsimp only [foldedPos]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        have ht : (spec.q : ℤ).toNat = spec.q := by omega
        rw [ht, if_neg (lt_irrefl _)]; omega
    -- Now verify directly by cases on spec.kind (G, E, O) and p!
    rcases spec with ⟨kind, q, hq_pos, hq_dvd, hE_cond⟩
    simp only [blockSeq] at *
    rw [hfp_p, hfp_prev, hfp_next]
    cases kind
    · -- Kind G: numVars = q, blockEntry p = some (⟨p, hp⟩, 1)
      let specG : BlockSpec N := ⟨BlockKind.G, q, hq_pos, hq_dvd, hE_cond⟩
      have hbe : ∀ m (hm : m < q),
          blockEntry specG m = some (⟨m, hm⟩, 1) := by
        intro m hm; simp [specG, blockEntry, hm]
      have hpG : p < specG.numVars := hp
      change (match blockEntry specG (if p = 0 then 0 else p - 1) with | none => 0 | some (r, σ) => if j = r then σ else 0) +
          (match blockEntry specG (if p + 1 < q then p + 1 else q - 1) with | none => 0 | some (r, σ) => if j = r then σ else 0) =
          ∑ k : Fin specG.numVars,
            (match blockEntry specG p with | none => 0 | some (r, σ) => if k = r then σ else 0) * blockB specG k j
      have hRHS : (∑ k : Fin specG.numVars,
          (match blockEntry specG p with | none => 0 | some (r, σ) => if k = r then σ else 0) * blockB specG k j) =
          blockB specG ⟨p, hpG⟩ j := by
        rw [hbe p hp, Finset.sum_eq_single ⟨p, hpG⟩]
        · simp
        · intro k _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hL1 : (match blockEntry specG (if p = 0 then 0 else p - 1) with
          | none => 0 | some (r, σ) => if j = r then σ else 0) =
          if j.val = (if p = 0 then 0 else p - 1) then (1 : ℝ) else 0 := by
        rw [hbe (if p = 0 then 0 else p - 1) (by split_ifs <;> omega)]; simp [Fin.ext_iff]
      have hL2 : (match blockEntry specG (if p + 1 < q then p + 1 else q - 1) with
          | none => 0 | some (r, σ) => if j = r then σ else 0) =
          if j.val = (if p + 1 < q then p + 1 else q - 1) then (1 : ℝ) else 0 := by
        rw [hbe (if p + 1 < q then p + 1 else q - 1) (by split_ifs <;> omega)]; simp [Fin.ext_iff]
      rw [hRHS, hL1, hL2]
      simp only [blockB, specG, BlockSpec.numVars, show BlockKind.G ≠ BlockKind.E by decide, and_false, ↓reduceIte]
      change (if j.val = (if p = 0 then 0 else p-1) then (1:ℝ) else 0) +
          (if j.val = (if p+1 < q then p+1 else q-1) then (1:ℝ) else 0) =
          (if p+1 = j.val then 1 else if j.val+1=p then 1 else if p=j.val then
             (if p=0 then 1 else 0) + (if p+1=q then 1 else 0) else 0)
      have hj : j.val < q := j.isLt
      split_ifs <;> first | rfl | (exfalso; omega) | norm_num




    · -- Kind E: q = 2m + 1 ≥ 3, numVars = (q + 1) / 2 = m + 1!
      let specE : BlockSpec N := ⟨BlockKind.E, q, hq_pos, hq_dvd, hE_cond⟩
      obtain ⟨⟨m, hqm⟩, hq3⟩ := hE_cond rfl
      have hs_eq : (q + 1) / 2 = m + 1 := by omega
      have hbeE : ∀ idx (hidx : idx < q),
          blockEntry specE idx =
          some (⟨if idx < m + 1 then idx else 2 * m - idx, by
            change (if idx < m + 1 then idx else 2 * m - idx) < (q + 1) / 2; split_ifs <;> omega⟩, 1) := by
        intro idx hidx
        simp only [specE, blockEntry]
        by_cases hlt : idx < m + 1
        · have hlt' : idx < (q + 1) / 2 := by omega
          simp only [hlt', hlt, ↓reduceDIte, ↓reduceIte]
        · have hlt' : ¬ (idx < (q + 1) / 2) := by omega
          simp only [hlt', hlt, hidx, ↓reduceDIte, ↓reduceIte]
          apply congrArg some; apply Prod.ext
          · apply Fin.ext; dsimp; omega
          · rfl
      have hval_eval : ∀ idx (hidx : idx < q),
          (match blockEntry specE idx with
            | none => 0 | some (r, σ) => if j = r then σ else 0) =
          if j.val = (if idx < m + 1 then idx else 2 * m - idx) then (1 : ℝ) else 0 := by
        intro idx hidx; rw [hbeE idx hidx]; simp [Fin.ext_iff]
      let pE : Fin specE.numVars := ⟨if p < m + 1 then p else 2 * m - p, by
        change (if p < m + 1 then p else 2 * m - p) < (q + 1) / 2; split_ifs <;> omega⟩
      change (match blockEntry specE (if p = 0 then 0 else p - 1) with | none => 0 | some (r, σ) => if j = r then σ else 0) +
          (match blockEntry specE (if p + 1 < q then p + 1 else q - 1) with | none => 0 | some (r, σ) => if j = r then σ else 0) =
          ∑ k : Fin specE.numVars,
            (match blockEntry specE p with | none => 0 | some (r, σ) => if k = r then σ else 0) * blockB specE k j
      have hRHS : (∑ k : Fin specE.numVars,
          (match blockEntry specE p with
            | none => 0 | some (r, σ) => if k = r then σ else 0) *
            blockB specE k j) = blockB specE pE j := by
        rw [hbeE p hp, Finset.sum_eq_single pE]
        · simp [pE]
        · intro k _ hne; change (if k = pE then (1:ℝ) else 0) * _ = _; rw [if_neg hne,zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hRHS, hval_eval (if p = 0 then 0 else p - 1) (by split_ifs <;> omega),
          hval_eval (if p + 1 < q then p + 1 else q - 1) (by split_ifs <;> omega)]
      simp only [blockB, specE, pE, BlockSpec.numVars, hs_eq, and_true]
      have hj : j.val < m + 1 := by rw [← hs_eq]; exact j.isLt
      by_cases hpm : p < m + 1
      · by_cases hp_mid : p = m
        · simp only [hpm, ↓reduceIte]; split_ifs <;> first | rfl | (exfalso; omega) | norm_num












        · have hp_lt_m : p < m := by omega
          have h1 : p + 1 < m + 1 := by omega
          have h2 : p + 1 < q := by omega
          have h3 : (if p = 0 then 0 else p - 1) < m + 1 := by split_ifs <;> omega
          simp only [hpm, h1, h2, h3, ↓reduceIte, show ¬ (p + 1 = m + 1) by omega, false_and]
          split_ifs <;> first | rfl | (exfalso; omega) | norm_num


      · let p' := 2 * m - p
        have hp'_lt : p' < m := by omega
        have hprev_eq : (if (if p = 0 then 0 else p - 1) < m + 1 then (if p = 0 then 0 else p - 1)
            else 2 * m - (if p = 0 then 0 else p - 1)) = p' + 1 := by
          split_ifs <;> omega
        have hnext_eq : (if (if p + 1 < q then p + 1 else q - 1) < m + 1
            then (if p + 1 < q then p + 1 else q - 1)
            else 2 * m - (if p + 1 < q then p + 1 else q - 1)) = if p' = 0 then 0 else p' - 1 := by
          split_ifs <;> omega
        rw [hprev_eq, hnext_eq]
        simp only [hpm, ↓reduceIte, show 2 * m - p = p' from rfl, show ¬ (p' + 1 = m + 1) by omega, false_and]
        split_ifs <;> first | rfl | (exfalso; omega) | norm_num


    · -- Kind O: numVars = s = q / 2!
      let s := q / 2
      let specO : BlockSpec N := ⟨BlockKind.O, q, hq_pos, hq_dvd, hE_cond⟩
      have hj : j.val < s := j.isLt
      have hval_O : ∀ idx (hidx : idx < q),
          (match blockEntry specO idx with
            | none => 0 | some (r, σ) => if j = r then σ else 0) =
          if idx < s then (if j.val = idx then (1 : ℝ) else 0)
          else if idx < q - s then 0
          else (if j.val = q - 1 - idx then (-1 : ℝ) else 0) := by
        intro idx hidx
        simp only [specO, blockEntry]
        by_cases h1 : idx < s
        · simp [s, h1, Fin.ext_iff]
        · by_cases h2 : idx < q - s
          · simp [s, h1, h2]
          · simp [s, h1, h2, hidx, Fin.ext_iff]
      have hspec_eq : ∀ a b, blockB specO a b =
          if a.val + 1 = b.val then 1
          else if b.val + 1 = a.val then 1
          else if a.val = b.val then (if a.val = 0 then 1 else 0) + (if a.val + 1 = s then (if Even q then -1 else 0) else 0)
          else 0 := fun _ _ => by dsimp only [blockB, specO, BlockSpec.numVars, s]; simp <;> rfl
      change (match blockEntry specO (if p = 0 then 0 else p - 1) with | none => 0 | some (r, σ) => if j = r then σ else 0) +
          (match blockEntry specO (if p + 1 < q then p + 1 else q - 1) with | none => 0 | some (r, σ) => if j = r then σ else 0) =
          ∑ k : Fin specO.numVars,
            (match blockEntry specO p with | none => 0 | some (r, σ) => if k = r then σ else 0) * blockB specO k j
      by_cases hps : p < s
      · -- First half 0 ≤ p < s!
        have hps' : p < specO.numVars := hps
        have hbe : blockEntry specO p = some (⟨p, hps'⟩, 1) := by
          simp [specO, blockEntry, s, hps]
        have hRHS : (∑ k : Fin specO.numVars,
            (match blockEntry specO p with | none => 0 | some (r, σ) => if k = r then σ else 0) * blockB specO k j) =
            blockB specO ⟨p, hps'⟩ j := by
          rw [hbe, Finset.sum_eq_single ⟨p, hps'⟩]
          · simp
          · intro k _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hRHS, hval_O (if p = 0 then 0 else p - 1) (by split_ifs <;> omega),
            hval_O (if p + 1 < q then p + 1 else q - 1) (by split_ifs <;> omega), hspec_eq]
        dsimp
        by_cases hp_last : p + 1 = s
        · have hev_iff : Even q ↔ q = 2 * s := ⟨fun ⟨m, hm⟩ => by omega, fun h => ⟨s, by omega⟩⟩
          have h1 : (if p = 0 then 0 else p - 1) < s := by split_ifs <;> omega
          have h2 : p + 1 < q := by omega
          have h3 : ¬ (p + 1 < s) := by omega
          simp only [h1, h2, h3, hp_last, ↓reduceIte]
          by_cases hev : Even q
          · have hq2s : q = 2 * s := hev_iff.mp hev
            have hnotmid : ¬ (p + 1 < q - s) := by omega
            have hmirror : q - 1 - (p + 1) = p := by omega
            simp only [hev, hnotmid, hmirror, ↓reduceIte]
            split_ifs <;> first | rfl | (exfalso; omega) | norm_num


          · have hq2s1 : q = 2 * s + 1 := by
              have : q ≠ 2 * s := fun h => hev (hev_iff.mpr h)
              omega
            have hmid : p + 1 < q - s := by omega
            simp only [hev, hmid, ↓reduceIte]
            split_ifs <;> first | rfl | (exfalso; omega) | norm_num


        · have h1 : (if p = 0 then 0 else p - 1) < s := by split_ifs <;> omega
          have h2 : p + 1 < q := by omega
          have h3 : p + 1 < s := by omega
          simp only [h1, h2, h3, hp_last, ↓reduceIte, add_zero]
          split_ifs <;> first | rfl | (exfalso; omega) | norm_num


      · by_cases hpmid : p < q - s
        · -- Middle zero entry (only when q = 2s + 1 is odd, p = s)!
          have hbe : blockEntry specO p = none := by simp [specO, blockEntry, s, hps, hpmid]
          rw [hbe]
          simp only [zero_mul, Finset.sum_const_zero]
          rw [hval_O (if p = 0 then 0 else p - 1) (by split_ifs <;> omega),
              hval_O (if p + 1 < q then p + 1 else q - 1) (by split_ifs <;> omega)]
          by_cases hs0 : s = 0
          · omega
          · have hp_eq : p = s := by omega
            have hq_eq : q = 2 * s + 1 := by omega
            have hp_ne0 : p ≠ 0 := by omega
            have hnext_lt : p + 1 < q := by omega
            have hprev_lt : p - 1 < s := by omega
            have hnext_ge : ¬ (p + 1 < s) := by omega
            have hnext_ge2 : ¬ (p + 1 < q - s) := by omega
            have hmir : q - 1 - (p + 1) = p - 1 := by omega
            simp only [hp_ne0, hnext_lt, hprev_lt, hnext_ge, hnext_ge2, hmir, ↓reduceIte]
            split_ifs <;> ring
        · -- Second half q - s ≤ p < q! Mirror p' = q - 1 - p < s!
          let p' := q - 1 - p
          have hp'_lt : p' < specO.numVars := by change p' < q / 2; omega
          have hbe : blockEntry specO p = some (⟨p', hp'_lt⟩, -1) := by
            simp [specO, blockEntry, s, hps, hpmid, hp, p']
          have hRHS : (∑ k : Fin specO.numVars,
              (match blockEntry specO p with | none => 0 | some (r, σ) => if k = r then σ else 0) * blockB specO k j) =
              -blockB specO ⟨p', hp'_lt⟩ j := by
            rw [hbe, Finset.sum_eq_single ⟨p', hp'_lt⟩]
            · simp
            · intro k _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hRHS, hval_O (if p = 0 then 0 else p - 1) (by split_ifs <;> omega),
              hval_O (if p + 1 < q then p + 1 else q - 1) (by split_ifs <;> omega), hspec_eq]
          dsimp
          have hp_ne0 : p ≠ 0 := by omega
          have hnext_mir : (if (if p + 1 < q then p + 1 else q - 1) < s
              then (if j.val = (if p + 1 < q then p + 1 else q - 1) then (1 : ℝ) else 0)
              else if (if p + 1 < q then p + 1 else q - 1) < q - s then 0
              else if j.val = q - 1 - (if p + 1 < q then p + 1 else q - 1) then (-1 : ℝ) else 0) =
              if j.val = (if p' = 0 then 0 else p' - 1) then (-1 : ℝ) else 0 := by
            by_cases hp'0 : p' = 0
            · have hpl : ¬ (p + 1 < q) := by omega
              simp only [hp'0, hpl, ↓reduceIte, show ¬ (q - 1 < s) by omega,
                show ¬ (q - 1 < q - s) by omega, show q - 1 - (q - 1) = 0 by omega]
            · have hpl : p + 1 < q := by omega
              simp only [hp'0, hpl, ↓reduceIte, show ¬ (p + 1 < s) by omega,
                show ¬ (p + 1 < q - s) by omega, show q - 1 - (p + 1) = p' - 1 by omega]
          rw [hnext_mir]
          simp only [hp_ne0, ↓reduceIte]
          by_cases hp'_last : p' + 1 = s
          · have hev_iff : Even q ↔ q = 2 * s := ⟨fun ⟨m, hm⟩ => by omega, fun h => ⟨s, by omega⟩⟩
            simp only [hp'_last, ↓reduceIte]
            by_cases hev : Even q
            · have hq2s : q = 2 * s := hev_iff.mp hev
              have hprev_lt : p - 1 < s := by omega
              have hprev_eq : p - 1 = p' := by omega
              simp only [hev, hprev_lt, hprev_eq, ↓reduceIte]
              split_ifs <;> first | rfl | (exfalso; omega) | norm_num


            · have hq2s1 : q = 2 * s + 1 := by
                have : q ≠ 2 * s := fun h => hev (hev_iff.mpr h)
                omega
              have hprev_ge : ¬ (p - 1 < s) := by omega
              have hprev_mid : p - 1 < q - s := by omega
              simp only [hev, hprev_ge, hprev_mid, ↓reduceIte]
              split_ifs <;> first | rfl | (exfalso; omega) | norm_num


          · have hprev_ge : ¬ (p - 1 < s) := by omega
            have hprev_ge2 : ¬ (p - 1 < q - s) := by omega
            have hprev_mir : q - 1 - (p - 1) = p' + 1 := by omega
            simp only [hp'_last, hprev_ge, hprev_ge2, hprev_mir, ↓reduceIte, add_zero]
            split_ifs <;> first | rfl | (exfalso; omega) | norm_num


  -- Now reduce arbitrary t to p < q via r = (t % 2q).toNat and reflection across q!
  have ht0 := hmod_same 0; rw [add_zero, add_zero] at ht0
  have ht1 := hmod_same 1
  have htm1 := hmod_same (-1)
  have htm1' : blockSeq spec (t - 1) = blockSeq spec ((r : ℤ) - 1) := by
    simpa [sub_eq_add_neg] using htm1
  rw [congrFun htm1' j, congrFun ht1 j]
  simp_rw [congrFun ht0]
  by_cases hrq : r < spec.q
  · exact hstep_r r hrq
  · -- Reflect: p := 2q - 1 - r < q!
    let p : ℕ := 2 * spec.q - 1 - r
    have hp_lt : p < spec.q := by omega
    have href : ∀ u : ℤ, blockSeq spec (2 * (spec.q : ℤ) - 1 - u) = blockSeq spec u := fun u => by
      ext k; simp only [blockSeq, foldedPos_reflect_q]
    have h0 : blockSeq spec (r : ℤ) = blockSeq spec (p : ℤ) := by
      have : (p : ℤ) = 2 * (spec.q : ℤ) - 1 - (r : ℤ) := by omega
      rw [this, href]
    have h1 : blockSeq spec ((r : ℤ) - 1) = blockSeq spec ((p : ℤ) + 1) := by
      have : (p : ℤ) + 1 = 2 * (spec.q : ℤ) - 1 - ((r : ℤ) - 1) := by omega
      rw [this, href]
    have h2 : blockSeq spec ((r : ℤ) + 1) = blockSeq spec ((p : ℤ) - 1) := by
      have : (p : ℤ) - 1 = 2 * (spec.q : ℤ) - 1 - ((r : ℤ) + 1) := by omega
      rw [this, href]
    rw [congrFun h1 j, congrFun h2 j, add_comm]
    simp_rw [congrFun h0]
    exact hstep_r p hp_lt

/-- Every `blockSpace V spec` is common-invariant under `(eq:chain)`. -/
theorem blockSpace_isCommonInvariant {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {N : ℕ} (hN : 0 < N) (spec : BlockSpec N) :
    IsCommonInvariant N (blockSpace V spec) := by
  rw [blockSpace, lem_linear_iff_laplacian_invariant _ (blockMatrix_isSignedPattern hN spec)]
  refine ⟨blockB spec, fun i j => ?_⟩
  rw [two_sub_pathLaplacian_eq hN (fun r => blockMatrix spec r j) i]
  have hrec := blockSeq_recurrence spec (i.val : ℤ) j
  -- Match extCoord (blockMatrix spec) with blockSeq spec at i - 1 and i + 1!
  have hprev : extCoord hN (fun r => blockMatrix spec r j) ((i.val : ℤ) - 1) = blockSeq spec ((i.val : ℤ) - 1) j := by
    by_cases hi0 : i.val = 0
    · simp only [extCoord, hi0, Nat.cast_zero, zero_sub, show (-1 : ℤ) < 0 by omega, ↓reduceDIte,
        blockMatrix, blockSeq, foldedPos_neg_one, foldedPos_of_lt spec.hq_pos spec.hq_pos]
      rw [show foldedPos spec.q spec.hq_pos (0 : ℤ) = 0 by simpa using foldedPos_of_lt (m:=0) spec.hq_pos spec.hq_pos]
    · have hnn : ¬ ((i.val : ℤ) - 1 < 0) := by omega
      have hlt : ¬ ((N : ℤ) ≤ (i.val : ℤ) - 1) := by have := i.isLt; omega
      simp only [extCoord, hnn, hlt, ↓reduceDIte, blockMatrix, blockSeq]
      have : (((i.val : ℤ) - 1).toNat : ℤ) = (i.val : ℤ) - 1 := by omega
      rw [this]
  have hnext : extCoord hN (fun r => blockMatrix spec r j) ((i.val : ℤ) + 1) = blockSeq spec ((i.val : ℤ) + 1) j := by
    by_cases hil : i.val + 1 = N
    · have hnn : ¬ ((i.val : ℤ) + 1 < 0) := by omega
      have hge : (N : ℤ) ≤ (i.val : ℤ) + 1 := by omega
      simp only [extCoord, hnn, hge, ↓reduceDIte, blockMatrix]
      have h1 : (i.val : ℤ) + 1 = (N : ℤ) := by omega
      rw [h1, congrFun (blockSeq_right_endpoint hN spec) j]
      rfl
    · have hnn : ¬ ((i.val : ℤ) + 1 < 0) := by omega
      have hlt : ¬ ((N : ℤ) ≤ (i.val : ℤ) + 1) := by have := i.isLt; omega
      simp only [extCoord, hnn, hlt, ↓reduceDIte, blockMatrix, blockSeq]
      have : (((i.val : ℤ) + 1).toNat : ℤ) = (i.val : ℤ) + 1 := by omega
      rw [this]
  rw [hprev, hnext]
  exact hrec

/-- Helper: two `Fin s → ℝ`-valued sequences satisfying the same recurrence `z(t+1) = z(t) B - z(t-1)`
that agree at `t = -1` and `t = 0` agree for all `t ≥ 0`! -/
lemma seq_eq_of_rec {s : ℕ} (B : Fin s → Fin s → ℝ) (z₁ z₂ : ℤ → Fin s → ℝ)
    (hrec1 : ∀ t : ℕ, ∀ j, z₁ ((t : ℤ) + 1) j = (∑ k, z₁ (t : ℤ) k * B k j) - z₁ ((t : ℤ) - 1) j)
    (hrec2 : ∀ t : ℕ, ∀ j, z₂ ((t : ℤ) + 1) j = (∑ k, z₂ (t : ℤ) k * B k j) - z₂ ((t : ℤ) - 1) j)
    (hneg1 : z₁ (-1) = z₂ (-1)) (h0 : z₁ 0 = z₂ 0) :
    ∀ t : ℕ, z₁ (t : ℤ) = z₂ (t : ℤ) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => exact h0
    | succ m =>
        ext j
        have h1 := hrec1 m j
        have h2 := hrec2 m j
        have hm := ih m (Nat.lt_succ_self m)
        have hprev : z₁ ((m : ℤ) - 1) = z₂ ((m : ℤ) - 1) := by
          cases m with
          | zero => simpa using hneg1
          | succ r => simpa using ih r (by omega)
        have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        rw [hcast, h1, h2, hm, hprev]


end
end RotaSeries.P11
