module

public import RotaSeries.P11.Count

@[expose] public section

namespace RotaSeries.P11
open Set Finset
noncomputable section

/-! ## Section 7: Cosine Eigenbasis and Inclusion Criterion (`Proposition`) -/

/-- The `k`-th cosine eigenmode `v_k(i) = cos(π k (i + 1/2) / N)` on `P_N`. -/
noncomputable def cosMode (N : ℕ) (k i : Fin N) : ℝ :=
  Real.cos (Real.pi * k.val * (i.val + (1 : ℝ) / 2) / N)

/-- Eigenvalue `λ_k = 2 - 2 cos(π k / N)` of `pathLaplacian N` on `cosMode N k`. -/
noncomputable def cosEigenval (N : ℕ) (k : Fin N) : ℝ :=
  2 - 2 * Real.cos (Real.pi * k.val / N)

/-- `cosMode N k` is an eigenvector of `pathLaplacian N` with eigenvalue `2 - 2 cos(π k / N)`. -/
lemma pathLaplacian_cosMode {N : ℕ} (hN : 0 < N) (k i : Fin N) :
    pathLaplacian N (cosMode N k) i = cosEigenval N k * cosMode N k i := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  -- Express extCoord of cosMode at t ∈ {-1, ..., N} directly as cos(π k (t + 1/2) / N)!
  have hext : ∀ (t : ℤ), -1 ≤ t → t ≤ N →
      extCoord hN (cosMode N k) t = Real.cos (Real.pi * k.val * ((t : ℝ) + 1 / 2) / N) := by
    intro t ht1 ht2
    by_cases h0 : t < 0
    · have ht_eq : t = -1 := by omega
      subst ht_eq
      simp only [extCoord, h0, ↓reduceDIte, cosMode, Nat.cast_zero, zero_add]
      have harg : Real.pi * k.val * ((-1 : ℝ) + 1 / 2) / N = -(Real.pi * k.val * (1 / 2) / N) := by ring
      rw [Int.cast_neg, Int.cast_one, harg, Real.cos_neg]
    · by_cases h1 : (N : ℤ) ≤ t
      · have ht_eq : t = (N : ℤ) := by omega
        subst ht_eq
        simp only [extCoord, h0, h1, ↓reduceDIte, cosMode]
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub hN, Nat.cast_one]
        rw [hcast]
        have hsum : Real.pi * k.val * ((N : ℝ) + 1 / 2) / N =
            -(Real.pi * k.val * (((N : ℝ) - 1) + 1 / 2) / N) + (k.val : ℤ) * (2 * Real.pi) := by
          push_cast; field_simp; ring
        rw [Int.cast_natCast, hsum, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      · simp only [extCoord, h0, h1, ↓reduceDIte, cosMode]
        have htoNat : (t.toNat : ℝ) = (t : ℝ) := by
          have : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [htoNat]
  have h2 := two_sub_pathLaplacian_eq hN (cosMode N k) i
  rw [hext (i.val - 1 : ℤ) (by omega) (by have := i.isLt; omega),
      hext (i.val + 1 : ℤ) (by omega) (by have := i.isLt; omega)] at h2
  -- Cosine addition identity: cos(θ - α) + cos(θ + α) = 2 cos(α) cos(θ)!
  let θ : ℝ := Real.pi * k.val * (i.val + 1 / 2) / N
  let α : ℝ := Real.pi * k.val / N
  have hminus : Real.pi * k.val * (((i.val - 1 : ℤ) : ℝ) + 1 / 2) / N = θ - α := by
    push_cast; dsimp only [θ, α]; field_simp; ring
  have hplus : Real.pi * k.val * (((i.val + 1 : ℤ) : ℝ) + 1 / 2) / N = θ + α := by
    push_cast; dsimp only [θ, α]; field_simp; ring
  rw [hminus, hplus, Real.cos_sub, Real.cos_add] at h2
  simp only [cosEigenval, cosMode]
  change pathLaplacian N (cosMode N k) i = (2 - 2 * Real.cos α) * Real.cos θ
  have hcosi : cosMode N k i = Real.cos θ := rfl
  rw [hcosi] at h2
  linarith

/-- The eigenvalues `cosEigenval N k` are strictly increasing (hence pairwise distinct) on `Fin N`. -/
lemma cosEigenval_strictMono {N : ℕ} (hN : 0 < N) : StrictMono (cosEigenval N) := by
  intro a b hab
  simp only [cosEigenval]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha0 : 0 ≤ Real.pi * a.val / N := by positivity
  have ha1 : Real.pi * a.val / N ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    have : (a.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr a.isLt.le
    nlinarith [Real.pi_pos]
  have hb0 : 0 ≤ Real.pi * b.val / N := by positivity
  have hb1 : Real.pi * b.val / N ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    have : (b.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr b.isLt.le
    nlinarith [Real.pi_pos]
  have hlt : Real.pi * a.val / N < Real.pi * b.val / N := by
    apply div_lt_div_of_pos_right _ hNpos
    have : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
    nlinarith [Real.pi_pos]
  have hcos_lt := Real.strictAntiOn_cos ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ hlt
  linarith

/-- The `N` cosine modes `{cosMode N k | k : Fin N}` are linearly independent over `ℝ`
(eigenvectors of a linear operator with distinct eigenvalues, none of which is zero!). -/
lemma cosMode_linearIndependent {N : ℕ} (hN : 0 < N) :
    LinearIndependent ℝ (cosMode N) := by
  -- Every cosMode N k is nonzero (at i = 0, cos(π k / (2N)) > 0 since 0 ≤ π k / (2N) < π / 2!).
  have hne0 : ∀ k : Fin N, cosMode N k ≠ 0 := by
    intro k h0
    have hk0 := congrFun h0 ⟨0, hN⟩
    simp only [cosMode, Pi.zero_apply, Nat.cast_zero, zero_add] at hk0
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have harg_nn : 0 ≤ Real.pi * k.val * (1 / 2) / N := by positivity
    have harg_lt : Real.pi * k.val * (1 / 2) / N < Real.pi / 2 := by
      have hk_lt : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k.isLt
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hpos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
    linarith
  -- Standard induction on support cardinality using the linear map pathLaplacian N!
  let L : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := pathLaplacian N
      map_add' := fun u v => by
        ext i; simp only [pathLaplacian, Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      map_smul' := fun c u => by
        ext i; simp only [pathLaplacian, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring }
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Strong induction on the support size `s.card` of `c`!
  suffices h : ∀ (m : ℕ) (c : Fin N → ℝ),
      (Finset.univ.filter (fun k => c k ≠ 0)).card = m →
      ∑ k : Fin N, c k • cosMode N k = 0 → ∀ k, c k = 0 by
    exact h _ c rfl hc
  intro m
  induction m with
  | zero =>
      intro c hm _ k
      by_contra hck
      have hmem : k ∈ Finset.univ.filter (fun k => c k ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
      have := Finset.card_pos.mpr ⟨k, hmem⟩
      omega
  | succ r ih =>
      intro c hm hsum
      let supp := Finset.univ.filter (fun k => c k ≠ 0)
      change supp.card = _ at hm
      have hne : supp.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k0, hk0_mem⟩ := hne
      have hk0_ne : c k0 ≠ 0 := (Finset.mem_filter.mp hk0_mem).2
      -- Apply (L - λ_{k0} I) to hsum to annihilate k0!
      let c' : Fin N → ℝ := fun k => (cosEigenval N k - cosEigenval N k0) * c k
      have hsum' : ∑ k : Fin N, c' k • cosMode N k = 0 := by
        have hL0 : L (∑ k : Fin N, c k • cosMode N k) = 0 := by rw [hsum, map_zero]
        have hL_eval : L (∑ k : Fin N, c k • cosMode N k) =
            ∑ k : Fin N, (cosEigenval N k * c k) • cosMode N k := by
          rw [map_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [map_smul]
          ext i
          have := pathLaplacian_cosMode hN k i
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul] at this ⊢
          rw [this]; ring
        have hcomb : (∑ k : Fin N, c' k • cosMode N k) =
            L (∑ k : Fin N, c k • cosMode N k) - cosEigenval N k0 • (∑ k : Fin N, c k • cosMode N k) := by
          rw [hL_eval, Finset.smul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _
          simp only [c', smul_smul, sub_mul, sub_smul]

        rw [hcomb, hL0, hsum, smul_zero, sub_zero]
      have hsupp' : Finset.univ.filter (fun k => c' k ≠ 0) = supp.erase k0 := by
        ext k
        simp only [supp, c', Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨fun hEq => h (by rw [hEq, sub_self, zero_mul]),
            fun hck => h (by rw [hck, mul_zero])⟩
        · rintro ⟨hne', hck⟩
          exact mul_ne_zero (sub_ne_zero.mpr ((cosEigenval_strictMono hN).injective.ne hne')) hck
      have hcard' : (Finset.univ.filter (fun k => c' k ≠ 0)).card = r := by
        rw [hsupp', Finset.card_erase_of_mem hk0_mem]; omega
      have hc'0 := ih c' hcard' hsum'
      -- Therefore c k = 0 for all k ≠ k0!
      have hother0 : ∀ k : Fin N, k ≠ k0 → c k = 0 := by
        intro k hne'
        have h0 := hc'0 k
        simp only [c'] at h0
        exact (mul_eq_zero.mp h0).resolve_left
          (sub_ne_zero.mpr ((cosEigenval_strictMono hN).injective.ne hne'))
      -- Plug into hsum: c k0 • cosMode N k0 = 0, contradicting hne0 k0!
      rw [Finset.sum_eq_single k0 (fun k _ hne' => by rw [hother0 k hne', zero_smul])
        (fun h => absurd (Finset.mem_univ k0) h)] at hsum
      have hk0_eq0 : c k0 = 0 := (smul_eq_zero.mp hsum).resolve_right (hne0 k0)
      exact absurd hk0_eq0 hk0_ne

/-- The set of cosine mode indices for `spec : BlockSpec N` (`d = N / q`).
- `G q`: `{ d * j | 0 ≤ j < q }`
- `E q`: `{ d * j | 0 ≤ j < q, Even j }`
- `O q`: `{ d * j | 0 ≤ j < q, Odd j }`. -/
def modeSet {N : ℕ} (spec : BlockSpec N) : Finset (Fin N) :=
  if hN : 0 < N then
    let d := N / spec.q
    have hqd : d * spec.q = N := Nat.div_mul_cancel spec.hq_dvd
    match spec.kind with
    | BlockKind.G =>
        Finset.univ.image (fun j : Fin spec.q => ⟨d * j.val, by
          have := j.isLt; have := spec.hq_pos
          have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hN spec.hq_dvd) spec.hq_pos
          exact (Nat.mul_lt_mul_of_pos_left j.isLt hd).trans_eq hqd⟩)
    | BlockKind.E =>
        (Finset.univ.filter (fun j : Fin spec.q => Even j.val)).image (fun j : Fin spec.q => ⟨d * j.val, by
          have := j.isLt; have := spec.hq_pos
          have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hN spec.hq_dvd) spec.hq_pos
          exact (Nat.mul_lt_mul_of_pos_left j.isLt hd).trans_eq hqd⟩)
    | BlockKind.O =>
        (Finset.univ.filter (fun j : Fin spec.q => Odd j.val)).image (fun j : Fin spec.q => ⟨d * j.val, by
          have := j.isLt; have := spec.hq_pos
          have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hN spec.hq_dvd) spec.hq_pos
          exact (Nat.mul_lt_mul_of_pos_left j.isLt hd).trans_eq hqd⟩)
  else ∅
/-- Every cosine mode in `modeSet spec` lies in the scalar space `blockSpace ℝ spec`. -/
lemma cosMode_mem_blockSpace {N : ℕ} (hN : 0 < N) (spec : BlockSpec N) {k : Fin N}
    (hk : k ∈ modeSet spec) : cosMode N k ∈ blockSpace ℝ spec := by
  let d := N / spec.q
  have hqd : d * spec.q = N := Nat.div_mul_cancel spec.hq_dvd
  have hd_pos : 0 < d := by
    exact Nat.div_pos (Nat.le_of_dvd hN spec.hq_dvd) spec.hq_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq_pos_R : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq_pos
  -- Extract j < q with k.val = d * j (and parity matching spec.kind)!
  have hj_spec : ∃ j : Fin spec.q, k.val = d * j.val ∧
      (spec.kind = BlockKind.E → Even j.val) ∧
      (spec.kind = BlockKind.O → Odd j.val) := by
    simp only [modeSet, hN, ↓reduceDIte] at hk
    cases hkind : spec.kind <;> simp only [hkind] at hk
    · rcases Finset.mem_image.mp hk with ⟨j, _, hEq⟩
      exact ⟨j, congrArg Fin.val hEq.symm, by simp [hkind], by simp [hkind]⟩
    · rcases Finset.mem_image.mp hk with ⟨j, hjf, hEq⟩
      exact ⟨j, congrArg Fin.val hEq.symm, fun _ => (Finset.mem_filter.mp hjf).2, by simp [hkind]⟩
    · rcases Finset.mem_image.mp hk with ⟨j, hjf, hEq⟩
      exact ⟨j, congrArg Fin.val hEq.symm, by simp [hkind], fun _ => (Finset.mem_filter.mp hjf).2⟩
  rcases hj_spec with ⟨j, hkj, hjE, hjO⟩
  -- For k = d * j, cosMode N k i = cos(π * j * (i + 1/2) / q)!
  have hcos_q : ∀ i : Fin N, cosMode N k i = Real.cos (Real.pi * j.val * (i.val + 1 / 2) / spec.q) := by
    intro i
    simp only [cosMode, hkj, Nat.cast_mul]
    congr 1
    have hqd_R : (d : ℝ) * (spec.q : ℝ) = (N : ℝ) := by exact_mod_cast hqd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [← hqd_R]; field_simp
  -- Key symmetry of cos(π j (t + 1/2) / q) under foldedPos:
  -- 1. Period 2q: cos(π j (t + 2q + 1/2) / q) = cos(π j (t + 1/2) / q + 2π j) = cos(...)!
  -- 2. Reflection across 2q - 1: cos(π j (2q - 1 - r + 1/2) / q) = cos(2π j - π j (r + 1/2) / q) = cos(...)!
  have hfold_cos : ∀ i : Fin N,
      Real.cos (Real.pi * j.val * (i.val + 1 / 2) / spec.q) =
      Real.cos (Real.pi * j.val * ((foldedPos spec.q spec.hq_pos (i.val : ℤ) : ℝ) + 1 / 2) / spec.q) := by
    intro i
    let m := i.val / (2 * spec.q)
    let r := i.val % (2 * spec.q)
    have hdiv : i.val = 2 * spec.q * m + r := (Nat.div_add_mod i.val (2 * spec.q)).symm
    have hr_lt : r < 2 * spec.q := Nat.mod_lt _ (by have := spec.hq_pos; omega)
    have hfp_eq : foldedPos spec.q spec.hq_pos (i.val : ℤ) = if r < spec.q then r else 2 * spec.q - 1 - r := by
      simp only [foldedPos]
      have hmod : (i.val : ℤ) % (2 * spec.q : ℤ) = (r : ℤ) := by exact_mod_cast rfl
      rw [hmod]; simp
    rw [hfp_eq]
    have hstep1 : Real.cos (Real.pi * j.val * (i.val + 1 / 2) / spec.q) =
        Real.cos (Real.pi * j.val * (r + 1 / 2) / spec.q) := by
      have hi_R : (i.val : ℝ) = 2 * (spec.q : ℝ) * (m : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
      have harg : Real.pi * j.val * (i.val + 1 / 2) / spec.q =
          Real.pi * j.val * (r + 1 / 2) / spec.q + ((j.val * m : ℕ) : ℤ) * (2 * Real.pi) := by
        rw [hi_R]; push_cast; field_simp; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    rw [hstep1]
    split_ifs with hrq
    · rfl
    · have hsub : ((2 * spec.q - 1 - r : ℕ) : ℝ) = 2 * (spec.q : ℝ) - 1 - (r : ℝ) := by
        have hle : 1 + r ≤ 2 * spec.q := by omega
        have h1 : 2 * spec.q - 1 - r = 2 * spec.q - (1 + r) := by omega
        rw [h1, Nat.cast_sub hle]; push_cast; ring
      rw [hsub]
      have harg : Real.pi * j.val * (2 * (spec.q : ℝ) - 1 - r + 1 / 2) / spec.q =
          -(Real.pi * j.val * (r + 1 / 2) / spec.q) + (j.val : ℤ) * (2 * Real.pi) := by
        push_cast; field_simp; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  -- Reflection inside [0, q): cos(π j (q - 1 - p + 1/2) / q) = (-1)^j * cos(π j (p + 1/2) / q)!
  have hinner_cos : ∀ p : ℕ, p < spec.q →
      Real.cos (Real.pi * j.val * (((spec.q - 1 - p : ℕ) : ℝ) + 1 / 2) / spec.q) =
      (-1 : ℝ) ^ j.val * Real.cos (Real.pi * j.val * ((p : ℝ) + 1 / 2) / spec.q) := by
    intro p hp
    have hsub : ((spec.q - 1 - p : ℕ) : ℝ) = (spec.q : ℝ) - 1 - (p : ℝ) := by
      have hle : 1 + p ≤ spec.q := by omega
      have h1 : spec.q - 1 - p = spec.q - (1 + p) := by omega
      rw [h1, Nat.cast_sub hle]; push_cast; ring
    rw [hsub]
    have harg : Real.pi * j.val * ((spec.q : ℝ) - 1 - p + 1 / 2) / spec.q =
        -(Real.pi * j.val * ((p : ℝ) + 1 / 2) / spec.q) + (j.val : ℤ) * Real.pi := by
      push_cast; field_simp; ring
    rw [harg, Real.cos_add_int_mul_pi, Real.cos_neg]
    norm_cast
  -- Now construct the witness `a : Fin spec.numVars → ℝ` directly!
  refine ⟨fun r => Real.cos (Real.pi * j.val * ((r.val : ℝ) + 1 / 2) / spec.q), fun i => ?_⟩
  rw [hcos_q i, hfold_cos i]
  let p := foldedPos spec.q spec.hq_pos (i.val : ℤ)
  have hp : p < spec.q := foldedPos_lt spec.q spec.hq_pos (i.val : ℤ)
  change Real.cos (Real.pi * j.val * ((p : ℝ) + 1 / 2) / spec.q) =
      ∑ r : Fin spec.numVars, (match blockEntry spec p with | none => 0 | some (m, σ) => if r = m then σ else 0) •
        Real.cos (Real.pi * j.val * ((r.val : ℝ) + 1 / 2) / spec.q)
  cases hkind : spec.kind
  · -- Kind G: p < q = numVars!
    have hbe : blockEntry spec p = some (⟨p, by simp [BlockSpec.numVars, hkind, hp]⟩, 1) := by
      unfold blockEntry; split <;> rename_i he <;> simp [hkind] at he <;> simp [ hp]
    rw [hbe, Finset.sum_eq_single ⟨p, by simp [BlockSpec.numVars, hkind, hp]⟩]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Kind E: Even j.val ⇒ (-1)^j = 1!
    have hj_ev : Even j.val := hjE hkind
    have hpow1 : (-1 : ℝ) ^ j.val = 1 := hj_ev.neg_one_pow
    let s := (spec.q + 1) / 2
    by_cases hps : p < s
    · have hbe : blockEntry spec p = some (⟨p, by simp [BlockSpec.numVars, hkind, s, hps]⟩, 1) := by
        unfold blockEntry; split <;> rename_i he <;> simp [hkind] at he <;> simp [ s, hps]
      rw [hbe, Finset.sum_eq_single ⟨p, by simp [BlockSpec.numVars, hkind, s, hps]⟩]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have ⟨hodd, h3⟩ := spec.hE_cond hkind
      have hmir_lt : spec.q - 1 - p < spec.numVars := by
        rcases hodd with ⟨m, hm⟩; simp [BlockSpec.numVars, hkind]; omega
      have hbe : blockEntry spec p = some (⟨spec.q - 1 - p, hmir_lt⟩, 1) := by
        unfold blockEntry; split <;> rename_i he <;> simp [hkind] at he <;> simp [ s, hps, hp]
      rw [hbe, Finset.sum_eq_single ⟨spec.q - 1 - p, hmir_lt⟩]
      · simp only [↓reduceIte, one_smul]
        have h1 := hinner_cos p hp
        rw [hpow1, one_mul] at h1
        exact h1.symm
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
  · -- Kind O: Odd j.val ⇒ (-1)^j = -1!
    have hj_odd : Odd j.val := hjO hkind
    have hpowm1 : (-1 : ℝ) ^ j.val = -1 := hj_odd.neg_one_pow
    let s := spec.q / 2
    by_cases hps : p < s
    · have hbe : blockEntry spec p = some (⟨p, by simp [BlockSpec.numVars, hkind, s, hps]⟩, 1) := by
        unfold blockEntry; split <;> rename_i he <;> simp [hkind] at he <;> simp [ s, hps]
      rw [hbe, Finset.sum_eq_single ⟨p, by simp [BlockSpec.numVars, hkind, s, hps]⟩]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hpmid : p < spec.q - s
      · -- Middle entry of odd q = 2s + 1: p = s, so q - 1 - p = p, hence cos = -cos ⇒ cos = 0!
        have hbe : blockEntry spec p = none := by unfold blockEntry; split <;> rename_i he <;> simp [hkind] at he <;> simp [ s, hps, hpmid]
        rw [hbe]
        simp only [zero_smul, Finset.sum_const_zero]
        have hmir : spec.q - 1 - p = p := by omega
        have h1 := hinner_cos p hp
        rw [hmir, hpowm1] at h1
        linarith
      · have hmir_lt : spec.q - 1 - p < spec.numVars := by
          simp [BlockSpec.numVars, hkind]; omega
        have hbe : blockEntry spec p = some (⟨spec.q - 1 - p, hmir_lt⟩, -1) := by
          unfold blockEntry; split <;> rename_i he <;> simp [hkind] at he <;> simp [ s, hps, hpmid, hp]
        rw [hbe, Finset.sum_eq_single ⟨spec.q - 1 - p, hmir_lt⟩]
        · simp only [↓reduceIte, smul_eq_mul]
          have h1 := hinner_cos p hp
          rw [hpowm1] at h1
          linarith
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Cardinality of `modeSet spec` equals `spec.numVars`. -/
lemma card_modeSet_eq_numVars {N : ℕ} (hN : 0 < N) (spec : BlockSpec N) :
    (modeSet spec).card = spec.numVars := by
  let d := N / spec.q
  have hqd : d * spec.q = N := Nat.div_mul_cancel spec.hq_dvd
  have hd_pos : 0 < d := by
    exact Nat.div_pos (Nat.le_of_dvd hN spec.hq_dvd) spec.hq_pos
  have hinj : ∀ (f : Fin spec.q → Fin N), (∀ j, (f j).val = d * j.val) → Function.Injective f := by
    intro f hf a b hab
    have := congrArg Fin.val hab
    rw [hf a, hf b] at this
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd_pos this)
  simp only [modeSet, hN, ↓reduceDIte, BlockSpec.numVars]
  cases hk : spec.kind <;> simp only [hk]
  · rw [Finset.card_image_of_injective _ (hinj _ (fun _ => rfl)), Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ (hinj _ (fun _ => rfl))]
    -- Count of even j < q for odd q = 2m + 1 is m + 1 = (q + 1) / 2!
    obtain ⟨⟨m, hqm⟩, _⟩ := spec.hE_cond hk
    have hbij : (Finset.univ.filter (fun j : Fin spec.q => Even j.val)).card = (Finset.range (m + 1)).card := by
      apply Finset.card_bij (fun (j : Fin spec.q) _ => j.val / 2)
      · intro j hj; rw [Finset.mem_range]; have := j.isLt; omega
      · intro a ha b hb hab
        obtain ⟨ka, hka⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨kb, hkb⟩ := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro r hr
        have hr' : r < m + 1 := Finset.mem_range.mp hr
        refine ⟨⟨2 * r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, by dsimp; omega⟩⟩, by dsimp; omega⟩
    rw [hbij, Finset.card_range]; omega
  · rw [Finset.card_image_of_injective _ (hinj _ (fun _ => rfl))]
    -- Count of odd j < q is q / 2!
    have hbij : (Finset.univ.filter (fun j : Fin spec.q => Odd j.val)).card = (Finset.range (spec.q / 2)).card := by
      apply Finset.card_bij (fun (j : Fin spec.q) _ => j.val / 2)
      · intro j hj
        rw [Finset.mem_range]
        obtain ⟨k, hk'⟩ := (Finset.mem_filter.mp hj).2
        have := j.isLt; omega
      · intro a ha b hb hab
        obtain ⟨ka, hka⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨kb, hkb⟩ := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro r hr
        have hr' : r < spec.q / 2 := Finset.mem_range.mp hr
        refine ⟨⟨2 * r + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, by dsimp <;> omega⟩⟩, by dsimp <;> omega⟩
    rw [hbij, Finset.card_range]

/-- **Proposition (Section 3, Spectral Basis and Inclusion Criterion)**:
1. For every `spec : BlockSpec N` (`N ≥ 1`), the scalar space `blockSpace ℝ spec` equals the
   span of `{cosMode N k | k ∈ modeSet spec}` (which is linearly independent of size `spec.numVars`).
2. For any nonzero real vector space `V` and any `spec₁ spec₂ : BlockSpec N`,
   `blockSpace V spec₁ ≤ blockSpace V spec₂ ↔ modeSet spec₁ ⊆ modeSet spec₂`. -/
theorem prop_spectral_inclusion {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V]
    {N : ℕ} (hN : 0 < N) :
    (∀ spec : BlockSpec N,
      blockSpace ℝ spec = Submodule.span ℝ (cosMode N '' (modeSet spec : Set (Fin N)))) ∧
    (∀ spec₁ spec₂ : BlockSpec N,
      blockSpace V spec₁ ≤ blockSpace V spec₂ ↔ modeSet spec₁ ⊆ modeSet spec₂) := by
  classical
  -- Step 1: Prove scalar equality `blockSpace ℝ spec = span (cosMode N '' modeSet spec)` by dimension!
  have hscalar : ∀ spec : BlockSpec N,
      blockSpace ℝ spec = Submodule.span ℝ (cosMode N '' (modeSet spec : Set (Fin N))) := by
    intro spec
    let Mspan := Submodule.span ℝ (cosMode N '' (modeSet spec : Set (Fin N)))
    have hle : Mspan ≤ blockSpace ℝ spec := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact cosMode_mem_blockSpace hN spec hk
    -- Compute finrank of Mspan = (modeSet spec).card = spec.numVars,
    -- and finrank of blockSpace ℝ spec = spec.numVars (via linear equivalence Fin spec.numVars ≃ₗ blockSpace ℝ spec)!
    let emb : (Fin spec.numVars → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
      { toFun := fun a i => ∑ k : Fin spec.numVars, blockMatrix spec i k * a k
        map_add' := fun a b => by
          ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring }
    have hemb_range : LinearMap.range emb = blockSpace ℝ spec := by
      ext x; simp [emb, blockSpace, patternSubspace, smul_eq_mul,funext_iff,eq_comm]
    have hfin_blk : Module.finrank ℝ (blockSpace ℝ spec) ≤ spec.numVars := by
      rw [← hemb_range]
      calc Module.finrank ℝ (LinearMap.range emb)
          ≤ Module.finrank ℝ (Fin spec.numVars → ℝ) := LinearMap.finrank_range_le emb
        _ = spec.numVars := by simp
    have hlin_sub : LinearIndependent ℝ (fun k : {k // k ∈ modeSet spec} => cosMode N k.1) :=
      (cosMode_linearIndependent hN).comp Subtype.val Subtype.val_injective
    have hspan_range : Mspan = Submodule.span ℝ (Set.range (fun k : {k // k ∈ modeSet spec} => cosMode N k.1)) := by
      have hs : cosMode N '' (modeSet spec : Set (Fin N)) = Set.range (fun k : {k // k ∈ modeSet spec} => cosMode N k.1) := by
        ext v; simp [Set.mem_image,Set.mem_range]
      exact congrArg (Submodule.span ℝ) hs
    have hfin_span : Module.finrank ℝ Mspan = spec.numVars := by
      rw [hspan_range, finrank_span_eq_card hlin_sub, Fintype.card_coe, card_modeSet_eq_numVars hN spec]
    exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
  -- Step 2: General V inclusion equivalence!
  refine ⟨hscalar, fun spec₁ spec₂ => ?_⟩
  constructor
  · intro hle_V
    -- Restrict to a 1-dimensional line `ℝ • v0` inside V to deduce scalar inclusion!
    obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
    obtain ⟨φ, hφ⟩ := exists_dual_ne_zero hv0
    have hle_R : blockSpace ℝ spec₁ ≤ blockSpace ℝ spec₂ := by
      rintro u ⟨a, ha⟩
      have hmem1 : (fun i => u i • v0) ∈ blockSpace V spec₁ := by
        refine ⟨fun k => a k • v0, fun i => ?_⟩
        change u i • v0 = _
        rw [ha i, Finset.sum_smul]
        apply Finset.sum_congr rfl; intro k _; rw [smul_smul]; rfl
      rcases hle_V hmem1 with ⟨b, hb⟩
      refine ⟨fun k => φ (b k) / φ v0, fun i => ?_⟩
      have h1 := congrArg φ (hb i)
      simp only [map_smul, smul_eq_mul, map_sum] at h1
      have h2 : u i = (∑ k, blockMatrix spec₂ i k * φ (b k)) / φ v0 := by
        rw [← h1, mul_div_cancel_right₀ _ hφ]
      rw [h2, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; simp only [smul_eq_mul]; ring
    -- Deduce modeSet spec₁ ⊆ modeSet spec₂ from linear independence of cosMode N!
    intro k hk1
    have hmem2 : cosMode N k ∈ Submodule.span ℝ (cosMode N '' (modeSet spec₂ : Set (Fin N))) := by
      rw [← hscalar spec₂]
      exact hle_R (cosMode_mem_blockSpace hN spec₁ hk1)
    by_contra hk2
    -- Express cosMode N k as a linear combination of modes in modeSet spec₂, contradicting linear independence!
    exact (cosMode_linearIndependent hN).notMem_span_image hk2 hmem2
















  · intro hsub_modes
    -- Mode inclusion ⇒ scalar inclusion ⇒ general V inclusion (coordinate-wise via any basis of V or directly!)
    have hle_R : blockSpace ℝ spec₁ ≤ blockSpace ℝ spec₂ := by
      rw [hscalar spec₁, hscalar spec₂]
      exact Submodule.span_mono (Set.image_mono (by exact_mod_cast hsub_modes))
    -- Every column j of blockMatrix spec₁ lies in blockSpace ℝ spec₁ ≤ blockSpace ℝ spec₂,
    -- giving a real transition matrix T with blockMatrix spec₁ = blockMatrix spec₂ * T!
    have hex_T : ∀ j : Fin spec₁.numVars, ∃ c : Fin spec₂.numVars → ℝ,
        ∀ i : Fin N, blockMatrix spec₁ i j = ∑ k : Fin spec₂.numVars, blockMatrix spec₂ i k * c k := by
      intro j
      have hcol_mem : (fun i => blockMatrix spec₁ i j) ∈ blockSpace ℝ spec₁ := by
        refine ⟨fun k => if k = j then 1 else 0, fun i => ?_⟩
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      rcases hle_R hcol_mem with ⟨c, hc⟩
      exact ⟨c, fun i => by simpa [smul_eq_mul] using hc i⟩
    choose T hT using hex_T
    rintro x ⟨a, ha⟩
    refine ⟨fun k => ∑ j : Fin spec₁.numVars, T j k • a j, fun i => ?_⟩
    rw [ha i]
    simp_rw [hT, Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]


end
end RotaSeries.P11
