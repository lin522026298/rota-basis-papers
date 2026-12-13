module

public import RotaSeries.P11.Linear

@[expose] public section

namespace RotaSeries.P11
open Set Finset
noncomputable section

/-! ## Section 5: The Four Block Families and Exact Classification (`th:classification`) -/

/-- The three block families from Theorem 1.1:
- `G q` (`q ≥ 1`): `(x_1, ..., x_q)` (`s = q`)
- `E q` (`q ≥ 3` odd, `q = 2s - 1`): `(x_1, ..., x_{s-1}, x_s, x_{s-1}, ..., x_1)`
- `O q` (`q ≥ 1`): `O_{2s} = (x_1, ..., x_s, -x_s, ..., -x_1)` for even `q = 2s`,
  and `O_{2s+1} = (x_1, ..., x_s, 0, -x_s, ..., -x_1)` for odd `q = 2s + 1` (with `O_1 = (0)`). -/
inductive BlockKind
  | G
  | E
  | O
  deriving DecidableEq, Repr

/-- A valid block specification for the path `P_N` (`N ≥ 1`). -/
structure BlockSpec (N : ℕ) where
  kind : BlockKind
  q : ℕ
  hq_pos : 0 < q
  hq_dvd : q ∣ N
  hE_cond : kind = BlockKind.E → Odd q ∧ 3 ≤ q
  deriving DecidableEq

/-- Number of free variables `s` in a block specification. -/
def BlockSpec.numVars {N : ℕ} (spec : BlockSpec N) : ℕ :=
  match spec.kind with
  | BlockKind.G => spec.q
  | BlockKind.E => (spec.q + 1) / 2
  | BlockKind.O => spec.q / 2

/-- Entry `(var_index, sign)` inside a single block of length `q` at position `p < q`.
Returns `none` for a zero entry, or `some (k, σ)` with `k : Fin spec.numVars`, `σ ∈ {1, -1}`. -/
def blockEntry {N : ℕ} (spec : BlockSpec N) (p : ℕ) : Option (Fin spec.numVars × ℝ) :=
  match hkind : spec.kind with
  | BlockKind.G =>
      if hp : p < spec.q then some (⟨p, by simp [BlockSpec.numVars, hkind, hp]⟩, 1) else none
  | BlockKind.E =>
      let s := (spec.q + 1) / 2
      if hp : p < s then some (⟨p, by simp [BlockSpec.numVars, hkind, s, hp]⟩, 1)
      else if hp2 : p < spec.q then
        some (⟨spec.q - 1 - p, by
          have ⟨hodd, h3⟩ := spec.hE_cond hkind
          rcases hodd with ⟨m, hm⟩
          simp [BlockSpec.numVars, hkind]; omega⟩, 1)
      else none
  | BlockKind.O =>
      let s := spec.q / 2
      if hp : p < s then some (⟨p, by simp [BlockSpec.numVars, hkind, s, hp]⟩, 1)
      else if hp2 : p < spec.q - s then none
      else if hp3 : p < spec.q then
        some (⟨spec.q - 1 - p, by simp [BlockSpec.numVars, hkind]; omega⟩, -1)
      else none

/-- Position within the base block of length `q` after alternating `S, rev(S), S, rev(S), ...`
for any integer index `t : ℤ` (extended periodically with period `2q` and reflection across `0` and `q`). -/
def foldedPos (q : ℕ) (hq : 0 < q) (t : ℤ) : ℕ :=
  let r := (t % (2 * q : ℤ)).toNat
  if r < q then r else 2 * q - 1 - r

lemma foldedPos_lt (q : ℕ) (hq : 0 < q) (t : ℤ) : foldedPos q hq t < q := by
  dsimp only [foldedPos]
  have hmod_nn : 0 ≤ t % (2 * q : ℤ) := Int.emod_nonneg t (by omega)
  have hmod_lt : t % (2 * q : ℤ) < (2 * q : ℤ) := Int.emod_lt_of_pos t (by omega)
  split_ifs with h <;> omega

lemma foldedPos_neg_one (q : ℕ) (hq : 0 < q) : foldedPos q hq (-1) = 0 := by
  dsimp only [foldedPos]
  have hmod : (-1 : ℤ) % (2 * q : ℤ) = (2 * q : ℤ) - 1 := by
    have h1 : (-1 : ℤ) = ((2 * q : ℤ) - 1) + (2 * q : ℤ) * (-1) := by ring
    rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod]
  have htoNat : ((2 * q : ℤ) - 1).toNat = 2 * q - 1 := by omega
  rw [htoNat]
  have hnotlt : ¬ (2 * q - 1 < q) := by omega
  simp [hnotlt]

lemma foldedPos_of_lt {q : ℕ} (hq : 0 < q) {m : ℕ} (hm : m < q) :
    foldedPos q hq (m : ℤ) = m := by
  dsimp only [foldedPos]
  have hmod : (m : ℤ) % (2 * q : ℤ) = (m : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  simp [hm]

lemma foldedPos_reflect_zero (q : ℕ) (hq : 0 < q) (t : ℤ) :
    foldedPos q hq (-1 - t) = foldedPos q hq t := by
  dsimp only [foldedPos]
  let m : ℤ := 2 * q
  have hm : 0 < m := by omega
  have h1 : 0 ≤ t % m := Int.emod_nonneg t (by omega)
  have h2 : t % m < m := Int.emod_lt_of_pos t hm
  have hneg : (-1 - t) % m = m - 1 - t % m := by
    have hmod_eq : (-1 - t) % m = (m - 1 - t % m) % m := by
      rw [Int.sub_emod, Int.sub_emod (m - 1), Int.emod_emod]
      congr 1
      have h1' : (m - 1) % m = (-1) % m := by
        have : m - 1 = -1 + m := by ring
        rw [this, Int.add_emod_right]
      rw [h1']
    rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hneg]
  dsimp only [m] at h1 h2 ⊢
  split_ifs <;> omega

lemma foldedPos_reflect_q (q : ℕ) (hq : 0 < q) (t : ℤ) :
    foldedPos q hq (2 * (q : ℤ) - 1 - t) = foldedPos q hq t := by
  have hper : ∀ u : ℤ, foldedPos q hq (u + 2 * (q : ℤ)) = foldedPos q hq u := fun u => by
    simp only [foldedPos, Int.add_emod_right]
  have h1 := foldedPos_reflect_zero q hq t
  have h2 : (2 * (q : ℤ) - 1 - t) = (-1 - t) + 2 * (q : ℤ) := by ring
  rw [h2, hper (-1 - t), h1]

lemma foldedPos_add_q (q : ℕ) (hq : 0 < q) (t : ℤ) :
    foldedPos q hq (t + (q : ℤ)) = q - 1 - foldedPos q hq t := by
  dsimp only [foldedPos]
  let m : ℤ := 2 * q
  have hm : 0 < m := by omega
  have h1 : 0 ≤ t % m := Int.emod_nonneg t (by omega)
  have h2 : t % m < m := Int.emod_lt_of_pos t hm
  have hadd : (t + q) % m = if t % m < q then t % m + q else t % m - q := by
    split_ifs with hlt
    · have hmod_eq : (t + q) % m = (t % m + q) % m := by
        symm; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
    · have hmod_eq : (t + q) % m = (t % m - q) % m := by
        have hstep : (t % m - q) % m = (t % m + q) % m := by
          have : t % m + q = (t % m - q) + m := by dsimp [m]; ring
          rw [this, Int.add_emod_right]
        rw [hstep]; symm; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hadd]
  dsimp only [m] at h1 h2 ⊢
  split_ifs <;> omega

/-- The pattern matrix `Z_spec : Fin N → Fin spec.numVars → ℝ` for a block specification `spec`. -/
def blockMatrix {N : ℕ} (spec : BlockSpec N) (i : Fin N) (k : Fin spec.numVars) : ℝ :=
  match blockEntry spec (foldedPos spec.q spec.hq_pos (i.val : ℤ)) with
  | none => 0
  | some (j, σ) => if k = j then σ else 0

/-- The extended infinite sequence `blockSeq spec : ℤ → Fin spec.numVars → ℝ`
alternating `S` and `rev(S)`. -/
def blockSeq {N : ℕ} (spec : BlockSpec N) (t : ℤ) (k : Fin spec.numVars) : ℝ :=
  match blockEntry spec (foldedPos spec.q spec.hq_pos t) with
  | none => 0
  | some (j, σ) => if k = j then σ else 0

/-- The subspace of `Fin N → V` associated with `spec : BlockSpec N`. -/
def blockSpace (V : Type*) [AddCommGroup V] [Module ℝ V] {N : ℕ} (spec : BlockSpec N) :
    Submodule ℝ (Fin N → V) :=
  patternSubspace (blockMatrix spec)

lemma blockEntry_sign {N : ℕ} (spec : BlockSpec N) (p : ℕ) (k : Fin spec.numVars) (σ : ℝ)
    (h : blockEntry spec p = some (k, σ)) : σ = 1 ∨ σ = -1 := by
  rcases spec with ⟨kind, q, hq_pos, hq_dvd, hE_cond⟩
  cases kind <;> simp only [blockEntry] at h <;> split_ifs at h <;> cases h <;> simp

lemma blockMatrix_isSignedPattern {N : ℕ} (hN : 0 < N) (spec : BlockSpec N) :
    IsSignedPattern N spec.numVars (blockMatrix spec) := by
  refine ⟨?_, ?_⟩
  · intro i
    simp only [blockMatrix]
    cases h : blockEntry spec (foldedPos spec.q spec.hq_pos (i.val : ℤ)) with
    | none => exact Or.inl (fun _ => rfl)
    | some p =>
        exact Or.inr ⟨p.1, p.2, blockEntry_sign spec _ p.1 p.2 h, fun _ => rfl⟩
  · rcases spec with ⟨kind, q, hq_pos, hq_dvd, hE_cond⟩
    intro k
    have hqN : q ≤ N := by
      rcases hq_dvd with ⟨d, hd⟩
      cases d with
      | zero => simp at hd; omega
      | succ d' =>
          have : q * (d' + 1) = N := hd.symm
          nlinarith
    have hk_lt_q : k.val < q := by
      have hk := k.isLt
      cases kind
      · exact hk
      · have ⟨_, h3⟩ := hE_cond rfl; dsimp only [BlockSpec.numVars] at hk; omega
      · dsimp only [BlockSpec.numVars] at hk; omega
    refine ⟨⟨k.val, by omega⟩, ?_⟩
    simp only [blockMatrix, foldedPos_of_lt hq_pos hk_lt_q]
    have hbe : blockEntry (⟨kind, q, hq_pos, hq_dvd, hE_cond⟩ : BlockSpec N) k.val = some (k, 1) := by
      cases kind
      · simp [blockEntry, hk_lt_q]
      · have hk : k.val < (q + 1) / 2 := k.isLt
        simp [blockEntry, hk]
      · have hk : k.val < q / 2 := k.isLt
        simp [blockEntry, hk]
    rw [hbe]; simp

/-- Right-endpoint boundary equality for `blockSeq`: `blockSeq spec N = blockSeq spec (N - 1)`
because `q ∣ N`. -/
lemma blockSeq_right_endpoint {N : ℕ} (hN : 0 < N) (spec : BlockSpec N) :
    blockSeq spec (N : ℤ) = blockSeq spec ((N - 1 : ℕ) : ℤ) := by
  ext k
  simp only [blockSeq]
  congr 1
  rcases spec.hq_dvd with ⟨d, hd⟩
  have hq := spec.hq_pos
  have hpos_d : 0 < d := by
    cases d with
    | zero => simp at hd; omega
    | succ _ => exact Nat.succ_pos _
  -- Show foldedPos q N = foldedPos q (N - 1) for any multiple N = q * d (d ≥ 1)!
  have hfp : foldedPos spec.q hq (spec.q * d : ℤ) = foldedPos spec.q hq ((spec.q * d : ℤ) - 1) := by
    by_cases heven : d % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, d = 2 * m := ⟨d / 2, by omega⟩
      have h1 : (spec.q * d : ℤ) = (0 : ℤ) + (2 * (spec.q : ℤ)) * (m : ℤ) := by rw [hm]; push_cast; ring
      have h2 : (spec.q * d : ℤ) - 1 = (-1 : ℤ) + (2 * (spec.q : ℤ)) * (m : ℤ) := by rw [hm]; push_cast; ring
      conv_lhs => rw [h1]
      conv_rhs => rw [h2]
      have hL : foldedPos spec.q hq ((0 : ℤ) + (2 * (spec.q : ℤ)) * (m : ℤ)) = 0 := by
        simp only [foldedPos, Int.add_mul_emod_self_left, Int.zero_emod, Int.toNat_zero, hq, ↓reduceIte]
      have hR : foldedPos spec.q hq ((-1 : ℤ) + (2 * (spec.q : ℤ)) * (m : ℤ)) = foldedPos spec.q hq (-1) := by
        simp only [foldedPos, Int.add_mul_emod_self_left]
      rw [hL, hR, foldedPos_neg_one spec.q hq]
    · obtain ⟨m, hm⟩ : ∃ m, d = 2 * m + 1 := ⟨d / 2, by omega⟩
      have h1 : (spec.q * d : ℤ) = (spec.q : ℤ) + (2 * (spec.q : ℤ)) * (m : ℤ) := by rw [hm]; push_cast; ring
      have h2 : (spec.q * d : ℤ) - 1 = ((spec.q : ℤ) - 1) + (2 * (spec.q : ℤ)) * (m : ℤ) := by rw [hm]; push_cast; ring
      conv_lhs => rw [h1]
      conv_rhs => rw [h2]
      simp only [foldedPos, Int.add_mul_emod_self_left]
      have hm1 : (spec.q : ℤ) % (2 * (spec.q : ℤ)) = (spec.q : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have hm2 : ((spec.q : ℤ) - 1) % (2 * (spec.q : ℤ)) = (spec.q : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm1, hm2]
      have ht1 : (spec.q : ℤ).toNat = spec.q := by omega
      have ht2 : ((spec.q : ℤ) - 1).toNat = spec.q - 1 := by omega
      rw [ht1, ht2]
      simp only [lt_irrefl, ↓reduceIte, show spec.q - 1 < spec.q by omega]
      omega
  have hN1 : (N : ℤ) = (spec.q : ℤ) * (d : ℤ) := by exact_mod_cast hd
  have hN2 : ((N - 1 : ℕ) : ℤ) = (spec.q : ℤ) * (d : ℤ) - 1 := by omega
  rw [hN1, hN2, hfp]

/-- Explicit matrix `B_spec` for `spec : BlockSpec N` such that `blockSeq spec` satisfies the
recurrence `z_{t+1} + z_{t-1} = z_t B_spec` for EVERY integer `t : ℤ`! -/
def blockB {N : ℕ} (spec : BlockSpec N) (a b : Fin spec.numVars) : ℝ :=
  if a.val + 1 = b.val then 1
  else if b.val + 1 = a.val then
    if a.val + 1 = spec.numVars ∧ spec.kind = BlockKind.E then 2 else 1
  else if a.val = b.val then
    (if a.val = 0 then 1 else 0) +
    (if a.val + 1 = spec.numVars then
      match spec.kind with
      | BlockKind.G => 1
      | BlockKind.O => if Even spec.q then -1 else 0
      | BlockKind.E => 0
     else 0)
  else 0

end
end RotaSeries.P11
