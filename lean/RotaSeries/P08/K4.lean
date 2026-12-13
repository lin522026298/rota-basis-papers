module

public import RotaSeries.P08.SAT

/-!
Local cuts. Vertices v,w,z are listed in this order. A bit on each edge
records the tree receiving it. The fourth vertex is the common root.
-/

@[expose] public section

namespace RotaSeries.P08.Columns

structure K4 where
  rv : Bool
  rw : Bool
  rz : Bool
  vw : Bool
  vz : Bool
  wz : Bool

namespace K4

/-- Respect the selected edges. At the roots of the first three edges allow
separate potentials. This also treats a triangle with three attachments. -/
abbrev Respects (K : K4) (s u v w a b c : Bool) : Prop :=
  (K.rv = s → u = a) ∧ (K.rw = s → v = b) ∧ (K.rz = s → w = c) ∧
  (K.vw = s → a = b) ∧ (K.vz = s → a = c) ∧ (K.wz = s → b = c)

abbrev Zero (a b c : Bool) := a = false ∧ b = false ∧ c = false

/-- Both colours span the K4, by the absence of a nonconstant cut. -/
abbrev Both (K : K4) : Prop :=
  ∀ s a b c, K.Respects s false false false a b c → Zero a b c

set_option maxHeartbeats 1600000 in
private theorem table : ∀ a b c d e f : Bool, c ≠ d →
    (Both ⟨a,b,c,d,e,f⟩ ↔ (a = f ∧ b = e ∧ a ≠ b)) := by
  decide +kernel

/-- Under the split of {rz,vw}, the remaining four edges are two opposite
pairs. There are exactly four allocations, one for each choice of rv and rz. -/
theorem paths (K : K4) (h : K.rz ≠ K.vw) :
    K.Both ↔ (K.rv = K.wz ∧ K.rw = K.vz ∧ K.rv ≠ K.rw) :=
  table K.rv K.rw K.rz K.vw K.vz K.wz h

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000 in
private theorem extendTable : ∀ a b c d e f : Bool, Both ⟨a,b,c,d,e,f⟩ →
    ∀ s u v w, ∃ x y z, Respects ⟨a,b,c,d,e,f⟩ s u v w x y z := by
  decide +kernel

/-- An arbitrary labelling of the three attachment points extends through
each of the two forests on the triangle vertices. -/
theorem extend (K : K4) (h : K.Both) (s u v w : Bool) :
    ∃ x y z, K.Respects s u v w x y z :=
  extendTable K.rv K.rw K.rz K.vw K.vz K.wz h s u v w

theorem mixed (K : K4) (h : K.Both) : NAE K.rv K.rw K.rz = true := by
  by_contra hn
  have H : K.rv = K.rw ∧ K.rw = K.rz := by simpa [NAE] using hn
  have H0 := h (!K.rv) true true true
  simp [Respects,Zero,← H.2,← H.1] at H0

/-- The forward construction assigns each triangle edge to the side
opposite its tail's attachment. -/
def triangle (a b c : Bool) : K4 := ⟨a,b,c,!a,!c,!b⟩

theorem triangle_iff (a b c : Bool) : (triangle a b c).Both ↔ NAE a b c = true := by
  cases a <;> cases b <;> cases c <;> decide

def localPath (b : Bool) : K4 := ⟨!b,b,b,!b,b,!b⟩

theorem localPath_both (b : Bool) : (localPath b).Both := by
  cases b <;> decide

def edgeCount (K : K4) (s : Bool) : ℕ :=
  (K.rv == s).toNat + (K.rw == s).toNat + (K.rz == s).toNat +
  (K.vw == s).toNat + (K.vz == s).toNat + (K.wz == s).toNat

theorem edgeCount_eq (K : K4) (h : K.Both) (s : Bool) : K.edgeCount s = 3 := by
  have t : ∀ a b c d e f : Bool, Both ⟨a,b,c,d,e,f⟩ →
      ∀ side, edgeCount ⟨a,b,c,d,e,f⟩ side = 3 := by decide +kernel
  exact t _ _ _ _ _ _ h s

end K4
end RotaSeries.P08.Columns
