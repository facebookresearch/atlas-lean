/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Board
import Mathlib.Tactic.FinCases

/-!
# A cell for one dense clause slot

The first six variables are west, north, center, buffer, east and south. Each of the three
crossing computations uses three more variables. Clauses 0 through 35 describe four NAND gates
per XOR. Clauses 36 through 38 update the horizontal signal, and the last five clauses carry
signals to neighboring cells or pin the two horizontal ends. Slots without wires in an active
clause are true, so an unused constraint can keep its location in the layout.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

/-- The fifteen local variable indices of one crossing cell. -/
public abbrev Var := Fin 15

/-- Clause numbers, including the four seam clauses and the west pin. -/
public abbrev Row := Fin 44

/-- The twelve NAND gates, specified by two inputs and one output. -/
@[expose] public def gate : Fin 12 → Var × Var × Var :=
  ![(0, 1, 6), (0, 6, 7), (1, 6, 8), (7, 8, 2),
    (1, 2, 9), (1, 9, 10), (2, 9, 11), (10, 11, 3),
    (0, 2, 12), (0, 12, 13), (2, 12, 14), (13, 14, 5)]

/-- For a literal position, the cell offset (0 here, 1 east, 2 south) and variable.
Only used positions matter. -/
@[expose] public def target (c : Row) (j : Fin 3) : Fin 3 × Var :=
  if h : c.val < 36 then
    let g := gate ⟨c.val / 3, by omega⟩
    (0, if c.val % 3 = 0 then ![g.1, g.2.1, g.2.2] j
      else if j = 0 then (if c.val % 3 = 1 then g.1 else g.2.1) else g.2.2)
  else if c.val = 36 then (0, ![3, 4, 1] j)
  else if c.val < 39 then (0, if j = 0 then (if c.val = 37 then 1 else 3) else 4)
  else if c.val < 41 then (if j = 0 then (0, 4) else (1, 0))
  else if c.val < 43 then (if j = 0 then (0, 5) else (2, 1))
  else (0, 0)

/-- Last active literal index. `hit` records a present literal, `east` a right neighbor. -/
@[expose] public def last (hit east : Bool) (c : Row) : Fin 3 :=
  if c.val < 36 then (if c.val % 3 = 0 then 2 else 1)
  else if c.val = 36 ∧ hit then 2
  else if c.val = 43 ∨ (c.val = 40 ∧ ¬east) then 0 else 1

/-- Forbidden assignment bit for an active position, or `none` for a true literal.
`pos` is the desired vertical bit when `hit` holds. `east` and `south` denote neighbors,
and `first` denotes the left boundary. -/
@[expose] public def forbid (hit pos east south first : Bool) (c : Row) (j : Fin 3) : Option Bool :=
  if c.val < 36 then some (decide (c.val % 3 = 0))
  else if c.val = 36 then some (![false, true, !pos] j)
  else if c.val = 37 then (if hit then some (if j = 0 then pos else false) else none)
  else if c.val = 38 then some (decide (j = 0))
  else if c.val = 39 then (if east then some (decide (j = 0)) else none)
  else if c.val = 40 then some (decide (j ≠ 0))
  else if c.val < 43 then
    (if south then some (decide ((c.val = 41) ↔ (j = 0))) else none)
  else if first then some true else none

/-- The output horizontal bit after reading a possibly absent signed literal. -/
@[expose] public def advance (hit pos w n : Bool) : Bool := w || (hit && (n == pos))

/-- The clauses of this cell hold for local values `a` and the west and north values of
the cells to the right and below. Missing neighbors impose no matching condition. -/
@[expose] public def Holds (hit pos east south first : Bool) (a : Var → Bool) (r d : Bool) : Prop :=
  ∀ c, ∃ j ≤ last hit east c, ∀ b, forbid hit pos east south first c j = some b →
    (if (target c j).1 = 0 then a (target c j).2 else if (target c j).1 = 1 then r else d) ≠ b

private def nand (x y : Bool) := !(x && y)

private def valid (k : Fin 3) (p : Fin 3 → Option Bool) (a : Fin 3 → Bool) :=
  ∃ j ≤ k, ∀ b, p j = some b → a j ≠ b

private theorem nand_iff (x y z : Bool) :
    (valid 2 (fun _ => some true) ![x, y, z] ∧
      valid 1 (fun _ => some false) ![x, z, z] ∧ valid 1 (fun _ => some false) ![y, z, z]) ↔
      z = nand x y := by
  revert x y z
  unfold valid
  decide +kernel

private theorem blocks (P : Row → Prop) : (∀ c, P c) ↔
    (∀ k : Fin 12, P ⟨3 * k.val, by omega⟩ ∧ P ⟨3 * k.val + 1, by omega⟩ ∧
      P ⟨3 * k.val + 2, by omega⟩) ∧
    P 36 ∧ P 37 ∧ P 38 ∧ P 39 ∧ P 40 ∧ P 41 ∧ P 42 ∧ P 43 := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, and_assoc]
  rfl

private theorem update : ∀ (hit pos n b e : Bool),
    (valid (if hit then 2 else 1) (fun j => some (![false, true, !pos] j)) ![b, e, n] ∧
     valid 1 (fun j => if hit then some (if j = 0 then pos else false) else none) ![n, e, e] ∧
     valid 1 (fun j => some (decide (j = 0))) ![b, e, e]) ↔ e = advance hit pos b n := by
  unfold valid
  decide +kernel

set_option synthInstance.maxSize 512 in
private theorem seams : ∀ (east south first w e s r d : Bool),
    (valid 1 (fun j => if east then some (decide (j = 0)) else none) ![e, r, r] ∧
     valid (if east then 1 else 0) (fun j => some (decide (j ≠ 0))) ![e, r, r] ∧
     valid 1 (fun j => if south then some (decide (j = 0)) else none) ![s, d, d] ∧
     valid 1 (fun j => if south then some (decide (j ≠ 0)) else none) ![s, d, d] ∧
     valid 0 (fun _ => if first then some true else none) ![w, w, w]) ↔
    (east → e = r) ∧ (¬east → e = true) ∧ (south → s = d) ∧ (first → w = false) := by
  unfold valid
  decide +kernel

private theorem gates (hit pos east south first : Bool) (a : Var → Bool) (r d : Bool) :
    Holds hit pos east south first a r d ↔
    (∀ k, a (gate k).2.2 = nand (a (gate k).1) (a (gate k).2.1)) ∧
    a 4 = advance hit pos (a 3) (a 1) ∧ (east → a 4 = r) ∧ (¬east → a 4 = true) ∧
    (south → a 5 = d) ∧ (first → a 0 = false) := by
  let P (c : Row) := valid (last hit east c) (forbid hit pos east south first c)
    (fun j => if (target c j).1 = 0 then a (target c j).2 else
      if (target c j).1 = 1 then r else d)
  have congr {k l : Fin 3} {f g : Fin 3 → Option Bool} {u v : Fin 3 → Bool}
      (hk : k = l) (hf : ∀ i, f i = g i) (hu : ∀ i, u i = v i) : valid k f u ↔ valid l g v := by
    rw [hk, funext hf, funext hu]
  change (∀ c, P c) ↔ _
  rw [blocks]
  apply and_congr
  · refine forall_congr' fun k => ?_
    rw [← nand_iff]
    apply and_congr _ (and_congr _ _) <;> apply congr <;>
      first | (fin_cases k <;> rfl) | (intro i; fin_cases i <;> fin_cases k <;> rfl)
  · rw [← update, ← seams]
    conv_rhs => rw [and_assoc, and_assoc]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_
      (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))))
    all_goals apply congr <;> first | rfl | (intro i; fin_cases i <;> rfl) |
      (cases hit <;> cases east <;> rfl)

private theorem crossed (a : Var → Bool)
    (h : ∀ k, a (gate k).2.2 = nand (a (gate k).1) (a (gate k).2.1)) :
    a 3 = a 0 ∧ a 5 = a 1 := by
  let xor (x y : Bool) := nand (nand x (nand x y)) (nand y (nand x y))
  have law : ∀ x y, xor y (xor x y) = x ∧ xor x (xor x y) = y := by decide
  have one (x y c d e z : Bool) (hc : c = nand x y) (hd : d = nand x c)
      (he : e = nand y c) (hz : z = nand d e) : z = xor x y := by rw [hz, hd, he, hc]
  have h₂ : a 2 = xor (a 0) (a 1) := one _ _ (a 6) (a 7) (a 8) _ (h 0) (h 1) (h 2) (h 3)
  have h₃ : a 3 = xor (a 1) (a 2) := one _ _ (a 9) (a 10) (a 11) _ (h 4) (h 5) (h 6) (h 7)
  have h₅ : a 5 = xor (a 0) (a 2) := one _ _ (a 12) (a 13) (a 14) _ (h 8) (h 9) (h 10) (h 11)
  rw [h₃, h₅, h₂]
  exact law _ _

private theorem complete (w n e : Bool) :
    ∃ a : Var → Bool, a 0 = w ∧ a 1 = n ∧ a 4 = e ∧
      ∀ k, a (gate k).2.2 = nand (a (gate k).1) (a (gate k).2.1) := by
  let u := nand w n
  let x := nand w u
  let y := nand n u
  let o := nand x y
  let v := nand n o
  let z := nand w o
  refine ⟨![w, n, o, nand (nand n v) (nand o v), e, nand (nand w z) (nand o z),
    u, x, y, v, nand n v, nand o v, z, nand w z, nand o z], rfl, rfl, rfl, ?_⟩
  intro k
  fin_cases k <;> rfl

/-- A satisfying cell passes the north bit to the south and updates the west bit at the
east. Its two outgoing signals agree with the neighbors when present. The west pin forces
false at the left end and the east pin forces true at the right end. -/
public theorem sound {hit pos east south first : Bool} {a : Var → Bool} {r d : Bool}
    (h : Holds hit pos east south first a r d) :
    a 5 = a 1 ∧ a 4 = advance hit pos (a 0) (a 1) ∧ (east → a 4 = r) ∧
    (¬east → a 4 = true) ∧ (south → a 5 = d) ∧ (first → a 0 = false) := by
  obtain ⟨hg, he, hs⟩ := (gates ..).mp h
  obtain ⟨hb, hv⟩ := crossed a hg
  exact ⟨hv, hb ▸ he, hs⟩

/-- For any west and north bits there is a choice of local values that works for every
pair of neighboring inputs satisfying the seam and boundary conditions. -/
public theorem realize (hit pos east south first w n : Bool) :
    ∃ a : Var → Bool, a 0 = w ∧ a 1 = n ∧ ∀ r d, (east → advance hit pos w n = r) →
      (¬east → advance hit pos w n = true) → (south → n = d) → (first → w = false) →
      Holds hit pos east south first a r d := by
  obtain ⟨a, hw, hn, he, hg⟩ := complete w n (advance hit pos w n)
  obtain ⟨hb, hv⟩ := crossed a hg
  refine ⟨a, hw, hn, fun r d hr ht hd hf => (gates ..).mpr ⟨hg, ?_⟩⟩
  simp only [hb, hv, hw, hn, he]
  exact ⟨trivial, hr, ht, hd, hf⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
