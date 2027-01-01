/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Crossing

/-!
# Exact-one equations at the seams of the instruction stack

The values on the two horizontal rims of a layer are read in increasing
lane order. All lanes outside the instruction have the same value at
both ends of their carry. In a ternary layer the two inner top connections
carry `b` and `c`, the lower fork carries `a`, and the free input is `t`.
Eliminate these four unknowns before composing the layers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing

open Logic

/-- Constraints on one padded instruction, with the two Boolean lane lists
as they occur at the top and bottom seams. -/
def Stage (z : ℕ × Option Op) (u v : List Bool) : Prop :=
  u.length = z.1 ∧ legal z.1 z.2 = true ∧
    match z.2 with
    | none => v = u
    | some (.dup j) => v = u.take j ++ u.getD j false :: u.drop j
    | some (.nand j) => ∃ a b c t : Bool,
      One (!(u.getD j false)) a b ∧ One t b c ∧ One (!(u.getD (j + 1) false)) c a ∧
      v = u.take j ++ (!a) :: u.drop (j + 2)

/-- The two constraints meeting at each seam refer to the same wire values. -/
def Across : List (ℕ × Option Op) → List Bool → List Bool → Prop
  | [], u, v => u = v
  | z :: zs, u, v => ∃ t, Stage z u t ∧ Across zs t v

/-- An active layer enforces precisely its partial instruction. -/
theorem stage_iff (op : Op) (u v : List Bool) :
    Stage (u.length, some op) u v ↔ act u op = some v := by
  cases op with
  | dup j =>
    simp only [Stage, legal, act, Bool.and_eq_true, decide_eq_true_eq, true_and]
    split <;> simp_all [eq_comm]
  | nand j =>
    simp only [Stage, legal, act, Bool.and_eq_true, decide_eq_true_eq, true_and]
    split
    · next h =>
      rw [Option.some.injEq, and_iff_right h]
      let x := u.getD j false
      let y := u.getD (j + 1) false
      constructor
      · rintro ⟨a, b, c, t, h₁, h₂, h₃, rfl⟩
        have e := (Logic.nand x y (!a)).mp ⟨a, b, c, t, h₁, h₂, h₃, rfl⟩
        rw [e]
      rintro rfl
      obtain ⟨a, b, c, t, h₁, h₂, h₃, e⟩ := (Logic.nand x y (!(x && y))).mpr rfl
      exact ⟨a, b, c, t, h₁, h₂, h₃, by dsimp [x, y] at e; rw [e]⟩
    · next h => simp [h]

/-- Each successful instruction changes the number of wires by the declared amount. -/
theorem output_width {op : Op} {u v : List Bool} (h : act u op = some v) :
    v.length = width u.length (some op) := by
  cases op <;> simp only [act, width] at h ⊢ <;> split at h <;>
    simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst v
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons]
    omega

theorem stack_iff (ops : List Op) (u v : List Bool) :
    Across (stack u.length ops) u v ↔ ops.foldlM act u = some v := by
  induction ops generalizing u with
  | nil => simp [Across, stack]
  | cons op ops ih =>
    rw [stack, Across, List.foldlM_cons]
    simp only [stage_iff]
    cases he : act u op with
    | none => simp
    | some t => simp [← output_width he, ih]

theorem across_append (a b : List (ℕ × Option Op)) (u v : List Bool) :
    Across (a ++ b) u v ↔ ∃ t, Across a u t ∧ Across b t v := by
  induction a generalizing u with
  | nil => simp [Across]
  | cons z zs ih =>
    simp only [List.cons_append, Across, ih]
    constructor
    · rintro ⟨t, ht, w, hw, hv⟩
      exact ⟨w, ⟨t, ht, hw⟩, hv⟩
    · rintro ⟨w, ⟨t, ht, hw⟩, hv⟩
      exact ⟨t, ht, w, hw, hv⟩

private theorem padded (k : ℕ) (u v : List Bool) (hv : v.length = 2) :
    Across (List.replicate k (2, none)) u v ↔ u = v := by
  induction k generalizing u with
  | zero => simp [Across]
  | succ k ih =>
    rw [List.replicate_succ, Across]
    simp only [ih, Stage, legal]
    constructor
    · rintro ⟨t, ⟨-, -, rfl⟩, h⟩; exact h
    · rintro rfl; exact ⟨_, ⟨hv, by decide, rfl⟩, rfl⟩

/-- The 32-layer seam relations realize the crossing program, with the
south output on the left and the east output on the right. -/
theorem layers_iff (mask : Option Bool) (w a e b : Bool) :
    Across (layers mask) [w, a] [b, e] ↔ run mask w a = some [b, e] := by
  unfold layers
  rw [across_append]
  simp only [padded _ _ [b, e] rfl, exists_eq_right]
  exact stack_iff (program mask) [w, a] [b, e]

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing
