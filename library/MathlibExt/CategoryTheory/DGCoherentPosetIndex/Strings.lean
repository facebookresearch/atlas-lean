/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-!
# The differential on marked strings

The string algebra is defined over any semiring; the signed differential below is constructed
over a field.

A cut has degree zero and is closed. A free vertex has degree `-1`; its boundary is the
empty string minus the cut at that vertex. The differential squares to zero and satisfies
the graded Leibniz rule, with sign determined by the number of free vertices on the left.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGCoherentPosetIndex

variable {J k : Type*}

/-- Strings distinguish free vertices (`inl`) from cuts (`inr`). -/
abbrev Strings (k J : Type*) [Semiring k] := MonoidAlgebra k (FreeMonoid (J ⊕ J))

/-- A string, as a basis vector of the ambient algebra. -/
abbrev atom [Semiring k] (l : List (J ⊕ J)) : Strings k J :=
  MonoidAlgebra.of k _ (.ofList l)

variable [Field k]

/-- Boundary on a basis string, before linear extension. -/
def boundaryString : List (J ⊕ J) → Strings k J
  | [] => 0
  | .inl v :: l => atom l - atom [.inr v] * atom l - atom [.inl v] * boundaryString l
  | .inr v :: l => atom [.inr v] * boundaryString l

/-- Linear extension of the signed delete-minus-cut operation. -/
def boundary : Strings k J →ₗ[k] Strings k J :=
  (Finsupp.linearCombination k (fun w : FreeMonoid (J ⊕ J) ↦ boundaryString w.toList)).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem boundary_atom (l : List (J ⊕ J)) :
    boundary (atom (k := k) l) = boundaryString l := by
  change Finsupp.linearCombination k _ (Finsupp.single _ 1) = _
  simp

/-- The boundary kills the empty word. -/
@[simp] theorem boundary_one : boundary (1 : Strings k J) = 0 := boundary_atom []

/-- A string consisting of a single cut has zero boundary. -/
theorem boundary_cut (v : J) : boundary (atom (k := k) [.inr v]) = 0 := by
  rw [boundary_atom]
  exact mul_zero _

/-- A marked (cut) vertex is closed. -/
theorem boundary_cut_mul (v : J) (x : Strings k J) :
    boundary (atom [.inr v] * x) = atom [.inr v] * boundary x := by
  induction x using MonoidAlgebra.induction_on with
  | of w =>
    obtain ⟨l⟩ := w
    rw [← map_mul]
    change boundary (atom (.inr v :: l)) = _ * boundary (atom l)
    rw [boundary_atom, boundary_atom]
    rfl
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | smul c x hx => simp only [mul_smul_comm, map_smul, hx]

/-- An unmarked vertex contributes its two faces and reverses the signs after it. -/
theorem boundary_free_mul (v : J) (x : Strings k J) :
    boundary (atom [.inl v] * x) = x - atom [.inr v] * x - atom [.inl v] * boundary x := by
  induction x using MonoidAlgebra.induction_on with
  | of w =>
    obtain ⟨l⟩ := w
    rw [← map_mul]
    change boundary (atom (.inl v :: l)) = atom l - _ * atom l - _ * boundary (atom l)
    rw [boundary_atom, boundary_atom]
    rfl
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]; abel
  | smul c x hx => simp only [mul_smul_comm, map_smul, hx, smul_sub]

private theorem square_atom (l : List (J ⊕ J)) : boundary (boundary (atom (k := k) l)) = 0 := by
  induction l with
  | nil => simp [atom, map_one]
  | cons v l ih =>
    rw [show atom (k := k) (v :: l) = atom [v] * atom l from
      map_mul (MonoidAlgebra.of k _) (FreeMonoid.of v) (.ofList l)]
    cases v with
    | inl v => simp only [boundary_free_mul, map_sub, boundary_cut_mul, ih,
        mul_zero, sub_zero, sub_self]
    | inr v => simp only [boundary_cut_mul, ih, mul_zero]

/-- Deleting or marking two distinct free vertices cancels in opposite orders. -/
theorem boundary_square (x : Strings k J) : boundary (boundary x) = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of w => exact square_atom w.toList
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]

/-- Graded Leibniz rule with a homogeneous basis string in the first factor. -/
theorem boundary_atom_mul (l : List (J ⊕ J)) (x : Strings k J) :
    boundary (atom l * x) = boundary (atom l) * x +
      (-1 : ℤ) ^ l.countP Sum.isLeft • (atom l * boundary x) := by
  induction l with
  | nil => simp [atom, map_one]
  | cons v l ih =>
    rw [show atom (k := k) (v :: l) = atom [v] * atom l from
      map_mul (MonoidAlgebra.of k _) (FreeMonoid.of v) (.ofList l), mul_assoc]
    cases v with
    | inl v =>
      rw [boundary_free_mul, ih, boundary_free_mul]
      simp only [List.countP_cons_of_pos (Sum.isLeft_inl), pow_succ, mul_neg_one, neg_smul,
        sub_mul, mul_assoc, mul_add, mul_smul_comm]
      abel
    | inr v =>
      rw [boundary_cut_mul, ih, boundary_cut_mul]
      simp only [List.countP_cons_of_neg (p := Sum.isLeft) (a := Sum.inr (α := J) v) (by simp),
        mul_add, mul_assoc, mul_smul_comm]

end MathlibExt.CategoryTheory.DGCoherentPosetIndex
