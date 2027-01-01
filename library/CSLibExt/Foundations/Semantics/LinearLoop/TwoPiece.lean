/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LinearLoop.LinearConstraints
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Two-piece linear integer loops

One coordinate selects a linear update after the common guard succeeds. The two paths
express each assignment as opposed inequalities in the current and next states.
The binary encoding is a convention for decision problems about these loops.
-/

@[expose] public section

namespace Cslib.Semantics.LinearLoop

open scoped Matrix

/-- A two-piece linear integer loop with positive dimensions. The distinguished coordinate
uses zero-based indexing here. The matrices may agree and the guard may be infeasible.

Source: [Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine and James Worrell,
*Termination Analysis of Linear-Constraint Programs* (§3.3, Theorem 3.8, p. 38,
§2.3, pp. 12–14, especially Remark 2.1, and §2.3.2.1, p. 16)][benamram2026terminationv3]
(not read; unverified). -/
structure TwoPieceLoop where
  /-- Number of state coordinates. -/
  n : ℕ+
  /-- Number of common guard inequalities. -/
  p : ℕ+
  /-- Coordinate tested for its sign. -/
  i : Fin n.val
  /-- Coefficients of the common guard. -/
  B : Matrix (Fin p.val) (Fin n.val) ℤ
  /-- Lower bounds for the common guard. -/
  b : Fin p.val → ℤ
  /-- Update at a nonpositive coordinate. -/
  A₀ : Matrix (Fin n.val) (Fin n.val) ℤ
  /-- Update at a positive coordinate. -/
  A₁ : Matrix (Fin n.val) (Fin n.val) ℤ

namespace TwoPieceLoop

variable (L : TwoPieceLoop)

/-- Integer states of the loop. -/
abbrev State := Fin L.n.val → ℤ

/-- Every row of the common guard meets its lower bound. -/
def guard (x : L.State) : Prop := ∀ j, L.b j ≤ (L.B *ᵥ x) j

/-- A path with the common guard, an extra test s xᵢ ≤ t, and assignment by A. -/
def path (s t : ℤ) (A : Matrix (Fin L.n.val) (Fin L.n.val) ℤ) :
    LinearConstraintPath L.n.val where
  guardRows := L.p.val + 1
  updateRows := L.n.val + L.n.val
  B := Matrix.of (Fin.cons (Pi.single L.i (s : ℚ)) fun j ↦ -(fun k ↦ (L.B j k : ℚ)))
  b := Fin.cons (t : ℚ) fun j ↦ -(L.b j : ℚ)
  A := Matrix.of (Fin.append
    (fun j ↦ Sum.elim (fun k ↦ (A j k : ℚ)) (Pi.single j (-1)))
    (fun j ↦ Sum.elim (-(fun k ↦ (A j k : ℚ))) (Pi.single j 1)))
  c := 0

private theorem cast_dot {n : ℕ} (v w : Fin n → ℤ) :
    (fun k ↦ (v k : ℚ)) ⬝ᵥ (fun k ↦ (w k : ℚ)) = ((v ⬝ᵥ w : ℤ) : ℚ) :=
  (RingHom.map_dotProduct (Int.castRingHom ℚ) v w).symm

private theorem path_iff (s t : ℤ) (A : Matrix (Fin L.n.val) (Fin L.n.val) ℤ)
    (x y : L.State) :
    ((fun k ↦ (x k : ℚ)) ∈ (L.path s t A).conditionPolyhedron ∧
      (L.path s t A).A *ᵥ Sum.elim (fun k ↦ (x k : ℚ)) (fun k ↦ (y k : ℚ)) ≤
        (L.path s t A).c) ↔
      L.guard x ∧ s * x L.i ≤ t ∧ y = A *ᵥ x := by
  change ((∀ j : Fin (L.p.val + 1), (L.path s t A).B j ⬝ᵥ (fun k ↦ (x k : ℚ)) ≤
      (L.path s t A).b j) ∧ (∀ j : Fin (L.n.val + L.n.val),
      (L.path s t A).A j ⬝ᵥ Sum.elim (fun k ↦ (x k : ℚ)) (fun k ↦ (y k : ℚ)) ≤ 0)) ↔ _
  rw [Fin.forall_fin_succ, Fin.forall_fin_add]
  have row {m n : Type} (r : m → n → ℚ) (j : m) : Matrix.of r j = r j := rfl
  simp only [path, row, Fin.cons_zero, Fin.cons_succ,
    Fin.append_left, Fin.append_right,
    sumElim_dotProduct_sumElim, single_dotProduct, neg_dotProduct, cast_dot,
    neg_one_mul, one_mul, neg_le_neg_iff, ← Int.cast_mul, Int.cast_le, guard]
  simp only [← sub_eq_add_neg, neg_add_eq_sub, sub_nonpos, Int.cast_le]
  constructor
  · rintro ⟨⟨hs, hg⟩, hu, hv⟩
    exact ⟨hg, hs, funext fun j ↦ le_antisymm (hv j) (hu j)⟩
  · rintro ⟨hg, hs, rfl⟩
    exact ⟨⟨hs, hg⟩, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- The two linear-constraint paths, with sign tests xᵢ ≤ 0 and -xᵢ ≤ -1. -/
def paths : List (LinearConstraintPath L.n.val) :=
  [L.path 1 0 L.A₀, L.path (-1) (-1) L.A₁]

/-- Stop on a failed guard. Otherwise multiply by the selected matrix. -/
def step (x : L.State) : Option L.State :=
  if ∀ j, L.b j ≤ (L.B *ᵥ x) j then
    some (if x L.i ≤ 0 then L.A₀ *ᵥ x else L.A₁ *ᵥ x)
  else none

/-- A step stops exactly when some common guard inequality fails. -/
theorem step_eq_none_iff (x : L.State) :
    L.step x = none ↔ ∃ j, (L.B *ᵥ x) j < L.b j := by
  simp [step]

/-- On success the common guard holds and the sign selects one of two pure linear updates. -/
theorem step_eq_some_iff (x y : L.State) :
    L.step x = some y ↔ L.guard x ∧
      ((x L.i ≤ 0 ∧ y = L.A₀ *ᵥ x) ∨ (1 ≤ x L.i ∧ y = L.A₁ *ᵥ x)) := by
  by_cases h : x L.i ≤ 0
  · have h' : ¬ 1 ≤ x L.i := by omega
    simp [step, guard, h, h', eq_comm]
  · have h' : 1 ≤ x L.i := by omega
    simp [step, guard, h, h', eq_comm]

/-- Integer transitions of the two paths coincide with successful steps. -/
theorem integerStep_iff_step (x y : L.State) :
    IntegerStep L.paths x y ↔ L.step x = some y := by
  rw [integerStep_iff, step_eq_some_iff]
  simp [paths, path_iff, and_or_left]

/-- The two paths cannot take the same input to different outputs. -/
theorem deterministic {x y z : L.State} (hy : IntegerStep L.paths x y)
    (hz : IntegerStep L.paths x z) : y = z :=
  Option.some.inj (((L.integerStep_iff_step x y).mp hy).symm.trans
    ((L.integerStep_iff_step x z).mp hz))

/-- An infinite execution takes a successful step at every natural time. -/
def InfiniteExecution (r : ℕ → L.State) : Prop :=
  ∀ t, L.step (r t) = some (r (t + 1))

/-- The pointwise form of `integerStep_iff_step` for infinite executions. -/
theorem infiniteExecution_iff (r : ℕ → L.State) :
    L.InfiniteExecution r ↔ ∀ t, IntegerStep L.paths (r t) (r (t + 1)) :=
  forall_congr' fun _ ↦ (L.integerStep_iff_step _ _).symm

/-- Dimensions, one-based coordinate, guard matrix and bounds, then the two updates.
Matrices are listed row by row. -/
def fields : List ℤ :=
  let rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :=
    (List.finRange m).flatMap fun j ↦ List.ofFn (M j)
  [(L.n.val : ℤ), L.p.val, (L.i.val : ℤ) + 1] ++ rows L.B ++ List.ofFn L.b ++
    rows L.A₀ ++ rows L.A₁

/-- A negative sign is encoded by one. The length in unary, terminated by zero,
precedes the binary magnitude, most significant bit first. Zero uses one digit. -/
def block (z : ℤ) : List ℕ :=
  let bits := if z = 0 then [0] else (Nat.digits 2 z.natAbs).reverse
  (if z < 0 then 1 else 0) :: (List.replicate bits.length 1 ++ [0] ++ bits)

/-- Zero has a nonnegative sign, a length of one and a single zero digit. -/
theorem block_zero : block 0 = [0, 1, 0, 0] := by decide

/-- Prefix the concatenated blocks with a one and read the word in base two.
This encoding is a convention for the decision problems about these loops. -/
def code : ℕ := Nat.ofDigits 2 (1 :: L.fields.flatMap block).reverse

/-- Only codes with a witness among well-formed two-piece loops are accepted. -/
def ValidCode : Set ℕ := Set.range code

/-- Zero cannot carry the initial one of a valid code. -/
theorem zero_notMem_validCode : 0 ∉ ValidCode := by
  rintro ⟨L, h⟩
  simp only [code, List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, mul_one] at h
  exact (Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))) h

end TwoPieceLoop
end Cslib.Semantics.LinearLoop
