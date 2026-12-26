/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.WordWeight
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# A cycle of differences and sections

Four spellings represent one element of the fourth direct power. Each
transition applies a specified number of cyclic differences, then reads
one section from all four coordinates, allowing a rotation. At the point
of taking sections, all four root permutations are trivial.

A bounded test of both sections certifies the word equalities in the
cycle. Only the direction from a successful test to equality is needed.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter Function

/-- The left rotation of the four factors. -/
def shift : MulAut (Fin 4 → Γ) :=
  MulEquiv.arrowCongr (finRotate 4).symm (MulEquiv.refl Γ)

/-- A shift advances the coordinate index by one. -/
theorem shift_apply (x : Fin 4 → Γ) (i : Fin 4) : shift x i = x (i + 1) :=
  congrArg x (finRotate_apply i)

/-- Four rotations restore every tuple. -/
theorem shift_four (x : Fin 4 → Γ) : shift (shift (shift (shift x))) = x := by
  have h : ∀ i : Fin 4, i + 1 + 1 + 1 + 1 = i := by decide
  funext i
  simp only [shift_apply, h]

private abbrev Tuple := Fin 4 → Γ

private def diff (x : Tuple) := x⁻¹ * shift x

private def Fixed (x : Tuple) := ∀ i, root (x i) false = false

private noncomputable def readSec (r : Bool) (k : Fin 4) (x : Tuple) : Tuple :=
  fun i => sec (x (i + k)) r

private theorem fixed_diff {x : Tuple} (h : Fixed x) : Fixed (diff x) := by
  intro i
  unfold Fixed at h
  simp [diff, shift_apply, h]

private theorem read_diff {x : Tuple} (h : Fixed x) (r : Bool) (k : Fin 4) :
    readSec r k (diff x) = diff (readSec r k x) := by
  funext i
  simp only [readSec, diff, Pi.mul_apply, Pi.inv_apply, shift_apply, sec_mul, sec_inv,
    root_inv, root_fix (h _), add_right_comm i k 1]

private theorem read_iterate {x : Tuple} (h : Fixed x) (r : Bool) (k : Fin 4) (n : ℕ) :
    readSec r k (diff^[n] x) = diff^[n] (readSec r k x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply, ih (fixed_diff h), read_diff h]

private theorem descend {x y : Tuple} {n t : ℕ} {r : Bool} {k : Fin 4}
    (h : diff^[n] x = 1) (hf : Fixed (diff^[t] x)) (he : readSec r k (diff^[t] x) = y) :
    diff^[n - t] y = 1 := by
  have h' : diff^[n - t + t] x = 1 := by
    rw [show n - t + t = (t - n) + n by omega, iterate_add_apply, h]
    exact iterate_fixed (show diff 1 = 1 by simp [diff]) _
  rw [← he, ← read_iterate hf, ← iterate_add_apply, h']
  funext i
  simp [readSec]

private def test : ℕ → List Letter → Bool
  | 0, w => w.isEmpty
  | n + 1, w => !(finish w false) && test n (red (parts w false)) &&
      test n (red (parts w true))

private theorem test_sound {n : ℕ} {w : List Letter} (h : test n w = true) : eval w = 1 := by
  induction n generalizing w with
  | zero =>
    cases w
    · rfl
    · contradiction
  | succ n ih =>
    simp only [test, Bool.and_eq_true, Bool.not_eq_true'] at h
    apply split_ext
    · rw [root_eval, root_one, h.1.1]
    · intro i
      rw [sec_eval, sec_one, ← eval_red]
      cases i
      · exact ih h.1.2
      · exact ih h.2

private abbrev Words := Fin 4 → List Letter

private def changeWords (x : Words) : Words := fun i => red ((x i).reverse ++ x (i + 1))

private theorem eval_changes (x : Words) (t : ℕ) :
    eval ∘ (changeWords^[t] x) = diff^[t] (eval ∘ x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    funext i
    simp [diff, shift_apply, changeWords]

private def Check (x : Words) (t : ℕ) (r : Bool) (k : Fin 4) (y : Words) : Prop :=
  let u := changeWords^[t] x
  ∀ i, finish (u i) false = false ∧
    test 6 (red (parts (u (i + k)) r ++ (y i).reverse)) = true

private instance (x : Words) (t : ℕ) (r : Bool) (k : Fin 4) (y : Words) :
    Decidable (Check x t r k y) := by unfold Check; infer_instance

private theorem transition {x y : Words} {n t : ℕ} {r : Bool} {k : Fin 4}
    (h : diff^[n] (eval ∘ x) = 1) (hc : Check x t r k y) :
    diff^[n - t] (eval ∘ y) = 1 := by
  apply descend (r := r) (k := k) h
  · intro i
    rw [← eval_changes, comp_apply, root_eval]
    exact (hc i).1
  · funext i
    rw [← eval_changes, readSec, comp_apply, sec_eval, comp_apply]
    have he := test_sound (hc i).2
    rw [eval_red, eval_append, eval_reverse, mul_inv_eq_one] at he
    exact he

private def four (w x y z : List Letter) : Words
  | 0 => w
  | 1 => x
  | 2 => y
  | 3 => z

private def v₀ := four [a, b, a, c] [b, a, d, a] [d] [a, c, a]
private def v₁ := four [] [d] [c, a] [a, b]
private def v₂ := four [a, d] [a, d, a, d] [a, d, a, c, a, c] [c, a, c, a]
private def v₃ := four [a, b, a, b, a, d] [d, a, c, a, d, a] [d, a] [c, a]
private def v₄ := four [b, a] [c] [d, a, c] [c, a, b, a, b]
private def v₅ := four [a, b, a, c, a] [a, c, a, b, a, b] [b, a, c] [c, a]

private theorem cycle :
    Check v₀ 0 false 2 v₁ ∧ Check v₁ 3 false 3 v₂ ∧ Check v₂ 2 false 1 v₃ ∧
    Check v₃ 1 false 1 v₄ ∧ Check v₄ 2 false 1 v₅ ∧ Check v₅ 1 true 0 v₀ := by
  decide +kernel

private theorem survives (n : ℕ) : diff^[n] (eval ∘ v₀) ≠ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h
    cases n with
    | zero =>
      have he : gen d = 1 := congrFun h 2
      have hv := congrArg (fun g => act g [true, false, false]) he
      rw [act_gen, act_one] at hv
      contradiction
    | succ n =>
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := cycle
      have h' := transition (transition (transition
        (transition (transition (transition h h₁) h₂) h₃) h₄) h₅) h₆
      exact ih _ (by omega) h'

/-- Some tuple in the fourth power has nonidentity iterated shift differences
at every natural time, including time zero. -/
theorem persistent_difference :
    ∃ x : Fin 4 → Γ, ∀ n : ℕ, (fun y => y⁻¹ * shift y)^[n] x ≠ 1 :=
  ⟨_, survives⟩

end MathlibExt.GroupTheory.BinaryBranchShift
