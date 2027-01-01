/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.QuaternionRotationAxisAngle
public import MathlibExt.GroupTheory.ThreeRotation.Meridian
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Evaluating words in three unit quaternions

We keep the quaternion lift of a rotation throughout word evaluation. Its imaginary
vector detects the kernel of the rotation representation and records the sign of
the sine of the total half-angle when all three axes coincide.
-/

noncomputable section

open Quaternion QuaternionRotation Real

namespace ThreeRotation

local notation "Axis" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 : Type)
local notation "Longitude" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 : Type)

/-- The signed exponent sum of letter `i` in `w`. -/
@[expose] public def weight (w : FreeGroup (Fin 3)) (i : Fin 3) : ℤ :=
  (FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0)) w).toAdd

/-- A lift to the unit quaternions of the rotation by `2t` about `x`. -/
@[expose] public def spin (x : Axis) (t : ℝ) : unitary ℍ :=
  ⟨axisAngle x.val (2 * t), by
    rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star,
      normSq_eq_norm_mul_self, norm_axisAngle (axis_sq x)]
    simp⟩

private lemma spin_val (x : Axis) (t : ℝ) : (spin x t).val =
    ⟨cos t, sin t * x.val 0, sin t * x.val 1, sin t * x.val 2⟩ := by
  simp [spin, axisAngle]

private lemma spin_zero (x : Axis) : spin x 0 = 1 := by
  apply Subtype.ext
  rw [spin_val]
  ext <;> simp

private lemma spin_add (x : Axis) (s t : ℝ) : spin x (s + t) = spin x s * spin x t := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, spin_val, spin_val, spin_val]
  ext <;> simp [cos_add, sin_add]
  · linear_combination sin s * sin t * axis_sq x
  all_goals ring

private lemma spin_inv (x : Axis) (t : ℝ) : spin x (-t) = (spin x t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← spin_add, neg_add_cancel, spin_zero]

public lemma spin_neg (x : Axis) (t : ℝ) : spin (-x) t = spin x (-t) := by
  apply Subtype.ext
  rw [spin_val, spin_val]
  simp

public lemma spin_pow (x : Axis) (t : ℝ) (n : ℕ) : spin x t ^ n = spin x (n * t) := by
  induction n with
  | zero => simp [spin_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, spin_add]

/-- The imaginary vector of a quaternion in Euclidean coordinates. -/
@[expose] public def vector (z : ℍ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (imCoords z)

public lemma vector_spin (x : Axis) (t : ℝ) : vector (spin x t) = sin t • x.val := by
  rw [spin_val]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [vector, imCoords]

public lemma rotation_eq_one (q : unitary ℍ) :
    unitaryHomSpecialOrthogonalGroup q = 1 ↔ vector q = 0 := by
  have h : normSq q.val = 1 := by
    apply Quaternion.coe_inj.mp
    rw [← Quaternion.star_mul_self, Unitary.coe_star_mul_self, Quaternion.coe_one]
  have hn : ‖q.val‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← normSq_eq_norm_mul_self, h, one_pow]
  rw [show unitaryHomSpecialOrthogonalGroup q = 1 ↔ rotMatrix q.val = 1 from Subtype.ext_iff,
    rotMatrix_eq_one_iff hn]
  constructor
  · rintro (e | e) <;> rw [e] <;> apply PiLp.ext <;> intro i <;>
      fin_cases i <;> simp [vector, imCoords]
  · intro e
    have hi : q.val.imI = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
    have hj : q.val.imJ = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
    have hk : q.val.imK = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
    have hr : q.val.re = 1 ∨ q.val.re = -1 := by simpa [normSq_def', hi, hj, hk] using h
    rcases hr with hr | hr
    · left; ext <;> simp [hi, hj, hk, hr]
    · right; ext <;> simp [hi, hj, hk, hr]

/-- Evaluate `w` at rotations around a single axis, before taking the quotient by signs. -/
public lemma lift_spin (w : FreeGroup (Fin 3)) (x : Axis) (a b c : ℝ) :
    FreeGroup.lift ![spin x a, spin x b, spin x c] w =
      spin x (weight w 0 * a + weight w 1 * b + weight w 2 * c) := by
  induction w using FreeGroup.induction_on with
  | one => simp [weight, spin_zero]
  | of i => fin_cases i <;> simp [weight]
  | inv_of i ih =>
    rw [map_inv, ih, ← spin_inv]
    congr 1
    simp [weight]
    ring
  | mul u v hu hv =>
    rw [map_mul, hu, hv, ← spin_add]
    congr 1
    simp [weight]
    ring

/-- Imaginary vector of the lifted word, with the middle rotation about the first axis. -/
@[expose] public def value (w : FreeGroup (Fin 3)) (a b c : ℝ) (x z : Axis) :
    EuclideanSpace ℝ (Fin 3) :=
  vector (FreeGroup.lift ![spin x a, spin north b, spin z c] w)

private lemma continuous_spin (a : ℝ) : Continuous fun x : Axis => spin x a := by
  apply continuous_induced_rng.mpr
  change Continuous fun x : Axis => (spin x a).val
  simp_rw [spin_val]
  let v : Axis → EuclideanSpace ℝ (Fin 4) := fun x =>
    !₂[cos a, sin a * x.val 0, sin a * x.val 1, sin a * x.val 2]
  have hv : Continuous v := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp hv

private lemma continuous_vector : Continuous vector := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Quaternion.continuous_imI
  · exact Quaternion.continuous_imJ
  · exact Quaternion.continuous_imK

public lemma continuous_value (w : FreeGroup (Fin 3)) (a b c : ℝ) :
    Continuous fun p : Axis × Axis => value w a b c p.1 p.2 := by
  apply continuous_vector.comp
  apply continuous_subtype_val.comp
  induction w using FreeGroup.induction_on with
  | one => simp only [map_one]; exact continuous_const
  | of i =>
    simp only [FreeGroup.lift_apply_of]
    fin_cases i
    · exact (continuous_spin a).comp continuous_fst
    · exact continuous_const
    · exact (continuous_spin c).comp continuous_snd
  | inv_of i ih => simp only [map_inv]; exact ih.inv
  | mul u v hu hv => simp only [map_mul]; exact hu.mul hv

private def twist (u : Longitude) (q : ℍ) : ℍ :=
  ⟨q.re, q.imI, u.val 0 * q.imJ - u.val 1 * q.imK, u.val 1 * q.imJ + u.val 0 * q.imK⟩

private lemma twist_mul (u : Longitude) (p q : ℍ) :
    twist u (p * q) = twist u p * twist u q := by
  ext <;> simp [twist]
  · linear_combination (p.imJ * q.imJ + p.imK * q.imK) * longitude_sq u
  · linear_combination (p.imK * q.imJ - p.imJ * q.imK) * longitude_sq u
  all_goals ring

private lemma twist_star (u : Longitude) (q : ℍ) : twist u (star q) = star (twist u q) := by
  ext <;> simp [twist] <;> ring

private lemma twist_spin (u : Longitude) (x : Axis) (a : ℝ) :
    twist u (spin x a) = spin (turn u x) a := by
  rw [spin_val, spin_val]
  ext <;> simp [twist, turn, turnVec] <;> ring

private lemma twist_lift (w : FreeGroup (Fin 3)) (u : Longitude) (a b c : ℝ) (x z : Axis) :
    twist u (FreeGroup.lift ![spin x a, spin north b, spin z c] w) =
      FreeGroup.lift ![spin (turn u x) a, spin north b, spin (turn u z) c] w := by
  induction w using FreeGroup.induction_on with
  | one => simp [twist, Quaternion.ext_iff]
  | of i => fin_cases i <;> simp [twist_spin, turn_north]
  | inv_of i ih =>
    rw [map_inv, map_inv]
    exact (twist_star u _).trans (congrArg star ih)
  | mul v w hv hw => rw [map_mul, map_mul, Submonoid.coe_mul, twist_mul, hv, hw]; rfl

public lemma value_turn (w : FreeGroup (Fin 3)) (u : Longitude) (a b c : ℝ) (x z : Axis) :
    value w a b c (turn u x) (turn u z) = turnVec u (value w a b c x z) := by
  unfold value
  rw [← twist_lift]
  rfl

end ThreeRotation
