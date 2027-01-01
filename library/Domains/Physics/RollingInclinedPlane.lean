/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PhyslibExt.EarthScience.ConservativeForceWork
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rolling without slipping on an inclined plane

The scalar Newton–Euler model gives the acceleration, the threshold for static friction,
and the speed after a vertical drop from rest, for arbitrary nonnegative axial inertia.

## References

- [W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*
  (§11.1, Example 11.1, Eq. (11.4) and conservation of energy)][moebs2016universityPhysics1]
- [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*
  (Vol. I, §19-4)][feynman2010lectures1]
-/

open MeasureTheory

namespace WantedExt.Physics

/-- Let `s` be the downslope coordinate, with derivative `v u` at every point `u` between `0`
and `t`, and suppose `v` is integrable on that interval. For constant downslope force `m *
g * sin α`, the work `∫ u in 0..t, m * g * sin α * v u` equals `m * g * h`, where `h = (s
t - s 0) * sin α` is the signed vertical drop. -/
public theorem rolling_gravity_work (m g α t : ℝ) (s v : ℝ → ℝ)
    (hs : ∀ u ∈ Set.uIcc 0 t, HasDerivAt s (v u) u)
    (hv : IntervalIntegrable v volume 0 t) :
    (∫ u in (0 : ℝ)..t, m * g * Real.sin α * v u) =
      m * g * ((s t - s 0) * Real.sin α) := by
  have hgrad : ∀ x : ℝ,
      HasFDerivAt (fun y : ℝ => -(m * g * Real.sin α) * y)
        (innerSL ℝ (-(m * g * Real.sin α))) x := by
    intro x
    convert ((hasDerivAt_id x).const_mul (-(m * g * Real.sin α))).hasFDerivAt
      using 1 <;> ext <;> simp [innerSL_apply_apply]
  have hw := EarthScience.conservative_force_work_eq_potential_decrease_of_hasFDerivAt
    (U := fun x : ℝ => -(m * g * Real.sin α) * x)
    (g := fun _ : ℝ => -(m * g * Real.sin α))
    (F := fun _ : ℝ => m * g * Real.sin α)
    (γ := s) (γ' := v) (a := 0) (b := t)
    (fun _ => by simp) hgrad hs (by simpa [real_inner_comm, mul_comm] using
      (hv.const_mul (m * g * Real.sin α)))
  calc
    (∫ u in (0 : ℝ)..t, m * g * Real.sin α * v u) =
        ∫ u in (0 : ℝ)..t, inner ℝ (m * g * Real.sin α) (v u) := by
      congr 1
      ext u
      simp [mul_comm]
    _ = -(-(m * g * Real.sin α) * s t - -(m * g * Real.sin α) * s 0) := hw
    _ = m * g * ((s t - s 0) * Real.sin α) := by ring

-- Derivative uniqueness on the closed half-line also covers the initial time.
private lemma rolling_acceleration_constraint {R t : ℝ} {v ω : ℝ → ℝ} {a β : ℝ}
    (ht : 0 ≤ t) (hv : HasDerivAt v a t) (hω : HasDerivAt ω β t)
    (hRolling : ∀ u : ℝ, 0 ≤ u → v u - R * ω u = 0) : a = R * β := by
  have h : HasDerivWithinAt v (R * β) (Set.Ici 0) t :=
    (hω.const_mul R).hasDerivWithinAt.congr_of_mem (fun u hu => sub_eq_zero.mp (hRolling u hu)) ht
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 t ht) hv.hasDerivWithinAt h

-- Eliminate the angular acceleration and contact force from the two balances.
private lemma rolling_balances {m R I k G a β f : ℝ} (hm : m ≠ 0) (hR : R ≠ 0)
    (hk : k * (m * R ^ 2) = I) (ha : a = R * β)
    (hForce : m * a = m * G - f) (hTorque : I * β = R * f) :
    a * (1 + k) = G ∧ f = k * m * a := by
  have hf : f = k * m * a := by
    apply mul_left_cancel₀ hR
    rw [← hTorque, ← hk, ha]
    ring
  refine ⟨mul_left_cancel₀ hm ?_, hf⟩
  linear_combination hForce - hf

-- Gravity supplies the change in translational plus rotational kinetic energy.
private lemma rolling_energy_from_rest {m g α k t : ℝ} {s v a : ℝ → ℝ} (ht : 0 ≤ t)
    (hs : ∀ u : ℝ, 0 ≤ u → HasDerivAt s (v u) u)
    (hv : ∀ u : ℝ, 0 ≤ u → HasDerivAt v (a u) u)
    (ha : ∀ u : ℝ, 0 ≤ u → a u * (1 + k) = g * Real.sin α) (hv0 : v 0 = 0) :
    m * (1 + k) / 2 * v t ^ 2 = m * g * ((s t - s 0) * Real.sin α) := by
  have htime {u : ℝ} (hu : u ∈ Set.uIcc 0 t) : 0 ≤ u := (Set.uIcc_of_le ht ▸ hu).1
  have hcont : ContinuousOn v (Set.uIcc 0 t) :=
    fun u hu => (hv u (htime hu)).continuousAt.continuousWithinAt
  have hint := hcont.intervalIntegrable (μ := volume)
  have hpower (u : ℝ) (hu : u ∈ Set.uIcc 0 t) :
      HasDerivAt (fun x => m * (1 + k) / 2 * (v x * v x)) (m * g * Real.sin α * v u) u := by
    have hd := hv u (htime hu)
    apply ((hd.mul hd).const_mul (m * (1 + k) / 2)).congr_deriv
    linear_combination m * v u * ha u (htime hu)
  have hkin := intervalIntegral.integral_eq_sub_of_hasDerivAt hpower
    (hint.const_mul (m * g * Real.sin α))
  have hwork := rolling_gravity_work m g α t s v (fun u hu => hs u (htime hu)) hint
  simpa [hv0, pow_two] using hkin.symm.trans hwork

-- Compare the required friction with the positive normal force, including equality.
private lemma rolling_friction_bound {k m g α μ : ℝ} {f : ℝ → ℝ}
    (hN : 0 < m * g * Real.cos α) (hc : 0 < Real.cos α) (hk : 0 < 1 + k)
    (hf : ∀ t : ℝ, 0 ≤ t → f t = k * m * g * Real.sin α / (1 + k) ∧ 0 ≤ f t) :
    (∀ t : ℝ, 0 ≤ t → |f t| ≤ μ * (m * g * Real.cos α)) ↔ k * Real.tan α / (1 + k) ≤ μ := by
  have hratio (t : ℝ) (ht : 0 ≤ t) :
      |f t| = (k * Real.tan α / (1 + k)) * (m * g * Real.cos α) := by
    rw [abs_of_nonneg (hf t ht).2, (hf t ht).1, Real.tan_eq_sin_div_cos]
    field_simp [hc.ne', hk.ne']
  constructor
  · intro h
    simpa only [hratio 0 le_rfl, mul_le_mul_iff_left₀ hN] using h 0 le_rfl
  · intro h t ht
    rw [hratio t ht]
    exact mul_le_mul_of_nonneg_right h hN.le

/-- Rolling without slipping down a fixed inclined plane, in the scalar Newton–Euler model.
The body is rigid and axisymmetric, its centre of mass lies on its symmetry axis, and its
contact circle has radius `R`. The axis stays horizontal and perpendicular to steepest descent.
These geometric assumptions reduce the motion to downslope centre coordinate `s`, velocity
`v`, axial angular velocity `ω`, acceleration `a`, and angular acceleration `β`; `f` is the
signed upslope friction force. The derivative hypotheses describe the motion for `t ≥ 0`.
The contact slip velocity is `v - R * ω`, so `hRolling` expresses stationary contact.
`hForce` and `hTorque` are the tangential force and axial torque balances under uniform gravity,
with no rolling resistance or other applied force or torque. The normal reaction is
`N = m * g * cos α`. A static friction coefficient is nonnegative, and sticking is possible
precisely when the required contact force satisfies `|f| ≤ μs * N`.

With positive mass, radius and gravity, nonnegative axial inertia and `0 < α < π / 2`, set
`k = I / (m * R ^ 2)`. The downslope acceleration is constant, `g * sin α / (1 + k)`; the
required upslope friction is `k * m * g * sin α / (1 + k)`, and its static friction bound holds
iff `μs ≥ k * tan α / (1 + k)`. Starting from rest, a height drop `h ≥ 0` gives
`v ^ 2 = 2 * g * h / (1 + k)` and the nonnegative speed `sqrt (2 * g * h / (1 + k))`.
The inertias `m * R ^ 2`, `(1 / 2) * m * R ^ 2`, and `(2 / 5) * m * R ^ 2` give respectively
`k = 1`, `1 / 2`, and `2 / 5` for a thin hoop, uniform solid cylinder, and uniform solid sphere.

Sources: W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*, OpenStax (2016),
Section 11.1, Example 11.1, Eq. (11.4), and “Conservation of Mechanical Energy in Rolling
Motion”, https://openstax.org/books/university-physics-volume-1/pages/11-1-rolling-motion;
R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition (2010), Section 19-4, https://www.feynmanlectures.caltech.edu/I_19.html.
The gravitational work used in the energy argument is `rolling_gravity_work`, a specialization
of `EarthScience.conservative_force_work_eq_potential_decrease_of_hasFDerivAt`. -/
public theorem rolling_without_slipping_inclined_plane
    (m R I g α : ℝ) (hm : 0 < m) (hR : 0 < R) (hI : 0 ≤ I) (hg : 0 < g)
    (hα : 0 < α) (hα_lt : α < Real.pi / 2)
    (s v ω a β f : ℝ → ℝ)
    (hs : ∀ t : ℝ, 0 ≤ t → HasDerivAt s (v t) t)
    (hv : ∀ t : ℝ, 0 ≤ t → HasDerivAt v (a t) t)
    (hω : ∀ t : ℝ, 0 ≤ t → HasDerivAt ω (β t) t)
    (hRolling : ∀ t : ℝ, 0 ≤ t → v t - R * ω t = 0)
    (hForce : ∀ t : ℝ, 0 ≤ t → m * a t = m * g * Real.sin α - f t)
    (hTorque : ∀ t : ℝ, 0 ≤ t → I * β t = R * f t) :
    let k := I / (m * R ^ 2)
    let N := m * g * Real.cos α
    (∀ t : ℝ, 0 ≤ t → a t = g * Real.sin α / (1 + k) ∧ 0 < a t) ∧
    (∀ t : ℝ, 0 ≤ t → f t = k * m * g * Real.sin α / (1 + k) ∧ 0 ≤ f t) ∧
    (∀ μs : ℝ, 0 ≤ μs →
      ((∀ t : ℝ, 0 ≤ t → |f t| ≤ μs * N) ↔ k * Real.tan α / (1 + k) ≤ μs)) ∧
    (v 0 = 0 → ∀ t : ℝ, 0 ≤ t →
      0 ≤ v t ∧ ∀ h : ℝ, 0 ≤ h → h = (s t - s 0) * Real.sin α →
        v t ^ 2 = 2 * g * h / (1 + k) ∧ v t = Real.sqrt (2 * g * h / (1 + k))) ∧
    (I = m * R ^ 2 → k = 1) ∧
    (I = (1 / 2) * m * R ^ 2 → k = 1 / 2) ∧
    (I = (2 / 5) * m * R ^ 2 → k = 2 / 5) := by
  intro k N
  have hmr : 0 < m * R ^ 2 := by positivity
  have hk : k * (m * R ^ 2) = I := div_mul_cancel₀ _ hmr.ne'
  have hk₀ : 0 ≤ k := div_nonneg hI hmr.le
  have hd : 0 < 1 + k := by positivity
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hbal (t : ℝ) (ht : 0 ≤ t) :
      a t * (1 + k) = g * Real.sin α ∧ f t = k * m * a t :=
    rolling_balances hm.ne' hR.ne' hk
      (rolling_acceleration_constraint ht (hv t ht) (hω t ht) hRolling)
      (by simpa only [mul_assoc] using hForce t ht) (hTorque t ht)
  have hacc (t : ℝ) (ht : 0 ≤ t) : a t = g * Real.sin α / (1 + k) ∧ 0 < a t := by
    have heq := (eq_div_iff hd.ne').2 (hbal t ht).1
    exact ⟨heq, heq ▸ div_pos (mul_pos hg hsin) hd⟩
  have hfr (t : ℝ) (ht : 0 ≤ t) : f t = k * m * g * Real.sin α / (1 + k) ∧ 0 ≤ f t := by
    rw [(hbal t ht).2]
    refine ⟨?_, mul_nonneg (mul_nonneg hk₀ hm.le) (hacc t ht).2.le⟩
    rw [(hacc t ht).1]
    ring
  have inertia (q : ℝ) (h : I = q * m * R ^ 2) : k = q :=
    (div_eq_iff hmr.ne').2 (by rw [h, mul_assoc])
  refine ⟨hacc, hfr, fun μs _ => rolling_friction_bound (mul_pos (mul_pos hm hg) hcos) hcos hd hfr,
    ?_, fun h => inertia 1 (by simpa only [one_mul] using h), inertia (1 / 2), inertia (2 / 5)⟩
  intro hv0 t ht
  have hmono : MonotoneOn v (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u hu => (hv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => (hacc u (interior_subset hu)).2.le)
  have hvt : 0 ≤ v t := hv0 ▸ hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  refine ⟨hvt, ?_⟩
  intro h _ hh
  have henergy := rolling_energy_from_rest (m := m) ht hs hv (fun u hu => (hbal u hu).1) hv0
  rw [← hh] at henergy
  have hsq : v t ^ 2 = 2 * g * h / (1 + k) := by
    apply (eq_div_iff hd.ne').2
    apply mul_left_cancel₀ hm.ne'
    linear_combination 2 * henergy
  exact ⟨hsq, by rw [← hsq, Real.sqrt_sq hvt]⟩

end WantedExt.Physics
