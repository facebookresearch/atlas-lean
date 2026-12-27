/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-velocity kinetic transport and density observations

The two off-diagonal tumbling rates in each spatial cell are indexed by the *arrival*
velocity. The diagonal does not affect transport. The velocity integral is counting measure,
so macroscopic observations see the sum, not the mean, of the two densities.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval

namespace KineticReconstruction

/-- The two velocities are encoded by `false` for `-1` and `true` for `+1`.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, §2, (4). -/
def speed (v : Bool) : ℝ := if v then 1 else -1

/-- The off-diagonal rate with arrival velocity `v` is the sum of the parameters `k (r,v)`
 on cells containing `x`. For strictly increasing endpoints these are left-closed, right-open
 cells, extended to infinity in the first and last cells as in (3). For one cell it is all of ℝ.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, §2, (3)–(4). -/
def cellRate {R : ℕ} (a : Fin (R + 1) → ℝ) (k : Fin R × Bool → ℝ) (x : ℝ) (v : Bool) : ℝ :=
  ∑ r : Fin R, if (r.val = 0 ∨ a r.castSucc ≤ x) ∧ (r.val + 1 = R ∨ x < a r.succ)
    then k (r, v) else 0

/-- At a fixed point, the gain-minus-loss collision map on real two-velocity profiles
 sends `f` to `v ↦ k(v) f(-v) - k(-v) f(v)`, linearly in `f`. Here `k(v)` is the
 rate from `-v` to `v`; this algebraic definition allows signed rates.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (1), (3)–(4). -/
def collision (k : Bool → ℝ) : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) where
  toFun f v := k v * f (!v) - k (!v) * f v
  map_add' f g := by
    funext v
    change k v * (f (!v) + g (!v)) - k (!v) * (f v + g v) = _
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext v
    change k v * (c * f (!v)) - k (!v) * (c * f v) = c * (k v * f (!v) - k (!v) * f v)
    ring

/-- For any rates and profile, the sum over the two velocities of the collision term is zero.
Sources: Derived here by exchanging the two velocities in (1) of
Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5. -/
theorem collision_conserves_density (k f : Bool → ℝ) :
    collision k f false + collision k f true = 0 := by
  change (k false * f true - k true * f false) + (k true * f false - k false * f true) = 0
  ring

/-- A bounded mild density is jointly measurable on the time-space slab `[0,T] × ℝ` in each
 velocity, with no condition on values outside the slab. It is uniformly bounded there in the
 spatial essential-sup and mixed `L¹ₓL∞ᵥ` norms, and satisfies
 the characteristic integral equation for each time and velocity, almost everywhere in space.
 The foot of a characteristic at time `s` is `x - v(t-s)`; the collision integrand must be
 integrable in time. At time zero the equation imposes the given initial profile `φ` a.e.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (1)–(4), Appendix B. -/
def IsMildDensity {R : ℕ} (a : Fin (R + 1) → ℝ) (k : Fin R × Bool → ℝ)
    (φ : ℝ → Bool → ℝ) (T : ℝ) (f : ℝ → ℝ → Bool → ℝ) : Prop :=
  (∀ v, Measurable (fun z : Icc 0 T × ℝ => f z.1 z.2 v)) ∧
  (∃ B : ℝ, ∀ t ∈ Icc 0 T, Integrable (f t) ∧ (∫ x, ‖f t x‖) ≤ B ∧
    ∀ᵐ x, ‖f t x‖ ≤ B) ∧
  ∀ t ∈ Icc 0 T, ∀ v, ∀ᵐ x,
    let rhs := fun s =>
      let z := x - speed v * (t - s)
      collision (cellRate a k z) (f s z) v
    IntervalIntegrable rhs volume 0 t ∧
      f t x v = φ (x - speed v * t) v + ∫ s in (0 : ℝ)..t, rhs s

/-- The observation of a spatial two-velocity density profile `f` with test `μ` is
 `∫ (f(x,-1) + f(x,+1)) μ(x) dx`, using the Bochner integral (zero if not integrable).
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (5). -/
def observation (μ : ℝ → ℝ) (f : ℝ → Bool → ℝ) : ℝ :=
  ∫ x, (f x false + f x true) * μ x

/-- For a nonnegative bound `b`, an integrable test `μ` and a profile whose two components
 have absolute value at most `b` almost everywhere, the absolute observation is at most
 `2b ∫ |μ|`. The factor two is the counting mass of the velocity space.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, Lemma 3.5
(the observation estimate, applied to a density difference). -/
theorem abs_observation_le (μ : ℝ → ℝ) (hμ : Integrable μ) (f : ℝ → Bool → ℝ)
    (b : ℝ) (hf : ∀ᵐ x, ∀ v, |f x v| ≤ b) :
    |observation μ f| ≤ (2 * b) * ∫ x, |μ x| := by
  unfold observation
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hμ.abs.const_mul (2 * b))
  filter_upwards [hf] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith [abs_add_le (f x false) (f x true), hx false, hx true]

/-- The measurement is the velocity-summed observation at `T` of a mild solution for the
 specified mesh, rates and initial data. A solution is chosen independently of the test;
 outside the domain of existence the choice is unspecified.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (1)–(5). -/
def measurement {R : ℕ} (a : Fin (R + 1) → ℝ) (φ : ℝ → Bool → ℝ) (T : ℝ)
    (μ : ℝ → ℝ) (k : Fin R × Bool → ℝ) : ℝ :=
  observation μ ((Classical.epsilon (IsMildDensity a k φ T)) T)

/-- If `f` is a mild density and every such density agrees with `f` almost everywhere at
 the observation time, then the measurement equals the observation of `f` for every test.
Sources: Derived here from (5) and mild-solution uniqueness in Appendix B of
Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5. -/
theorem measurement_eq_of_unique {R : ℕ} (a : Fin (R + 1) → ℝ) (k : Fin R × Bool → ℝ)
    (φ : ℝ → Bool → ℝ) (T : ℝ) (f : ℝ → ℝ → Bool → ℝ) (hf : IsMildDensity a k φ T f)
    (hu : ∀ g, IsMildDensity a k φ T g → g T =ᵐ[volume] f T) (μ : ℝ → ℝ) :
    measurement a φ T μ k = observation μ (f T) := by
  have h := hu _ (Classical.epsilon_spec (show ∃ g, IsMildDensity a k φ T g from ⟨f, hf⟩))
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [hx]

/-- For an integrable test `μ` and two profiles whose weighted densities are integrable,
 suppose their difference is bounded in absolute value by `b` in both velocities a.e.
 Then their observations differ by at most `2b ∫ |μ|`.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, Lemma 3.5,
first inequality with `|V| = 2`. -/
theorem abs_observation_sub_le (μ : ℝ → ℝ) (hμ : Integrable μ) (f g : ℝ → Bool → ℝ)
    (hf : Integrable (fun x => (f x false + f x true) * μ x))
    (hg : Integrable (fun x => (g x false + g x true) * μ x))
    (b : ℝ) (hb : ∀ᵐ x, ∀ v, |f x v - g x v| ≤ b) :
    |observation μ f - observation μ g| ≤ (2 * b) * ∫ x, |μ x| := by
  have he : observation μ f - observation μ g = observation μ (fun x v => f x v - g x v) := by
    unfold observation
    rw [← integral_sub hf hg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  rw [he]
  exact abs_observation_le μ hμ _ b hb

end KineticReconstruction
