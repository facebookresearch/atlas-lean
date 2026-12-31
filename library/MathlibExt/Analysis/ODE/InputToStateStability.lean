/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.InputToStateStability.Smoothing
public import MathlibExt.Analysis.ODE.InputToStateStability.Transitions
import Mathlib.Tactic.Linarith

/-!
# Input-to-state stability and smooth ISS-Lyapunov functions

The direct implication from a Lyapunov function uses a weighted Picard contraction and
an integral estimate for every admissible trajectory. For the converse, choose small
feedback and form a family of value functions. Smooth cutoffs have strict derivative on
overlapping annuli. A weighted sum gives a proper smooth energy after inversion.
Rescaling the energy yields an unbounded radial decay rate.

## References

* E. D. Sontag and Y. Wang, *On characterizations of the input-to-state stability
  property*, [Systems & Control Letters 24 (1995)](https://doi.org/10.1016/0167-6911(94)00050-6),
  Definitions 2.1–2.2, Remark 2.4, Lemmas 2.12–2.14 and Theorem 1.
* Y. Lin, E. D. Sontag and Y. Wang, *A smooth converse Lyapunov theorem for robust
  stability*, [SIAM J. Control Optim. 34 (1996)](https://doi.org/10.1137/S0363012993259981),
  Definition 2.6 and Theorem 2.9. The unit-ball, single-equilibrium case is proved here.

The comparison functions use class K∞ decay in both Lyapunov inequalities, as in the
argument of Remark 2.4. The derivation covers all finite dimensions, including zero.
-/

public section

noncomputable section

open Set Filter Metric MeasureTheory WantedExt.Physics
open scoped NNReal Interval ContDiff

namespace InputToStateStability

variable {n m : ℕ} {g : System n m} {A : ℝ → ℝ}

/-- The smoothed cutoff has positive derivative on the prescribed annulus. -/
theorem Stable.transition (h : Stable g A) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ U : Space n → ℝ, ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ x, 0 ≤ U x ∧ U x ≤ U 0) ∧ (∀ x, ‖x‖ ≤ R → 0 < U x) ∧
      (∀ x u, ‖u‖ ≤ 1 → 0 ≤ fderiv ℝ U x (g (x, u))) ∧
      ∀ x, 3 * δ < ‖x‖ → ‖x‖ ≤ R → U x < U 0 ∧
        ∀ u, ‖u‖ ≤ 1 → 0 < fderiv ℝ U x (g (x, u)) := by
  obtain ⟨G, b, hG, hb, hG0, hlow, hupp, hneg⟩ := h.smooth_band hδ R
  obtain ⟨H, hH, hbounds, hpos, hzero, hlt, hder, hflat⟩ := smooth_cut hδ hb
  let U := H ∘ G
  have hU0 : U 0 = H 0 := by simp [U, hG0]
  have hD (x : Space n) (u : Space m) :
      fderiv ℝ U x (g (x, u)) = deriv H (G x) * fderiv ℝ G x (g (x, u)) := by
    unfold U
    rw [fderiv_comp x (hH.differentiable (by simp) _) (hG.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]
  have hstrict (x : Space n) (hx : G x ∈ Ioo δ b) (u : Space m) (hu : ‖u‖ ≤ 1) :
      0 < fderiv ℝ U x (g (x, u)) := by
    rw [hD]
    exact mul_pos_of_neg_of_neg (hder _ hx) (hneg x hx.1 hx.2 u hu)
  refine ⟨U, hH.comp hG, ?_, ?_, fun x hx => hpos _ (hupp x hx), ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space n) (b + 2 * δ))
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! hbig
    exact hx (hzero (G x) (by linarith only [hbig, hlow x]))
  · intro x
    rw [hU0]
    exact hbounds _
  · intro x u hu
    by_cases hx : G x ∈ Ioo δ b
    · exact (hstrict x hx u hu).le
    · rw [hD, hflat _ hx, zero_mul]
  · intro x hx hxR
    have hδx : δ < G x := by linarith only [hx, hlow x]
    rw [hU0]
    exact ⟨hlt _ hδx, hstrict x ⟨hδx, hupp x hxR⟩⟩

/-- Use growing balls and shrinking inner radii to cover every nonzero point. -/
theorem Stable.transitions (h : Stable g A) : HasTransitions g := by
  let R := fun k : ℕ => (k : ℝ) + 1
  let δ := fun k => (R k)⁻¹
  have hR (k) : 0 < R k := by unfold R; positivity
  have hδ (k) : 0 < δ k := inv_pos.mpr (hR k)
  choose U hc hs hbounds hpos hnonneg hstrict using fun k => h.transition (hδ k) (R k)
  refine ⟨U, hc, hs, hbounds, ?_, hnonneg, ?_⟩
  · intro x
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, hpos k x (hk.le.trans (le_add_of_nonneg_right zero_le_one))⟩
  · intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ (3 / ‖x‖))
    have hbig : max ‖x‖ (3 / ‖x‖) < R k := hk.trans (lt_add_one _)
    have hmul := (div_lt_iff₀ (norm_pos_iff.mpr hx)).mp ((le_max_right _ _).trans_lt hbig)
    have hsmall : 3 * δ k < ‖x‖ := by
      unfold δ
      rw [← div_eq_mul_inv, div_lt_iff₀ (hR k), mul_comm ‖x‖]
      exact hmul
    exact ⟨k, hstrict k x hsmall ((le_max_left _ _).trans hbig.le)⟩

/-- Smooth robust converse for the origin and compact unit-ball parameters. -/
theorem robust_converse (n m : ℕ) : SmoothRobustConverse n m := by
  intro g hg h0 hL hstable hattract
  obtain ⟨A, hA, hbound⟩ := hstable
  have h : Stable g A := ⟨hg, h0, hL, hA, hbound, hattract⟩
  exact robust_lyapunov_of_transitions hg h0 h.transitions

end InputToStateStability

namespace WantedExt.Physics

open InputToStateStability

/-- A `C¹` system `ẋ = f (x, d)` with `f (0, 0) = 0` is input-to-state stable if and only if
it admits a smooth (`C^∞`) ISS-Lyapunov function in implication form; moreover the
implication and dissipation forms are equivalent for the same `V`. The `L∞` norm is the
essential supremum on `[0, ∞)`.

Source: E. D. Sontag and Y. Wang, On Characterizations of the Input-to-State Stability
Property, Systems & Control Letters 24(5) (1995), 351–359,
doi:10.1016/0167-6911(94)00050-6. -/
public theorem input_to_state_stable_iff_iss_lyapunov {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (hf : ContDiff ℝ 1 f) (hf0 : f (0, 0) = 0) :
    (IsInputToStateStable f ↔ ∃ V, IsISSLyapunov f V) ∧
    ∀ V, IsISSLyapunov f V ↔ IsISSLyapunovDiss f V :=
  ⟨⟨iss_to_lyapunov_of_robust_converse (robust_converse n m) hf hf0, lyapunov_to_iss hf⟩,
    same_function_equivalence hf hf0⟩

end WantedExt.Physics
