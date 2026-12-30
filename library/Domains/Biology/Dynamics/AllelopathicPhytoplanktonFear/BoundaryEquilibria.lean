/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
public import Domains.Biology.Ecology.ConsumerResourceInvasion

/-!
# Boundary equilibria of the allelopathic phytoplankton model with fear

`boundary_equilibria` concerns the equilibria of the model of
`Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear` with at most one surviving species. The
origin is a source. The equilibrium `(1, 0)` of the toxic species alone is a hyperbolic stable node
for fear levels `k` above `1 / a - 1` and a hyperbolic saddle below; the equilibrium `(0, 1)` of the
non-toxic species alone is a hyperbolic stable node for `c > 1` and a hyperbolic saddle for `c < 1`.

The theorem is deduced from `dynamics_stability_saddleNode`, on the whole model, whose second item
gives these equilibria, the derivative of the field, the eigenvalues and the trace–determinant
types.

## References

* S. Chen, F. Chen, V. Srivastava and R. D. Parshad, *Dynamical analysis of an allelopathic
  phytoplankton model with fear effect*, Qualitative Theory of Dynamical Systems 23 (2024), 189;
  numbering as in arXiv:2309.08383 (2023), version 1.
-/

public section

open Domains.Biology.Ecology.ConsumerResourceInvasion (IsHyperbolic)
open MathlibExt.Biology.Dynamics.PlanarStability (linearType)

namespace Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear

private theorem isHyperbolic_of_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ι → ℝ} {q : ι → ℝ} {M : Matrix ι ι ℝ}
    (hF : HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) q)
    (hM : ∀ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), z.re ≠ 0) : IsHyperbolic F q := by
  intro μ hμ
  refine hM μ ?_
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin'] at hμ
  convert hμ
  ext i j
  simp [hF.fderiv]

/-- **Boundary equilibria of the allelopathic phytoplankton model.** Let `a, b, c, k, m > 0`, and
consider `x' = b x (1 - x - c y)`, `y' = y (1 / (1 + k x) - y - a x - m x y)` (`field`, with `1 / 0`
read as `0`), the matrices `J x y = jacobian a b c k m x y` and `k* = 1 / a - 1`.

* A point `(x, y)` with `x = 0` or `y = 0` is an equilibrium iff it is `E₀ = (0, 0)`,
  `E₁ = (1, 0)` or `E₂ = (0, 1)`. At every point `(x, y)` with `1 + k x ≠ 0`, `J x y` is the matrix
  of the Fréchet derivative of `field`.
* The diagonal entry of `J 1 0` for `y`, the per capita growth rate at `E₁` of a rare species `y`,
  is positive iff `k < k*`. The diagonal entry of `J 0 1` for `x`, the per capita growth rate at
  `E₂` of a rare species `x`, is positive iff `c < 1`.
* `E₀` is a source.
* `E₁` is a hyperbolic stable node if `k > k*` and a hyperbolic saddle if `k < k*`.
* `E₂` is a hyperbolic stable node if `c > 1` and a hyperbolic saddle if `c < 1`.

Here a source is an equilibrium `(x, y)` for which every complex eigenvalue of `J x y` has positive
real part, and hyperbolic (`IsHyperbolic`) means that no complex eigenvalue of the derivative of
`field` there has real part `0`. Stable nodes and saddles are given by the trace–determinant type
(`linearType`) of `J x y`: `stableNode` if both eigenvalues are real and negative, `saddle` if they
are real of opposite signs.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, *Dynamical analysis of an allelopathic
phytoplankton model with fear effect*, Qualitative Theory of Dynamical Systems 23 (2024), 189,
Theorem 4, for system (6), in the numbering of arXiv:2309.08383 (2023), version 1. -/
theorem boundary_equilibria {a b c k m : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k)
    (hm : 0 < m) :
    (∀ x y, x = 0 ∨ y = 0 → (field a b c k m ![x, y] = 0 ↔
      (x, y) = (0, 0) ∨ (x, y) = (1, 0) ∨ (x, y) = (0, 1))) ∧
    (∀ x y, 1 + k * x ≠ 0 → HasFDerivAt (field a b c k m)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian a b c k m x y))) ![x, y]) ∧
    (0 < jacobian a b c k m 1 0 1 1 ↔ k < 1 / a - 1) ∧
    (0 < jacobian a b c k m 0 1 0 0 ↔ c < 1) ∧
    (∀ z ∈ spectrum ℂ ((jacobian a b c k m 0 0).map (algebraMap ℝ ℂ)), 0 < z.re) ∧
    (1 / a - 1 < k → IsHyperbolic (field a b c k m) ![1, 0] ∧
      linearType (jacobian a b c k m 1 0).trace (jacobian a b c k m 1 0).det = .stableNode) ∧
    (k < 1 / a - 1 → IsHyperbolic (field a b c k m) ![1, 0] ∧
      linearType (jacobian a b c k m 1 0).trace (jacobian a b c k m 1 0).det = .saddle) ∧
    (1 < c → IsHyperbolic (field a b c k m) ![0, 1] ∧
      linearType (jacobian a b c k m 0 1).trace (jacobian a b c k m 0 1).det = .stableNode) ∧
    (c < 1 → IsHyperbolic (field a b c k m) ![0, 1] ∧
      linearType (jacobian a b c k m 0 1).trace (jacobian a b c k m 0 1).det = .saddle) := by
  obtain ⟨heq, hder, hE₀, -, hE₁, hnode₁, hsaddle₁, hE₂, hnode₂, hsaddle₂⟩ :=
    dynamics_stability_saddleNode.2.1 a b c k m ha hb hc hk hm
  have hrate : 1 / (1 + k) - a = (1 / a - 1 - k) * (a / (1 + k)) := by field_simp; ring
  have hyp₁ (h : k ≠ 1 / a - 1) : IsHyperbolic (field a b c k m) ![1, 0] := by
    refine isHyperbolic_of_hasFDerivAt (hder 1 0 (by positivity)) fun z hz => ?_
    rcases (hE₁ z).1 hz with rfl | rfl <;> rw [Complex.ofReal_re]
    · exact (neg_neg_of_pos hb).ne
    · rw [hrate]
      exact mul_ne_zero (sub_ne_zero.2 h.symm) (by positivity)
  have hyp₂ (h : c ≠ 1) : IsHyperbolic (field a b c k m) ![0, 1] := by
    refine isHyperbolic_of_hasFDerivAt (hder 0 1 (by simp)) fun z hz => ?_
    rcases (hE₂ z).1 hz with rfl | rfl
    · rw [Complex.ofReal_re]
      exact mul_ne_zero hb.ne' (sub_ne_zero.2 h.symm)
    · norm_num
  refine ⟨heq, hder, ?_, ?_, fun z hz => ?_, fun h => ⟨hyp₁ h.ne', hnode₁ h⟩,
    fun h => ⟨hyp₁ h.ne, hsaddle₁ h⟩, fun h => ⟨hyp₂ h.ne', hnode₂ h⟩,
    fun h => ⟨hyp₂ h.ne, hsaddle₂ h⟩⟩
  · have hentry : jacobian a b c k m 1 0 1 1 = 1 / (1 + k) - a := by simp [jacobian]
    rw [hentry, hrate, mul_pos_iff_of_pos_right (by positivity), sub_pos]
  · simp [jacobian, hb]
  · rcases (hE₀ z).1 hz with rfl | rfl
    · rwa [Complex.ofReal_re]
    · norm_num

end Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
