/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.ContDiffOnPi
public import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Holomorphy and the coordinate Cauchy–Riemann equations

A function `f : ℂⁿ → ℂ` is complex differentiable on an open set `U` exactly when it is
continuously differentiable over `ℝ` on `U` and its `n` barred coordinate derivatives
`∂f/∂z̄ⱼ = ½ (∂f/∂xⱼ + i ∂f/∂yⱼ)` vanish at every point of `U`.

## Main results

* `Complex.differentiableAt_of_barDerivAlong_single_eq_zero`: a function that is real
  differentiable at a point, with vanishing barred coordinate derivatives there, is complex
  differentiable there.
* `Complex.differentiableOn_iff_contDiffOn_and_barDerivAlong_eq_zero`: the equivalence on an open
  set.

## Implementation notes

The barred derivatives are main's `Complex.barDerivAlong` along the coordinate vectors
`Pi.single j 1`. The forward direction combines `Complex.contDiffOn_one_of_differentiableOn_pi`
with `Complex.barDerivAlong_eq_zero_of_differentiableAt`. For the converse, the coordinate
equations say that the real derivative `L` satisfies `L (I • eⱼ) = I * L eⱼ`; writing `c • eⱼ`
as `c.re • eⱼ + c.im • (I • eⱼ)` and expanding a vector in the coordinate vectors shows that `L` is
complex linear, and `differentiableAt_iff_restrictScalars` concludes. Physlib's pointwise
`Physlib.Wirtinger.differentiableAt_complex_iff_dWirtingerAntiCoord_eq_zero` is not imported, as
`MathlibExt` modules import no Physlib module.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.1) (not read; unverified)][lebl2026scv]
-/

open Complex

public section

namespace Complex

variable {n : ℕ}

/-- **The coordinate Cauchy–Riemann equations at a point give complex differentiability.** Let
$f : \mathbb{C}^n \to \mathbb{C}$ be real differentiable at $x$, and suppose that all $n$ barred
coordinate derivatives $\partial f / \partial \bar z_j$ vanish at $x$. Then $f$ is complex
differentiable at $x$: its real derivative there is complex linear.

Source: derived here. -/
theorem differentiableAt_of_barDerivAlong_single_eq_zero {f : (Fin n → ℂ) → ℂ}
    {x : Fin n → ℂ} (hf : DifferentiableAt ℝ f x)
    (h : ∀ j : Fin n, barDerivAlong f (Pi.single j 1) x = 0) :
    DifferentiableAt ℂ f x := by
  set L := fderiv ℝ f x with hL
  -- The coordinate equations: `L (I • eⱼ) = I * L eⱼ`.
  have hbasis (j : Fin n) : L (I • Pi.single j 1) = I * L (Pi.single j 1) := by
    have hj := h j
    rw [barDerivAlong, ← hL, mul_eq_zero] at hj
    rcases hj with hj | hj
    · norm_num at hj
    · linear_combination (-I) * hj + L (I • Pi.single j 1) * I_sq
  -- Hence `L (c • eⱼ) = c * L eⱼ` for every complex `c`.
  have hscal (c : ℂ) (j : Fin n) : L (c • Pi.single j 1) = c * L (Pi.single j 1) := by
    have hc : c • (Pi.single j 1 : Fin n → ℂ) =
        c.re • (Pi.single j 1 : Fin n → ℂ) + c.im • (I • (Pi.single j 1 : Fin n → ℂ)) := by
      rw [← coe_smul, ← coe_smul, smul_smul, ← add_smul, re_add_im]
    rw [hc, map_add, map_smul, map_smul, hbasis, real_smul, real_smul]
    conv_rhs => rw [← re_add_im c]
    ring
  -- Hence `L` is complex linear.
  have hsmul (c : ℂ) (v : Fin n → ℂ) : L (c • v) = c * L v := by
    rw [pi_eq_sum_univ' v, Finset.smul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, hscal, hscal]
    ring
  refine (differentiableAt_iff_restrictScalars ℝ hf).2
    ⟨⟨⟨⟨L, L.map_add⟩, fun c v => by simpa using hsmul c v⟩, L.continuous⟩, ?_⟩
  ext v
  rfl

/-- **Holomorphy and the coordinate Cauchy–Riemann equations on an open set.** Let
$U \subseteq \mathbb{C}^n$ be open and $f : \mathbb{C}^n \to \mathbb{C}$. Then $f$ is holomorphic
(complex differentiable) on $U$ if and only if $f$ is continuously differentiable in the underlying
real variables on $U$ and, at every point of $U$, all $n$ barred coordinate derivatives
$\partial f / \partial \bar z_j = \tfrac12 (\partial f / \partial x_j + i\, \partial f / \partial
y_j)$, $1 \le j \le n$, vanish.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.1, the coordinate Wirtinger
operators and the alternative definition preceding Proposition 1.1.3, p. 15) (not read;
unverified)][lebl2026scv]. The proof is derived here. -/
theorem differentiableOn_iff_contDiffOn_and_barDerivAlong_eq_zero {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f : (Fin n → ℂ) → ℂ} :
    DifferentiableOn ℂ f U ↔ ContDiffOn ℝ 1 f U ∧
      ∀ x ∈ U, ∀ j : Fin n, barDerivAlong f (Pi.single j 1) x = 0 := by
  constructor
  · intro hf
    exact ⟨(contDiffOn_one_of_differentiableOn_pi hU hf).restrict_scalars ℝ, fun x hx j =>
      barDerivAlong_eq_zero_of_differentiableAt (hf.differentiableAt (hU.mem_nhds hx)) _⟩
  · rintro ⟨hC, h⟩ x hx
    have hd : DifferentiableAt ℝ f x :=
      (hC.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    exact (differentiableAt_of_barDerivAlong_single_eq_zero hd (h x hx)).differentiableWithinAt

end Complex
