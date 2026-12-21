/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Schwarz

/-!
# Derivative bound and rigidity in the Schwarz lemma

A holomorphic self-map `f` of the open unit disc with `f 0 = 0` satisfies `|f'(0)| ≤ 1`. It is
a rotation `z ↦ λ z` with `|λ| = 1` as soon as `|f'(0)| = 1` or `|f(w)| = |w|` at some nonzero
point `w` of the disc.

## Main results

* `MathlibExt.Analysis.Complex.SchwarzRigidity.schwarz_derivative_bound`: the bound at zero.
* `MathlibExt.Analysis.Complex.SchwarzRigidity.schwarz_rigidity`: the rigidity statement.

## Implementation notes

Either equality says that the divided difference `dslope f 0`, equal to `f'(0)` at `0` and to
`f(w) / w` at `w ≠ 0`, has modulus one at a point of the disc. Mathlib's equality case of the
Schwarz lemma, `Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'`, then makes `f`
linear with slope of modulus one.
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex.SchwarzRigidity

open Set Metric
open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted (unitDisk)

/-- **Schwarz derivative bound at the origin.** Let $D = \{z \in \mathbb C : |z| < 1\}$ and let
$f : \mathbb C \to \mathbb C$ be holomorphic on $D$, with $f(D) \subseteq D$ and $f(0) = 0$.
Then $f$ has a complex Fréchet derivative $L$ at zero and $|f'(0)| = |L(1)| \le 1$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis* (§3.5.1, Lemma 3.5.1(ii), pp. 86–87)
(not read; unverified)][lebl2026gcca]. -/
theorem schwarz_derivative_bound {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f unitDisk)
    (hmaps : MapsTo f unitDisk unitDisk) (h0 : f 0 = 0) :
    ∃ L : ℂ →L[ℂ] ℂ, HasFDerivAt f L 0 ∧ ‖L 1‖ ≤ 1 := by
  refine ⟨fderiv ℂ f 0, (hd.differentiableAt (ball_mem_nhds _ one_pos)).hasFDerivAt, ?_⟩
  rw [fderiv_apply_one_eq_deriv]
  refine Complex.norm_deriv_le_one_of_mapsTo_ball hd ?_ one_pos
  rw [h0]
  exact hmaps.mono_right ball_subset_closedBall

/-- **Rigidity in the Schwarz lemma.** Let $f : \mathbb{C} \to \mathbb{C}$ be holomorphic on the
open unit disc $\mathbb{D} = \{z : |z| < 1\}$, with $f(\mathbb{D}) \subseteq \mathbb{D}$ and
$f(0) = 0$. Suppose that $|f'(0)| = 1$, where the derivative is the value at $1$ of the complex
Fréchet derivative $L$ of $f$ at $0$, or that $|f(w)| = |w|$ for some nonzero $w \in \mathbb{D}$.
Then there is a $\lambda \in \mathbb{C}$ with $|\lambda| = 1$ and $f(z) = \lambda z$ for every
$z \in \mathbb{D}$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis* (§3.5.1, Lemma 3.5.1, pp. 86–87)
(not read; unverified)][lebl2026gcca]. -/
theorem schwarz_rigidity {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f unitDisk)
    (hmaps : MapsTo f unitDisk unitDisk) (h0 : f 0 = 0)
    (h : (∃ L : ℂ →L[ℂ] ℂ, HasFDerivAt f L 0 ∧ ‖L 1‖ = 1) ∨
      ∃ w ∈ unitDisk, w ≠ 0 ∧ ‖f w‖ = ‖w‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ unitDisk, f z = c * z := by
  have hmaps' : MapsTo f (ball 0 1) (closedBall (f 0) 1) := fun z hz => by
    rw [h0]
    exact ball_subset_closedBall (hmaps hz)
  have hz₀ : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖dslope f 0 z₀‖ = 1 / 1 := by
    rcases h with ⟨L, hL, hL1⟩ | ⟨w, hw, hw0, hfw⟩
    · refine ⟨0, mem_ball_self one_pos, ?_⟩
      rw [dslope_same, hL.hasDerivAt.deriv, hL1, div_one]
    · refine ⟨w, hw, ?_⟩
      rw [dslope_of_ne f hw0, slope_def_field, h0, sub_zero, sub_zero, norm_div, hfw,
        div_self (norm_ne_zero_iff.2 hw0), div_one]
  obtain ⟨C, hC, hEq⟩ :=
    Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hd hmaps' hz₀
  refine ⟨C, by rw [hC, div_one], fun z hz => ?_⟩
  have hz' := hEq hz
  simp only [h0, zero_add, sub_zero, smul_eq_mul] at hz'
  rw [hz', mul_comm]

end MathlibExt.Analysis.Complex.SchwarzRigidity
