/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.KolmogorovEquations
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Probability current for cross-sectional cell-state densities

At a fixed time, the current for state-dependent diffusion admits a score representation.
A force perturbation with divergence-free weighted field preserves the divergence of the
current, including skew linear perturbations at points with radial density gradient.
These local identities require no normalization of the density.

The model follows the ATLAS roadmap page *Probability flow ODE and non-identifiability of
force fields*. The identities below concern spatial derivatives only.
-/

@[expose] public section

open MathlibExt.Probability.FokkerPlanck Matrix

namespace Domains.Biology.SystemsBiology.ProbabilityCurrent

variable {d : ℕ}

local notation "V" n:max => (Fin n → ℝ)
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ

/-- The probability current at one time slice, with force `f`, diffusion tensor `D` and
scalar field `p`. Component `i` is `p fᵢ - ∑ⱼ ∂ⱼ(p Dᵢⱼ)`. The diffusion convention is
`D = G Gᵀ` for noise coefficient `√2 G`; the formula accepts any matrix field. A partial
uses the Fréchet derivative, taken as zero where the scalar function is not differentiable. -/
noncomputable def probabilityCurrent (f : V d → V d) (D : V d → M d) (p : V d → ℝ)
    (x : V d) : V d :=
  fun i => p x * f x i - divergence (fun y j => p y * D y i j) x

variable {f h : V d → V d} {D : V d → M d} {p : V d → ℝ} {x : V d}

/-- At a point where `p` is positive and `p` and every entry of `D` are differentiable,
the current equals `p` times the probability flow velocity `f - div D - D ∇ log p`,
with row-wise divergence. No symmetry of `D` is required. -/
theorem probabilityCurrent_eq_smul_velocity (f : V d → V d) (hp : DifferentiableAt ℝ p x)
    (hpos : 0 < p x) (hD : ∀ i j, DifferentiableAt ℝ (fun y => D y i j) x) :
    probabilityCurrent f D p x = p x • (f x - (fun i => divergence (fun y => D y i) x) -
      D x *ᵥ grad (fun y => Real.log (p y)) x) := by
  have hscore (j : Fin d) : p x * grad (fun y => Real.log (p y)) x j = pderiv j p x := by
    rw [grad, pderiv, (hp.hasFDerivAt.log hpos.ne').fderiv, pderiv]
    simp [smul_eq_mul, hpos.ne']
  funext i
  simp only [probabilityCurrent, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, divergence,
    mulVec, dotProduct, mul_sub, Finset.mul_sum]
  rw [← sub_add_eq_sub_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_mul hp (hD i j) j, mul_left_comm (p x) (D x i j), hscore, mul_comm (D x i j),
    add_comm]

/-- For a force increment `h`, the change in the divergence of the current is exactly
`div (p h)` wherever the original current and `p h` are differentiable. -/
theorem divergence_probabilityCurrent_add (hJ : DifferentiableAt ℝ (probabilityCurrent f D p) x)
    (hh : DifferentiableAt ℝ (fun y => p y • h y) x) :
    divergence (probabilityCurrent (f + h) D p) x =
      divergence (probabilityCurrent f D p) x + divergence (fun y => p y • h y) x := by
  have hsum : probabilityCurrent (f + h) D p =
      fun y => probabilityCurrent f D p y + p y • h y := by
    funext y i
    simp only [probabilityCurrent, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    exact add_sub_right_comm ..
  rw [hsum, divergence, divergence, divergence, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    pderiv_add (differentiableAt_pi.mp hJ i) (differentiableAt_pi.mp hh i) i

private theorem skew_cancellations {K : M d} (hK : Kᵀ = -K) (x : V d) :
    K.trace = 0 ∧ x ⬝ᵥ K *ᵥ x = 0 := by
  have ht := trace_transpose K
  have hq := dotProduct_transpose_mulVec K x x
  rw [hK, trace_neg] at ht
  rw [hK, neg_mulVec, dotProduct_neg] at hq
  constructor <;> linarith

/-- For a real skew-symmetric matrix `K`, the field `y ↦ p(y) K y` has zero divergence
at any point `x` where `p` is differentiable and its gradient is a scalar multiple of `x`.
At the origin this hypothesis requires a zero gradient. -/
theorem divergence_weighted_rotation {K : M d} (hK : Kᵀ = -K)
    (hp : DifferentiableAt ℝ p x) {c : ℝ} (hrad : grad p x = c • x) :
    divergence (fun y => p y • K *ᵥ y) x = 0 := by
  obtain ⟨ht, hq⟩ := skew_cancellations hK x
  have hlin : HasFDerivAt (fun y => K *ᵥ y) K.mulVecLin.toContinuousLinearMap x :=
    K.mulVecLin.toContinuousLinearMap.hasFDerivAt
  calc
    _ = grad p x ⬝ᵥ K *ᵥ x + p x * K.trace := by
      rw [divergence, dotProduct, trace, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hasFDerivAt_pi'.mp hlin i
      have hdiag : pderiv i (fun y => (K *ᵥ y) i) x = K i i := by
        rw [pderiv, hi.fderiv]
        change (K *ᵥ Pi.single i 1) i = K i i
        rw [mulVec_single_one, col_apply]
      simp only [Pi.smul_apply, smul_eq_mul, pderiv_mul hp hi.differentiableAt i, hdiag,
        grad, diag_apply]
    _ = 0 := by rw [hrad, smul_dotProduct, hq, ht, smul_zero, mul_zero, add_zero]

/-- Adding the force `y ↦ K y` for skew-symmetric `K` leaves the divergence of the current
unchanged at `x` if the current and `p` are differentiable there and `∇p(x) = c x`.
The current itself need not be unchanged. -/
theorem divergence_probabilityCurrent_add_rotation {K : M d} (hK : Kᵀ = -K)
    (hJ : DifferentiableAt ℝ (probabilityCurrent f D p) x) (hp : DifferentiableAt ℝ p x)
    {c : ℝ} (hrad : grad p x = c • x) :
    divergence (probabilityCurrent (f + fun y => K *ᵥ y) D p) x =
      divergence (probabilityCurrent f D p) x := by
  have hlin : DifferentiableAt ℝ (fun y => K *ᵥ y) x :=
    K.mulVecLin.toContinuousLinearMap.differentiableAt
  rw [divergence_probabilityCurrent_add hJ (hp.fun_smul hlin),
    divergence_weighted_rotation hK hp hrad, add_zero]

end Domains.Biology.SystemsBiology.ProbabilityCurrent
