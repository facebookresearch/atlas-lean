/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.StrictMonotoneGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Tests for the strict monotonicity of the gradient

Compile-time checks for
`MathlibExt.Analysis.Convex.gradient_sub_dotProduct_sub_pos_of_hessianMatrix_pos`: under its
hypotheses the gradient takes distinct values at distinct points of $\Omega$, and for
$f(z) = z_0^2$ on $\mathbb{R}^1$, whose Hessian is $2$, the gradient is strictly monotone on the
whole line.
-/

open scoped Matrix

namespace MathlibExtTest.Analysis.Convex.StrictMonotoneGradient

open MathlibExt.Analysis.Convex

-- Under the hypotheses of the theorem, the gradient is injective on `Ω`.
example {n : ℕ} {Ω : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hf : ContDiffOn ℝ 2 f Ω)
    (hpos : ∀ z ∈ Ω, ∀ v : Fin n → ℝ, v ≠ 0 →
      0 < v ⬝ᵥ (MetaMathlibExt.hessianMatrix f z *ᵥ v))
    {x y : Fin n → ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    (fun i => fderiv ℝ f x (Pi.single i 1)) ≠ fun i => fderiv ℝ f y (Pi.single i 1) := by
  intro hg
  have h := gradient_sub_dotProduct_sub_pos_of_hessianMatrix_pos ho hc hf hpos hx hy hxy
  simp only [hg, sub_self, map_zero, lt_irrefl] at h

-- The Hessian of `z ↦ z₀ ^ 2` on `ℝ¹` is the `1 × 1` matrix `2`.
theorem hessianMatrix_sq (z : Fin 1 → ℝ) (i j : Fin 1) :
    MetaMathlibExt.hessianMatrix (fun z : Fin 1 → ℝ => z 0 ^ 2) z i j = 2 := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, MetaMathlibExt.hessianMatrix_apply]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have h1 : ∀ s : ℝ, deriv (fun t : ℝ => (z 0 + s + t) ^ 2) 0 = 2 * (z 0 + s) := by
    intro s
    rw [(((hasDerivAt_id' (0 : ℝ)).const_add (z 0 + s)).fun_pow 2).deriv]
    simp
  simp only [h1]
  rw [(((hasDerivAt_id' (0 : ℝ)).const_add (z 0)).const_mul (2 : ℝ)).deriv]
  simp

-- For `f(z) = z₀ ^ 2` on `ℝ¹`, whose Hessian is `2`, the gradient is strictly monotone on the
-- whole line.
example {x y : Fin 1 → ℝ} (hxy : x ≠ y) :
    let g (z : Fin 1 → ℝ) (i : Fin 1) := fderiv ℝ (fun z : Fin 1 → ℝ => z 0 ^ 2) z (Pi.single i 1)
    0 < Real.dotL (x - y) (g x - g y) := by
  refine gradient_sub_dotProduct_sub_pos_of_hessianMatrix_pos isOpen_univ convex_univ
    ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 2).contDiffOn (fun z _ v hv => ?_)
    (Set.mem_univ x) (Set.mem_univ y) hxy
  have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  simp only [dotProduct, Matrix.mulVec, hessianMatrix_sq, Fin.sum_univ_one]
  nlinarith [sq_pos_of_ne_zero hv0]

end MathlibExtTest.Analysis.Convex.StrictMonotoneGradient
