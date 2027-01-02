/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.DelayedSIRReproductionNumberWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

def delayedSIRField (f : ℝ × ℝ → ℝ) (v p : ℝ → ℝ)
    (a b b₁ d c α r d₁ η τ δ : ℝ) (x y z : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (a - b * f (x t, y t) - d * x t - c * v (x (t - η)) + α * z t,
    b₁ * f (x (t - τ), y t) - r * p (y t) - d₁ * y t,
    r * p (y (t - δ)) - α * z t)

/-- **Reproduction number for a delayed SIR model with vaccination and treatment.**
The delayed equations are `(x', y', z') = delayedSIRField f v p a b b₁ d c α r d₁ η τ δ x y z`.
The eight model constants and six Lipschitz constants are positive, and the delays are
nonnegative. On the nonnegative population domains, `f`, `v` and `p` are nonnegative and
`C¹`, vanish at the stated boundaries, are nondecreasing in each argument, and satisfy
`|f(x,y) - f(x̄,ȳ)| ≤ K₃|x-x̄| + K₄|y-ȳ|`,
`M₁|x-x̄| ≤ |v(x)-v(x̄)| ≤ M₂|x-x̄|` and
`L₁|y-ȳ| ≤ |p(y)-p(ȳ)| ≤ L₂|y-ȳ|`.
There exists `xStar > 0` with `a = d*xStar + c*v(xStar)`, and the constant history
`(xStar, 0, 0)` solves the delayed equations at every real time.
Writing `fy = f_y(xStar, 0)` and `p0 = p'(0)`, with both derivatives taken from the right
within `[0, ∞)`, the scalar infection and removal derivative matrices are
`F = (b₁*fy) • 1` and `V = (r*p0 + d₁) • 1`. Consequently,
`F*V⁻¹ = (b₁*fy/(r*p0 + d₁)) • 1` and `R₀(F,V) = b₁*fy/(r*p0 + d₁)`.
Here increasing means nondecreasing, and `C¹` regularity includes the boundary.

Sources: Sushil Pathak and Venkata Ratnam Kota, "An influential study of a time-delayed
epidemic model incorporating vaccination and treatment interventions",
Advances in Continuous and Discrete Models 2025 (2025), 57,
https://doi.org/10.1186/s13662-025-03920-0; preprint arXiv:2307.00339 (2023),
https://doi.org/10.48550/arXiv.2307.00339, Section 2, system (2), conditions (3),
and Section 3.3. -/
theorem_wanted diseaseFree_equilibrium_and_R0
    (f : ℝ × ℝ → ℝ) (v p : ℝ → ℝ)
    (a b b₁ d c α r d₁ η τ δ K₃ K₄ M₁ M₂ L₁ L₂ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hb₁ : 0 < b₁) (hd : 0 < d)
    (hc : 0 < c) (hα : 0 < α) (hr : 0 < r) (hd₁ : 0 < d₁)
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hK₃ : 0 < K₃) (hK₄ : 0 < K₄)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf_C1 : ContDiffOn ℝ 1 f {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})
    (hv_C1 : ContDiffOn ℝ 1 v (Set.Ici 0))
    (hp_C1 : ContDiffOn ℝ 1 p (Set.Ici 0))
    (hf_nonneg : ∀ x ∈ Set.Ici 0, ∀ y ∈ Set.Ici 0, 0 ≤ f (x, y))
    (hv_nonneg : ∀ x ∈ Set.Ici 0, 0 ≤ v x)
    (hp_nonneg : ∀ y ∈ Set.Ici 0, 0 ≤ p y)
    (hf_zero_left : ∀ y ∈ Set.Ici 0, f (0, y) = 0)
    (hf_zero_right : ∀ x ∈ Set.Ici 0, f (x, 0) = 0)
    (hv_zero : v 0 = 0) (hp_zero : p 0 = 0)
    (hf_mono_left : ∀ y ∈ Set.Ici 0, MonotoneOn (fun x => f (x, y)) (Set.Ici 0))
    (hf_mono_right : ∀ x ∈ Set.Ici 0, MonotoneOn (fun y => f (x, y)) (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ici 0))
    (hp_mono : MonotoneOn p (Set.Ici 0))
    (hf_bounds : ∀ x ∈ Set.Ici 0, ∀ y ∈ Set.Ici 0,
      ∀ xbar ∈ Set.Ici 0, ∀ ybar ∈ Set.Ici 0,
        |f (x, y) - f (xbar, ybar)| ≤ K₃ * |x - xbar| + K₄ * |y - ybar|)
    (hv_bounds : ∀ x ∈ Set.Ici 0, ∀ xbar ∈ Set.Ici 0,
      M₁ * |x - xbar| ≤ |v x - v xbar| ∧ |v x - v xbar| ≤ M₂ * |x - xbar|)
    (hp_bounds : ∀ y ∈ Set.Ici 0, ∀ ybar ∈ Set.Ici 0,
      L₁ * |y - ybar| ≤ |p y - p ybar| ∧ |p y - p ybar| ≤ L₂ * |y - ybar|) :
    ∃ xStar : ℝ, 0 < xStar ∧ a = d * xStar + c * v xStar ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (xStar, (0 : ℝ), (0 : ℝ)))
        (delayedSIRField f v p a b b₁ d c α r d₁ η τ δ
          (fun _ => xStar) (fun _ => 0) (fun _ => 0) t) t) ∧
      (let fy := derivWithin (fun y => f (xStar, y)) (Set.Ici 0) 0
       let p0 := derivWithin p (Set.Ici 0) 0
       let F : Matrix (Fin 1) (Fin 1) ℝ :=
         derivWithin (fun y => b₁ * f (xStar, y)) (Set.Ici 0) 0 • 1
       let V : Matrix (Fin 1) (Fin 1) ℝ :=
         derivWithin (fun y => r * p y + d₁ * y) (Set.Ici 0) 0 • 1
       F = (b₁ * fy) • 1 ∧ V = (r * p0 + d₁) • 1 ∧
         F * V⁻¹ = (b₁ * fy / (r * p0 + d₁)) • 1 ∧
         R0 F V = b₁ * fy / (r * p0 + d₁))

end WantedExt.Biology.DelayedSIRReproductionNumberWanted
