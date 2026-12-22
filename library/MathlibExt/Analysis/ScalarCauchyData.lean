/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Analysis.CauchyKovalevskaya

/-!
# Scalar Cauchy data on a coordinate hyperplane

The Cauchy data of the scalar analytic Cauchy problem of order `m ≥ 1`: the
analytic transverse derivatives along the fixed coordinate direction.
-/

@[expose] public section

namespace WantedExt.Analysis.ScalarCauchyDataWanted

open Filter
open scoped Topology
open MathlibExt.Analysis.CauchyKovalevskayaWanted.Analysis (E)

/-- **Scalar Cauchy data on a coordinate hyperplane.** In the scalar analytic Cauchy
problem of order `m ≥ 1`, write `(t, x) ∈ ℝ × ℝ^d` with the initial hypersurface
`t = 0`. `(IsScalarCauchyData d m u x₀ g).val` says that `g` is the Cauchy data of `u` at `x₀`,
defined by the conjunction of: (i) `1 ≤ m` (so the predicate is `False` for
`m = 0`); (ii) each `g j` is real analytic at `x₀`; (iii) each slice
`t ↦ u (t, x)`, for `x` near `x₀`, is `C^{m-1}` at `t = 0`; (iv) near `x₀`, each
`g j` agrees with the `j`-th transverse derivative `∂_t^j u (0, x)`, taken as the
`j`-th derivative of the slice `t ↦ u (t, x)` at `t = 0`. By (iii), this is a
genuine derivative for every `j < m`. The transverse direction is the fixed
coordinate direction `∂_t`. For `j = 0`, `iteratedDeriv_zero` gives `u (0, x) = g 0 x`.

Source: Xinwei Yu, *The Cauchy-Kowalevski Theorem*, University of Alberta Math 527,
lecture dated 8 September 2008, §1, Theorem 1, Cauchy data in (5)
(https://www.math.ualberta.ca/~xinweiyu/527.1.08f/lec02.pdf#page=1). -/
def IsScalarCauchyData (d m : ℕ)
    (u : ℝ × E d → ℝ) (x₀ : E d) (g : Fin m → E d → ℝ) : { P : Prop //
      P ↔ 1 ≤ m ∧
        (∀ j, AnalyticAt ℝ (g j) x₀) ∧
        (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ (m - 1) (fun t : ℝ => u (t, x)) 0) ∧
        ∀ᶠ x in 𝓝 x₀, ∀ j, iteratedDeriv j.val (fun t : ℝ => u (t, x)) 0 = g j x } :=
  ⟨1 ≤ m ∧ (∀ j, AnalyticAt ℝ (g j) x₀) ∧
      ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ (m - 1) (fun t : ℝ => u (t, x)) 0 ∧
        ∀ j, iteratedDeriv j.val (fun t : ℝ => u (t, x)) 0 = g j x,
    and_congr_right' (and_congr_right' eventually_and)⟩

end WantedExt.Analysis.ScalarCauchyDataWanted
