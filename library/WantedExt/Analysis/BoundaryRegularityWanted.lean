/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.GraphBoundaryRegularity
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Boundary regularity of open sets
-/

@[expose] public section

namespace MathlibExt.Analysis.BoundaryRegularityWanted

open Set Metric
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **An open set with `Cᵏ` or `C^{k,α}` boundary.** For ambient dimension `n + 1 ≥ 2` and
`1 ≤ k ≤ ∞`, the boundary-regularity predicate for `U ⊆ ℝⁿ⁺¹` holds exactly when `U` is open
and every boundary point `x₀` admits a radius `r > 0`, orthogonal coordinates
`A (x - x₀) = (x', xₙ₊₁)`, and a graph function `γ : ℝⁿ → ℝ`, with `γ 0 = 0`, such that
`U ∩ B(x₀, r) = {x ∈ B(x₀, r) | xₙ₊₁ > γ(x')}`.

For `α = none`, the graph function is `Cᵏ`. For `α = some a`, with `0 < a ≤ 1`, it is
`C^{k,a}`: at finite order `k = r`, it additionally satisfies the prerequisite `MemHolder r a`.
This prerequisite requires globally bounded derivatives through order `r` and global
`a`-Hölder control of the `r`-th derivative.
We use `C^{∞,a} = C^∞`, with no additional global Hölder or boundedness requirement.

The bounds on `n`, `k` and `α` give the intended dimension, order and exponent. The predicate can
be formed without them, so the names of these three hypotheses begin with an underscore.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS (2010), Appendix C.1,
pp. 705–706, https://doi.org/10.1090/gsm/019; D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, Springer (2001), §6.2,
pp. 94–95, https://doi.org/10.1007/978-3-642-61798-0. -/
def_wanted HasGraphBoundary
    (n : ℕ) (_hn : 1 ≤ n) (k : ℕ∞) (_hk : 1 ≤ k)
    (α : Option ℝ) (_hα : ∀ a ∈ α, 0 < a ∧ a ≤ 1) (U : Set (E (n + 1))) :
    {P : Prop // P ↔
      IsOpen U ∧ ∀ x₀ ∈ frontier U, ∃ r > 0,
        ∃ A : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1), ∃ γ : E n → ℝ,
          BoundaryFunctionRegularity k α γ ∧ γ 0 = 0 ∧
            U ∩ ball x₀ r =
              {x ∈ ball x₀ r |
                γ (firstCoordinates (A (x - x₀))) < A (x - x₀) (Fin.last n)}}

end MathlibExt.Analysis.BoundaryRegularityWanted
