/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Radial stability of the avascular tumour equilibrium

In the two-dimensional mean-field model of an avascular tumour with oxygen thresholds, the
squared radii `r_p²`, `r_q²`, `r_n²` of the tumour and of its proliferative/quiescent and
quiescent/necrotic interfaces obey two algebraic threshold relations and the area equation
`d/dt (r_p²) = r_p² - r_q² - μ_death r_n²`. The target states the radial eigenvalue at a
stationary tumour, its sign for small tumours, and the resulting radial stability in the
conditional decay form of Lyapunov's indirect method.

## References

* E. Blom and S. Engblom, *Morphological stability for in silico models of avascular tumors*,
  arXiv:2309.07889 (2023), Section 3.1.
-/

public section

namespace WantedExt.Biology.CancerGenomics.AvascularTumorRadialStabilityWanted

open Filter Topology

/-- **Radial eigenvalue of the stationary avascular tumour.** Oxygen consumption rate `ℓ > 0`
(the model's `λ`), thresholds `0 < κdeath < κprol < 1` and death rate `μ > 0` are fixed; write
`K_prol = 4 (1 - κprol) / ℓ` and `K_death = 4 (1 - κdeath) / ℓ`. Let `0 < rn < rq ≤ rp < 1` be a
stationary solution of the radial relations: the threshold relations
`K_prol = -rp² log rp² + rn² log rq² - rq² + rp²` and
`K_death = -rp² log rp² + rn² log rn² - rn² + rp²`, and stationarity of the area equation,
`rp² - rq² - μ rn² = 0`. Write
`Λ = 1 - (log rp / log rn) (μ + 2 log (rq / rn) / (rq² - rn²) · rq²)`.

In the variable `s = r_p²`, call a pair of functions `q, n : ℝ → ℝ` a branch of the threshold
relations at the equilibrium when `q (rp²) = rq²`, `n (rp²) = rn²`, both are differentiable at
`rp²`, and `(s, q s, n s)` satisfies both threshold relations for every `s` near `rp²`. Along a
branch the radius equation reduces to the scalar equation `ds/dt = F s` with
`F s = s - q s - μ n s`, which has the equilibrium `rp²`; its linearization there is
multiplication by `F' (rp²)`, the single eigenvalue. The target states:

* a branch exists (by the implicit function theorem);
* along every branch, `F` has derivative `Λ` at `rp²`;
* `Λ < 0` whenever `rp ≤ e⁻¹`;
* whenever `rp ≤ e⁻¹`, along every branch the stationary tumour is stable to radial
  perturbations in the conditional decay form of Lyapunov's indirect method: there are
  `δ, C, α > 0` such that every curve `x` with `x' t = F (x t)` for all `t ≥ 0` and
  `|x 0 - rp²| < δ` satisfies `|x t - rp²| ≤ C e^{-α t} |x 0 - rp²|` for all `t ≥ 0`. This is
  conditional on the solution being defined on all of `[0, ∞)`; it does not assert that
  solutions exist.

The model allows `0 ≤ rn ≤ rq`; the formula involves `log rn` and divides by `rq² - rn²`, and
its derivation writes `rn² = η rq²` with `η ∈ (0, 1)`, so the target assumes `0 < rn < rq`.
The conditions on `ℓ`, `κdeath` and `κprol` are the model's standing assumptions; the
conclusions do not need them.

Source: E. Blom and S. Engblom, *Morphological stability for in silico models of avascular
tumors*, arXiv:2309.07889 (2023) (Section 3.1, radial relations, radial dynamics and
Proposition 3.1). -/
public theorem_wanted radial_eigenvalue_and_neg (μ ℓ κprol κdeath rp rq rn : ℝ) (hμ : 0 < μ)
    (_hℓ : 0 < ℓ) (_hκdeath : 0 < κdeath) (_hκ : κdeath < κprol) (_hκprol : κprol < 1)
    (hrn : 0 < rn) (hnq : rn < rq) (hqp : rq ≤ rp) (hp : rp < 1)
    (hprol : 4 * (1 - κprol) / ℓ =
      -rp ^ 2 * Real.log (rp ^ 2) + rn ^ 2 * Real.log (rq ^ 2) - rq ^ 2 + rp ^ 2)
    (hdeath : 4 * (1 - κdeath) / ℓ =
      -rp ^ 2 * Real.log (rp ^ 2) + rn ^ 2 * Real.log (rn ^ 2) - rn ^ 2 + rp ^ 2)
    (hstat : rp ^ 2 - rq ^ 2 - μ * rn ^ 2 = 0) :
    let Λ := 1 - Real.log rp / Real.log rn *
      (μ + 2 * Real.log (rq / rn) / (rq ^ 2 - rn ^ 2) * rq ^ 2)
    let IsBranch : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun q n =>
      q (rp ^ 2) = rq ^ 2 ∧ n (rp ^ 2) = rn ^ 2 ∧
        DifferentiableAt ℝ q (rp ^ 2) ∧ DifferentiableAt ℝ n (rp ^ 2) ∧
        ∀ᶠ s in 𝓝 (rp ^ 2),
          4 * (1 - κprol) / ℓ = -s * Real.log s + n s * Real.log (q s) - q s + s ∧
          4 * (1 - κdeath) / ℓ = -s * Real.log s + n s * Real.log (n s) - n s + s
    (∃ q n, IsBranch q n) ∧
      (∀ q n, IsBranch q n → HasDerivAt (fun s => s - q s - μ * n s) Λ (rp ^ 2)) ∧
      (rp ≤ Real.exp (-1) → Λ < 0) ∧
      (rp ≤ Real.exp (-1) → ∀ q n, IsBranch q n → ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧
        ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (x t - q (x t) - μ * n (x t)) t) →
          |x 0 - rp ^ 2| < δ →
            ∀ t, 0 ≤ t → |x t - rp ^ 2| ≤ C * Real.exp (-(α * t)) * |x 0 - rp ^ 2|)

end WantedExt.Biology.CancerGenomics.AvascularTumorRadialStabilityWanted
