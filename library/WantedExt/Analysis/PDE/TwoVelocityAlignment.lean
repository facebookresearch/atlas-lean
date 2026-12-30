/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.TwoVelocityAlignment
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# A uniform aligned hyperbolic limit on the unit torus

The singular parameter approaches zero through positive values. The layer uses the same
total initial mass as the transported bulk, so the composite approximation has the prescribed
initial value before any limit is taken.
-/

@[expose] public section

namespace TwoVelocityAlignment

open Set

local notation "𝕋" => AddCircle (1 : ℝ)

/-- **Uniform aligned hyperbolic limit with an initial layer (target).** Fix:
* `γ > 1`, the sensitivity;
* `T > 0`, the time horizon;
* `0 < μ ≤ L`, lower and upper bounds for the minority profile alone;
* `D ≥ 0`, a bound on the absolute first derivatives of both periodic lifts.

The target asks for one threshold `c > 1` for these parameters, before the profiles. Assume:
* `k` is either of the two unit velocities (`true` is rightward).
* Both initial density profiles `F` are nonnegative continuous functions on the unit torus.
* Both periodic lifts are twice continuously differentiable.
* `μ ≤ F(-k,x) ≤ L` at every point of the torus.
* `|F'_j(x)| ≤ D` at every real lift coordinate, for both `j`.
* The minimum of `F(k)` is at least `c` times the maximum of `F(-k)`.

There is no bound from above on `F(k)`. The initial layer `h`, unique on `τ ≥ 0`, satisfies
`0 < h(τ,x) ≤ F(-k,x) exp(-δτ)` for a single `δ > 0`. There are `ε₀,C > 0` such that, for
all `0 < ε < ε₀`, a nonnegative mild solution exists on `[0,T]`. Uniformly there, the sum of
the spatial sup norms of the component errors relative to `(ρ₀(x-kt)-h(t/ε,x),h(t/ε,x))`
in `(k,-k)` order is at most `Cε`, where `ρ₀ = F(k)+F(-k)`. Only `c` is chosen before `F`;
the layer, its decay rate, `ε₀`, and the error constant may depend on the profiles.

Sources: J. Banasiak and M. Lachowicz, *On a macroscopic limit of a kinetic model of alignment*,
arXiv:1207.2643, Lemma 5.1 and Theorem 5.2; Math. Models Methods Appl. Sci. 23 (2013),
2647–2670, doi:10.1142/S0218202513500425. The threshold uniform over this specific data class
is a question formulated here, not the quantifier order stated in Theorem 5.2. The estimate
(65) uses the norm of the full profile, not just its minority. The total initial mass comes
from (38) and (46), rather than the single component printed in (41), after (47), and in
Theorem 5.2; (16) and the fast time require `ε > 0`. -/
theorem_wanted alignedHyperbolicLimit : ∀ γ : ℝ, 1 < γ → ∀ T : ℝ, 0 < T →
    ∀ μ L D : ℝ, 0 < μ → μ ≤ L → 0 ≤ D →
    ∃ c : ℝ, 1 < c ∧ ∀ (k : Bool) (F : Bool → C(𝕋, ℝ)),
      (∀ j x, 0 ≤ F j x) →
      (∀ j, ContDiff ℝ 2 (fun x : ℝ => F j (x : 𝕋))) →
      (∀ x, F (!k) x ∈ Icc μ L) →
      (∀ j (x : ℝ), |deriv (fun y : ℝ => F j (y : 𝕋)) x| ≤ D) →
      (∀ x y, c * F (!k) y ≤ F k x) →
      ∃ h : ℝ → C(𝕋, ℝ), IsInitialLayer γ F k h ∧
        (∀ h', IsInitialLayer γ F k h' → EqOn h' h (Ici 0)) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Ici 0, ∀ x,
          0 < h τ x ∧ h τ x ≤ F (!k) x * Real.exp (-δ * τ)) ∧
        ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε ∈ Ioo 0 ε₀,
          ∃ f : Bool → ℝ → C(𝕋, ℝ), IsMildSolution γ ε T F f ∧ ∀ t ∈ Icc 0 T,
            ‖f k t - transportedMass F k t + h (t / ε)‖ + ‖f (!k) t - h (t / ε)‖ ≤ C * ε

end TwoVelocityAlignment
