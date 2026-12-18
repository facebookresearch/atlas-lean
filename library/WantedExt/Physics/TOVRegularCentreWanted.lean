/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Tolman–Oppenheimer–Volkoff system near the centre of a star

Pressure and enclosed mass have prescribed limits at the centre. The differential equations
are imposed only at positive radii, where the compactness must be less than one.
-/

namespace WantedExt.Physics

open Filter Set
open scoped Topology Real

/-- Take positive gravitational constant `G`, light speed `c`, rest energy per particle `e₀`
and central particle density `n₀`. The pressure law `p` is nonnegative, increasing and `C¹`
on `[0, ∞)`, positive at positive densities, and satisfies `n * p'(n) / p(n) ≥ γ` for all
sufficiently small positive `n`, for some `γ > 4/3`. Energy density as a function of pressure
is specified on the pressure range by `ε (p n) = n * e₀ + n * ∫₀ⁿ p(ν) / ν² dν` for `n ≥ 0`.

There is a radius `R > 0` on whose open interval `(0, R)` exactly one `C¹` pair of pressure
`P` and mass `m` satisfies the following conditions. The limits from the right at zero are
`p n₀` and `0`, respectively. At every interior radius the pressure belongs to the range of
`p` on nonnegative densities, the compactness `u = 2 G m / (r c²)` is less than one, and
`P' = -G (ε(P) + P) (m c² + 4π r³ P) / (c⁴ r² (1 - u))`, `m' = 4π r² ε(P) / c²`.
Uniqueness compares only the restrictions of the two functions to `(0, R)`.

Source: [E. Chávez Nambo and O. Sarbach, *Static spherical perfect fluid stars with finite
radius in general relativity: a review* (arXiv:2010.02859v2, §II C–E, Eqs. (35), (39),
(43)–(45), (47)–(55), pp. 5–8; §III, Eq. (57) and Theorem 2, pp. 8–11; §IV, Theorem 3,
p. 12)][chavezNambo2021stars]. Theorem 2 treats the dimensionless pressure equation with
averaged density. It does not prove the two-function statement directly in these units.
The stronger low-density threshold used here comes from §IV, not the local theorem. -/
public theorem_wanted tov_regular_centre (G c e₀ n₀ : ℝ) (p ε : ℝ → ℝ)
    (hG : 0 < G) (hc : 0 < c) (he : 0 < e₀) (hn : 0 < n₀)
    (hp : ContDiffOn ℝ 1 p (Ici 0)) (hcod : MapsTo p (Ici 0) (Ici 0))
    (hpos : ∀ n > 0, 0 < p n) (hmono : MonotoneOn p (Ici 0))
    (hindex : ∃ γ : ℝ, 4 / 3 < γ ∧ ∀ᶠ n in 𝓝[>] (0 : ℝ), γ ≤ n * deriv p n / p n)
    (hε : ∀ n ≥ 0, ε (p n) = n * e₀ + n * ∫ ν in (0 : ℝ)..n, p ν / ν ^ 2) :
    ∃ R : ℝ, 0 < R ∧
      let I := Ioo 0 R
      let solves := fun (P m : ℝ → ℝ) =>
        ContDiffOn ℝ 1 P I ∧ ContDiffOn ℝ 1 m I ∧
        Tendsto P (𝓝[>] 0) (𝓝 (p n₀)) ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
        ∀ r ∈ I,
          let u := 2 * G * m r / (r * c ^ 2)
          P r ∈ p '' Ici 0 ∧ u < 1 ∧
          HasDerivAt P (-G * (ε (P r) + P r) * (m r * c ^ 2 + 4 * π * r ^ 3 * P r) /
            (c ^ 4 * r ^ 2 * (1 - u))) r ∧
          HasDerivAt m (4 * π * r ^ 2 * ε (P r) / c ^ 2) r
      ∃ P m, solves P m ∧ ∀ Q M, solves Q M → EqOn Q P I ∧ EqOn M m I

end WantedExt.Physics
