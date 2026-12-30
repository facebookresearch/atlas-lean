/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.Assembly

/-!
# A nef class of positive volume contains a Kähler current

Under the four theory assumptions listed in the docstring of `nef_positiveVolume_kahlerCurrent`
below, on a compact connected Hausdorff complex manifold of dimension `n > 0` with
finite-dimensional second real de Rham cohomology and a Kähler form `eta`, every closed real
two-form whose class lies in the closure of the Kähler cone and whose top power has positive
integral is cohomologous to a closed current of type (1,1) which is bounded below by a positive
multiple of `eta` on positive test forms.

The proof does not use the hypothesis `SecondCountableTopology M`: every compact manifold modelled
on `ℂⁿ` is second-countable.

Reference: J.-P. Demailly and M. Păun, *Numerical characterization of the Kähler cone of a compact
Kähler manifold*, Ann. of Math. 159 (2004), arXiv:math/0105176v2, Theorem 0.4 (Theorem 0.5 of the
published version). Only the existence of the current is proved here. Nothing is proved about its
singularities, in particular not that it can be chosen smooth outside an analytic subset.
This formalisation makes no claim of independence or priority.

The plan of the proof is that of I. Chiose, *The Kähler rank of compact complex manifolds*, J. Geom.
Anal. 26 (2016), arXiv:1308.2043v1, Section 3 and Remark 3.5: a small multiple of `eta` is added to
the given form, a Monge–Ampère equation gives a lower bound for the new class against forms `β` of
complementary degree, the contribution of this multiple is subtracted, and a duality turns the bound
which remains for the given class into a current. For `ddcAdjoint β = 0` the lower bound is that of
D. Popovici, *Sufficient bigness criterion for differences of two nef classes*, Math. Ann. 364
(2016), arXiv:1405.2518v2, Lemmas 3.1 and 3.2. The duality is that of A. Lamari, *Courants
kählériens et surfaces compactes*, Ann. Inst. Fourier 49 (1999), Lemme 3.3.

The equation is solved here only approximately, by nearly maximal smooth subsolutions. To find them,
the convolutions in different charts of any subsolution with a fixed bound are compared and glued as
in Z. Błocki and S. Kołodziej, *On regularization of plurisubharmonic functions on manifolds*, Proc.
Amer. Math. Soc. 135 (2007), Lemma 4 and proof of Theorem 2, with a logarithmic sum instead of a
regularised maximum.

One step of the proof bounds the second differences of an envelope on the unit ball by composing
with automorphisms of the ball and averaging. This is the method of E. Bedford and B. A. Taylor,
*The Dirichlet problem for a complex Monge–Ampère equation*, Invent. Math. 37 (1976).

## Map of the proof

The files named here are in `NefPositiveVolume/Internal`. `nef_positiveVolume_kahlerCurrent` below
applies `exists_kahler_current` in `Assembly`. We work under the hypotheses in the public theorem's
docstring, writing `α` for `alpha`, `η` for `eta` and `n = k + 1`.

The current comes by duality from a lower bound (step 3). The bound holds for a Kähler form whose
class is close to that of `α` (step 2), and there is such a form because the class of `α` is nef
(step 1). The proof of the bound uses an approximate solution of a Monge–Ampère equation (step 4).
Step 5 constructs this solution and is the longest part.

Notation: `Pos` and `Psd` in `HermitianForms` are the positive and the nonnegative forms of type
(1,1). We write `d dᶜ v` for `ddcForm` on smooth functions (`DdcManifold`), and use `D β` for
`ddcAdjoint β = d (rotateForm I (d β))` on forms of degree `2n - 2` (`ComplexDual`), so
`∫ d dᶜ v ∧ β = -∫ v D β`. Also, `mixedPower k χ η` is `χ ^ (n - 1) ∧ η` (`WedgeStokes`). On the
standard frame the top power `A ^ n` of a positive form is `formDet A` times the constant
`orientConst R k hk * n` (`topDensity_power` in `Normalization`).

### Step 1: a Kähler form close to `α`

For every `t > 0` there is a Kähler form `χ = α + t • η + dθ` (`nef_shift` in `NefClass`). Nefness
is used only here. By Stokes' theorem (`WedgeStokes`) the integrals `V = ∫ χ ^ n` and
`W = ∫ χ ^ (n - 1) ∧ η` depend only on `t`. As `t → 0`, `V` tends to `∫ α ^ n > 0` and `W` stays
bounded, so we choose `t > 0` with `V > 0` and `V - t * n * W > 0`. Positivity of `χ` and `V` gives
`orientConst R k hk > 0` (`orientConst_pos`, private in `Assembly`), hence `W > 0` (`mixedPower_pos`
in `CurrentInequality`). Thus `t < V / (n * W)` as needed in step 3. The choice is made in the proof
of `exists_kahler_current`, below the comment `a small parameter`.

### Step 2: a lower bound for `χ`

This is `kahler_lower` in `CurrentInequality`. For a positive form `μ₀` of top degree there is a
constant `C ≥ 0` with `∫ χ ∧ β ≥ V / (n * W) * ∫ η ∧ β - s * C` for all forms `β` of degree `2n - 2`
which are pointwise nonnegative against nonnegative forms of type (1,1) (`IsWedgeNonneg`) and all
`s` with `|D β| ≤ s * μ₀` pointwise. Step 3 needs that `C` is the same for all `β`.

### Step 3: from the bound to the current

This is `exists_current` in `KahlerCurrent`. When `t * ∫ η ∧ β` is subtracted in step 2, a bound for
`α + dθ` remains, with the factor `ε = V / (n * W) - t > 0` and the same error. By the Hahn–Banach
theorem (`exists_linear_sandwich` in `CurrentBounds`) the error can be replaced by `Ψ (D β)` with
one bounded linear functional `Ψ` on the forms of top degree. Then `T β = ∫ (α + dθ) ∧ β + Ψ (D β)`
is a closed current in the class of `α`, and `T β ≥ ε * ∫ η ∧ β` for these `β`, which also forces
`T` to have type (1,1). That `T` is a current follows from the estimates in `CurrentConstruct` and
the hypothesis `CurrentDifferentialTheory`. The positive test forms of the theorem are among the `β`
of step 2 (`isWedgeNonneg_of_positiveTest` in `PositiveTest`).

### Step 4: the proof of the bound

For `β` as in step 2 and `0 < δ < 1`, put `μ = η ∧ β + δ • μ₀`, `c = orientConst R k hk * n` and
`V₁ = V / c`. By `exists_normalized` in `Normalization` there are `lam > 0` and a smooth `v` with
`A = χ + d dᶜ v` positive, `A ^ n ≥ c * exp (lam * v) μ` and
`(1 - δ) V₁ ≤ ∫ exp (lam * v) μ ≤ exp (lam * max v) ∫ μ ≤ (1 + δ) V₁`. Integrating the pointwise
inequality (`wedge_lower`, private in `CurrentInequality`) gives the lower bound for `∫ A ∧ β` up to
an error tending to zero with `δ`.

The error `s * C` comes from the passage from `A` to `χ`. Integration by parts
(`topIntegral_ddc_wedge` in `ComplexDual`) gives `∫ d dᶜ v ∧ β = ∫ (max v - v) D β`, since
`∫ D β = 0`. On a connected `M` the integral of `max v - v` against `μ₀` has a bound uniform over
smooth `v` with `χ + d dᶜ v ≥ 0` (`exists_sup_bound` in `SupBound`). This is the `C` of step 2.

### Step 5: the approximate solution

A smooth function `v` with `χ + d dᶜ v ≥ 0` and `(χ + d dᶜ v) ^ n ≥ c * exp (lam * v) μ` is a
subsolution (`IsSubsolution` in `Subsolutions`). The condition is convex (`convex_mongeAmpereSet` in
`Mollify`), so averages and smooth maxima of subsolutions are again subsolutions, up to small
corrections. By Stokes' theorem the integral of `exp (lam * v)` against `μ` is at most `V₁`. With
`exists_sup_bound` this gives, for small `lam`, the estimate for the maximum in step 4 and a common
upper bound for all subsolutions (`Normalization`). What is missing is a subsolution for which the
integral is close to `V₁`. For fixed `lam > 0` and a common upper bound on subsolutions,
`global_mass` in `GlobalMass` gives, for every `δ' > 0`, a subsolution `v` and `0 < κ ≤ δ'` with
`V ≤ c * ∫ exp (lam * (v + 2 * κ)) μ + δ'`. `Normalization` removes the shift by taking `δ'` small.
The mass argument has four parts.

* *A nearly maximal subsolution.* For every `κ > 0` there is a subsolution `v` which no other one
  exceeds by more than `κ` (`exists_near_max` in `NearMaximal`). Subsolutions have a common upper
  bound, and they are first cut off from below by a constant. Averages of such a function in
  different charts are close to each other (`chartMollify_cross` in `SmoothingLocal`) and can be
  glued (`glueSmooth_sub` in `SmoothingGlobal`). Slightly changed, the glued functions are
  subsolutions, and near each point they vary little, uniformly for all of them. So by compactness a
  smooth maximum of finitely many of them is enough. For the remaining parts choose `0 < κ ≤ 1`
  sufficiently small and apply this result with `κ / 2`, so every subsolution `w` satisfies
  `w ≤ v + κ / 2`. Comparison with a constant subsolution and the common upper bound give `|v| ≤ C₀`
  independently of `κ`.
* *A local problem.* On a chart ball rescaled to the unit ball, take functions `h` smooth inside and
  continuous up to the boundary, with `h ≤ v` on the boundary and, inside, `χ + d dᶜ h ≥ 0` and
  `(χ + d dᶜ h) ^ n ≥ c * exp (lam * (v + 2 * κ)) μ` in the rescaled coordinates. Their supremum,
  the envelope (`BallProblem.envelope` in `BallEnvelope`), differs from `v` by at most a constant
  times `κ` (`exists_problem` in `LocalProblem`, which gives this local problem as a
  `P : BallProblem n`; there `exp P.G` is the lower bound for the determinant). It is not much
  larger, since one of these functions could then be glued into `v` and would raise it by too much
  (`local_le` in `LocalComparison`). It is not much smaller, since `v`, slightly changed, is one of
  these functions. Unlike `v`, the envelope is an exact supremum. The next part needs this.
* *The mass of the envelope.* The mass of a function `w` is the integral of `(χ + d dᶜ w) ^ n`
  against a fixed continuous nonnegative weight supported in a smaller closed ball. For each
  positive tolerance there is a slightly corrected average `w` uniformly within that tolerance of
  the envelope, with `χ + d dᶜ w` positive there and weighted mass at most that of the right-hand
  side plus an arbitrarily small error (`BallProblem.envelope_final` in `BallFinal`). For the proof,
  automorphisms of the ball are used to bound the second differences of the envelope from above
  (`BallProblem.envelope_regular` in `BallEnvelope`). As `d dᶜ` of its averages is bounded below,
  its derivative is Lipschitz on smaller balls (`BallHessian`, and `BallProblem.envelope_C11` in
  `BallMongeAmpere`). So the envelope `u` has second derivatives almost everywhere. Almost
  everywhere the corrected forms converge to the nonnegative `χ + d dᶜ u`. At such twice
  differentiable points its determinant is at most `exp P.G`, since otherwise the envelope could be
  raised (`BallProblem.envelope_ma`, private in `BallFinal`).
* *Back to `v`.* For each smooth partition weight `ψ` supported where the chart cutoff is at least
  `1 / 2`, `local_mass` in `LocalMassBound` uses `LocalMass` to extend the corrected average to a
  smooth `b` on `M` with `d dᶜ b ≥ -K' χ` uniformly and `χ + d dᶜ b > 0` on the support. There `b`
  is close to `v`. Positivity along the segment from `b` to `v` on this support, positivity after
  adding `K' χ` globally, and a bound on `±d dᶜ ψ` by a multiple of `χ` let `mass_compare` in
  `MassPath` bound the excess of the mass of `v` over that of `b` by a constant times this distance.
  Hence the mass of `v` is at most that of the right-hand side, up to a small error (`chart_mass`,
  private in `GlobalMass`). The weights form a partition of unity, and by Stokes' theorem the masses
  of `v` add up to `V`. This gives `global_mass`.

### The other files

* Forms and second derivatives on `ℂⁿ`: `WedgeLeibniz`, `TopForms`, `DdcEuclidean`,
  `SecondDerivative`.
* Forms and integrals on `M`: `ManifoldForms`, `IntegrationByParts`, `ChartIntegral`.
* Averages, smooth maxima and covers by chart balls: `ThreeCircles`, `MeanValue`, `Averages`,
  `Gluing`, `ChartCover`, `SubsolutionOps`.
* The unit ball: `BallMoebius`, `BallTaylor`, `BallSmoothing`, `BallRegularity`, `ChartScaling`.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AnalyticCurrentsWanted

open MathlibExt.AlgebraicGeometry
open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals AnalyticCurrents
open scoped Manifold ContDiff

/-- Demailly–Păun, Theorem 0.4 (0.5 in the published version): let $M$ be a compact, connected,
second-countable Hausdorff complex manifold of dimension $n > 0$ (charts in $\mathbb{C}^n$, smooth
as a real and as a complex manifold) whose second real de Rham cohomology is finite-dimensional,
with a chosen Kähler form $\eta$, assuming the laws of the exterior derivative and the wedge
product, that the distributional differential of a current is a current, and the laws of
coordinate integration (`ExteriorTheory`, `WedgeTheory`, `CurrentDifferentialTheory`,
`IntegrationTheory`, the last for a chosen real coordinate map `R` and integration atlas `A`).
Let $\alpha$ be a closed real 2-form, not necessarily of type (1,1) pointwise, whose class lies in
the closure of the Kähler cone and with $\int_M \alpha^n > 0$. Then there are a closed current $T$
of degree 2 and type (1,1) representing the class of $\alpha$ ($T - \alpha = dS$ for a current $S$
of degree 1) and $\varepsilon > 0$ with $T(\beta) \ge \varepsilon \int_M \eta \wedge \beta$ for
every positive test form $\beta$. -/
@[nolint unusedArguments] -- `SecondCountableTopology M` holds for every compact manifold.
public theorem nef_positiveVolume_kahlerCurrent
    (n : ℕ) (hn : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [SecondCountableTopology M]
    [ChartedSpace (Coordinates n) M]
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    [ExteriorTheory ℝ (Coordinates n) M] [FiniteDimensional ℝ (H2 n M)]
    [WedgeTheory n M] [CurrentDifferentialTheory n M]
    (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]
    (eta : KahlerStructure n M) (alpha : ClosedTwoForms n M)
    (hnef : letI := cohomologyTopology n M
      classOfClosedTwoForm ℝ (Coordinates n) M alpha ∈ closure (kahlerCone n M))
    (hvolume : 0 < integral n M R A
      (castForm n M (Nat.mul_comm 2 n) (wedgePower n M alpha.val n))) :
    ∃ T : Current n M 2, IsTypeOneOneCurrent n M T ∧ IsClosedCurrent n M T ∧
      Represents n M R A hn T alpha ∧
      ∃ epsilon : ℝ, 0 < epsilon ∧ Dominates n M R A hn T eta.form.val epsilon :=
  NefPositiveVolume.Internal.exists_kahler_current R A hn eta alpha hnef hvolume

end WantedExt.AlgebraicGeometry.AnalyticCurrentsWanted
