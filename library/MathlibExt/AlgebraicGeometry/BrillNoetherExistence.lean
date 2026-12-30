/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
import MathlibExt.AlgebraicGeometry.BrillNoetherFamily
import Mathlib.Tactic

@[expose] public section

/-!
# Brill--Noether nonemptiness

Let `k` be an algebraically closed field of characteristic zero and `C` an integral proper
`k`-scheme smooth of relative dimension one. Let `g` be the dimension over `k` of the first
cohomology of its structure sheaf. For natural numbers `d` and `r` with
`0 ≤ g - (r + 1) * (g - d + r)` in the integers, `C` admits a line bundle of degree `d`
with an `(r + 1)`-dimensional subspace of its global sections.

Sources: G. Kempf, *Schubert methods with an application to algebraic
curves* (1971); S. Kleiman and D. Laksov, *On the existence of special
divisors*, Amer. J. Math. 94 (1972), 431--436; ACGH, *Geometry of Algebraic
Curves I*, Chapter V. https://doi.org/10.2307/2374630

The existence theorem of Kempf and Kleiman–Laksov is formalized here.
This formalisation makes no claim of independence or priority.

## Map of the proof

The files below are in this folder. Unless qualified otherwise, names refer to
`MathlibExt.AlgebraicGeometry.BrillNoether.Internal`; `IsProperCurve` and
`HasConstantGlobalSections` are in `MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries`,
`adeles` and `localRings` in `CurveAdeles`, and `SmoothOfRelativeDimension` is Mathlib's. Degrees
of ideles are integers; `d`, `e`, `r`, `q` and chart dimension bounds are natural numbers.

**Setting.** Here a curve is an integral scheme `X` with `f : X ⟶ Spec k` over a field `k`,
proper of dimension one (`IsProperCurve f`). Its function field `K` is a `k`-algebra via the
germs of constants, as specified by `hf`. Smooth means `SmoothOfRelativeDimension 1 f`. When
using the genus `g` we assume `HasConstantGlobalSections f`, automatic for these curves over
an algebraically closed field. An idele `a` is a unit of `adeles (localRings hf)`. Its degree
is `deg hf a`, and `hZero hf a` is the dimension of its rational section space `space hf a`.
Effectivity means `ContainsUnit hf a`. A point condition `P : Condition hf` has an integral
idele `P.t` of degree minus one and a surjective linear evaluation to `k` whose kernel consists
of the multiples of its integral generator. For `k`-subspaces of `K`, the submodule `M / V`
consists of multipliers `z` with `z • V ≤ M`. Two subspaces are equivalent if one is a
nonzero scalar multiple of the other by an element of `K`.

1. **Ideles and line bundles** (`BrillNoetherLattices.lean`, `BrillNoetherResidual.lean`). For
   every idele there is a line bundle of the same degree and the same section dimension
   (`realize_idele`). Thus it suffices to find an idele of degree `d` with at least `r + 1`
   independent sections. A smooth curve over an algebraically closed field has a point condition
   (`exists_condition`). For a smooth curve with constant global functions, a point condition and
   positive genus, `residual` provides an idele `c` of degree `2g − 2` such that the section
   dimension of `c / b` equals the dimension of the obstruction space of `b` for every idele `b`.
   This allows the reduction to exchange a degree with its residual degree.

2. **Reduction to a short range** (`BrillNoetherResidual.lean`). Let `k` be algebraically closed
   and `C` integral, proper and smooth of relative dimension one over `Spec k`. Suppose the
   Brill–Noether number for `d` and `r` is nonnegative. If `ShortSecant hf P r` holds for every
   compatible algebra structure, compatibility proof `hf` and point condition `P`, then `C` has a
   linear series of degree `d` and rank `r` (`of_short_secant`). On a curve with constant global
   functions, `ShortSecant hf P q` asks for the following estimate when `1 ≤ r ≤ q`, `e ≤ g` and
   `(r + 1) ^ 2 ≤ g`. Consider effective ideles of degree `e` with at least `r + 1` independent
   sections, expressed using `principalRank_formula` (`BrillNoetherLattices.lean`). Suppose this
   locus is nonempty and throughout it the section dimension is `r + 1` before imposing `P` and
   `r` afterwards. The required inequality is `e ≤ r * (g - e + r) + 2 * r`. The next parts supply
   two dimension bounds for this purpose.

3. **Effective divisors as subspaces** (`BrillNoetherCoordinates.lean` and `divisor_form` in
   `BrillNoetherChartHeight.lean`). Assume a smooth curve with constant global functions, a
   point condition `P` and `Twists hf e m b c`: positive genus, the two lower bounds on the
   degree of `m` and the strict auxiliary bound for `b` listed there, and the residual degree
   and dimension properties of `c` in part 1. Put `M = space hf m` and `B = space hf b`.
   In `Divisors M B e`, the subspaces `V ≤ M` have codimension `e` and `V * B` has codimension
   at least `e` in `M * B`. These are exactly the section spaces of ideles below `m` of degree
   `deg hf m - e` (`divisor_form`). The further condition in `SeriesLocus M B e r` is that
   `M / V` have dimension at least `r + 1`. Every divisor admits a multiplication chart, on
   which the rank of a single evaluation map determines that dimension (`local_evaluation`).
   For `D ≤ M`, `Large Y M D n` means the algebra of polynomial functions on projections onto
   `D` with kernel in `Y` has Krull dimension at least `n`. The lower and upper bounds in
   `DimensionEstimates hf P` imply `ShortSecant hf P q` for every `q` (`secant_of_dimensions`).

4. **The lower bound** (`BrillNoetherChartHeight.lean`, `BrillNoetherLower.lean`). In part 3
   assume also that `k` is algebraically closed. For `D ≤ M`, moving one point condition at a time
   gives height at least `e` for the evaluation ideal at each projection in the chart of `Divisors
   M B e` (`divisor_height`). When `e ≤ g` and the series locus is nonempty with multiplier
   dimension `r + 1` everywhere, local rank equations and Krull's height theorem give some `D ≤ M`
   of dimension `e` for which the chart of the series locus has dimension at least `e - r * (g - e
   + r)` (natural subtraction, `lower`, private). What remains is `Upper hf P`. For `1 ≤ r`, `e ≤
   g`, `(r + 1) ^ 2 ≤ g`, twists as in part 3 and a nonempty series locus, set `H = space hf (m *
   P.t)`. If `M / V` and `H / V` have dimensions `r + 1` and `r` throughout the locus, `Upper`
   asks that for every `D ≤ M` of dimension `e` the chart of the series locus have dimension at
   most `2 * r`. For `k`, `C`, `d`, `r` as in part 2, this bound for all compatible structures and
   point conditions implies existence (`existence_of_upper`).

5. **Dimension from Čech complexes** (`BrillNoetherCech.lean`, `BrillNoetherCone.lean`). Over an
   algebraically closed field, exactness in positive degrees transfers between two nonempty finite
   families of principal opens of a finite-type function algebra with the same nonvanishing locus
   on characters (`Cover.compare_principal`). Linear Noether normalization
   (`Cover.linear_normalization` for a nonzero algebra with a finite generating family in the
   specified linear space over an infinite field) and a nonzero top class give a dimension test.
   For finite-dimensional `D ≤ M` and a set `Y` of subspaces of the ambient vector space, consider
   the cone of scaled maximal minors of surjections from `M` to `D` with kernel in `Y`. If `k` is
   algebraically closed and its coordinate complex is exact above degree `q` (`Vanishing Y M D
   q`), then `Large Y M D n` implies `n ≤ q` (`chart_bound`). Part 6 supplies a criterion with `q
   = 2 * r`.

6. **Affine bundles** (`BrillNoetherPolynomial.lean`, `BrillNoetherTotal.lean`). Over a field
   of characteristic zero, take a rank-`r` bundle in the sense of `Cover.AffineBundle`, with
   compatible polynomial charts and injective pullbacks on forms on nonempty index sets. If
   the Čech complexes of relative polynomial forms in every form degree are exact above `r`,
   the base complex is exact above `2 * r` (`Cover.AffineBundle.shift`). For the cone of part 5,
   `ShortBundle Y M D r` asks for a nonempty finite principal cover away from the vertex, tested
   on characters, and compatible rank-`r` affine frames (`Cover.Trivializations`). Near every
   maximal ideal in the algebra of total-space functions, `r + 1` functions must give the same
   open as the lifted cover up to radicals (`Cover.Trivializations.Short`). Over an algebraically
   closed field of characteristic zero, for finite-dimensional `D ≤ M`, `ShortBundle Y M D r`
   and `Large Y M D n` imply `n ≤ 2 * r` (`short_dimension`). We need such a bundle on the
   cone of the series locus.

7. **A criterion for short bundles** (`BrillNoetherEliminate.lean`, `BrillNoetherPartners.lean`,
   `BrillNoetherConstraints.lean`). Over an algebraically closed field of characteristic zero,
   take finite-dimensional subspaces `M`, `B`, `D` of a field extension, with `dim D = e < dim M`.
   Assume `M / V` has dimension `r + 1` on the series locus. Take a cover and frames as in part 6,
   a map of `k`-algebras from a finite-type commutative parameter algebra `R` to the total-space
   functions, and `Conditions` with a finite coefficient index set. At each character of `R`
   suppose only finitely many members of the locus satisfy the conditions. If each point above the
   cover has an equivalent partner in the locus, given by a surjection onto `D` and fitting the
   parameter at that point, then `ShortBundle` holds (`bound_from_constraints`). This uses
   realization of nonvertex characters (`plucker_character`), `projective_elimination` and
   `Cover.Trivializations.short_of_separates`. Part 8 provides parameters and conditions; part 9
   supplies the cover, the frames and the family of partners.

8. **The pencil** (`BrillNoetherPencil.lean`). In the curve setting of parts 3 and 4,
   `pencil_exists` gives `Pencil M B H e r`. Its two maps induce an endomorphism of the quotient
   vector space of `M` by any member of the series locus not contained in `H`. A prescribed
   characteristic polynomial forces that member to contain a fixed nonzero section, and each such
   section belongs to only finitely many members. Under the field and dimension hypotheses of part
   7, including the multiplier dimension, `Pencil` and `HasFamily M B H D e r` together imply
   `ShortBundle` (`of_family`). The characteristic coefficients give the parameters and
   Cayley–Hamilton supplies the required membership condition.

9. **The family** (`BrillNoetherFamily.lean`). Over an algebraically closed field, take
   finite-dimensional subspaces `M`, `B`, `D` of a field extension with `dim D = e < dim M` and `H
   ≤ M`. Suppose `M / V` and `H / V` have dimensions `r + 1` and `r` throughout the series locus.
   Then `has_family` proves `HasFamily M B H D e r`. Normalizing multipliers off `H` gives affine
   coordinates with regular changes on a finite principal cover of the punctured cone. Each
   partner quotient has a kernel plane in the series locus, equivalent to the base point's plane
   and not contained in `H`. Its kernel has regular generators in each chart.

10. **Conclusion** (this file). For a smooth proper integral curve over an algebraically closed
    field of characteristic zero with a compatible function field algebra and a point condition
    `P`, parts 8 and 9 and `short_dimension` give `Upper hf P` (`upper`, private). The twist
    bounds and `high` give `e < dim M`; `shorten` and `space_mono` give `H ≤ M`. With
    `existence_of_upper` this proves the stated theorem `brillNoether_nonempty` in the namespace
    `WantedExt.AlgebraicGeometry.BrillNoetherExistence`.
-/

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles Module
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

private theorem upper {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
    [IsProperCurve f] [HasConstantGlobalSections f] [SmoothOfRelativeDimension 1 f]
    (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))
    (P : Condition hf) : Upper hf P := by
  intro e r _ _ _ m b c h M Y _ h₁ h₂ D hD he n hn
  have : Module.Finite k M := finite_space hf m
  have : Module.Finite k (space hf b) := finite_space hf b
  have : Module.Finite k D := Module.Finite.of_injective _ (Submodule.inclusion_injective hD)
  have ht := h.very_positive
  have hg := h.genus_pos
  have hd := high hf P hg m (by omega)
  have hm : e < finrank k M := by unfold M; omega
  have hH := space_mono hf (shorten hf m P)
  obtain ⟨L⟩ := pencil_exists hf P e r m b c h
  have hh := has_family he hm hH h₁ h₂
  exact short_dimension Y M D hD n r hn (of_family he hm h₁ L hh)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace WantedExt.AlgebraicGeometry.BrillNoetherExistence

open CategoryTheory _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.MathlibExt.AlgebraicGeometry.BrillNoether.Internal

universe u

/-- **Existence of linear series with nonnegative Brill–Noether number.** Kempf, Kleiman–Laksov:
let $k$ be an algebraically closed field of characteristic zero and $C$ an integral proper
$k$-scheme, smooth of relative dimension one, of genus $g = \dim_k H^1(C, \mathcal{O}_C)$. If
$d, r \in \mathbb{N}$ satisfy $\rho(g, r, d) = g - (r + 1)(g - d + r) \ge 0$, then $C$ carries a
linear series $g^r_d$: a line bundle of degree $d$ with an $(r + 1)$-dimensional subspace of its
global sections. -/
public theorem brillNoether_nonempty
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom]
    (d r : ℕ) (hρ : 0 ≤ brillNoetherNumber (genus C.hom) d r) :
    Nonempty (LinearSeries C.hom d r) :=
  existence_of_upper k C d r hρ fun h P ↦ upper h P

end WantedExt.AlgebraicGeometry.BrillNoetherExistence
