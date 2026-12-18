/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UniformSpace.Completion

/-!
# Hedonic price equilibria

Chiappori, McCann and Nesheim's competitive hedonic model: buyers of types `x ∈ X` and sellers of
types `y ∈ Y` trade contracts of qualities `z ∈ Z`, with quasi-linear utilities `u x z - P z` and
`P z - v y z` at a price `P`, and a hedonic equilibrium is an assignment of buyers and sellers to
each other and to contracts whose marginals are the type distributions and in which every assigned
agent chooses optimally.

## Main definitions

* `HedonicModel`: the types, utilities and type distributions, with the source's standing
  hypotheses.
* `IsHedonicEquilibrium`: a price and an assignment form a hedonic equilibrium.

## Implementation notes

* **Types.** The source takes buyer, seller and contract types in subsets `X₀`, `Y₀`, `Z₀` of
  complete separable metric spaces and adds an isolated point to each for non-participation. Here
  `X`, `Y` and `Z` are separable metric spaces with distinguished points `nullX`, `nullY`, `nullZ`
  whose singletons are open, and `X₀ = X \ {nullX}`; a separable metric space is a subset of its
  completion, which is complete and separable. The measures on `X₀` and `Y₀` are finite Borel
  measures on `X` and `Y` without mass at the null points.
* **Values.** Utilities, costs and prices take values in `EReal`. Its subtraction already satisfies
  the source's conventions `(-∞) - (-∞) = -∞` and `∞ - ∞ = -∞` (`EReal.bot_sub`,
  `EReal.sub_top`).
* **Completions.** The completion of `X × Z` is taken as the product of the completions of `X` and
  `Z`, its canonical form.
* **Hypothesis (6).** The source assumes its integrability hypothesis (6) when `u` or `-v` is
  unbounded. It is a field here without that condition. Read literally the condition holds unless
  `Z = {nullZ}`, since `u nullX z = -∞` for `z ≠ nullZ`, and when `Z = {nullZ}` (6) holds with zero
  functions; read as "`u` is not bounded above or `v` not bounded below", (6) holds whenever
  `u ≤ C` and `v ≥ -C`, with `q = r = C` and the extensions `min ū C` and `max v̄ (-C)`. Either
  way the class of models is the same. The extensions in (6) are some semicontinuous extensions of
  `u` and `v`, with values in `EReal`, chosen with `q` and `r`; the same field states the existence
  of such extensions.
* **Maximizers.** The source assumes that the set of maximizers of the surplus is compact and
  depends upper hemicontinuously on `(x, y)` only when `u` or `v` is discontinuous or `Z` is not
  compact. These are fields here without that condition, which gives the same models: when `u` and
  `v` are continuous and `Z` is compact, `u - v` is continuous, as `EReal` addition is continuous
  away from `(⊤, ⊥)` and `(⊥, ⊤)` and `u < ⊤`, `-v < ⊤`; the maximizers then form a closed, hence
  compact, set that depends upper hemicontinuously on `(x, y)` by Berge's maximum theorem (main's
  `MathlibExt.Topology.BergeMaximum.berge_maximum_upperHemicontinuous_argmax`, after an increasing
  homeomorphism of `EReal` onto an interval of `ℝ`).

## References

* P.-A. Chiappori, R. J. McCann and L. P. Nesheim, *Hedonic price equilibria, stable matching,
  and optimal transport: equivalence, topology, and uniqueness*, Economic Theory 42 (2010),
  317–354 (the version read: the published article as posted by McCann): §2.1, (1)–(10).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.GameTheory.HedonicEquilibrium

open MeasureTheory Set Topology UniformSpace

/-- **Competitive hedonic model.** Buyer, seller and contract types form separable metric spaces
$X$, $Y$ and $Z$ with Borel σ-algebras, each with an isolated point standing for non-participation
($\varnothing_X$, $\varnothing_Y$ and the null contract $\varnothing_Z$, fields `nullX`, `nullY`
and `nullZ`, whose singletons are open). Buyer $x$ has utility $u(x, z) < \infty$ from contract
$z$ and seller $y$ has cost $v(y, z) > -\infty$, both in $[-\infty, \infty]$ (`EReal`), with
* $u(\varnothing_X, \varnothing_Z) = 0$ and $u(\varnothing_X, z) = -\infty$ for
  $z \ne \varnothing_Z$; $v(\varnothing_Y, \varnothing_Z) = 0$ and $v(\varnothing_Y, z) = \infty$
  for $z \ne \varnothing_Z$;
* $u(x, \varnothing_Z) = 0 = v(y, \varnothing_Z)$ for all $x$ and $y$.

The type distributions are finite Borel measures $\mu_0$ on $X$ and $\nu_0$ on $Y$ without mass at
$\varnothing_X$ and $\varnothing_Y$, extended to
$\mu = c^{-1} \big(\mu_0 + (\nu_0(Y) + 1)\, \delta_{\varnothing_X}\big)$ and
$\nu = c^{-1} \big(\nu_0 + (\mu_0(X) + 1)\, \delta_{\varnothing_Y}\big)$, where
$c = \mu_0(X) + \nu_0(Y) + 1$, so that both are probability measures (fields `μ` and `ν`, with
their defining equations). The standing hypotheses are:
* for every pair $(x, y)$ the surplus $\sup_z \big(u(x, z) - v(y, z)\big)$ is attained, and the
  set of maximizers is compact and depends upper hemicontinuously on $(x, y)$;
* there are an upper semicontinuous extension $\bar u$ of $u$ and a lower semicontinuous
  extension $\bar v$ of $v$, with values in $[-\infty, \infty]$, to the products of the
  completions, $\overline X \times \overline Z$ and $\overline Y \times \overline Z$, and
  real-valued lower semicontinuous functions $q$ on $\overline X$ and $r$ on $\overline Y$,
  integrable on $X$ for $\mu$ and on $Y$ for $\nu$, with
  $\sup_{x \in \overline X} \big(\bar u(x, z) - q(x)\big) \le
  \inf_{y \in \overline Y} \big(\bar v(y, z) + r(y)\big)$ for every $z \in Z$.

Source's version: Chiappori, McCann and Nesheim take the types in subsets of complete separable
metric spaces, each augmented by an isolated point; state the compactness and upper
hemicontinuity of the maximizers only in case $u$ or $v$ is discontinuous or $Z$ is not compact;
and state the integrability hypothesis (the last one) only when $u$ or $-v$ is unbounded, without
saying which semicontinuous extensions it uses or whether their values must stay below $\infty$
(for $\bar u$) and above $-\infty$ (for $\bar v$). The encoding by separable metric spaces with
open singletons, the extensions chosen with $q$ and $r$ with their values left unrestricted, the
completion of a product as the product of the completions, and the unconditional forms of the
compactness and upper hemicontinuity of the maximizers and of the last hypothesis, which give the
same models, are chosen here.

Source: P.-A. Chiappori, R. J. McCann and L. P. Nesheim, *Hedonic price equilibria, stable
matching, and optimal transport: equivalence, topology, and uniqueness*, Economic Theory 42 (2010),
317–354 (the version read: the published article as posted by McCann,
<https://www.math.toronto.edu/mccann/papers/hedonicLP.pdf>): §2.1, (1)–(6). -/
structure HedonicModel (X Y Z : Type*) [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [TopologicalSpace.SeparableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [BorelSpace X] [BorelSpace Y] [BorelSpace Z] where
  /-- The dummy buyer, a partner for unmatched sellers. -/
  nullX : X
  /-- The dummy seller, a partner for unmatched buyers. -/
  nullY : Y
  /-- The null contract. -/
  nullZ : Z
  isOpen_singleton_nullX : IsOpen ({nullX} : Set X)
  isOpen_singleton_nullY : IsOpen ({nullY} : Set Y)
  isOpen_singleton_nullZ : IsOpen ({nullZ} : Set Z)
  /-- The utility `u x z` of contract `z` to buyer `x`. -/
  u : X → Z → EReal
  /-- The cost `v y z` of contract `z` to seller `y`. -/
  v : Y → Z → EReal
  u_lt_top : ∀ x z, u x z < ⊤
  bot_lt_v : ∀ y z, ⊥ < v y z
  u_nullX_nullZ : u nullX nullZ = 0
  u_nullX : ∀ z, z ≠ nullZ → u nullX z = ⊥
  v_nullY_nullZ : v nullY nullZ = 0
  v_nullY : ∀ z, z ≠ nullZ → v nullY z = ⊤
  u_nullZ : ∀ x, u x nullZ = 0
  v_nullZ : ∀ y, v y nullZ = 0
  /-- The distribution of buyer types. -/
  μ₀ : Measure X
  /-- The distribution of seller types. -/
  ν₀ : Measure Y
  isFiniteMeasure_μ₀ : IsFiniteMeasure μ₀
  isFiniteMeasure_ν₀ : IsFiniteMeasure ν₀
  μ₀_nullX : μ₀ {nullX} = 0
  ν₀_nullY : ν₀ {nullY} = 0
  /-- The extended and renormalized distribution of buyer types. -/
  μ : Measure X
  /-- The extended and renormalized distribution of seller types. -/
  ν : Measure Y
  μ_eq : μ = (μ₀ univ + ν₀ univ + 1)⁻¹ • (μ₀ + (ν₀ univ + 1) • Measure.dirac nullX)
  ν_eq : ν = (μ₀ univ + ν₀ univ + 1)⁻¹ • (ν₀ + (μ₀ univ + 1) • Measure.dirac nullY)
  surplus_attained : ∀ x y, ∃ z, ∀ z', u x z' - v y z' ≤ u x z - v y z
  isCompact_argmax : ∀ x y, IsCompact {z | ∀ z', u x z' - v y z' ≤ u x z - v y z}
  upperHemicontinuous_argmax :
    UpperHemicontinuous fun p : X × Y => {z | ∀ z', u p.1 z' - v p.2 z' ≤ u p.1 z - v p.2 z}
  exists_extensions_integrable_bounds :
    ∃ (ubar : Completion X × Completion Z → EReal) (vbar : Completion Y × Completion Z → EReal)
      (q : Completion X → ℝ) (r : Completion Y → ℝ),
      UpperSemicontinuous ubar ∧ (∀ (x : X) (z : Z), ubar ((x : Completion X), (z : Completion Z)) =
        u x z) ∧
      LowerSemicontinuous vbar ∧ (∀ (y : Y) (z : Z), vbar ((y : Completion Y), (z : Completion Z)) =
        v y z) ∧
      LowerSemicontinuous q ∧ LowerSemicontinuous r ∧
      Integrable (fun x : X => q x) μ ∧ Integrable (fun y : Y => r y) ν ∧
      ∀ z : Z, (⨆ x, ubar (x, (z : Completion Z)) - (q x : EReal)) ≤
        ⨅ y, vbar (y, (z : Completion Z)) + (r y : EReal)

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [TopologicalSpace.SeparableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [BorelSpace X] [BorelSpace Y] [BorelSpace Z]

/-- **Hedonic price equilibrium.** In a competitive hedonic model (`HedonicModel`), a price
$P : Z \to [-\infty, \infty]$ with $P(\varnothing_Z) = 0$ gives buyer $x$ the indirect utility
$U(x) = \sup_{z \in Z} \big(u(x, z) - P(z)\big)$ and seller $y$ the indirect utility
$V(y) = \sup_{z \in Z} \big(P(z) - v(y, z)\big)$, with $(-\infty) - (-\infty) = -\infty$ and
$\infty - \infty = -\infty$ (the subtraction of `EReal`). An assignment, a Borel measure $\alpha$
on $X \times Y \times Z$, and the price $P$ form a hedonic equilibrium if
* $P(\varnothing_Z) = 0$;
* the marginals of $\alpha$ on $X$ and $Y$ are $\mu$ and $\nu$ (`Measure.map`);
* for $\alpha$-almost every $(x, y, z)$ in the support of $\alpha$ (`Measure.support`),
  $U(x) = u(x, z) - P(z)$ and $V(y) = P(z) - v(y, z)$.

Source: P.-A. Chiappori, R. J. McCann and L. P. Nesheim, *Hedonic price equilibria, stable
matching, and optimal transport: equivalence, topology, and uniqueness*, Economic Theory 42 (2010),
317–354 (the version read: the published article as posted by McCann,
<https://www.math.toronto.edu/mccann/papers/hedonicLP.pdf>): §2.1, (7)–(10). -/
def IsHedonicEquilibrium (M : HedonicModel X Y Z) (α : Measure (X × Y × Z)) (P : Z → EReal) :
    Prop :=
  P M.nullZ = 0 ∧ α.map Prod.fst = M.μ ∧ α.map (fun p => p.2.1) = M.ν ∧
    ∀ᵐ p ∂α, p ∈ α.support →
      (⨆ z, M.u p.1 z - P z) = M.u p.1 p.2.2 - P p.2.2 ∧
        (⨆ z, P z - M.v p.2.1 z) = P p.2.2 - M.v p.2.1 p.2.2

end MathlibExt.GameTheory.HedonicEquilibrium
