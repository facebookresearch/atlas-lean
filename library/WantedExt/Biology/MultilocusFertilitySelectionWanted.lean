/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot
public import Domains.Biology.PopulationGenetics.Linkage
public import Domains.Biology.PopulationGenetics.Selection
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.LocalExtr

/-!
# Multilocus and fertility selection dynamics

Target statements showing that selection models beyond one-locus viability selection need not
climb a fitness landscape: the discrete-time and continuous-time two-locus, two-allele models
with recombination, one-locus diploid viability selection with any number of alleles, and
one-locus fertility selection with two alleles.

1. Moran: with recombination, mean fitness can decrease, and a stable equilibrium need not be a
   local maximum of mean fitness.
2. Akin: continuous-time selection is a Shahshahani gradient, while selection together with
   recombination has stable limit cycles.
3. Hastings: the discrete-time two-locus model has an attracting invariant closed curve that
   contains no equilibrium. Hastings (1981, Abstract) reports numerical examples of stable
   cycling; the source does not prove this statement.
4. Losert and Akin: every trajectory of one-locus diploid viability selection converges to an
   equilibrium.
5. Karlin and Feldman: the equilibria of the symmetric two-locus viability model.
6. Bodmer: multiplicative fertilities reduce to viability selection.
7. Pollak: under fertility selection, mean fertility can decrease.
8. Hadeler and Liberman: fertility selection can have a stable two-cycle and two stable
   polymorphisms.

Each statement defines its model in its docstring and gives its sources there.
-/

@[expose] public section

open Filter Topology
open Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot (freqSimplex)
open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq)
open MathlibExt.Biology.PopulationGenetics.Selection (marginalFitness diploidMeanFitness
  diploidSelect)

namespace WantedExt.Biology.MultilocusFertilitySelectionWanted

/-! ## Stability notions -/

/-- **Locally asymptotically stable fixed point relative to a set.** Let $E$ be a pseudometric
space with distance $d$, let $f \colon E \to E$, let $S \subseteq E$ and let $x \in E$; write
$f^n$ for the $n$-fold iterate of $f$, with $f^0$ the identity. The point $x$ is a locally
asymptotically stable fixed point of $f$ relative to $S$ when $f(x) = x$; for every
$\varepsilon > 0$ there is $\delta > 0$ such that every $y \in S$ with $d(y, x) < \delta$
satisfies $d(f^n(y), x) < \varepsilon$ for all $n \ge 0$; and there is $\delta > 0$ such that
$f^n(y) \to x$ as $n \to \infty$ for every $y \in S$ with $d(y, x) < \delta$. Neither $x \in S$
nor $f(S) \subseteq S$ is required.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
Mathematics 140, American Mathematical Society, Providence, RI, 2012, Section 10.2: attracting
periodic points (p. 283) and stable and asymptotically stable periodic orbits (p. 284), applied
to a fixed point, with metric balls as neighborhoods and with orbits started in $S$ (page numbers
of the author's preliminary version, preface dated April 2012). -/
def IsAsympStableFixedOn {E : Type*} [PseudoMetricSpace E] (f : E → E) (S : Set E) (x : E) :
    Prop :=
  f x = x ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, dist y x < δ → ∀ n : ℕ, dist (f^[n] y) x < ε) ∧
    ∃ δ > 0, ∀ y ∈ S, dist y x < δ → Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x)

/-- **Stable and attracting invariant set relative to a set.** Let $E$ be a pseudometric space
with distance $d$, let $f \colon E \to E$ and let $S, C \subseteq E$; write $f^n$ for the
$n$-fold iterate of $f$ and $d(y, C) = \inf_{c \in C} d(y, c)$, with $d(y, C) = 0$ when $C$ is
empty. The set $C$ is a stable and attracting invariant set of $f$ relative to $S$ when
$f(C) = C$; for every $\varepsilon > 0$ there is $\delta > 0$ such that every $y \in S$ with
$d(y, C) < \delta$ satisfies $d(f^n(y), C) < \varepsilon$ for all $n \ge 0$; and there is
$\delta > 0$ such that $d(f^n(y), C) \to 0$ as $n \to \infty$ for every $y \in S$ with
$d(y, C) < \delta$. Compactness of $C$ is not required.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
Mathematics 140, American Mathematical Society, Providence, RI, 2012, Section 11.6, p. 307
(attracting compact invariant sets of a map) and Section 10.2, p. 284 (stability of periodic
orbits), with the distance to $C$ in place of neighborhoods and with orbits started in $S$ (page
numbers of the author's preliminary version, preface dated April 2012). -/
def IsAttractingInvariantOn {E : Type*} [PseudoMetricSpace E] (f : E → E) (S C : Set E) :
    Prop :=
  f '' C = C ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, Metric.infDist y C < δ →
      ∀ n : ℕ, Metric.infDist (f^[n] y) C < ε) ∧
    ∃ δ > 0, ∀ y ∈ S, Metric.infDist y C < δ →
      Tendsto (fun n : ℕ => Metric.infDist (f^[n] y) C) atTop (𝓝 0)

/-- **Solution of an autonomous differential equation for nonnegative times.** Let $E$ be a real
normed space, let $V \colon E \to E$ and let $u \colon \mathbb{R} \to E$. The function $u$
solves $u' = V(u)$ for $t \ge 0$ when, at every $t \ge 0$, $u$ is differentiable with
derivative $u'(t) = V(u(t))$; the derivative is two-sided, also at $t = 0$.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
Mathematics 140, American Mathematical Society, Providence, RI, 2012, Section 1.2, (1.14), p. 6
(a solution of a differential equation on an interval), here on the interval $[0, \infty)$
(page number of the author's preliminary version, preface dated April 2012). -/
def SolvesOnNonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E)
    (u : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt u (V (u t)) t

/-- **Orbitally asymptotically stable set of a differential equation, relative to a set.** Let
$E$ be a real normed space, let $V \colon E \to E$ and let $S, C \subseteq E$; write
$d(y, C) = \inf_{c \in C} \lVert y - c \rVert$, with $d(y, C) = 0$ when $C$ is empty. A
solution on $[0, \infty)$ is a function $u \colon \mathbb{R} \to E$ that is differentiable at
every $t \ge 0$ with $u'(t) = V(u(t))$. The set $C$ is orbitally asymptotically stable for
$u' = V(u)$ relative to $S$ when for every $\varepsilon > 0$ there is $\delta > 0$ such that
every solution $u$ on $[0, \infty)$ with $u(0) \in S$ and $d(u(0), C) < \delta$ satisfies
$d(u(t), C) < \varepsilon$ for all $t \ge 0$; and there is $\delta > 0$ such that
$d(u(t), C) \to 0$ as $t \to \infty$ for every solution $u$ on $[0, \infty)$ with $u(0) \in S$
and $d(u(0), C) < \delta$. Uniqueness of solutions is not assumed: both conditions concern every
solution.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
Mathematics 140, American Mathematical Society, Providence, RI, 2012, Section 12.1, (12.1), p. 315
(stable and asymptotically stable orbits, measured by the distance to the orbit), with
solutions started in $S$ (page number of the author's preliminary version, preface dated April
2012). -/
def IsOrbitallyAsympStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (S C : Set E) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ u : ℝ → E, u 0 ∈ S → SolvesOnNonneg V u →
      Metric.infDist (u 0) C < δ → ∀ t, 0 ≤ t → Metric.infDist (u t) C < ε) ∧
    ∃ δ > 0, ∀ u : ℝ → E, u 0 ∈ S → SolvesOnNonneg V u → Metric.infDist (u 0) C < δ →
      Tendsto (fun t => Metric.infDist (u t) C) atTop (𝓝 0)

/-! ## The two-locus, two-allele model -/

/-- **Moran's two-locus counterexamples to an adaptive topography, as a statement to prove.**
Gametes of two diallelic loci are $AB$, $Ab$, $aB$ and $ab$. A gamete-frequency vector
$x = (x_{AB}, x_{Ab}, x_{aB}, x_{ab})$ lies in the simplex $\Delta$ when its entries are
nonnegative and sum to $1$, and in the interior of $\Delta$ when moreover every entry is
positive; distances in $\mathbb{R}^4$ are taken in the maximum norm. A real matrix $W$ gives the
fitness $W_{gh}$ of the genotype formed by gametes $g$ and $h$. Write
$w_g(x) = \sum_h \tfrac12 (W_{gh} + W_{hg})\, x_h$ for the marginal fitness of gamete $g$,
$\bar w(x) = \sum_{g, h} x_g x_h W_{gh}$ for the mean fitness and
$D(x) = x_{AB} x_{ab} - x_{Ab} x_{aB}$ for the linkage disequilibrium, and let $\eta_g = 1$ for
$g \in \{AB, ab\}$ and $\eta_g = -1$ for $g \in \{Ab, aB\}$. One generation of the
discrete-time two-locus viability model with recombination fraction $r$ is the map $T_{W,r}$
given by

$$T_{W,r}(x)_g = \frac{x_g\, w_g(x) - \eta_g\, r\, W_{AB,ab}\, D(x)}{\bar w(x)},$$

where $W_{AB,ab}$ is the fitness of the double heterozygote $AB/ab$; a quotient with
denominator $0$ is read as $0$.

1. (Mean fitness can decrease.) There are a symmetric matrix $W$ with positive entries and
   $W_{AB,ab} = W_{Ab,aB}$, a recombination fraction $0 < r \le 1/2$ and a point $x$ in the
   interior of $\Delta$ with $\bar w(T_{W,r}(x)) < \bar w(x)$.
2. (Equilibria in linkage disequilibrium are not local maxima.) For every real matrix $W$ with
   $W_{AB,ab} \ne 0$, every $r > 0$ and every point $x$ in the interior of $\Delta$ with
   $T_{W,r}(x) = x$ and $D(x) \ne 0$, the point $x$ is not a local maximum of $\bar w$ on
   $\Delta$, not even a nonstrict one. The map depends on $W$ only through
   $(W + W^{\mathsf T})/2$ and the entry $W_{AB,ab}$, so $W$ need not be symmetric.
3. (A stable equilibrium off the fitness peaks.) There are a matrix $W$ and a recombination
   fraction $r$ as in item 1 and a point $x$ in the interior of $\Delta$ with $D(x) \ne 0$ that
   is a locally asymptotically stable fixed point of $T_{W,r}$ relative to $\Delta$ and is not a
   local maximum of $\bar w$ on $\Delta$. Here local asymptotic stability means that
   $T_{W,r}(x) = x$; for every $\varepsilon > 0$ there is $\delta > 0$ such that every orbit of
   $T_{W,r}$ started in $\Delta$ within distance $\delta$ of $x$ stays within distance
   $\varepsilon$ of $x$; and every orbit started in $\Delta$ close enough to $x$ converges to
   $x$.

Source: for items 1 and 3, M. Pontz, J. Hofbauer and R. Bürger, *Evolutionary dynamics in the
two-locus two-allele model with weak selection*, J. Math. Biol. 76 (2018), 151–203, Section 1,
fourth paragraph: for multiplicative fitnesses, which satisfy the hypotheses on $W$ in items 1
and 3, mean fitness may decrease away from linkage equilibrium, and equilibria in linkage
disequilibrium may be asymptotically stable when the recombination rate is intermediate; the
paper credits this, among others, to P. A. P. Moran, *On the nonexistence of adaptive
topographies*, Ann. Human Genet. 27 (1964), 383–393 (not read; unverified). Item 2, and the
clause of item 3 that the stable equilibrium is not a local maximum of $\bar w$, are computed
from the fixed-point equations of the model and are not taken from these sources. -/
theorem_wanted moran_no_adaptive_topography :
    let gamete : Bool × Bool → Fin 4 := fun g =>
      if g.1 then (if g.2 then 0 else 1) else (if g.2 then 2 else 3)
    let eta : Fin 4 → ℝ := ![1, -1, -1, 1]
    let D : (Fin 4 → ℝ) → ℝ := fun x => linkageDiseq (x ∘ gamete)
    let T : (Fin 4 → Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ := fun W r x i =>
      (x i * marginalFitness x W i - eta i * r * W 0 3 * D x) / diploidMeanFitness x W
    (∃ W : Fin 4 → Fin 4 → ℝ, (∀ i j, 0 < W i j) ∧ (∀ i j, W i j = W j i) ∧ W 0 3 = W 1 2 ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∃ x ∈ freqSimplex 4, (∀ i, 0 < x i) ∧
        diploidMeanFitness (T W r x) W < diploidMeanFitness x W) ∧
    (∀ (W : Fin 4 → Fin 4 → ℝ) (r : ℝ), W 0 3 ≠ 0 → 0 < r → ∀ x ∈ freqSimplex 4,
      (∀ i, 0 < x i) → T W r x = x → D x ≠ 0 →
      ¬ IsLocalMaxOn (fun y => diploidMeanFitness y W) (freqSimplex 4) x) ∧
    ∃ W : Fin 4 → Fin 4 → ℝ, (∀ i j, 0 < W i j) ∧ (∀ i j, W i j = W j i) ∧ W 0 3 = W 1 2 ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∃ x ∈ freqSimplex 4, (∀ i, 0 < x i) ∧ D x ≠ 0 ∧
        IsAsympStableFixedOn (T W r) (freqSimplex 4) x ∧
        ¬ IsLocalMaxOn (fun y => diploidMeanFitness y W) (freqSimplex 4) x

/-- **Akin's theorem on selection–recombination cycling, as a statement to prove.** Gametes of
two diallelic loci are $AB$, $Ab$, $aB$ and $ab$. A gamete-frequency vector
$x = (x_{AB}, x_{Ab}, x_{aB}, x_{ab})$ lies in the simplex $\Delta$ when its entries are
nonnegative and sum to $1$, and in the interior of $\Delta$ when moreover every entry is
positive; distances in $\mathbb{R}^4$ are taken in the maximum norm. A real matrix $W$ gives the
Malthusian fitness $W_{gh}$ of the genotype formed by gametes $g$ and $h$. Write
$w_g(x) = \sum_h \tfrac12 (W_{gh} + W_{hg})\, x_h$ for the marginal fitness of gamete $g$,
$\bar w(x) = \sum_{g, h} x_g x_h W_{gh}$ for the mean fitness and
$D(x) = x_{AB} x_{ab} - x_{Ab} x_{aB}$ for the linkage disequilibrium, and let $\eta_g = 1$ for
$g \in \{AB, ab\}$ and $\eta_g = -1$ for $g \in \{Ab, aB\}$. The continuous-time two-locus
selection–recombination model with recombination rate $r$ is the vector field $X_{W,r}$ on
$\mathbb{R}^4$ given by
$X_{W,r}(x)_g = x_g \bigl(w_g(x) - \bar w(x)\bigr) - \eta_g\, r\, D(x)$.

1. (Selection is a Shahshahani gradient.) Without recombination, for every real matrix $W$ and
   every point $x$ in the interior of $\Delta$, the field $X = X_{W,0}$ satisfies
   $\sum_g X_g(x) = 0$, and for every $v \in \mathbb{R}^4$ with $\sum_g v_g = 0$ the function
   $s \mapsto \bar w(x + s v)$ has derivative $2 \sum_g X_g(x)\, v_g / x_g$ at $s = 0$. That
   is, $X(x)$ is the gradient of $\bar w / 2$ at $x$ for the Shahshahani inner product
   $\langle u, v \rangle_x = \sum_g u_g v_g / x_g$ on the vectors with entries summing to $0$.
   The field depends on $W$ only through $(W + W^{\mathsf T})/2$, so $W$ need not be symmetric.
2. (Stable cycling with recombination.) There are a symmetric matrix $W$ with positive entries
   and $W_{AB,ab} = W_{Ab,aB}$, a recombination rate $r > 0$, a period $P > 0$ and a
   non-constant function $\gamma \colon \mathbb{R} \to \mathbb{R}^4$ with
   $\gamma(t + P) = \gamma(t)$, with values in the interior of $\Delta$ and with
   $\gamma'(t) = X_{W,r}(\gamma(t))$ for every real $t$, whose orbit
   $C = \gamma(\mathbb{R})$ is orbitally asymptotically stable relative to $\Delta$: for every
   $\varepsilon > 0$ there is $\delta > 0$ such that every solution $u$ of $u' = X_{W,r}(u)$ on
   $[0, \infty)$ with $u(0) \in \Delta$ within distance $\delta$ of $C$ stays within distance
   $\varepsilon$ of $C$ for all $t \ge 0$, and the distance to $C$ of every such solution with
   $u(0) \in \Delta$ close enough to $C$ tends to $0$ as $t \to \infty$.

Source: for item 1, J. Hofbauer, *The selection mutation equation*, J. Math. Biol. 23 (1985),
41–53, Section 3, pp. 45–46: the remark on p. 45 that symmetric fitnesses give the selection
equation a potential, the Shahshahani inner product (3.2), the Shahshahani gradient (3.3) and
Theorem 3 on p. 46; Hofbauer credits S. Shahshahani, *A new mathematical framework for the study
of linkage and selection*, Mem. Amer. Math. Soc. 211 (1979) (not read; unverified), and
E. Akin, *The Geometry of Population Genetics*, Lecture Notes in Biomathematics 31, Springer,
Berlin, 1979 (not read; unverified). For item 2, M. Pontz, J. Hofbauer and R. Bürger,
*Evolutionary dynamics in the two-locus two-allele model with weak selection*, J. Math. Biol. 76
(2018), 151–203, Section 1, fifth paragraph, which states that stable limit cycles exist in the
continuous-time two-locus two-allele model and credits Akin (1979) and E. Akin, *Cycling in
simple genetic systems*, J. Math. Biol. 13 (1982), 305–324 (not read; unverified); and
Hofbauer (1985), Section 4, p. 51, which credits the computations showing stable limit cycles
with recombination to E. Akin, *Hopf bifurcation in the two locus genetic model*, Mem. Amer.
Math. Soc. 44 (1983), no. 284 (not read; unverified). -/
theorem_wanted akin_selection_recombination_cycling :
    let gamete : Bool × Bool → Fin 4 := fun g =>
      if g.1 then (if g.2 then 0 else 1) else (if g.2 then 2 else 3)
    let eta : Fin 4 → ℝ := ![1, -1, -1, 1]
    let X : (Fin 4 → Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ := fun W r x i =>
      x i * (marginalFitness x W i - diploidMeanFitness x W) -
        eta i * r * linkageDiseq (x ∘ gamete)
    (∀ W : Fin 4 → Fin 4 → ℝ, ∀ x ∈ freqSimplex 4, (∀ i, 0 < x i) →
      ∑ i, X W 0 x i = 0 ∧
      ∀ v : Fin 4 → ℝ, ∑ i, v i = 0 →
        HasDerivAt (fun s : ℝ => diploidMeanFitness (x + s • v) W)
          (2 * ∑ i, X W 0 x i * v i / x i) 0) ∧
    ∃ W : Fin 4 → Fin 4 → ℝ, (∀ i j, 0 < W i j) ∧ (∀ i j, W i j = W j i) ∧ W 0 3 = W 1 2 ∧
      ∃ r : ℝ, 0 < r ∧ ∃ (γ : ℝ → Fin 4 → ℝ) (P : ℝ), 0 < P ∧ Function.Periodic γ P ∧
        (∃ t, γ t ≠ γ 0) ∧ (∀ t, γ t ∈ freqSimplex 4 ∧ ∀ i, 0 < γ t i) ∧
        (∀ t, HasDerivAt γ (X W r (γ t)) t) ∧
        IsOrbitallyAsympStableOn (X W r) (freqSimplex 4) (Set.range γ)

/-- **Hastings's stable cycling in the discrete-time two-locus model, as a statement to
prove.** Gametes of two diallelic loci are $AB$, $Ab$, $aB$ and $ab$. A gamete-frequency vector
$x = (x_{AB}, x_{Ab}, x_{aB}, x_{ab})$ lies in the simplex $\Delta$ when its entries are
nonnegative and sum to $1$, and in the interior of $\Delta$ when moreover every entry is
positive; distances in $\mathbb{R}^4$ are taken in the maximum norm. A real matrix $W$ gives the
fitness $W_{gh}$ of the genotype formed by gametes $g$ and $h$. Write
$w_g(x) = \sum_h \tfrac12 (W_{gh} + W_{hg})\, x_h$ for the marginal fitness of gamete $g$,
$\bar w(x) = \sum_{g, h} x_g x_h W_{gh}$ for the mean fitness and
$D(x) = x_{AB} x_{ab} - x_{Ab} x_{aB}$ for the linkage disequilibrium, and let $\eta_g = 1$ for
$g \in \{AB, ab\}$ and $\eta_g = -1$ for $g \in \{Ab, aB\}$. One generation of the
discrete-time two-locus viability model with recombination fraction $r$ is the map $T_{W,r}$
given by

$$T_{W,r}(x)_g = \frac{x_g\, w_g(x) - \eta_g\, r\, W_{AB,ab}\, D(x)}{\bar w(x)},$$

where $W_{AB,ab}$ is the fitness of the double heterozygote $AB/ab$; a quotient with
denominator $0$ is read as $0$.

There are a symmetric matrix $W$ with positive entries and $W_{AB,ab} = W_{Ab,aB}$, a
recombination fraction $0 < r < 1/2$ and a continuous function
$\gamma \colon \mathbb{R} \to \mathbb{R}^4$ with $\gamma(t + 1) = \gamma(t)$ for every $t$ and
injective on $[0, 1)$, such that the closed curve $C = \gamma(\mathbb{R})$ lies in the interior
of $\Delta$, contains no fixed point of $T_{W,r}$, and is a stable and attracting invariant set
of $T_{W,r}$ relative to $\Delta$: $T_{W,r}(C) = C$; for every $\varepsilon > 0$ there is
$\delta > 0$ such that every orbit of $T_{W,r}$ started in $\Delta$ within distance $\delta$ of
$C$ stays within distance $\varepsilon$ of $C$; and the distance to $C$ of every orbit started
in $\Delta$ close enough to $C$ tends to $0$.

Hastings (1981) reports numerical examples of stable cycling in discrete-time two-locus,
two-allele models with constant fitnesses, found by a numerical search for stable Hopf
bifurcations; the source does not prove this statement.

Source: A. Hastings, *Stable cycling in discrete-time genetic models*, Proc. Natl. Acad. Sci.
USA 78 (1981), 7224–7225, Abstract. -/
theorem_wanted hastings_discrete_two_locus_stable_cycling :
    let gamete : Bool × Bool → Fin 4 := fun g =>
      if g.1 then (if g.2 then 0 else 1) else (if g.2 then 2 else 3)
    let eta : Fin 4 → ℝ := ![1, -1, -1, 1]
    let D : (Fin 4 → ℝ) → ℝ := fun x => linkageDiseq (x ∘ gamete)
    let T : (Fin 4 → Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ := fun W r x i =>
      (x i * marginalFitness x W i - eta i * r * W 0 3 * D x) / diploidMeanFitness x W
    ∃ W : Fin 4 → Fin 4 → ℝ, (∀ i j, 0 < W i j) ∧ (∀ i j, W i j = W j i) ∧ W 0 3 = W 1 2 ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ ∃ γ : ℝ → Fin 4 → ℝ, Continuous γ ∧
        Function.Periodic γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
        (∀ t, γ t ∈ freqSimplex 4 ∧ ∀ i, 0 < γ t i) ∧ (∀ t, T W r (γ t) ≠ γ t) ∧
        IsAttractingInvariantOn (T W r) (freqSimplex 4) (Set.range γ)

/-! ## One-locus diploid viability selection -/

/-- **The Losert–Akin convergence theorem for diploid viability selection, as a statement to
prove.** Let $n$ be a natural number and let $W$ be a real $n \times n$ matrix with nonnegative
entries, the fitnesses of the genotypes formed by alleles $1, \dots, n$ at one locus. Allele
frequencies $x$ lie in the simplex $\Delta_n$ of vectors in $\mathbb{R}^n$ with nonnegative
entries summing to $1$. Write $w_i(x) = \sum_j \tfrac12 (W_{ij} + W_{ji})\, x_j$ for the
marginal fitness of allele $i$ and $\bar w(x) = \sum_{i, j} x_i x_j W_{ij}$ for the mean
fitness, and let $T(x)_i = x_i\, w_i(x) / \bar w(x)$ be one generation of diploid viability
selection under random mating, a quotient with denominator $0$ being read as $0$. For every
$x_0 \in \Delta_n$ with $\bar w(x_0) > 0$ there is a fixed point $x \in \Delta_n$ of $T$ such
that the iterates $T^t(x_0)$ converge to $x$ as $t \to \infty$. The model depends on $W$ only
through $(W + W^{\mathsf T})/2$, so $W$ need not be symmetric; for $n = 0$ the simplex is empty
and the statement holds vacuously.

Source: J. Hofbauer, *The selection mutation equation*, J. Math. Biol. 23 (1985), 41–53, p. 41,
first paragraph, which states that in the classical selection model, in discrete and in
continuous time, the state of the population tends to an equilibrium, citing V. Losert and
E. Akin, *Dynamics of games and genes: discrete versus continuous time*, J. Math. Biol. 17
(1983), 241–251 (not read; unverified). -/
theorem_wanted losert_akin_diploid_selection_convergence {n : ℕ} (W : Fin n → Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) :
    ∀ x₀ ∈ freqSimplex n, 0 < diploidMeanFitness x₀ W →
      ∃ x ∈ freqSimplex n, diploidSelect x W = x ∧
        Tendsto (fun t : ℕ => (fun y => diploidSelect y W)^[t] x₀) atTop (𝓝 x)

/-! ## The symmetric two-locus viability model -/

/-- **Karlin and Feldman's equilibria of the symmetric two-locus viability model, as a statement
to prove.** Gametes of two diallelic loci are $AB$, $Ab$, $aB$ and $ab$. A gamete-frequency
vector $x = (x_{AB}, x_{Ab}, x_{aB}, x_{ab})$ lies in the simplex $\Delta$ when its entries are
nonnegative and sum to $1$, and in the interior of $\Delta$ when moreover every entry is
positive; it is symmetric when $x_{AB} = x_{ab}$ and $x_{Ab} = x_{aB}$. For a real matrix $W$
of genotype fitnesses $W_{gh}$ write $w_g(x) = \sum_h \tfrac12 (W_{gh} + W_{hg})\, x_h$,
$\bar w(x) = \sum_{g, h} x_g x_h W_{gh}$ and $D(x) = x_{AB} x_{ab} - x_{Ab} x_{aB}$, let
$\eta_g = 1$ for $g \in \{AB, ab\}$ and $\eta_g = -1$ for $g \in \{Ab, aB\}$, and let

$$T_{W,r}(x)_g = \frac{x_g\, w_g(x) - \eta_g\, r\, W_{AB,ab}\, D(x)}{\bar w(x)}$$

be one generation of the discrete-time two-locus viability model with recombination fraction
$r$, a quotient with denominator $0$ being read as $0$. For real $\alpha, \beta, \gamma, \delta$
the symmetric viability matrix $V = V(\alpha, \beta, \gamma, \delta)$ gives viability
$1 - \delta$ to $AB/AB$ and $ab/ab$; $1 - \alpha$ to $Ab/Ab$ and $aB/aB$; $1 - \beta$ to
$AB/Ab$ and $aB/ab$ (the genotypes $AABb$ and $aaBb$); $1 - \gamma$ to $AB/aB$ and $Ab/ab$ (the
genotypes $AaBB$ and $Aabb$); and $1$ to the double heterozygotes $AB/ab$ and $Ab/aB$, each in
both orders of its two gametes. Let $T = T_{V,r}$; since $V_{AB,ab} = 1$, its recombination
term is $\eta_g\, r\, D(x)$.

1. (Symmetric equilibria and their cubic.) Let $\alpha, \beta, \gamma, \delta < 1$, so that
   every viability is positive, and let $r$ be real. Put $a = (\alpha - \delta)/4$ and
   $b = 2\beta + 2\gamma - \alpha - \delta$. For every symmetric point $x$ in the interior of
   $\Delta$, with $z = x_{AB} - 1/4$, one has $D(x) = z$, and $T(x) = x$ if and only if

    $$2 \Bigl(\frac{1}{16} - z^2\Bigr) (a + b z) = r z.$$

   If moreover $\alpha = \delta$, then $T(x) = x$ if and only if $x_{AB} = 1/4$ or
   $4 (\beta + \gamma - \delta)(1/16 - z^2) = r$.
2. (At most three symmetric equilibria.) For all real $\alpha, \beta, \gamma, \delta$ and every
   $r > 0$, at most three symmetric points in the interior of $\Delta$ are fixed points of $T$.
3. (At most seven interior equilibria.) Let $\alpha, \beta, \gamma, \delta < 1$ and
   $0 < r \le 1/2$. If $T$ has only finitely many fixed points in the interior of $\Delta$, it
   has at most seven there.
4. (Seven is attained.) There are $\alpha, \beta, \gamma, \delta < 1$ and $0 < r \le 1/2$ for
   which $T$ has exactly seven fixed points in the interior of $\Delta$.

Source: S. Karlin and M. W. Feldman, *Linkage and selection: new equilibrium properties of the
two-locus symmetric viability model*, Proc. Natl. Acad. Sci. USA 62 (1969), 70–74, Abstract:
the symmetric equilibria are generally given by the solutions of a cubic equation (items 1 and
2), and seven is the precise maximum number of interior equilibria (items 3 and 4). The
explicit cubic of item 1 and the bound of item 2 are computed from the model and are not taken
from the source. The parametrization of the symmetric viability model by
$\alpha, \beta, \gamma, \delta$ follows S. Karlin and M. W. Feldman, *Linkage and selection:
two locus symmetric viability model*, Theoret. Population Biol. 1 (1970), 39–71 (not read;
unverified). -/
theorem_wanted karlin_feldman_symmetric_viability_equilibria :
    let gamete : Bool × Bool → Fin 4 := fun g =>
      if g.1 then (if g.2 then 0 else 1) else (if g.2 then 2 else 3)
    let eta : Fin 4 → ℝ := ![1, -1, -1, 1]
    let D : (Fin 4 → ℝ) → ℝ := fun x => linkageDiseq (x ∘ gamete)
    let T : (Fin 4 → Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ := fun W r x i =>
      (x i * marginalFitness x W i - eta i * r * W 0 3 * D x) / diploidMeanFitness x W
    let V : ℝ → ℝ → ℝ → ℝ → Fin 4 → Fin 4 → ℝ := fun α β γ δ =>
      ![![1 - δ, 1 - β, 1 - γ, 1],
        ![1 - β, 1 - α, 1, 1 - γ],
        ![1 - γ, 1, 1 - α, 1 - β],
        ![1, 1 - γ, 1 - β, 1 - δ]]
    (∀ α β γ δ r : ℝ, α < 1 → β < 1 → γ < 1 → δ < 1 →
      ∀ x ∈ freqSimplex 4, (∀ i, 0 < x i) → x 0 = x 3 → x 1 = x 2 →
        D x = x 0 - 1 / 4 ∧
        (T (V α β γ δ) r x = x ↔
          2 * (1 / 16 - (x 0 - 1 / 4) ^ 2) *
              ((α - δ) / 4 + (2 * β + 2 * γ - α - δ) * (x 0 - 1 / 4)) =
            r * (x 0 - 1 / 4)) ∧
        (α = δ → (T (V α β γ δ) r x = x ↔
          x 0 = 1 / 4 ∨ 4 * (β + γ - δ) * (1 / 16 - (x 0 - 1 / 4) ^ 2) = r))) ∧
    (∀ α β γ δ r : ℝ, 0 < r →
      {x | x ∈ freqSimplex 4 ∧ (∀ i, 0 < x i) ∧ x 0 = x 3 ∧ x 1 = x 2 ∧
        T (V α β γ δ) r x = x}.encard ≤ 3) ∧
    (∀ α β γ δ r : ℝ, α < 1 → β < 1 → γ < 1 → δ < 1 → 0 < r → r ≤ 1 / 2 →
      {x | x ∈ freqSimplex 4 ∧ (∀ i, 0 < x i) ∧ T (V α β γ δ) r x = x}.Finite →
      {x | x ∈ freqSimplex 4 ∧ (∀ i, 0 < x i) ∧ T (V α β γ δ) r x = x}.encard ≤ 7) ∧
    ∃ α β γ δ r : ℝ, α < 1 ∧ β < 1 ∧ γ < 1 ∧ δ < 1 ∧ 0 < r ∧ r ≤ 1 / 2 ∧
      {x | x ∈ freqSimplex 4 ∧ (∀ i, 0 < x i) ∧ T (V α β γ δ) r x = x}.encard = 7

/-! ## Fertility selection at one diallelic locus -/

/-- **Bodmer's reduction of multiplicative fertility selection to viability selection, as a
statement to prove.** One diallelic locus has genotypes $AA$, $Aa$ and $aa$, with frequencies
$x = (x_{AA}, x_{Aa}, x_{aa})$ in the simplex $\Delta_3$ of vectors with nonnegative entries
summing to $1$. Adults mate at random, a mating of genotypes $i$ and $j$ has fertility $F_{ij}$,
and offspring follow Mendelian segregation: a parent of genotype $AA$, $Aa$ or $aa$ transmits
$A$ with probability $\pi_{AA} = 1$, $\pi_{Aa} = 1/2$ or $\pi_{aa} = 0$, so that a mating of
$i$ and $j$ produces $AA$ with probability $\pi_i \pi_j$, $Aa$ with probability
$\pi_i (1 - \pi_j) + (1 - \pi_i) \pi_j$ and $aa$ with probability $(1 - \pi_i)(1 - \pi_j)$.
Writing $P_{ij}(k)$ for these probabilities and $\bar F(x) = \sum_{i, j} x_i x_j F_{ij}$ for the
mean fertility, one generation maps $x$ to $S_F(x)$ with
$S_F(x)_k = \sum_{i, j} x_i x_j F_{ij} P_{ij}(k) / \bar F(x)$, a quotient with denominator $0$
being read as $0$. Let $H(p) = (p^2, 2p(1 - p), (1 - p)^2)$ be the Hardy–Weinberg genotype
frequencies for allele frequency $p$ of $A$.

Let $u = (u_{AA}, u_{Aa}, u_{aa})$ have positive entries, and let the fertilities be
multiplicative, $F_{ij} = u_i u_j$.

1. For every $x \in \Delta_3$, $S_F(x) = H(p')$ with
   $p' = (x_{AA} u_{AA} + x_{Aa} u_{Aa} / 2) / (x_{AA} u_{AA} + x_{Aa} u_{Aa} + x_{aa} u_{aa})$.
2. For every $p \in [0, 1]$, $S_F(H(p)) = H(p')$ with
   $p' = p\,(p u_{AA} + (1 - p) u_{Aa}) / (p^2 u_{AA} + 2p(1 - p) u_{Aa} + (1 - p)^2 u_{aa})$,
   the allele-frequency recursion of one-locus viability selection with genotype viabilities
   $u$.
3. For every $x \in \Delta_3$, the mean fertility $\bar F(S_F^t(x))$ is nondecreasing in $t$
   for $t \ge 1$, where $S_F^t$ is the $t$-fold iterate of $S_F$.

Source: K. E. Holsinger, M. W. Feldman and L. Altenberg, *Selection for increased mutation rates
with fertility differences between matings*, Genetics 112 (1986), 909–922, p. 913: a
multiplicative fertility model at one locus with two alleles is dynamically equivalent to a
viability selection model whose viabilities may differ between the sexes; the paper credits this
to W. F. Bodmer, *Differential fertility in population genetics models*, Genetics 51 (1965),
411–424 (not read; unverified). Items 1 and 2 write out this equivalence when the factors $u$
are the same in both sexes; item 3 is not taken from these sources. -/
theorem_wanted bodmer_multiplicative_fertility_reduction (u : Fin 3 → ℝ) (hu : ∀ i, 0 < u i) :
    let pA : Fin 3 → ℝ := ![1, 1 / 2, 0]
    let P : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j =>
      ![pA i * pA j, pA i * (1 - pA j) + (1 - pA i) * pA j, (1 - pA i) * (1 - pA j)]
    let S : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ := fun F x k =>
      (∑ i, ∑ j, x i * x j * F i j * P i j k) / diploidMeanFitness x F
    let H : ℝ → Fin 3 → ℝ := fun p => ![p ^ 2, 2 * p * (1 - p), (1 - p) ^ 2]
    let F : Fin 3 → Fin 3 → ℝ := fun i j => u i * u j
    (∀ x ∈ freqSimplex 3, S F x = H ((x 0 * u 0 + x 1 * u 1 / 2) / ∑ i, x i * u i)) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      S F (H p) = H (p * (p * u 0 + (1 - p) * u 1) /
        (p ^ 2 * u 0 + 2 * p * (1 - p) * u 1 + (1 - p) ^ 2 * u 2))) ∧
    ∀ x ∈ freqSimplex 3, Monotone (fun t : ℕ => diploidMeanFitness ((S F)^[t + 1] x) F)

/-- **Pollak's decrease of mean fertility under fertility selection, as a statement to prove.**
One diallelic locus has genotypes $AA$, $Aa$ and $aa$, with frequencies
$x = (x_{AA}, x_{Aa}, x_{aa})$ in the simplex $\Delta_3$ of vectors with nonnegative entries
summing to $1$; $x$ is in the interior of $\Delta_3$ when every entry is positive. Adults mate at
random, a mating of genotypes $i$ and $j$ has fertility $F_{ij}$, and offspring follow Mendelian
segregation: a parent of genotype $AA$, $Aa$ or $aa$ transmits $A$ with probability
$\pi_{AA} = 1$, $\pi_{Aa} = 1/2$ or $\pi_{aa} = 0$, so that a mating of $i$ and $j$ produces
$AA$ with probability $\pi_i \pi_j$, $Aa$ with probability
$\pi_i (1 - \pi_j) + (1 - \pi_i) \pi_j$ and $aa$ with probability $(1 - \pi_i)(1 - \pi_j)$.
Writing $P_{ij}(k)$ for these probabilities and $\bar F(x) = \sum_{i, j} x_i x_j F_{ij}$ for the
mean fertility, one generation maps $x$ to $S_F(x)$ with
$S_F(x)_k = \sum_{i, j} x_i x_j F_{ij} P_{ij}(k) / \bar F(x)$, a quotient with denominator $0$
being read as $0$.

There are fertilities $F_{ij} = F_{ji} > 0$ and a point $x$ in the interior of $\Delta_3$ with
$\bar F(S_F(x)) < \bar F(x)$: mean fertility can fall in a single generation.

Source: E. Pollak, *With selection for fecundity the mean fitness does not necessarily
increase*, Genetics 90 (1978), 383–389, Abstract: for one locus with two alleles, adults that
mate at random and a fecundity that depends on which pair of genotypes mates, the source
presents an example in which the mean fecundity falls between consecutive generations. The
clauses that every $F_{ij}$ is positive, that $F_{ij} = F_{ji}$ and that $x$ is in the interior
of $\Delta_3$ are added here and are not taken from the source. They lose no generality: $S_F$
and $\bar F$ depend on $F$ only through $(F + F^{\mathsf T})/2$, and a strict decrease at a point
with $\bar F(x) > 0$ persists under small changes of $F$ and $x$, so any example with
nonnegative fertilities, where a decrease forces $\bar F(x) > 0$, gives one of the form stated. -/
theorem_wanted pollak_mean_fertility_can_decrease :
    let pA : Fin 3 → ℝ := ![1, 1 / 2, 0]
    let P : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j =>
      ![pA i * pA j, pA i * (1 - pA j) + (1 - pA i) * pA j, (1 - pA i) * (1 - pA j)]
    let S : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ := fun F x k =>
      (∑ i, ∑ j, x i * x j * F i j * P i j k) / diploidMeanFitness x F
    ∃ F : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 < F i j) ∧ (∀ i j, F i j = F j i) ∧
      ∃ x ∈ freqSimplex 3, (∀ i, 0 < x i) ∧
        diploidMeanFitness (S F x) F < diploidMeanFitness x F

/-- **Hadeler and Liberman's cycling and multiple stable polymorphisms under fertility
selection, as a statement to prove.** One diallelic locus has genotypes $AA$, $Aa$ and $aa$,
with frequencies $x = (x_{AA}, x_{Aa}, x_{aa})$ in the simplex $\Delta_3$ of vectors with
nonnegative entries summing to $1$; $x$ is in the interior of $\Delta_3$ when every entry is
positive, and distances in $\mathbb{R}^3$ are taken in the maximum norm. Adults mate at random,
a mating of genotypes $i$ and $j$ has fertility $F_{ij}$, and offspring follow Mendelian
segregation: a parent of genotype $AA$, $Aa$ or $aa$ transmits $A$ with probability
$\pi_{AA} = 1$, $\pi_{Aa} = 1/2$ or $\pi_{aa} = 0$, so that a mating of $i$ and $j$ produces
$AA$ with probability $\pi_i \pi_j$, $Aa$ with probability
$\pi_i (1 - \pi_j) + (1 - \pi_i) \pi_j$ and $aa$ with probability $(1 - \pi_i)(1 - \pi_j)$.
Writing $P_{ij}(k)$ for these probabilities and $\bar F(x) = \sum_{i, j} x_i x_j F_{ij}$ for the
mean fertility, one generation maps $x$ to $S_F(x)$ with
$S_F(x)_k = \sum_{i, j} x_i x_j F_{ij} P_{ij}(k) / \bar F(x)$, a quotient with denominator $0$
being read as $0$. A point $y$ is a locally asymptotically stable fixed point of a map $f$
relative to $\Delta_3$ when $f(y) = y$; for every $\varepsilon > 0$ there is $\delta > 0$ such
that every orbit of $f$ started in $\Delta_3$ within distance $\delta$ of $y$ stays within
distance $\varepsilon$ of $y$; and every orbit started in $\Delta_3$ close enough to $y$
converges to $y$.

1. (A stable two-cycle.) There are fertilities $F_{ij} = F_{ji} > 0$ and a point $x$ in the
   interior of $\Delta_3$ such that $S_F(x)$ is in the interior of $\Delta_3$,
   $S_F(x) \ne x$, and $x$ is a locally asymptotically stable fixed point of $S_F \circ S_F$
   relative to $\Delta_3$: an attracting orbit of period two in the interior.
2. (Two stable polymorphisms.) There are fertilities $F_{ij} = F_{ji} > 0$ and two distinct
   points in the interior of $\Delta_3$, each a locally asymptotically stable fixed point of
   $S_F$ relative to $\Delta_3$.

Source: for item 1, J. Van Cleve and M. W. Feldman, *Stable long-period cycling and complex
dynamics in a single-locus fertility model with genomic imprinting*, J. Math. Biol. 57 (2008),
243–264, Abstract, which states that earlier studies showed that fertility selection alone can
produce stable two-cycles; and E. Pollak, *With selection for fecundity the mean fitness does
not necessarily increase*, Genetics 90 (1978), 383–389, Abstract, which gives an example with no
stable equilibrium in which the mean fecundity oscillates. The Van Cleve–Feldman abstract calls
those two-cycles stable but does not say that they are asymptotically stable or that their points
lie in the interior of $\Delta_3$; the Pollak abstract describes an oscillation of the mean
fecundity and does not say that the orbit has period two, that it is attracting or that it lies
in the interior of $\Delta_3$. The credits do not cover those clauses. For item 2, M. E. Scott,
D. M. Scott and E. Pollak, *Conditions under which the mean fertility is maximized when a
population is at a stable equilibrium*, Genetics 118 (1988), 713–720, Abstract, which finds for
one-locus, two-allele fertility selection stable equilibria at which the mean fertility is
maximal on a ridge, alongside another stable equilibrium that is not even a local maximum of the
mean fertility. The abstract does not say that these stable equilibria lie in the interior of
$\Delta_3$ or that they are asymptotically stable; the credit does not cover those clauses. None
of the three abstracts says that every $F_{ij}$ is positive, and no credit covers that clause in
either item; the symmetry clause $F_{ij} = F_{ji}$ loses no generality, since $S_F$ depends on
$F$ only through $(F + F^{\mathsf T})/2$. See also K. P. Hadeler and U. Liberman, *Selection
models with fertility differences*, J. Math. Biol. 2 (1975), 19–32 (not read; unverified). -/
theorem_wanted hadeler_liberman_fertility_selection_dynamics :
    let pA : Fin 3 → ℝ := ![1, 1 / 2, 0]
    let P : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j =>
      ![pA i * pA j, pA i * (1 - pA j) + (1 - pA i) * pA j, (1 - pA i) * (1 - pA j)]
    let S : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ := fun F x k =>
      (∑ i, ∑ j, x i * x j * F i j * P i j k) / diploidMeanFitness x F
    (∃ F : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 < F i j) ∧ (∀ i j, F i j = F j i) ∧
      ∃ x ∈ freqSimplex 3, (∀ i, 0 < x i) ∧ S F x ∈ freqSimplex 3 ∧ (∀ i, 0 < S F x i) ∧
        S F x ≠ x ∧ IsAsympStableFixedOn (S F ∘ S F) (freqSimplex 3) x) ∧
    ∃ F : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 < F i j) ∧ (∀ i j, F i j = F j i) ∧
      ∃ x ∈ freqSimplex 3, (∀ i, 0 < x i) ∧ ∃ y ∈ freqSimplex 3, (∀ i, 0 < y i) ∧ x ≠ y ∧
        IsAsympStableFixedOn (S F) (freqSimplex 3) x ∧
        IsAsympStableFixedOn (S F) (freqSimplex 3) y

end WantedExt.Biology.MultilocusFertilitySelectionWanted
