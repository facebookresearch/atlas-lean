/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Perfect competition with adverse selection

Azevedo and Gottlieb's competitive equilibria of a market with adverse selection. Consumers of
types `θ ∈ Θ`, distributed according to a finite measure `μ`, each buy one contract `x ∈ X` at a
price `p`, with utility `U x p θ`, and serving them costs a firm `c x θ`. A weak equilibrium is a
measurable price vector and an allocation, a finite measure on types and contracts with type
marginal `μ`, at which prices equal expected costs contract by contract and consumers choose
optimally, both almost everywhere. A perturbation of the economy keeps finitely many contracts and
adds a small mass of behavioral types, each of whom buys one given contract; an equilibrium is a
limit of weak equilibria of perturbations that approximate the economy.

## Main definitions

* `equilibriumSet`: the set of equilibria of an economy, for any topological spaces of types and
  of contracts whose open sets are measurable, the space of contracts second countable, any
  finite measure of types and any utility and cost functions.
* `equilibrium`: the same set, for an economy that meets the source's assumptions, with a nonzero
  finite measure of types: compact separable metric spaces with their Borel σ-algebras, a
  continuous utility strictly decreasing in price, a continuous nonnegative cost and bounded
  marginal rates of substitution.

## Conventions

* Behavioral types are the right summand of `Θ ⊕ X`, one for each contract.
* A perturbation's prices are measurable functions on all of `X` and its allocations finite
  measures on `(Θ ⊕ X) × X`; the economy's allocation is pushed forward along `Sum.inl` on types.
* Expected cost given the contract is Mathlib's `condExp` for the σ-algebra of the contract
  coordinate, which is zero when the cost is not integrable.
* Utilities and their suprema are compared in `EReal`.

## References

* [E. M. Azevedo and D. Gottlieb, *Perfect competition in markets with adverse selection*
  (Sections 2.1, 2.3, 3.1 and 3.3, Definitions 1–5 and footnote 18)][azevedo2016perfect]
-/

@[expose] public section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

-- The moved declarations keep the namespace in which they were stated, so the full name of
-- `equilibrium` matches the page.
namespace WantedExt.Economics.PerfectCompetitionWithAdverseSelection

-- A disjoint sum of spaces whose open sets are measurable has the same property.
instance sumOpensMeasurableSpace (Θ X : Type*)
    [TopologicalSpace Θ] [TopologicalSpace X] [MeasurableSpace Θ] [MeasurableSpace X]
    [OpensMeasurableSpace Θ] [OpensMeasurableSpace X] :
    OpensMeasurableSpace (Θ ⊕ X) where
  borel_le := by
    apply MeasurableSpace.generateFrom_le
    intro s hs
    exact measurableSet_sum_iff.mpr
      ⟨(hs.preimage continuous_inl).measurableSet, (hs.preimage continuous_inr).measurableSet⟩

/-- **Utilities of ordinary and behavioral types.** The types are the points of $\Theta \oplus X$:
an ordinary type $\theta \in \Theta$, or the behavioral type of a contract $y \in X$. Let
$U(x, p, \theta)$ be a given real function, the utility of an ordinary type $\theta$ from contract
$x \in X$ at price $p \in \mathbb{R}$. The utility of contract $x$ at price $p$ is
$U(x, p, \theta)$, as an extended real, for an ordinary type $\theta$; for the behavioral type of
$y$ it is $+\infty$ if $x = y$ and $0$ otherwise.

Writing the ordinary and behavioral types as the disjoint sum $\Theta \oplus X$, with utilities in
the extended reals, is the encoding used here.

Source: introduced here, for the behavioral types of [E. M. Azevedo and D. Gottlieb, *Perfect
competition in markets with adverse selection* (Sections 3.1 and 3.3, Definitions 1–5 and
footnote 18, pp. 11–14)][azevedo2016perfect], which are defined there for economies whose types and
contracts form compact separable metric spaces with their Borel σ-algebras (Section 2.3,
Assumption 1, p. 10). -/
noncomputable def extendedUtility (Θ X : Type*) (U : X → ℝ → Θ → ℝ)
    (x : X) (p : ℝ) (t : Θ ⊕ X) : EReal := by
  classical
  exact Sum.elim (fun θ => (U x p θ : EReal))
    (fun y => if x = y then ⊤ else 0) t

/-- **Costs of ordinary and behavioral types.** The types are the points of $\Theta \oplus X$: an
ordinary type $\theta \in \Theta$, or the behavioral type of a contract $y \in X$. Let
$c(x, \theta)$ be a given real cost of serving an ordinary type $\theta$ with contract $x \in X$.
The cost of serving a type with contract $x$ is $c(x, \theta)$ for an ordinary type $\theta$ and
$0$ for every behavioral type.

A behavioral type costs $0$ at a contract other than its own by a convention of the encoding
here, which does not affect which contract it buys.

Source: introduced here, for the behavioral types of [E. M. Azevedo and D. Gottlieb, *Perfect
competition in markets with adverse selection* (Sections 3.1 and 3.3, Definitions 1–5 and
footnote 18, pp. 11–14)][azevedo2016perfect], which are defined there for economies whose types and
contracts form compact separable metric spaces with their Borel σ-algebras (Section 2.3,
Assumption 1, p. 10). -/
def extendedCost (Θ X : Type*) (c : X → Θ → ℝ)
    (x : X) (t : Θ ⊕ X) : ℝ :=
  Sum.elim (c x) (fun _ => 0) t

/-- **Weak equilibrium.** Let $\Theta$ and $X$ be measurable spaces of types and of contracts, let
$\nu$ be a finite measure on $\Theta$, let $U(x, r, \theta)$ be an extended-real utility of
contract $x \in X$ at price $r \in \mathbb{R}$ for type $\theta$, let $c(x, \theta)$ be a real
cost, and let $A \subseteq X$ be a set of available contracts. A weak equilibrium is a pair
$(p, \alpha)$ of a measurable price vector $p : X \to \mathbb{R}$ and a finite measure $\alpha$ on
$\Theta \times X$ whose marginal on $\Theta$ is $\nu$ such that $\alpha$-almost every
$(\theta, x)$ has $x \in A$, has $p(x)$ equal to the value at $(\theta, x)$ of the conditional
expectation under $\alpha$ of $(\theta', x') \mapsto c(x', \theta')$ given the contract
coordinate, and has $U(x, p(x), \theta) = \sup_{x' \in A} U(x', p(x'), \theta)$.

The conditional expectation is taken to be $0$ when that function is not $\alpha$-integrable,
utilities are compared in the extended reals, and an empty supremum is $-\infty$; these are
conventions of the encoding here.

Source: introduced here, for the weak equilibria of [E. M. Azevedo and D. Gottlieb, *Perfect
competition in markets with adverse selection* (Sections 3.1 and 3.3, Definitions 1–5 and
footnote 18, pp. 11–14)][azevedo2016perfect], which are defined there for economies whose types and
contracts form compact separable metric spaces with their Borel σ-algebras (Section 2.3,
Assumption 1, p. 10). -/
def WeakEquilibrium (Θ X : Type*) [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : FiniteMeasure Θ) (U : X → ℝ → Θ → EReal) (c : X → Θ → ℝ)
    (available : Set X) (p : X → ℝ) (α : FiniteMeasure (Θ × X)) : Prop :=
  Measurable p ∧
    (α : Measure (Θ × X)).map Prod.fst = (ν : Measure Θ) ∧
    (∀ᵐ z ∂(α : Measure (Θ × X)), z.2 ∈ available) ∧
    (∀ᵐ z ∂(α : Measure (Θ × X)),
      p z.2 = condExp (MeasurableSpace.comap (Prod.snd : Θ × X → X)
        inferInstance) (α : Measure (Θ × X)) (fun w => c w.2 w.1) z) ∧
    (∀ᵐ z ∂(α : Measure (Θ × X)),
      U z.2 (p z.2) z.1 = ⨆ x : available, U x (p x) z.1)

/-- **Perturbation on a finite set of contracts.** Let $X$ be a measurable space of contracts. A
finite measure $\eta$ on $X$ is a perturbation on a finite set $s \subseteq X$ when
$\eta$-almost every point of $X$ lies in $s$ and $\eta(\{x\}) > 0$ for every $x \in s$. When
$s$ is empty, $\eta$ is the zero measure.

A measure on the finite set $s$ is represented here by a finite measure on $X$ concentrated on $s$.

Source: introduced here, for the perturbations of [E. M. Azevedo and D. Gottlieb, *Perfect
competition in markets with adverse selection* (Sections 3.1 and 3.3, Definitions 1–5 and
footnote 18, pp. 11–14)][azevedo2016perfect], which are defined there for economies whose types and
contracts form compact separable metric spaces with their Borel σ-algebras (Section 2.3,
Assumption 1, p. 10). -/
def IsPerturbation (X : Type*) [MeasurableSpace X]
    (s : Finset X) (η : FiniteMeasure X) : Prop :=
  (∀ᵐ x ∂(η : Measure X), x ∈ s) ∧
    ∀ x ∈ s, 0 < (η : Measure X) {x}

/-- **Perturbations that approximate an economy.** Let $X$ be a topological space of contracts
with a σ-algebra. Finite sets $s_n \subseteq X$ and finite measures $\eta_n$ on $X$, for
$n \in \mathbb{N}$, approximate an economy whose space of contracts is $X$ when every $x \in X$
is the limit of a sequence $(x_n)$ with $x_n \in s_n$ for every $n$, and the total mass
$\eta_n(X)$ tends to $0$.

Source: introduced here, for the convergence of perturbations to an economy in [E. M. Azevedo and
D. Gottlieb, *Perfect competition in markets with adverse selection* (Sections 3.1 and 3.3,
Definitions 1–5 and footnote 18, pp. 11–14)][azevedo2016perfect], which is defined there for
economies whose types and contracts form compact separable metric spaces with their Borel
σ-algebras (Section 2.3, Assumption 1, p. 10). -/
def PerturbationsConverge (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    (s : ℕ → Finset X) (η : ℕ → FiniteMeasure X) : Prop :=
  (∀ x : X, ∃ xs : ℕ → X,
    (∀ n, xs n ∈ s n) ∧ Tendsto xs atTop (𝓝 x)) ∧
    Tendsto (fun n => ((η n).mass : ℝ)) atTop (𝓝 0)

/-- **Convergence of perturbed weak equilibria.** Let $\Theta$ and $X$ be topological spaces, of
consumer types and of contracts, each with a σ-algebra containing its open sets, with $X$ second
countable; the disjoint sum $\Theta \oplus X$ and the products carry the sum and product
topologies and σ-algebras. Let $s_n \subseteq X$ be finite sets, $p_n : X \to \mathbb{R}$ price
vectors and $\alpha_n$ finite measures on $(\Theta \oplus X) \times X$, for $n \in \mathbb{N}$.
The pairs $(p_n, \alpha_n)$ converge along $(s_n)$ to a price vector $p : X \to \mathbb{R}$ and a
finite measure $\alpha$ on $\Theta \times X$ when $\alpha_n$ converges weakly to the push-forward
of $\alpha$ under $(\theta, x) \mapsto (\theta, x)$, with $\theta$ in the first summand of
$\Theta \oplus X$, and $p_n(x_n)$ tends to $p(x)$ for every $x \in X$ and every sequence $(x_n)$
converging to $x$ with $x_n \in s_n$ for every $n$.

Source: introduced here, for the convergence of perturbed weak equilibria in [E. M. Azevedo and
D. Gottlieb, *Perfect competition in markets with adverse selection* (Sections 3.1 and 3.3,
Definitions 1–5 and footnote 18, pp. 11–14)][azevedo2016perfect], which is defined there for
economies whose types and contracts form compact separable metric spaces with their Borel
σ-algebras (Section 2.3, Assumption 1, p. 10). -/
def EquilibriaConverge (Θ X : Type*) [TopologicalSpace Θ] [TopologicalSpace X]
    [MeasurableSpace Θ] [MeasurableSpace X]
    [OpensMeasurableSpace Θ] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (s : ℕ → Finset X) (pn : ℕ → X → ℝ)
    (αn : ℕ → FiniteMeasure ((Θ ⊕ X) × X))
    (p : X → ℝ) (α : FiniteMeasure (Θ × X)) : Prop :=
  Tendsto αn atTop (𝓝 (α.map (fun z => (Sum.inl z.1, z.2)))) ∧
    ∀ (x : X) (xs : ℕ → X), (∀ n, xs n ∈ s n) →
      Tendsto xs atTop (𝓝 x) → Tendsto (fun n => pn n (xs n)) atTop (𝓝 (p x))

/-- **Equilibria of an economy with adverse selection.** Let $\Theta$ and $X$ be topological
spaces, of consumer types and of contracts, each with a σ-algebra containing its open sets, with
$X$ second countable; the disjoint sum $\Theta \oplus X$ and the products carry the sum and product
topologies and σ-algebras. Let $\mu$ be a finite measure on $\Theta$, and let $U(x, p, \theta)$ and
$c(x, \theta)$ be any real functions: the utility of a consumer of type $\theta$ who buys contract
$x$ at price $p$, and the cost to a firm of serving her. In $\Theta \oplus X$ a contract $y$ stands
for a behavioral type, whose utility from contract $x$ at price $p$ is $+\infty$ if $x = y$ and
$0$ otherwise, and whose cost is $0$; an ordinary type $\theta$ has utility $U(x, p, \theta)$ and
cost $c(x, \theta)$. Write $\tilde U(x, p, t)$ and $\tilde c(x, t)$ for these utilities and costs
of the types $t \in \Theta \oplus X$.

For a finite measure $\nu$ on $\Theta \oplus X$ and a set $A \subseteq X$ of available contracts, a
weak equilibrium is a pair $(q, \beta)$ of a measurable price vector $q : X \to \mathbb{R}$ and a
finite measure $\beta$ on $(\Theta \oplus X) \times X$ whose marginal on $\Theta \oplus X$ is
$\nu$, such that $\beta$-almost every $(t, x)$ has $x \in A$, has $q(x)$ equal to the value at
$(t, x)$ of the conditional expectation under $\beta$ of $(t', x') \mapsto \tilde c(x', t')$ given
the σ-algebra generated by the contract coordinate, and has
$\tilde U(x, q(x), t) = \sup_{x' \in A} \tilde U(x', q(x'), t)$. The conditional expectation is
taken to be $0$ when that function is not $\beta$-integrable, and utilities are compared in the
extended reals, an empty supremum being $-\infty$.

A perturbation is a finite set $\bar X \subseteq X$ with a finite measure $\eta$ on $X$ such that
$\eta$-almost every point lies in $\bar X$ and $\eta(\{x\}) > 0$ for every $x \in \bar X$; its type
distribution is the sum of the push-forwards of $\mu$ and $\eta$ into the two summands of
$\Theta \oplus X$, and its available contracts are $\bar X$.

The set of equilibria consists of the pairs $(p, \alpha)$ of a measurable $p : X \to \mathbb{R}$
and a finite measure $\alpha$ on $\Theta \times X$ with marginal $\mu$ on $\Theta$ for which there
are perturbations $(\bar X_n, \eta_n)$ and weak equilibria $(p_n, \alpha_n)$ of them, for
$n \in \mathbb{N}$, such that every point of $X$ is the limit of a sequence $(x_n)$ with
$x_n \in \bar X_n$ for every $n$, the total mass $\eta_n(X)$ tends to $0$, $\alpha_n$ converges
weakly to the push-forward of $\alpha$ under $(\theta, x) \mapsto (\theta, x)$, with $\theta$ in
the first summand of $\Theta \oplus X$, and $p_n(x_n)$ tends to $p(x)$ for every $x \in X$ and every
sequence $(x_n)$ converging to $x$ with $x_n \in \bar X_n$ for every $n$.

Source: introduced here, for the equilibria of [E. M. Azevedo and D. Gottlieb, *Perfect
competition in markets with adverse selection* (Sections 3.1 and 3.3, Definitions 1–5 and
footnote 18, pp. 11–14)][azevedo2016perfect], which are defined there for economies whose types and
contracts form compact separable metric spaces with their Borel σ-algebras (Section 2.3,
Assumption 1, p. 10), with a positive mass of consumers, nonnegative costs and utilities strictly
decreasing in price (Section 2.1, p. 6); the source's standing assumptions also include bounded
marginal rates of substitution and continuity of $U$ and $c$ (Section 2.3, Assumptions 2 and 3,
p. 10). -/
def equilibriumSet (Θ X : Type*) [TopologicalSpace Θ] [TopologicalSpace X]
    [MeasurableSpace Θ] [MeasurableSpace X]
    [OpensMeasurableSpace Θ] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ : FiniteMeasure Θ) (U : X → ℝ → Θ → ℝ) (c : X → Θ → ℝ) :
    Set ((X → ℝ) × FiniteMeasure (Θ × X)) :=
  {pα | Measurable pα.1 ∧ (pα.2 : Measure (Θ × X)).map Prod.fst = (μ : Measure Θ) ∧
    ∃ (s : ℕ → Finset X) (η : ℕ → FiniteMeasure X)
      (pn : ℕ → X → ℝ) (αn : ℕ → FiniteMeasure ((Θ ⊕ X) × X)),
      (∀ n, IsPerturbation X (s n) (η n)) ∧
      (∀ n, WeakEquilibrium (Θ ⊕ X) X
        (μ.map Sum.inl + (η n).map Sum.inr)
        (extendedUtility Θ X U) (extendedCost Θ X c) (s n : Set X)
        (pn n) (αn n)) ∧
      PerturbationsConverge X s η ∧ EquilibriaConverge Θ X s pn αn pα.1 pα.2}

-- The construction is `equilibriumSet`, which uses none of the assumptions on the spaces, the
-- measure, the utility and the cost below; they are kept verbatim from the wanted statement.
set_option linter.unusedVariables false in
/-- **Perfect competition with adverse selection: equilibrium.** For the economy
`E = [Θ, X, μ]`, the set of equilibria consists exactly of measurable price vectors `p`
and allocations `α` with type marginal `μ` for which there are finite contract sets `sₙ`,
finite behavioral measures `ηₙ` positive at every available contract, and weak equilibria
`(pₙ, αₙ)` of `[Θ ⊕ sₙ, sₙ, μ + ηₙ]`, such that every contract is approximated by a
sequence in `sₙ`, the behavioral mass tends to zero, the allocations converge weakly to
`α`, and `pₙ(xₙ) → p(x)` for every available-contract sequence `xₙ → x`.
Weak equilibrium means that price equals expected cost conditional on the contract and
chosen utility equals the supremum of available utilities, both allocation-almost everywhere.

The ordinary spaces are compact separable metric Borel spaces, `μ` is finite and nonzero,
ordinary utility is continuous and strictly decreasing in price, and cost is continuous
and nonnegative. Bounded marginal substitution is restricted to prices in the range of cost.
Ordinary and behavioral types are distinguished by a disjoint sum; behavioral utility is
`+∞` at its own contract and zero elsewhere, with cost zero. Off-diagonal behavioral costs
are set to zero, a convention irrelevant to optimal behavioral purchases. Utilities and
suprema are compared in `EReal`. Measures on finite contract sets are represented by
finite measures on `X` concentrated there, and their prices by measurable extensions to `X`.
All allocations are compared on `(Θ ⊕ X) × X`, using the push-forward of the ordinary
allocation and Mathlib's weak topology on finite measures. The wanted object specifies the
whole set of equilibrium pairs, without requiring an inhabitant of that set.

Source: E. M. Azevedo and D. Gottlieb, *Perfect competition in markets with adverse
selection*, authors' accepted version, August 31, 2016, Sections 2.1 and 2.3 and Section 3,
Definitions 1–5 and footnote 18. Published in *Econometrica* 85(1) (2017), 67–105,
doi:10.3982/ECTA13434; correspondence with published numbering is not verified. -/
@[nolint unusedArguments]
def equilibrium (Θ X : Type*)
    [MetricSpace Θ] [CompactSpace Θ] [SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : FiniteMeasure Θ) (hμ : (μ : Measure Θ) ≠ 0)
    (U : X → ℝ → Θ → ℝ) (c : X → Θ → ℝ)
    (hprice : ∀ (x : X) (θ : Θ), StrictAnti (fun p => U x p θ))
    (hcost : ∀ (x : X) (θ : Θ), 0 ≤ c x θ)
    (hU : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hc : Continuous (fun z : X × Θ => c z.1 z.2))
    (L : ℝ)
    (hL : ∀ (p p' : ℝ), p ≤ p' →
      p ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      p' ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      ∀ (x x' : X) (θ : Θ), U x p θ ≤ U x' p' θ → p' - p ≤ L * dist x x') :
    { equilibria : Set ((X → ℝ) × FiniteMeasure (Θ × X)) //
      ∀ (p : X → ℝ) (α : FiniteMeasure (Θ × X)),
        (p, α) ∈ equilibria ↔
          Measurable p ∧ (α : Measure (Θ × X)).map Prod.fst = (μ : Measure Θ) ∧
            ∃ (s : ℕ → Finset X) (η : ℕ → FiniteMeasure X)
              (pn : ℕ → X → ℝ) (αn : ℕ → FiniteMeasure ((Θ ⊕ X) × X)),
              (∀ n, IsPerturbation X (s n) (η n)) ∧
              (∀ n, WeakEquilibrium (Θ ⊕ X) X
                (μ.map Sum.inl + (η n).map Sum.inr)
                (extendedUtility Θ X U) (extendedCost Θ X c) (s n : Set X)
                (pn n) (αn n)) ∧
              PerturbationsConverge X s η ∧ EquilibriaConverge Θ X s pn αn p α } :=
  ⟨equilibriumSet Θ X μ U c, fun _ _ => Iff.rfl⟩

end WantedExt.Economics.PerfectCompetitionWithAdverseSelection
