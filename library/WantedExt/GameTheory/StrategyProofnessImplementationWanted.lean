/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Strategy-proofness and implementation

Statements of Gibbard's random dictatorship theorem, the Muller–Satterthwaite theorem,
Maskin's Nash implementation theorem and Hurwicz's impossibility theorem for strategy-proof
exchange. Agents are $1,\dots,n$ and individual preferences are binary relations on the set of
alternatives.
-/

set_option autoImplicit false

namespace WantedExt.GameTheory.StrategyProofnessImplementationWanted

universe u

-- Ordering: a complete and transitive relation.
private def IsOrdering {A : Type*} (R : A → A → Prop) : Prop :=
  (∀ a b, R a b ∨ R b a) ∧ ∀ a b c, R a b → R b c → R a c

-- Strict part of a relation: a is related to b but b is not related to a.
private def StrictPart {A : Type*} (R : A → A → Prop) (a b : A) : Prop :=
  R a b ∧ ¬ R b a

-- Strict linear order: irreflexive, transitive and total on distinct elements.
private def IsStrictLinearOrder {A : Type*} (P : A → A → Prop) : Prop :=
  (∀ a, ¬ P a a) ∧ (∀ a b c, P a b → P b c → P a c) ∧ ∀ a b, a ≠ b → P a b ∨ P b a

-- Strict profile: every agent's relation is a strict linear order.
private def IsStrictProfile {A : Type*} {n : ℕ} (P : Fin n → A → A → Prop) : Prop :=
  ∀ i, IsStrictLinearOrder (P i)

-- a is the top alternative of P: a is ranked above every other alternative.
private def IsTopOf {A : Type*} (P : A → A → Prop) (a : A) : Prop :=
  ∀ b, b ≠ a → P a b

-- Decision scheme: at every strict profile the probabilities lie in the standard simplex.
private def IsDecisionScheme {A : Type*} [Fintype A] {n : ℕ}
    (d : (Fin n → A → A → Prop) → A → ℝ) : Prop :=
  ∀ P, IsStrictProfile P → d P ∈ stdSimplex ℝ A

-- Stochastic-dominance strategy-proofness: no report Q of agent i raises the probability of any
-- upper contour set {b | b P i a} ∪ {a} of the true preference.
open scoped Classical in
private def IsSDStrategyProof {A : Type*} [Fintype A] {n : ℕ}
    (d : (Fin n → A → A → Prop) → A → ℝ) : Prop :=
  ∀ (P : Fin n → A → A → Prop) (i : Fin n) (Q : A → A → Prop), IsStrictProfile P →
    IsStrictLinearOrder Q → ∀ a : A,
      ∑ b ∈ Finset.univ.filter (fun b => P i b a ∨ b = a), d (Function.update P i Q) b ≤
        ∑ b ∈ Finset.univ.filter (fun b => P i b a ∨ b = a), d P b

-- Ex post efficiency: a unanimously dominated alternative gets probability zero.
private def IsExPostEfficient {A : Type*} {n : ℕ} (d : (Fin n → A → A → Prop) → A → ℝ) :
    Prop :=
  ∀ P, IsStrictProfile P → ∀ a, (∃ b, ∀ i, P i b a) → d P a = 0

-- Random dictatorship: fixed weights w in the standard simplex, and the probability of a is the
-- total weight of the agents whose top alternative is a.
open scoped Classical in
private def IsRandomDictatorship {A : Type*} {n : ℕ} (d : (Fin n → A → A → Prop) → A → ℝ) :
    Prop :=
  ∃ w ∈ stdSimplex ℝ (Fin n), ∀ P, IsStrictProfile P → ∀ a,
    d P a = ∑ i ∈ Finset.univ.filter (fun i => IsTopOf (P i) a), w i

/-- **Gibbard's random dictatorship theorem.** Let $A$ be a finite set with at least three elements
and let $n$ be a natural number, with agents $1,\dots,n$. A strict linear order on $A$ is a relation
$P$ that is irreflexive, transitive and total on distinct elements ($a\ne b$ implies $a\,P\,b$ or
$b\,P\,a$); a profile is a tuple $P=(P_1,\dots,P_n)$ of strict linear orders on $A$; and $t(P_i)$,
the top alternative of $P_i$, is the $a\in A$ with $a\,P_i\,b$ for every $b\ne a$. Let $d$ assign to
every tuple $P$ of relations on $A$ a function $d(P)\colon A\to\mathbb{R}$, and assume that for
every profile $P$ the values $d(P)(a)$ are nonnegative and satisfy $\sum_{a\in A}d(P)(a)=1$.

Gibbard (1977, Section 5, Corollary 1, pp. 677–678, with the theorem of Section 4; not read;
unverified) states that, with at least three alternatives, a decision scheme on strict preferences
is strategy-proof and ex post efficient exactly when it is a random dictatorship. The statement to
prove here: the following are equivalent.

1. $d$ is strategy-proof in the stochastic dominance sense and ex post efficient: for every agent
   $i$, every profile $P$, every strict linear order $Q$ on $A$ and every $a\in A$, writing
   $U(a,P_i)=\{b\in A : b\,P_i\,a\}\cup\{a\}$ and $(Q,P_{-i})$ for the profile obtained from $P$ by
   replacing $P_i$ with $Q$, one has
   $\sum_{b\in U(a,P_i)}d(Q,P_{-i})(b)\le\sum_{b\in U(a,P_i)}d(P)(b)$; and for every profile $P$ and
   every $a\in A$ such that some $b\in A$ satisfies $b\,P_i\,a$ for every agent $i$, one has
   $d(P)(a)=0$.
2. $d$ is a random dictatorship: there are weights $\lambda_1,\dots,\lambda_n\ge 0$ with
   $\sum_i\lambda_i=1$ such that $d(P)(a)=\sum_{i:\ t(P_i)=a}\lambda_i$ for every profile $P$ and
   every $a\in A$.

Source: Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, Econometrica
45(3):665–681, 1977, https://doi.org/10.2307/1911681, Section 5, Corollary 1 (pp. 677–678), and
the theorem of Section 4 (not read; unverified) -/
public theorem_wanted gibbard_random_dictatorship {A : Type*} [Fintype A] {n : ℕ}
    (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (d : (Fin n → A → A → Prop) → A → ℝ) (hd : IsDecisionScheme d) :
    IsSDStrategyProof d ∧ IsExPostEfficient d ↔ IsRandomDictatorship d

-- Onto social choice function: every alternative is chosen at some strict profile.
private def IsOntoSCF {A : Type*} {n : ℕ} (f : (Fin n → A → A → Prop) → A) : Prop :=
  ∀ a, ∃ P, IsStrictProfile P ∧ f P = a

-- Maskin monotonicity on strict profiles: if no agent's lower contour set of f P shrinks from
-- P to P', then f P' = f P.
private def IsMaskinMonotonicSCF {A : Type*} {n : ℕ} (f : (Fin n → A → A → Prop) → A) :
    Prop :=
  ∀ P P' : Fin n → A → A → Prop, IsStrictProfile P → IsStrictProfile P' →
    (∀ i b, (b = f P ∨ P i (f P) b) → b = f P ∨ P' i (f P) b) → f P' = f P

-- Dictatorial social choice function: some agent's top alternative is always chosen.
private def IsDictatorialSCF {A : Type*} {n : ℕ} (f : (Fin n → A → A → Prop) → A) : Prop :=
  ∃ d : Fin n, ∀ P, IsStrictProfile P → IsTopOf (P d) (f P)

/-- **Muller–Satterthwaite theorem.** Let $A$ be a finite set with at least three elements and let
$n$ be a natural number, with agents $1,\dots,n$. A strict linear order on $A$ is a relation $P$
that is irreflexive, transitive and total on distinct elements, and a profile is a tuple
$P=(P_1,\dots,P_n)$ of strict linear orders on $A$. Let $f$ assign an alternative $f(P)\in A$ to
every tuple $P$ of relations on $A$.

Muller and Satterthwaite (1977; not read; unverified) state that, with at least three alternatives,
an onto social choice function on strict preferences that satisfies strong positive association is
dictatorial. The statement to prove here: assume that $f$ is onto (every $a\in A$ equals $f(P)$ for
some profile $P$) and Maskin monotonic (for all profiles $P,P'$, if for every agent $i$ every
$b\in A$ with $b=f(P)$ or $f(P)\,P_i\,b$ also satisfies $b=f(P)$ or $f(P)\,P'_i\,b$, then
$f(P')=f(P)$). Then $f$ is dictatorial: there is an agent $k$ such that, for every profile $P$,
$f(P)\,P_k\,b$ for every $b\in A$ with $b\ne f(P)$.

Source: Eitan Muller and Mark A. Satterthwaite, *The equivalence of strong positive association
and strategy-proofness*, Journal of Economic Theory 14(2):412–418, 1977,
https://doi.org/10.1016/0022-0531(77)90140-5, dictatorship result for onto social choice
functions satisfying strong positive association (not read; unverified) -/
public theorem_wanted muller_satterthwaite {A : Type*} [Finite A] {n : ℕ}
    (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (f : (Fin n → A → A → Prop) → A) (honto : IsOntoSCF f) (hmono : IsMaskinMonotonicSCF f) :
    IsDictatorialSCF f

-- Nash equilibrium of the mechanism with outcome function g at the profile R: no agent gains by
-- a unilateral change of message.
private def IsNashEquilibrium {A : Type*} {n : ℕ} {M : Fin n → Type*}
    (g : ((i : Fin n) → M i) → A) (R : Fin n → A → A → Prop) (m : (i : Fin n) → M i) :
    Prop :=
  ∀ (i : Fin n) (m' : M i), R i (g m) (g (Function.update m i m'))

-- Nash implementability on the domain D: some mechanism with nonempty message sets has
-- equilibrium outcome set equal to F R at every R in D.
private def IsNashImplementable {A : Type u} {n : ℕ} (D : Set (Fin n → A → A → Prop))
    (F : (Fin n → A → A → Prop) → Set A) : Prop :=
  ∃ (M : Fin n → Type u) (g : ((i : Fin n) → M i) → A), (∀ i, Nonempty (M i)) ∧
    ∀ R ∈ D, g '' {m | IsNashEquilibrium g R m} = F R

-- Maskin monotonicity on D: if a is in F R and no lower contour set of a shrinks from R to R',
-- then a is in F R'.
private def IsMaskinMonotonic {A : Type*} {n : ℕ} (D : Set (Fin n → A → A → Prop))
    (F : (Fin n → A → A → Prop) → Set A) : Prop :=
  ∀ R ∈ D, ∀ R' ∈ D, ∀ a ∈ F R, (∀ i b, R i a b → R' i a b) → a ∈ F R'

-- No veto power on D: an alternative top-ranked by all agents but one is in F R.
private def HasNoVetoPower {A : Type*} {n : ℕ} (D : Set (Fin n → A → A → Prop))
    (F : (Fin n → A → A → Prop) → Set A) : Prop :=
  ∀ R ∈ D, ∀ (a : A) (i : Fin n), (∀ j, j ≠ i → ∀ b, R j a b) → a ∈ F R

/-- **Maskin's Nash implementation theorem.** Let $A$ be a nonempty set of alternatives and $n$ a
natural number, with agents $1,\dots,n$. Let $\mathcal{D}$ be a set of profiles $R=(R_1,\dots,R_n)$
of relations on $A$ such that every $R_i$ is complete and transitive for every $R\in\mathcal{D}$,
and let $F$ assign to every profile $R$ a subset $F(R)\subseteq A$. A mechanism consists of nonempty
message sets $M_1,\dots,M_n$ and an outcome function $g\colon M_1\times\dots\times M_n\to A$; a
message profile $m$ is a Nash equilibrium at $R$ if $g(m)\,R_i\,g(m_i',m_{-i})$ for every agent $i$
and every $m_i'\in M_i$, where $(m_i',m_{-i})$ is obtained from $m$ by replacing $m_i$ with $m_i'$.
Say that $F$ is Nash implementable on $\mathcal{D}$ if some mechanism satisfies
$g(\mathrm{NE}(R))=F(R)$ for every $R\in\mathcal{D}$, where $\mathrm{NE}(R)$ is its set of Nash
equilibria at $R$; that $F$ is Maskin monotonic on $\mathcal{D}$ if $a\in F(R')$ whenever
$R,R'\in\mathcal{D}$, $a\in F(R)$ and, for every agent $i$ and every $b\in A$, $a\,R_i\,b$ implies
$a\,R_i'\,b$; and that $F$ satisfies no veto power on $\mathcal{D}$ if $a\in F(R)$ whenever
$R\in\mathcal{D}$, $a\in A$ and there is an agent $i$ with $a\,R_j\,b$ for every $b\in A$ and every
agent $j\ne i$.

Maskin (1999; not read; unverified) states that a Nash implementable social choice rule is monotonic
and that, with three or more agents, a monotonic social choice rule that satisfies no veto power is
Nash implementable; Maskin (2008, Theorems 1 and 2; not read; unverified) states the same two
results. The statement to prove here:

1. if $F$ is Nash implementable on $\mathcal{D}$, then $F$ is Maskin monotonic on $\mathcal{D}$;
2. if $n\ge 3$ and $F$ is Maskin monotonic and satisfies no veto power on $\mathcal{D}$, then $F$ is
   Nash implementable on $\mathcal{D}$.

Sources: Eric Maskin, *Nash Equilibrium and Welfare Optimality*, The Review of Economic Studies
66(1):23–38, 1999, https://doi.org/10.1111/1467-937x.00076, Abstract, necessity of monotonicity and
the main sufficiency theorem for three or more agents (not read; unverified); Eric S. Maskin,
*Mechanism Design: How to Implement Social Goals*, American Economic Review 98(3):567–576, 2008,
https://doi.org/10.1257/aer.98.3.567, Theorems 1 and 2 (not read; unverified) -/
public theorem_wanted maskin_nash_implementation {A : Type u} [Nonempty A] {n : ℕ}
    (D : Set (Fin n → A → A → Prop)) (hD : ∀ R ∈ D, ∀ i, IsOrdering (R i))
    (F : (Fin n → A → A → Prop) → Set A) :
    (IsNashImplementable D F → IsMaskinMonotonic D F) ∧
      (3 ≤ n → IsMaskinMonotonic D F → HasNoVetoPower D F → IsNashImplementable D F)

-- Classical preference on bundles of two goods: on the nonnegative orthant it is complete,
-- transitive, continuous (closed contour sets), strictly monotone and strictly convex.
private def IsClassicalPreference (R : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) : Prop :=
  (∀ x y, 0 ≤ x → 0 ≤ y → R x y ∨ R y x) ∧
  (∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → R x y → R y z → R x z) ∧
  (∀ y, 0 ≤ y → IsClosed {x : Fin 2 → ℝ | 0 ≤ x ∧ R x y} ∧
    IsClosed {x : Fin 2 → ℝ | 0 ≤ x ∧ R y x}) ∧
  (∀ x y, 0 ≤ y → y ≤ x → x ≠ y → StrictPart R x y) ∧
  (∀ x y, 0 ≤ x → 0 ≤ y → x ≠ y → R x y → ∀ t : ℝ, 0 < t → t < 1 →
    StrictPart R (t • x + (1 - t) • y) y)

-- Feasible allocation for the endowments ω: nonnegative bundles adding up to ω 0 + ω 1.
private def IsFeasibleAllocation (ω z : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ z 0 + z 1 = ω 0 + ω 1

-- At every profile of classical preferences, φ is feasible, strategy-proof against classical
-- misreports, Pareto efficient and individually rational.
private def IsSPEfficientIRRule (ω : Fin 2 → Fin 2 → ℝ)
    (φ : (Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∀ R : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop, (∀ i, IsClassicalPreference (R i)) →
    IsFeasibleAllocation ω (φ R) ∧
    (∀ i Q, IsClassicalPreference Q → R i (φ R i) (φ (Function.update R i Q) i)) ∧
    (¬ ∃ z, IsFeasibleAllocation ω z ∧ (∀ i, R i (z i) (φ R i)) ∧
      ∃ i, StrictPart (R i) (z i) (φ R i)) ∧
    ∀ i, R i (φ R i) (ω i)

/-- **Hurwicz's impossibility theorem for strategy-proof exchange.** Consider an exchange economy
with two agents $i\in\{1,2\}$ and two goods, in which agent $i$ has an endowment
$\omega^i\in\mathbb{R}^2$ with both coordinates strictly positive. Write $x\,P\,y$ for the strict
part of a relation $R$ ($x\,R\,y$ and not $y\,R\,x$) and $\mathbb{R}^2_+$ for the nonnegative
orthant. A relation $R$ on $\mathbb{R}^2$ is a classical preference if it is complete and transitive
on $\mathbb{R}^2_+$; for every $y\in\mathbb{R}^2_+$ the sets $\{x\in\mathbb{R}^2_+ : x\,R\,y\}$ and
$\{x\in\mathbb{R}^2_+ : y\,R\,x\}$ are closed; it is strictly monotone ($y\in\mathbb{R}^2_+$,
$y\le x$ componentwise and $x\ne y$ imply $x\,P\,y$); and it is strictly convex
($x,y\in\mathbb{R}^2_+$, $x\ne y$, $x\,R\,y$ and $0<t<1$ imply $(t\,x+(1-t)\,y)\,P\,y$). An
allocation $z=(z^1,z^2)$ is feasible if $z^1,z^2\in\mathbb{R}^2_+$ and $z^1+z^2=\omega^1+\omega^2$.

Hurwicz (1972; not read; unverified) states that, in two-agent, two-good exchange economies with a
sufficiently rich domain of classical preferences, no rule is strategy-proof, Pareto efficient and
individually rational; Serizawa (2002, Abstract; not read; unverified) restates this result. The
statement to prove here: there is no map $\phi$ assigning an allocation
$\phi(R)=(\phi^1(R),\phi^2(R))$ to every pair $R=(R_1,R_2)$ of relations on $\mathbb{R}^2$ such
that, for every pair $R$ of classical preferences: $\phi(R)$ is feasible; for each agent $i$ and
every classical preference $R_i'$, $\phi^i(R)\,R_i\,\phi^i(R_i',R_{-i})$, where $(R_i',R_{-i})$
replaces $R_i$ by $R_i'$ (strategy-proofness); no feasible allocation $z$ satisfies
$z^i\,R_i\,\phi^i(R)$ for both agents and $z^i\,P_i\,\phi^i(R)$ for some agent (Pareto efficiency);
and $\phi^i(R)\,R_i\,\omega^i$ for both agents (individual rationality).

Sources: Leonid Hurwicz, *On Informationally Decentralized Systems*, in C. B. McGuire and R. Radner
(eds.), Decision and Organization, North-Holland, Amsterdam, 1972, pp. 297–336, impossibility result
for two agents and two goods (not read; unverified); Shigehiro Serizawa, *Inefficiency of
Strategy-Proof Rules for Pure Exchange Economies*, Journal of Economic Theory 106(2):219–241, 2002,
https://doi.org/10.1006/jeth.2002.2940, Abstract, statement of Hurwicz's two-agent, two-good result
(not read; unverified) -/
public theorem_wanted hurwicz_strategyproof_exchange_impossibility
    (ω : Fin 2 → Fin 2 → ℝ) (hω : ∀ i j, 0 < ω i j) :
    ¬ ∃ φ : (Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) → Fin 2 → Fin 2 → ℝ,
      IsSPEfficientIRRule ω φ

end WantedExt.GameTheory.StrategyProofnessImplementationWanted
