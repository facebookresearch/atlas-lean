/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Consumer.BudgetSet
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Continuum and large economies

Statements of Aumann's core equivalence theorem and equilibrium existence theorem for atomless
continuum exchange economies, the Shapley–Folkman lemma, Starr's approximate equilibrium theorem
for non-convex economies, Bewley's equilibrium existence theorem in $L^\infty$, and Mas-Colell's
quasi-equilibrium existence theorem in topological vector lattices.

A bundle of $\ell$ commodities is a vector of $\mathbb{R}^\ell$, and $w \succ_t z$ says that
trader $t$ strictly prefers $w$ to $z$.
-/

set_option autoImplicit false

namespace WantedExt.Economics.ContinuumLargeEconomiesWanted

open MeasureTheory Topology
open MathlibExt.Economics.Consumer (budgetSet)
open scoped ENNReal Matrix

noncomputable section

-- A continuum exchange economy with ℓ commodities: a measure μ on the set T of traders, an
-- initial endowment, and for each trader t a strict preference (pref t w z: t prefers w to z).
private structure ContinuumEconomy (T : Type*) [MeasurableSpace T] (ℓ : ℕ) where
  -- the measure on the set of traders
  μ : Measure T
  -- the initial endowment
  endow : T → Fin ℓ → ℝ
  -- the strict preference of each trader
  pref : T → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop

-- The measure is atomless.
private def IsAtomlessMeasure {T : Type*} [MeasurableSpace T] (μ : Measure T) : Prop :=
  ∀ S, MeasurableSet S → 0 < μ S → ∃ S' ⊆ S, MeasurableSet S' ∧ 0 < μ S' ∧ μ S' < μ S

-- The economy is an atomless continuum exchange economy.
private def IsAtomlessContinuumEconomy {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) : Prop :=
  0 < ℓ ∧ IsFiniteMeasure E.μ ∧ 0 < E.μ Set.univ ∧ IsAtomlessMeasure E.μ ∧
    (∀ t, 0 ≤ E.endow t) ∧ (∀ h, Integrable (fun t => E.endow t h) E.μ) ∧
    ∀ x y : T → Fin ℓ → ℝ, Measurable x → Measurable y → (∀ t, 0 ≤ x t) →
      (∀ t, 0 ≤ y t) → MeasurableSet {t | E.pref t (x t) (y t)}

-- An allocation.
private def IsAllocation {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ)
    (x : T → Fin ℓ → ℝ) : Prop :=
  (∀ t, 0 ≤ x t) ∧ (∀ h, Integrable (fun t => x t h) E.μ) ∧
    ∀ h, ∫ t, x t h ∂E.μ = ∫ t, E.endow t h ∂E.μ

-- The coalition S blocks the allocation x.
private def Blocks {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ)
    (S : Set T) (x : T → Fin ℓ → ℝ) : Prop :=
  MeasurableSet S ∧ 0 < E.μ S ∧ ∃ y : T → Fin ℓ → ℝ, (∀ t ∈ S, 0 ≤ y t) ∧
    (∀ h, Integrable (fun t => y t h) (E.μ.restrict S)) ∧
    (∀ h, ∫ t, y t h ∂(E.μ.restrict S) = ∫ t, E.endow t h ∂(E.μ.restrict S)) ∧
    ∀ᵐ t ∂E.μ, t ∈ S → E.pref t (y t) (x t)

-- The core.
private def IsInCore {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ)
    (x : T → Fin ℓ → ℝ) : Prop :=
  IsAllocation E x ∧ ∀ S, ¬ Blocks E S x

-- A competitive equilibrium, with the shared budget set over the nonnegative orthant.
private def IsCompetitiveEquilibrium {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) (p : Fin ℓ → ℝ) (x : T → Fin ℓ → ℝ) : Prop :=
  p ≠ 0 ∧ IsAllocation E x ∧ ∀ᵐ t ∂E.μ, x t ∈ budgetSet (Set.Ici 0) p (p ⬝ᵥ E.endow t) ∧
    ∀ z ∈ budgetSet (Set.Ici 0) p (p ⬝ᵥ E.endow t), ¬ E.pref t z (x t)

-- A competitive allocation.
private def IsCompetitiveAllocation {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) (x : T → Fin ℓ → ℝ) : Prop :=
  ∃ p, IsCompetitiveEquilibrium E p x

-- (A0) Ordering.
private def IsOrdered {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ) :
    Prop :=
  ∀ t, ∃ R : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop,
    (∀ w ∈ Set.Ici (0 : Fin ℓ → ℝ), ∀ z ∈ Set.Ici (0 : Fin ℓ → ℝ), R w z ∨ R z w) ∧
    (∀ a ∈ Set.Ici (0 : Fin ℓ → ℝ), ∀ b ∈ Set.Ici (0 : Fin ℓ → ℝ),
      ∀ c ∈ Set.Ici (0 : Fin ℓ → ℝ), R a b → R b c → R a c) ∧
    ∀ w ∈ Set.Ici (0 : Fin ℓ → ℝ), ∀ z ∈ Set.Ici (0 : Fin ℓ → ℝ),
      (E.pref t w z ↔ R w z ∧ ¬ R z w)

-- (A1) Aggregate positivity.
private def AggregatePositive {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) : Prop :=
  ∀ h, 0 < ∫ t, E.endow t h ∂E.μ

-- (A2) Continuity.
private def IsContinuousPref {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) : Prop :=
  ∀ t, ∀ z ∈ Set.Ici (0 : Fin ℓ → ℝ),
    (∃ U, IsOpen U ∧ U ∩ Set.Ici 0 = {w | 0 ≤ w ∧ E.pref t w z}) ∧
    ∃ U, IsOpen U ∧ U ∩ Set.Ici 0 = {w | 0 ≤ w ∧ E.pref t z w}

-- (A3) Strict monotonicity (desirability).
private def IsStrictlyMonotone {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) : Prop :=
  ∀ t, ∀ w ∈ Set.Ici (0 : Fin ℓ → ℝ), ∀ z ∈ Set.Ici (0 : Fin ℓ → ℝ), z ≤ w → w ≠ z →
    E.pref t w z

-- (A4) Joint measurability.
private def IsJointlyMeasurable {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) : Prop :=
  MeasurableSet {q : T × (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
    0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ E.pref q.1 q.2.1 q.2.2}

/-- **Aumann's core equivalence theorem.** Fix $\ell \ge 1$ commodities and write
$\Omega = \mathbb{R}^\ell_+$. Let $\mathcal{E}$ be an atomless continuum exchange economy: a
finite measure space $(T, \mu)$ of traders with $\mu(T) > 0$ that is atomless (every measurable
$S$ with $\mu(S) > 0$ contains a measurable $S'$ with $0 < \mu(S') < \mu(S)$), an integrable
initial endowment $e \colon T \to \Omega$, and for each trader $t$ a strict preference
$\succ_t$ such that $\{t \in T : x(t) \succ_t y(t)\}$ is measurable for any two measurable maps
$x, y \colon T \to \Omega$. An allocation is an integrable map $x \colon T \to \Omega$ with
$\int_T x \, d\mu = \int_T e \, d\mu$. A coalition $S$ (measurable, with $\mu(S) > 0$) blocks
an allocation $x$ if some integrable $y \colon S \to \Omega$ has
$\int_S y \, d\mu = \int_S e \, d\mu$ and $y(t) \succ_t x(t)$ for $\mu$-almost every $t \in S$;
the core $\operatorname{Core}(\mathcal{E})$ is the set of allocations that no coalition blocks.
A competitive equilibrium is a pair $(p, x)$ of a price vector $p \in \mathbb{R}^\ell$,
$p \ne 0$, and an allocation $x$ such that for $\mu$-almost every $t$ the bundle $x(t)$ lies in
the budget set $B_t(p) = \{z \in \Omega : p \cdot z \le p \cdot e(t)\}$ and no $z \in B_t(p)$
has $z \succ_t x(t)$; an allocation is competitive if it belongs to a competitive equilibrium.
Assume, for every trader $t$:

- (A0) *ordering*: on $\Omega$, $w \succ_t z$ holds exactly when $w \succsim_t z$ and not
  $z \succsim_t w$, for a complete and transitive relation $\succsim_t$ on $\Omega$;
- (A1) *aggregate positivity*: $\int_T e \, d\mu \gg 0$;
- (A2) *continuity*: for every $z \in \Omega$ the sets $\{w \in \Omega : w \succ_t z\}$ and
  $\{w \in \Omega : z \succ_t w\}$ are open in $\Omega$;
- (A3) *desirability*: $w \succ_t z$ whenever $w, z \in \Omega$, $w \ge z$ and $w \ne z$.

Aumann (1964, Section 2, the Theorem; not read; unverified) states that, under (A0)–(A3)
and with no convexity assumed, $\operatorname{Core}(\mathcal{E})$ is the set of competitive
allocations. The statement to prove here: $\operatorname{Core}(\mathcal{E})$ is the set of
competitive allocations, and every competitive equilibrium price satisfies $p \gg 0$. The
source does not prove the clause $p \gg 0$.

Source: Robert J. Aumann, *Markets with a Continuum of Traders*, Econometrica 32(1/2):39–50,
1964, https://doi.org/10.2307/1913732, Section 2, the Theorem under assumptions (2.1)–(2.4),
proved in Section 4 (not read; unverified). -/
public theorem_wanted aumann_core_eq_competitive {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) (hE : IsAtomlessContinuumEconomy E) (h0 : IsOrdered E)
    (h1 : AggregatePositive E) (h2 : IsContinuousPref E) (h3 : IsStrictlyMonotone E) :
    (∀ x, IsInCore E x ↔ IsCompetitiveAllocation E x) ∧
      ∀ p x, IsCompetitiveEquilibrium E p x → ∀ h, 0 < p h

/-- **Aumann's equilibrium existence theorem for a continuum of traders.** Fix $\ell \ge 1$
commodities and write $\Omega = \mathbb{R}^\ell_+$. Let $\mathcal{E}$ be an atomless continuum
exchange economy: a finite atomless measure space $(T, \mu)$ of traders with $\mu(T) > 0$, an
integrable initial endowment $e \colon T \to \Omega$, and strict preferences $\succ_t$ such that
$\{t \in T : x(t) \succ_t y(t)\}$ is measurable for any two measurable maps
$x, y \colon T \to \Omega$. Allocations and competitive equilibria are as in Aumann's core
equivalence theorem: an allocation is an integrable $x \colon T \to \Omega$ with
$\int_T x \, d\mu = \int_T e \, d\mu$, and a competitive equilibrium is a pair $(p, x)$ with
$p \ne 0$ such that for $\mu$-almost every $t$ the bundle $x(t)$ lies in
$B_t(p) = \{z \in \Omega : p \cdot z \le p \cdot e(t)\}$ and no $z \in B_t(p)$ has
$z \succ_t x(t)$. Assume (A0) ordering ($\succ_t$ is on $\Omega$ the strict part of a complete
and transitive relation on $\Omega$), (A1) aggregate positivity $\int_T e \, d\mu \gg 0$,
(A2) continuity (for every $z \in \Omega$ the sets $\{w \in \Omega : w \succ_t z\}$ and
$\{w \in \Omega : z \succ_t w\}$ are open in $\Omega$), (A3) desirability ($w \succ_t z$
whenever $w, z \in \Omega$, $w \ge z$, $w \ne z$), and (A4) joint measurability (the set
$\{(t, w, z) \in T \times \Omega \times \Omega : w \succ_t z\}$ is measurable for the product
$\sigma$-algebra). Aumann (1966, Section 2, the Main Theorem; not read; unverified) states
that, under (A0)–(A4) and with no convexity assumed, $\mathcal{E}$ has a competitive
equilibrium. The statement to prove here: $\mathcal{E}$ has a competitive equilibrium
$(p, x)$, and every competitive equilibrium price satisfies $p \gg 0$. The source does not
prove the clause $p \gg 0$.

Source: Robert J. Aumann, *Existence of Competitive Equilibria in Markets with a Continuum of
Traders*, Econometrica 34(1):1–17, 1966, https://doi.org/10.2307/1909854, Section 2, the Main
Theorem under assumptions (2.1)–(2.4), deduced in Section 6 from the Auxiliary Theorem of
Section 3 (not read; unverified). -/
public theorem_wanted aumann_exists_competitiveEquilibrium {T : Type*} [MeasurableSpace T]
    {ℓ : ℕ} (E : ContinuumEconomy T ℓ) (hE : IsAtomlessContinuumEconomy E) (h0 : IsOrdered E)
    (h1 : AggregatePositive E) (h2 : IsContinuousPref E) (h3 : IsStrictlyMonotone E)
    (h4 : IsJointlyMeasurable E) :
    (∃ p x, IsCompetitiveEquilibrium E p x) ∧
      ∀ p x, IsCompetitiveEquilibrium E p x → ∀ h, 0 < p h

/-- **Shapley–Folkman lemma.** Let $n \ge 1$ and $m \ge 1$, and let $S_1, \dots, S_m$ be
nonempty compact subsets of $\mathbb{R}^n$. Let $x$ lie in the convex hull of the Minkowski sum
$S_1 + \dots + S_m = \{s_1 + \dots + s_m : s_i \in S_i\}$. Starr (1969, Appendix 2, Lemma 2
and its Corollary; not read; unverified), reproducing Shapley and Folkman, states that for
$m > n$ there are points $y_i \in \operatorname{conv} S_i$ with $y_1 + \dots + y_m = x$ and
$y_i \in S_i$ for all but at most $n$ indices $i$. The statement to prove here: such points
exist for every $m \ge 1$. The source states the lemma for $m > n$ only.

Source: Ross M. Starr, *Quasi-Equilibria in Markets with Non-Convex Preferences*, Econometrica
37(1):25–38, 1969, https://doi.org/10.2307/1909201, Appendix 2, Lemma 2 and its Corollary, which
Starr reproduces from Shapley and Folkman (not read; unverified). -/
public theorem_wanted shapley_folkman_lemma {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : Fin m → Set (Fin n → ℝ)) (hne : ∀ i, (S i).Nonempty) (hS : ∀ i, IsCompact (S i))
    (x : Fin n → ℝ)
    (hx : x ∈ convexHull ℝ {s | ∃ z : Fin m → Fin n → ℝ, (∀ i, z i ∈ S i) ∧ s = ∑ i, z i}) :
    ∃ y : Fin m → Fin n → ℝ, (∀ i, y i ∈ convexHull ℝ (S i)) ∧ ∑ i, y i = x ∧
      ∃ s : Finset (Fin m), s.card ≤ n ∧ ∀ i ∉ s, y i ∈ S i

/-- **Starr's approximate equilibrium theorem for non-convex economies.** Consider $m \ge 1$
consumers and $\ell \ge 1$ commodities, endowments $\omega_1, \dots, \omega_m \in
\mathbb{R}^\ell_+$, and for each consumer $i$ a nonempty compact demand set
$D_i \subseteq \mathbb{R}^\ell_+$ at a fixed price, not necessarily convex. Suppose the price is
an equilibrium price of the convexified economy,
$0 \in \sum_i (\operatorname{conv} D_i - \omega_i)$, that is, some $y_i \in \operatorname{conv} D_i$
have $\sum_i y_i = \sum_i \omega_i$, and that each $D_i$ lies in the closed Euclidean ball of
radius $L \ge 0$ about some center $c_i$. Starr (1969, Appendix 2 and Section 5, Theorem 2;
not read; unverified) states that some $x_i \in D_i$ satisfy the first bound below, the
Appendix 2 bound with every radius at most $L$. The statement to prove here: there are
$x_i \in D_i$ with
$$\Bigl\lVert \sum_i x_i - \sum_i \omega_i \Bigr\rVert^2 \le \min(\ell, m)\, L^2,$$
that is $\lVert \sum_i x_i - \sum_i \omega_i \rVert \le \sqrt{\min(\ell, m)}\, L$ for the
Euclidean norm, and the per-consumer excess demand satisfies
$\lVert (\sum_i x_i - \sum_i \omega_i) / m \rVert^2 \le \ell L^2 / m^2$, that is
$\lVert (\sum_i x_i - \sum_i \omega_i) / m \rVert \le \sqrt{\ell}\, L / m$.

The source does not state the per-consumer bound.

Source: Ross M. Starr, *Quasi-Equilibria in Markets with Non-Convex Preferences*, Econometrica
37(1):25–38, 1969, https://doi.org/10.2307/1909201, Appendix 2 (the Shapley–Folkman theorem
bounding the squared distance by the sum of the $\min(m, n)$ largest squared radii, and Starr's
corollary) and Theorem 2 of Section 5, which applies it to excess demand sets
(not read; unverified). -/
public theorem_wanted starr_approximate_equilibrium_nonconvex {ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    (hm : 1 ≤ m) (ω : Fin m → Fin ℓ → ℝ) (D : Fin m → Set (Fin ℓ → ℝ)) (hω : ∀ i, 0 ≤ ω i)
    (hne : ∀ i, (D i).Nonempty) (hcpt : ∀ i, IsCompact (D i)) (hD : ∀ i, D i ⊆ Set.Ici 0)
    (hconv : ∃ y : Fin m → Fin ℓ → ℝ, (∀ i, y i ∈ convexHull ℝ (D i)) ∧ ∑ i, y i = ∑ i, ω i)
    (L : ℝ) (hL : 0 ≤ L) (c : Fin m → Fin ℓ → ℝ)
    (hball : ∀ i, ∀ z ∈ D i, ∑ h, (z h - c i h) ^ 2 ≤ L ^ 2) :
    ∃ x : Fin m → Fin ℓ → ℝ, (∀ i, x i ∈ D i) ∧
      ∑ h, (∑ i, x i h - ∑ i, ω i h) ^ 2 ≤ ((min ℓ m : ℕ) : ℝ) * L ^ 2 ∧
      ∑ h, ((∑ i, x i h - ∑ i, ω i h) / m) ^ 2 ≤ (ℓ : ℝ) * L ^ 2 / (m : ℝ) ^ 2

-- The bundle x of L^∞ is nonnegative almost everywhere.
private def IsLinftyNonneg {M : Type*} [MeasurableSpace M] {ν : Measure M} (x : Lp ℝ ∞ ν) :
    Prop :=
  ∀ᵐ t ∂ν, 0 ≤ x t

-- The pairing of p in L^1 with x in L^∞.
private def pairing {M : Type*} [MeasurableSpace M] {ν : Measure M} (p : Lp ℝ 1 ν)
    (x : Lp ℝ ∞ ν) : ℝ :=
  ∫ t, p t * x t ∂ν

-- The weak topology σ(L^1, L^∞) on L^1.
@[instance_reducible]
private def weakL1Topology {M : Type*} [MeasurableSpace M] (ν : Measure M) :
    TopologicalSpace (Lp ℝ 1 ν) :=
  TopologicalSpace.induced (fun p (x : Lp ℝ ∞ ν) => pairing p x) inferInstance

-- C is closed in the nonnegative cone of L^∞ for the Mackey topology τ(L^∞, L^1), described
-- (Mackey–Arens) as uniform convergence on σ(L^1, L^∞)-compact subsets of L^1.
private def IsMackeyClosedInNonneg {M : Type*} [MeasurableSpace M] (ν : Measure M)
    (C : Set (Lp ℝ ∞ ν)) : Prop :=
  C ⊆ {y | IsLinftyNonneg y} ∧ ∀ x : Lp ℝ ∞ ν, IsLinftyNonneg x → x ∉ C →
    ∃ K : Set (Lp ℝ 1 ν), @IsCompact _ (weakL1Topology ν) K ∧ ∃ ε > 0,
      ∀ y ∈ C, ∃ g ∈ K, ε ≤ |pairing g (y - x)|

/-- **Bewley's equilibrium existence theorem in $L^\infty$.** Let $(M, \nu)$ be a finite measure
space with $\nu \ne 0$, and pair $L^\infty = L^\infty(M, \nu)$ with $L^1 = L^1(M, \nu)$ by
$\langle p, x \rangle = \int_M p \, x \, d\nu$. Write $L^\infty_+$ for the almost everywhere
nonnegative elements of $L^\infty$. A set $C \subseteq L^\infty_+$ is closed in $L^\infty_+$ for
the Mackey topology $\tau(L^\infty, L^1)$, the topology of uniform convergence on
$\sigma(L^1, L^\infty)$-compact subsets of $L^1$, when every $x \in L^\infty_+ \setminus C$ has
a $\sigma(L^1, L^\infty)$-compact $K \subseteq L^1$ and $\varepsilon > 0$ such that every
$y \in C$ has some $g \in K$ with $|\langle g, y - x \rangle| \ge \varepsilon$. Consider
$m \ge 1$ consumers with consumption set $L^\infty_+$, endowments $\omega_i \in L^\infty_+$, and
complete and transitive weak preferences $\succsim_i$ on $L^\infty_+$ such that, for every $i$:

- (B1) each upper contour set $\{y \in L^\infty_+ : y \succsim_i x\}$, $x \in L^\infty_+$, is
  convex;
- (B2) for every $x \in L^\infty_+$ the sets $\{y \in L^\infty_+ : y \succsim_i x\}$ and
  $\{y \in L^\infty_+ : x \succsim_i y\}$ are closed in $L^\infty_+$ for $\tau(L^\infty, L^1)$;
- (B3) $x + z \succsim_i x$ and not $x \succsim_i x + z$ whenever $x, z \in L^\infty_+$ and
  $z \ne 0$;
- (B4) there is $\varepsilon > 0$ with $\omega_i \ge \varepsilon$ almost everywhere.

Bewley (1972, Theorem 1; not read; unverified) states that, under these assumptions, the
economy has a competitive equilibrium. The statement to prove here: there are $p \in L^1$ with
$p \ge 0$ almost everywhere and $p \ne 0$, and
$x_1, \dots, x_m \in L^\infty_+$ with $\sum_i x_i = \sum_i \omega_i$, such that each $x_i$ lies
in the budget set $\{y \in L^\infty_+ : \langle p, y \rangle \le \langle p, \omega_i \rangle\}$
and $x_i \succsim_i y$ for every $y$ in it.

Source: Truman F. Bewley, *Existence of equilibria in economies with infinitely many
commodities*, Journal of Economic Theory 4(3):514–540, 1972,
https://doi.org/10.1016/0022-0531(72)90136-6, Theorem 1, the existence theorem for the commodity
space $L^\infty$ with Mackey-continuous preferences (not read; unverified). -/
public theorem_wanted bewley_exists_equilibrium {M : Type*} [MeasurableSpace M]
    (ν : Measure M) [IsFiniteMeasure ν] (hν : ν ≠ 0) (n : ℕ) (hn : 1 ≤ n)
    (ω : Fin n → Lp ℝ ∞ ν) (R : Fin n → Lp ℝ ∞ ν → Lp ℝ ∞ ν → Prop)
    (hω : ∀ i, IsLinftyNonneg (ω i))
    (hcomplete : ∀ i a b, IsLinftyNonneg a → IsLinftyNonneg b → R i a b ∨ R i b a)
    (htrans : ∀ i a b c, IsLinftyNonneg a → IsLinftyNonneg b → IsLinftyNonneg c →
      R i a b → R i b c → R i a c)
    (hconv : ∀ i x, IsLinftyNonneg x → Convex ℝ {y | IsLinftyNonneg y ∧ R i y x})
    (hmackey : ∀ i x, IsLinftyNonneg x →
      IsMackeyClosedInNonneg ν {y | IsLinftyNonneg y ∧ R i y x} ∧
        IsMackeyClosedInNonneg ν {y | IsLinftyNonneg y ∧ R i x y})
    (hmono : ∀ i x z, IsLinftyNonneg x → IsLinftyNonneg z → z ≠ 0 →
      R i (x + z) x ∧ ¬ R i x (x + z))
    (hint : ∀ i, ∃ ε > (0 : ℝ), ∀ᵐ t ∂ν, ε ≤ ω i t) :
    ∃ p : Lp ℝ 1 ν, (∀ᵐ t ∂ν, 0 ≤ p t) ∧ p ≠ 0 ∧ ∃ x : Fin n → Lp ℝ ∞ ν,
      (∀ i, IsLinftyNonneg (x i)) ∧ ∑ i, x i = ∑ i, ω i ∧
      ∀ i, pairing p (x i) ≤ pairing p (ω i) ∧
        ∀ y, IsLinftyNonneg y → pairing p y ≤ pairing p (ω i) → R i (x i) y

-- The order of L is translation invariant and preserved by nonnegative scalars, and 0 has a
-- base of solid neighborhoods.
private def IsTopologicalVectorLattice (L : Type*) [AddCommGroup L] [Module ℝ L] [Lattice L]
    [TopologicalSpace L] : Prop :=
  (∀ x y z : L, x ≤ y → x + z ≤ y + z) ∧
    (∀ (c : ℝ) (x y : L), 0 ≤ c → x ≤ y → c • x ≤ c • y) ∧
    ∀ U ∈ 𝓝 (0 : L), ∃ V ∈ 𝓝 (0 : L), V ⊆ U ∧ ∀ x ∈ V, ∀ y : L, y ⊔ -y ≤ x ⊔ -x → y ∈ V

-- The weak topology σ(L, L') on L.
@[instance_reducible]
private def weakDualTopology (L : Type*) [AddCommGroup L] [Module ℝ L] [TopologicalSpace L] :
    TopologicalSpace L :=
  TopologicalSpace.induced (fun x (f : L →L[ℝ] ℝ) => f x) inferInstance

/-- **Mas-Colell's quasi-equilibrium existence theorem in topological vector lattices.** Let $L$
be a Hausdorff locally convex topological vector lattice: a real vector space with a lattice
order that is translation invariant ($x \le y$ gives $x + z \le y + z$) and preserved by
nonnegative scalars, and a Hausdorff locally convex vector topology $\tau$ in which $0$ has a
base of solid neighborhoods $V$ ($x \in V$ and $|y| \le |x|$ give $y \in V$, where
$|x| = x \vee (-x)$). Write $L'$ for the continuous dual, $L_+$ for the positive cone,
$\sigma(L, L')$ for the weak topology and $[0, \omega] = \{x : 0 \le x \le \omega\}$. Consider
$m \ge 1$ consumers with consumption set $L_+$, endowments $\omega_i \in L_+$, and complete and
transitive weak preferences $\succsim_i$ on $L_+$ such that, for every $i$:

- (M1) each upper contour set $\{y \in L_+ : y \succsim_i x\}$, $x \in L_+$, is convex, and
  $x + z \succsim_i x$ whenever $x, z \in L_+$;
- (M2) each upper contour set $\{y \in L_+ : y \succsim_i x\}$ is $\sigma(L, L')$-closed and each
  lower contour set $\{y \in L_+ : x \succsim_i y\}$ is $\tau$-closed;
- (M3) uniform properness: there are $v \in L_+$ and a $\tau$-neighborhood $V$ of $0$, the same
  for all consumers, such that for every $x \in L_+$, $\alpha > 0$ and $z \in V$, the bundle
  $y = x - \alpha v + \alpha z$, if it lies in $L_+$, does not satisfy $y \succsim_i x$;
- (M4) $\omega = \sum_i \omega_i$ satisfies $\omega \ge 0$ and $\omega \ne 0$;
- (M5) the order interval $[0, \omega]$ is $\sigma(L, L')$-compact.

Mas-Colell (1986, Theorem 1; not read; unverified) states that, under these assumptions,
the economy has a quasi-equilibrium. The statement to prove here: there are $p \in L'$ with
$p \ne 0$ and $p(x) \ge 0$ for every $x \in L_+$, and
$x_1, \dots, x_m \in L_+$ with $\sum_i x_i = \omega$, forming a quasi-equilibrium: for every
$i$, $p(x_i) = p(\omega_i)$, and $p(y) \ge p(\omega_i)$ for every $y \in L_+$ with
$y \succsim_i x_i$.

Sources: Andreu Mas-Colell, *The Price Equilibrium Existence Problem in Topological Vector
Lattices*, Econometrica 54(5):1039–1054, 1986, https://www.jstor.org/stable/1912321, Theorem 1,
the quasi-equilibrium existence theorem under uniform properness (not read; unverified);
Charalambos D. Aliprantis, Rabee Tourky and Nicholas C. Yannelis, *Cone Conditions in General
Equilibrium Theory*, Journal of Economic Theory 92(1):96–121, 2000,
https://doi.org/10.1006/jeth.1999.2622, Definition 2.1(1), uniform properness in the form (M3)
(not read; unverified). -/
public theorem_wanted masColell_exists_quasiEquilibrium (L : Type*) [AddCommGroup L]
    [Module ℝ L] [Lattice L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [LocallyConvexSpace ℝ L] [T2Space L]
    (hL : IsTopologicalVectorLattice L) (n : ℕ) (hn : 1 ≤ n) (ω : Fin n → L)
    (R : Fin n → L → L → Prop) (hω : ∀ i, 0 ≤ ω i)
    (hcomplete : ∀ i (a b : L), 0 ≤ a → 0 ≤ b → R i a b ∨ R i b a)
    (htrans : ∀ i (a b c : L), 0 ≤ a → 0 ≤ b → 0 ≤ c → R i a b → R i b c → R i a c)
    (hconv : ∀ i (x : L), 0 ≤ x → Convex ℝ {y : L | 0 ≤ y ∧ R i y x})
    (hmono : ∀ i (x z : L), 0 ≤ x → 0 ≤ z → R i (x + z) x)
    (hclosed : ∀ i (x : L), 0 ≤ x → @IsClosed L (weakDualTopology L) {y | 0 ≤ y ∧ R i y x} ∧
      IsClosed {y : L | 0 ≤ y ∧ R i x y})
    (hproper : ∃ v : L, 0 ≤ v ∧ ∃ V ∈ 𝓝 (0 : L), ∀ i (x : L), 0 ≤ x → ∀ α : ℝ, 0 < α →
      ∀ z ∈ V, 0 ≤ x - α • v + α • z → ¬ R i (x - α • v + α • z) x)
    (hpos : 0 ≤ ∑ i, ω i) (hne : ∑ i, ω i ≠ 0)
    (hcpt : @IsCompact L (weakDualTopology L) (Set.Icc 0 (∑ i, ω i))) :
    ∃ p : L →L[ℝ] ℝ, p ≠ 0 ∧ (∀ x, 0 ≤ x → 0 ≤ p x) ∧ ∃ x : Fin n → L,
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = ∑ i, ω i ∧
      ∀ i, p (x i) = p (ω i) ∧ ∀ y, 0 ≤ y → R i y (x i) → p (ω i) ≤ p y

end

end WantedExt.Economics.ContinuumLargeEconomiesWanted
