/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Incomplete information and repeated games with public monitoring

Statements of the Mertens–Zamir universal type space theorem, the Milgrom–Weber
distributional strategy theorem, the Carlsson–van Damme global games theorem and the
Fudenberg–Levine–Maskin folk theorem with imperfect public monitoring.
-/

set_option autoImplicit false

namespace WantedExt.GameTheory.IncompleteInfoRepeatedMonitoringWanted

open MeasureTheory

-- A space with its topology and the Borel σ-algebra of that topology.
private def WithBorel (X : Type*) : Type _ := X

-- The topology of `X` on `WithBorel X`.
private instance instTopologicalSpaceWithBorel {X : Type*} [TopologicalSpace X] :
    TopologicalSpace (WithBorel X) :=
  inferInstanceAs (TopologicalSpace X)

-- The Borel σ-algebra on `WithBorel X`.
private noncomputable instance instMeasurableSpaceWithBorel {X : Type*} [TopologicalSpace X] :
    MeasurableSpace (WithBorel X) :=
  borel (WithBorel X)

-- `WithBorel X` is a Borel space.
private instance instBorelSpaceWithBorel {X : Type*} [TopologicalSpace X] :
    BorelSpace (WithBorel X) := ⟨rfl⟩

-- The regular Borel probability measures on `X`, with the topology of weak convergence.
private abbrev RegProb (X : Type*) [TopologicalSpace X] : Type _ :=
  {μ : ProbabilityMeasure (WithBorel X) // (μ : Measure (WithBorel X)).Regular}

-- The product of the spaces `T j` over the players `j ≠ i`.
private abbrev Others {ι : Type*} (T : ι → Type*) (i : ι) : Type _ := ∀ j : {j // j ≠ i}, T j

-- The map `id × φ₋ᵢ`.
private def pushPair {ι Θ : Type*} {T T' : ι → Type*} (φ : ∀ j, T j → T' j) (i : ι) :
    WithBorel (Θ × Others T i) → WithBorel (Θ × Others T' i) :=
  fun p => show Θ × Others T' i from
    ((p : Θ × Others T i).1, fun j => φ j ((p : Θ × Others T i).2 j))

-- A morphism of type spaces.
private def IsTypeMorphism {ι Θ : Type*} [TopologicalSpace Θ] {T T' : ι → Type*}
    [∀ i, TopologicalSpace (T i)] [∀ i, TopologicalSpace (T' i)]
    (β : ∀ i, T i → RegProb (Θ × Others T i)) (β' : ∀ i, T' i → RegProb (Θ × Others T' i))
    (φ : ∀ i, T i → T' i) : Prop :=
  (∀ i, Continuous (φ i)) ∧ ∀ i t, ((β' i (φ i t)).1 : Measure (WithBorel (Θ × Others T' i))) =
    Measure.map (pushPair φ i) ((β i t).1 : Measure (WithBorel (Θ × Others T i)))

-- The finite belief-hierarchy levels of every player, as spaces with topologies.
private noncomputable def hierLevel (ι Θ : Type) [TopologicalSpace Θ] :
    ℕ → ι → Σ X : Type, TopologicalSpace X
  | 0 => fun _ => ⟨Θ, inferInstance⟩
  | k + 1 => fun i =>
    letI : ∀ j, TopologicalSpace (hierLevel ι Θ k j).1 := fun j => (hierLevel ι Θ k j).2
    ⟨(hierLevel ι Θ k i).1 × (∀ j : {j // j ≠ i}, RegProb (hierLevel ι Θ k j.1).1),
      inferInstance⟩

-- The level `k` space of player `i`.
private def Level (ι Θ : Type) [TopologicalSpace Θ] (i : ι) (k : ℕ) : Type :=
  (hierLevel ι Θ k i).1

-- The product topology of a level.
private noncomputable instance instTopologicalSpaceLevel (ι Θ : Type) [TopologicalSpace Θ]
    (i : ι) (k : ℕ) : TopologicalSpace (Level ι Θ i k) :=
  (hierLevel ι Θ k i).2

-- A belief hierarchy of player `i`, with the product topology.
private abbrev Hierarchy (ι Θ : Type) [TopologicalSpace Θ] (i : ι) : Type :=
  ∀ k : ℕ, RegProb (Level ι Θ i k)

-- The projection from level `k + 1` to level `k`.
private def levelFstB {ι Θ : Type} [TopologicalSpace Θ] (i : ι) (k : ℕ) :
    WithBorel (Level ι Θ i (k + 1)) → WithBorel (Level ι Θ i k) :=
  fun x => (show Level ι Θ i k × (∀ j : {j // j ≠ i}, RegProb (Level ι Θ j.1 k)) from x).1

-- Coherence of a hierarchy.
private def IsCoherent {ι Θ : Type} [TopologicalSpace Θ] {i : ι} (μ : Hierarchy ι Θ i) :
    Prop :=
  ∀ k, Measure.map (levelFstB (ι := ι) (Θ := Θ) i k)
      ((μ (k + 1)).1 : Measure (WithBorel (Level ι Θ i (k + 1)))) =
    ((μ k).1 : Measure (WithBorel (Level ι Θ i k)))

-- The projection from states and the other players' hierarchies to level `k`.
private def projLevel {ι Θ : Type} [TopologicalSpace Θ] (i : ι) :
    (k : ℕ) → WithBorel (Θ × Others (Hierarchy ι Θ) i) → WithBorel (Level ι Θ i k)
  | 0 => fun p => show Θ from (p : Θ × Others (Hierarchy ι Θ) i).1
  | k + 1 => fun p => show Level ι Θ i k × (∀ j : {j // j ≠ i}, RegProb (Level ι Θ j.1 k)) from
      (projLevel i k p, fun j => (p : Θ × Others (Hierarchy ι Θ) i).2 j k)

-- `ν` extends the hierarchy `μ`.
private def IsExtension {ι Θ : Type} [TopologicalSpace Θ] {i : ι} (μ : Hierarchy ι Θ i)
    (ν : RegProb (Θ × Others (Hierarchy ι Θ) i)) : Prop :=
  ∀ k, Measure.map (projLevel i k)
      (ν.1 : Measure (WithBorel (Θ × Others (Hierarchy ι Θ) i))) =
    ((μ k).1 : Measure (WithBorel (Level ι Θ i k)))

-- The hierarchies under which coherence is certain up to order `n`.
private def commonCertainty (ι Θ : Type) [TopologicalSpace Θ] :
    ℕ → ∀ i, Set (Hierarchy ι Θ i)
  | 0 => fun _ => {μ | IsCoherent μ}
  | n + 1 => fun i => {μ | μ ∈ commonCertainty ι Θ n i ∧ ∀ ν, IsExtension μ ν →
      (ν.1 : Measure (WithBorel (Θ × Others (Hierarchy ι Θ) i)))
        {p | ∀ j, (p : Θ × Others (Hierarchy ι Θ) i).2 j ∈ commonCertainty ι Θ n j.1} = 1}

-- The hierarchies under which coherence is common certainty.
private def tStar (ι Θ : Type) [TopologicalSpace Θ] (i : ι) : Set (Hierarchy ι Θ i) :=
  {μ | ∀ n, μ ∈ commonCertainty ι Θ n i}

-- The universal type space of player `i`.
private abbrev StarType (ι Θ : Type) [TopologicalSpace Θ] (i : ι) : Type :=
  {μ : Hierarchy ι Θ i // μ ∈ tStar ι Θ i}

-- The inclusion of the universal types into the hierarchies.
private def inclStar {ι Θ : Type} [TopologicalSpace Θ] (i : ι) :
    WithBorel (Θ × Others (StarType ι Θ) i) → WithBorel (Θ × Others (Hierarchy ι Θ) i) :=
  fun p => show Θ × Others (Hierarchy ι Θ) i from
    ((p : Θ × Others (StarType ι Θ) i).1, fun j => ((p : Θ × Others (StarType ι Θ) i).2 j).1)

-- The maps to the levels induced by a hierarchy map `φ`.
private def psiOf {ι Θ : Type} [TopologicalSpace Θ] {T : ι → Type}
    (φ : ∀ i, T i → Hierarchy ι Θ i) :
    (k : ℕ) → ∀ i, WithBorel (Θ × Others T i) → WithBorel (Level ι Θ i k)
  | 0 => fun i p => show Θ from (p : Θ × Others T i).1
  | k + 1 => fun i p => show Level ι Θ i k × (∀ j : {j // j ≠ i}, RegProb (Level ι Θ j.1 k)) from
      (psiOf φ k i p, fun j => φ j ((p : Θ × Others T i).2 j) k)

-- `φ` is the recursively induced hierarchy map of the type space `β`.
private def IsHierarchyMap {ι Θ : Type} [TopologicalSpace Θ] {T : ι → Type}
    [∀ i, TopologicalSpace (T i)] (β : ∀ i, T i → RegProb (Θ × Others T i))
    (φ : ∀ i, T i → Hierarchy ι Θ i) : Prop :=
  ∀ i t k, (((φ i t) k).1 : Measure (WithBorel (Level ι Θ i k))) =
    Measure.map (psiOf φ k i) ((β i t).1 : Measure (WithBorel (Θ × Others T i)))

/-- **Mertens–Zamir theorem.** Mertens and Zamir (1985, Section 2, Theorem 2.9; not read;
unverified) state that the universal beliefs space exists and is unique: the coherent belief
hierarchies under which coherence is common certainty form a compact space homeomorphic to the space
of beliefs about the states and the other players' hierarchies, and every type space maps into it by
exactly one belief-preserving map.

The statement to prove here: let $\Theta$ be a nonempty compact Hausdorff space of states and $N$ a
finite set of players. For a topological space $X$, $\Delta(X)$ is the space of regular Borel
probability measures on $X$ with the topology of weak convergence; products carry the product
topology, and $X_{-i} = \prod_{j \ne i} X_j$ for a family of spaces $(X_j)_j$.

- The levels of player $i$ are $X^0_i = \Theta$ and
  $X^{k+1}_i = X^k_i \times \prod_{j \ne i} \Delta(X^k_j)$. A hierarchy of player $i$ is a
  sequence $\mu = (\mu^k)_{k \ge 0}$ with $\mu^k \in \Delta(X^k_i)$; the hierarchies form the
  space $H_i = \prod_k \Delta(X^k_i)$. The hierarchy is coherent if the marginal of
  $\mu^{k+1}$ on $X^k_i$ is $\mu^k$ for every $k$.
- Let $\operatorname{pr}^k \colon \Theta \times H_{-i} \to X^k_i$ be given by
  $\operatorname{pr}^0(\theta, h) = \theta$ and
  $\operatorname{pr}^{k+1}(\theta, h) = (\operatorname{pr}^k(\theta, h), (h^k_j)_{j \ne i})$.
  A measure $\nu \in \Delta(\Theta \times H_{-i})$ extends $\mu$ if the image of $\nu$ under
  $\operatorname{pr}^k$ is $\mu^k$ for every $k$.
- Let $C^0_i$ be the set of coherent hierarchies of $i$, and $C^{n+1}_i$ the set of
  $\mu \in C^n_i$ such that every extension of $\mu$ gives probability one to the set of
  $(\theta, h)$ with $h_j \in C^n_j$ for every $j \ne i$. Put $T^{\ast}_i = \bigcap_n C^n_i$, the
  coherent hierarchies under which coherence is common certainty.
- A type space consists of compact Hausdorff spaces $T_i$ and continuous maps
  $\beta_i \colon T_i \to \Delta(\Theta \times T_{-i})$. A morphism from $(T, \beta)$ to
  $(T', \beta')$ is a family of continuous maps $\varphi_i \colon T_i \to T'_i$ with
  $\beta'_i(\varphi_i(t)) = (\mathrm{id} \times \varphi_{-i})_{\ast} \beta_i(t)$ for all $i$ and
  $t \in T_i$, where $\varphi_{-i}$ applies $\varphi_j$ to each coordinate $j \ne i$. For maps
  $\varphi_i \colon T_i \to H_i$ define $\psi^k_i \colon \Theta \times T_{-i} \to X^k_i$ by
  $\psi^0_i(\theta, t) = \theta$ and
  $\psi^{k+1}_i(\theta, t) = (\psi^k_i(\theta, t), (\varphi_j(t_j)^k)_{j \ne i})$; the family
  $\varphi$ is the induced hierarchy map of $(T, \beta)$ if
  $\varphi_i(t)^k = (\psi^k_i)_{\ast} \beta_i(t)$ for all $i$, $t$ and $k$.

Then:

1. every $H_i$ is Hausdorff and the set of coherent hierarchies of $i$ is compact;
2. there are homeomorphisms from the space of coherent hierarchies of $i$ onto
   $\Delta(\Theta \times H_{-i})$ that send every coherent $\mu$ to an extension of $\mu$, and a
   hierarchy has at most one extension;
3. every $T^{\ast}_i$ is nonempty and compact;
4. there are homeomorphisms $\beta^{\ast}_i \colon T^{\ast}_i \to \Delta(\Theta \times
   T^{\ast}_{-i})$ such that the image of $\beta^{\ast}_i(\mu)$ under the inclusion into
   $\Theta \times H_{-i}$ followed by $\operatorname{pr}^k$ is $\mu^k$ for every $k$, with the
   following universal property: for every type space $(T, \beta)$ there is exactly one morphism
   into $(T^{\ast}, \beta^{\ast})$; every such morphism, viewed as a family of maps into the
   $H_i$, is the induced hierarchy map of $(T, \beta)$; and $(T, \beta)$ has at most one induced
   hierarchy map.

Sources: Jean-François Mertens and Shmuel Zamir, *Formulation of Bayesian analysis for games
with incomplete information*, *International Journal of Game Theory* 14(1):1–29, 1985,
https://doi.org/10.1007/bf01770224, Section 2, Theorem 2.9 (existence and uniqueness of the
universal beliefs space) (not read; unverified). -/
public theorem_wanted mertens_zamir_universal_type_space {ι : Type} [Fintype ι] [DecidableEq ι]
    (Θ : Type) [TopologicalSpace Θ] [CompactSpace Θ] [T2Space Θ] [Nonempty Θ] :
    (∀ i, T2Space (Hierarchy ι Θ i) ∧ IsCompact {μ : Hierarchy ι Θ i | IsCoherent μ}) ∧
    (∃ E : ∀ i, {μ : Hierarchy ι Θ i // IsCoherent μ} ≃ₜ
        RegProb (Θ × Others (Hierarchy ι Θ) i),
      ∀ i μ, IsExtension μ.1 (E i μ)) ∧
    (∀ (i : ι) (μ : Hierarchy ι Θ i) (ν ν' : RegProb (Θ × Others (Hierarchy ι Θ) i)),
      IsExtension μ ν → IsExtension μ ν' → ν = ν') ∧
    (∀ i, (tStar ι Θ i).Nonempty ∧ IsCompact (tStar ι Θ i)) ∧
    ∃ e : ∀ i, StarType ι Θ i ≃ₜ RegProb (Θ × Others (StarType ι Θ) i),
      (∀ i μ k, Measure.map
          (fun p : WithBorel (Θ × Others (StarType ι Θ) i) => projLevel i k (inclStar i p))
          ((e i μ).1 : Measure (WithBorel (Θ × Others (StarType ι Θ) i))) =
        ((μ.1 k).1 : Measure (WithBorel (Level ι Θ i k)))) ∧
      ∀ (T : ι → Type) (_ : ∀ i, TopologicalSpace (T i)), (∀ i, CompactSpace (T i)) →
        (∀ i, T2Space (T i)) → ∀ β : ∀ i, T i → RegProb (Θ × Others T i),
          (∀ i, Continuous (β i)) →
          (∃! φ : ∀ i, T i → StarType ι Θ i, IsTypeMorphism β (fun i t => e i t) φ) ∧
          (∀ φ : ∀ i, T i → StarType ι Θ i, IsTypeMorphism β (fun i t => e i t) φ →
            IsHierarchyMap β fun i t => (φ i t).1) ∧
          ∀ φ φ' : ∀ i, T i → Hierarchy ι Θ i,
            IsHierarchyMap β φ → IsHierarchyMap β φ' → φ = φ'

-- The expected payoff of player `i` under the strategies `τ`.
private noncomputable def distPayoff {ι T₀ : Type*} [Fintype ι] {T A : ι → Type*}
    [MeasurableSpace T₀] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (A i)]
    (η : Measure (T₀ × ∀ i, T i)) (u : ι → (∀ i, A i) → T₀ × (∀ i, T i) → ℝ)
    (τ : ∀ i, T i → ProbabilityMeasure (A i)) (i : ι) : ℝ :=
  integral η fun t => integral (Measure.pi fun j => (τ j (t.2 j) : Measure (A j))) fun a =>
    u i a t

-- Measurability of a strategy.
private def IsMeasurableStrategy {T A : Type*} [MeasurableSpace T] [MeasurableSpace A]
    (τ : T → ProbabilityMeasure A) : Prop :=
  ∀ B : Set A, MeasurableSet B → Measurable fun t => τ t B

-- Equilibrium in distributional strategies.
private def IsDistEquilibrium {ι T₀ : Type*} [Fintype ι] [DecidableEq ι] {T A : ι → Type*}
    [MeasurableSpace T₀] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (A i)]
    (η : Measure (T₀ × ∀ i, T i)) (u : ι → (∀ i, A i) → T₀ × (∀ i, T i) → ℝ)
    (τ : ∀ i, T i → ProbabilityMeasure (A i)) : Prop :=
  (∀ i, IsMeasurableStrategy (τ i)) ∧ ∀ i (τ' : T i → ProbabilityMeasure (A i)),
    IsMeasurableStrategy τ' → distPayoff η u (Function.update τ i τ') i ≤ distPayoff η u τ i

/-- **Milgrom–Weber theorem.** Milgrom and Weber (1985, Section 3, Theorem 1, p. 626, with
conditions R1 and R2, and Section 5, Theorem 4, p. 630; not read; unverified) state that a game of
incomplete information with equicontinuous payoffs and absolutely continuous information has an
equilibrium in distributional strategies, and that, when moreover the common component and the
action sets are finite, the private types are atomless and conditionally independent given the
common component, and every payoff depends only on the common component and the own type, there is
such an equilibrium in pure strategies.

The statement to prove here: let $N$ be a finite set of players. Let $T_0$ and every $T_i$,
$i \in N$, be complete separable metric spaces, and every action space $A_i$ a nonempty compact
metric space, all with their Borel $\sigma$-algebras; put $T = T_0 \times \prod_i T_i$ and
$A = \prod_i A_i$, with the product $\sigma$-algebras. Let $\eta$ be a probability measure on $T$
(the common prior), and let $u_i \colon A \times T \to \mathbb{R}$ be payoffs that are bounded and
jointly measurable on $A \times T$. Let $\eta_0$ and $\eta_i$ be the marginals of $\eta$ on $T_0$
and on $T_i$.

A strategy of player $i$ is a map $\tau_i$ from $T_i$ to the Borel probability measures on
$A_i$ such that $t_i \mapsto \tau_i(t_i)(B)$ is measurable for every Borel set $B \subseteq A_i$;
together with $\eta_i$ it defines the distributional strategy of $i$, the joint distribution of
type and action. The payoff of player $i$ is
$U_i(\tau) = \int_T \int_A u_i(a, t) \, d\big(\textstyle\bigotimes_j \tau_j(t_j)\big)(a) \,
d\eta(t)$, and $\tau$ is an equilibrium in distributional strategies if
$U_i(\tau'_i, \tau_{-i}) \le U_i(\tau)$ for every player $i$ and every strategy $\tau'_i$.

Suppose the payoffs are equicontinuous, that is, for every player $i$ the family of functions
$a \mapsto u_i(a, t)$ on $A$, $t \in T$, is equicontinuous, and that the information is
absolutely continuous, that is, $\eta$ is absolutely continuous with respect to
$\eta_0 \otimes \bigotimes_i \eta_i$. Then:

1. there is an equilibrium in distributional strategies;
2. if moreover $T_0$ and every $A_i$ are finite, every $\eta_i$ is atomless, the types are
   conditionally independent given $t_0$, in the sense that
   $\eta(\lbrace t_0 \rbrace \times \prod_i B_i) \, \eta(\lbrace t_0 \rbrace \times
   \prod_i T_i)^{n} = \eta(\lbrace t_0 \rbrace \times \prod_i T_i) \prod_i
   \eta(\lbrace t_0 \rbrace \times \lbrace t : t_i \in B_i \rbrace)$ for every $t_0 \in T_0$
   and all Borel sets $B_i \subseteq T_i$, where $n = |N|$, and every $u_i(a, t)$ depends on $t$
   only through $(t_0, t_i)$, then there are measurable pure strategies
   $\alpha_i \colon T_i \to A_i$ whose point-mass strategies $t_i \mapsto \delta_{\alpha_i(t_i)}$
   form an equilibrium in distributional strategies.

Sources: Paul R. Milgrom and Robert J. Weber, *Distributional Strategies for Games with
Incomplete Information*, *Mathematics of Operations Research* 10(4):619–632, 1985,
https://doi.org/10.1287/moor.10.4.619, Section 3, Theorem 1 (Existence Theorem), p. 626, with
conditions R1 and R2 (clause 1), and Section 5, Theorem 4 (Purification Theorem), p. 630
(clause 2) (not read; unverified). Representing a distributional strategy by its conditional
action distributions $\tau_i$ and writing conditional independence as the product identity
above are this formalization's own formulation. -/
public theorem_wanted milgrom_weber_distributional_strategy_existence {ι : Type*} [Fintype ι]
    [DecidableEq ι] (T₀ : Type*) (T A : ι → Type*) [MetricSpace T₀] [CompleteSpace T₀]
    [TopologicalSpace.SeparableSpace T₀] [MeasurableSpace T₀] [BorelSpace T₀]
    [∀ i, MetricSpace (T i)] [∀ i, CompleteSpace (T i)]
    [∀ i, TopologicalSpace.SeparableSpace (T i)] [∀ i, MeasurableSpace (T i)]
    [∀ i, BorelSpace (T i)] [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    (η : ProbabilityMeasure (T₀ × ∀ i, T i)) (u : ι → (∀ i, A i) → T₀ × (∀ i, T i) → ℝ) :
    (∀ i, Measurable fun p : (∀ j, A j) × (T₀ × ∀ j, T j) => u i p.1 p.2) →
    (∀ i, ∃ M, ∀ a t, |u i a t| ≤ M) →
    (∀ i, Equicontinuous fun t => fun a => u i a t) →
    ∀ (η₀ : ProbabilityMeasure T₀) (ηs : ∀ i, ProbabilityMeasure (T i)),
      (η : Measure (T₀ × ∀ i, T i)).map Prod.fst = η₀ →
      (∀ i, (η : Measure (T₀ × ∀ i, T i)).map (fun p => p.2 i) = ηs i) →
      (η : Measure (T₀ × ∀ i, T i)) ≪
        (η₀ : Measure T₀).prod (Measure.pi fun i => (ηs i : Measure (T i))) →
      (∃ τ, IsDistEquilibrium (η : Measure (T₀ × ∀ i, T i)) u τ) ∧
      (Finite T₀ → (∀ i, Finite (A i)) → (∀ i, NoAtoms (ηs i : Measure (T i))) →
        (∀ (t₀ : T₀) (B : ∀ i, Set (T i)), (∀ i, MeasurableSet (B i)) →
          η ({t₀} ×ˢ Set.univ.pi B) * η ({t₀} ×ˢ Set.univ) ^ Fintype.card ι =
            η ({t₀} ×ˢ Set.univ) * ∏ i, η ({t₀} ×ˢ {t | t i ∈ B i})) →
        (∀ i a t t', t.1 = t'.1 → t.2 i = t'.2 i → u i a t = u i a t') →
        ∃ α : ∀ i, T i → A i, (∀ i, Measurable (α i)) ∧
          IsDistEquilibrium (η : Measure (T₀ × ∀ i, T i)) u
            fun i t => ⟨Measure.dirac (α i t), inferInstance⟩)

-- The payoff of player `i` playing `c` against `d` in the 2 × 2 game `g`.
private def gpay (g : Fin 2 → Fin 2 → Fin 2 → ℝ) (i c d : Fin 2) : ℝ :=
  if i = 0 then g 0 c d else g 1 d c

-- `(a, a)` is a strict Nash equilibrium.
private def IsStrictAA (g : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop :=
  g 0 1 0 < g 0 0 0 ∧ g 1 0 1 < g 1 0 0

-- `(b, b)` is a strict Nash equilibrium.
private def IsStrictBB (g : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop :=
  g 0 0 1 < g 0 1 1 ∧ g 1 1 0 < g 1 1 1

-- The strict risk-dominance inequality for `(a, a)`.
private def RiskDominatesAA (g : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop :=
  (g 0 1 1 - g 0 0 1) * (g 1 1 1 - g 1 1 0) < (g 0 0 0 - g 0 1 0) * (g 1 0 0 - g 1 0 1)

-- Mixed Nash equilibrium of the 2 × 2 game, `p` and `q` being the probabilities of `a`.
private def IsNash2 (g : Fin 2 → Fin 2 → Fin 2 → ℝ) (p q : ℝ) : Prop :=
  let U : Fin 2 → ℝ → ℝ → ℝ := fun k x y => x * y * g k 0 0 + x * (1 - y) * g k 0 1 +
    (1 - x) * y * g k 1 0 + (1 - x) * (1 - y) * g k 1 1
  p ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, U 0 x q ≤ U 0 p q) ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1, U 1 p y ≤ U 1 p q

-- The unnormalized interim payoff in the global game.
private noncomputable def ggInterim (φ : (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ)
    (f : Fin 2 → (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ) (ε : ℝ) (i : Fin 2)
    (x : Fin 2 → Fin 2 → Fin 2 → ℝ) (c : Fin 2) (s : (Fin 2 → Fin 2 → Fin 2 → ℝ) → Fin 2) :
    ℝ :=
  ∫ g, ∫ e, φ g * f i (ε⁻¹ • (x - g)) * f i.rev e * gpay g i c (s (g + ε • e))

-- The strategies surviving `k` rounds of iterated strict dominance in the global game.
private def ggSurvivors (φ : (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ)
    (f : Fin 2 → (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ) (ε : ℝ) :
    ℕ → Fin 2 → Set ((Fin 2 → Fin 2 → Fin 2 → ℝ) → Fin 2)
  | 0 => fun _ => {s | Measurable s}
  | k + 1 => fun i => {s | s ∈ ggSurvivors φ f ε k i ∧ ∀ x, ¬ ∀ s' ∈ ggSurvivors φ f ε k i.rev,
      ggInterim φ f ε i x (s x) s' < ggInterim φ f ε i x (s x).rev s'}

/-- **Carlsson–van Damme theorem.** Carlsson and van Damme (1993, Section 2, pp. 993–994, and
Section 3, Theorem, p. 996; not read; unverified) state that in a two-player global game with two
actions per player, when the observed game has a risk-dominant strict equilibrium and is joined,
through suitable games, to a game in which that equilibrium action is strictly dominant, then for
small enough noise every strategy that survives iterated strict dominance plays the risk-dominant
equilibrium action at that observation.

The statement to prove here: two players $i \in \lbrace 1, 2 \rbrace$ each choose an action $a$ or
$b$, and $j$ denotes the other player. A game is a payoff vector $g \in \mathbb{R}^8$,
$g_i(c_1, c_2)$ being the payoff of player $i$ at the action profile $(c_1, c_2)$. The profile
$(a, a)$ is a strict Nash equilibrium of $g$ if $g_1(b, a) < g_1(a, a)$ and $g_2(a, b) < g_2(a, a)$,
and $(b, b)$ is one if $g_1(a, b) < g_1(b, b)$ and $g_2(b, a) < g_2(b, b)$. The profile $(a, a)$
strictly risk-dominates $(b, b)$ in $g$ if $\big(g_1(b, b) - g_1(a, b)\big)\big(g_2(b, b) - g_2(b,
a)\big) < \big(g_1(a, a) - g_1(b, a)\big)\big(g_2(a, a) - g_2(a, b)\big)$; this inequality is read
for every game, also where $(b, b)$ is not a strict equilibrium. A mixed Nash equilibrium of $g$ is
a pair $(p, q) \in [0, 1]^2$ of probabilities of $a$ for players $1$ and $2$ that are best replies
to each other in the expected payoffs.

Let $U \subseteq \mathbb{R}^8$ be bounded, open and connected. Let the prior density
$\varphi \colon \mathbb{R}^8 \to \mathbb{R}$ be positive on $U$, zero outside $U$, bounded,
continuously differentiable on $U$ and of Lebesgue integral $1$. For each player $i$ let the
noise density $f_i \colon \mathbb{R}^8 \to \mathbb{R}$ be continuous and nonnegative, vanish
outside a bounded set, and have integral $1$. For $\varepsilon > 0$ the global game
$G(\varepsilon)$ draws the true game $g$ with density $\varphi$ and independent noise vectors
$e_1, e_2$ with densities $f_1, f_2$; player $i$ observes $x_i = g + \varepsilon e_i$, a
strategy of player $i$ is a measurable map from observations in $\mathbb{R}^8$ to
$\lbrace a, b \rbrace$, and the players receive the payoffs of $g$. Against a strategy $s'$ of
player $j$, the interim payoff of action $c$ for player $i$ at the observation $x$ is
$\int \int \varphi(g) \, f_i\big(\varepsilon^{-1}(x - g)\big) \, f_j(e) \,
g_i\big(c, s'(g + \varepsilon e)\big) \, de \, dg$, with $g_i(c, d)$ the payoff of $i$ when $i$
plays $c$ and $j$ plays $d$. Iterated strict dominance starts from all strategies and, at each
round, keeps those strategies of player $i$ whose action at no observation $x$ has a strictly
smaller interim payoff than the other action against every surviving strategy of player $j$.

Suppose $g^{\ast} \in U$ has strict equilibria $(a, a)$ and $(b, b)$, and $(a, a)$ strictly
risk-dominates $(b, b)$ in $g^{\ast}$. Suppose there is a path $\gamma$ continuous on
$[0, 1]$ with $\gamma(0) = g^{\ast}$ such that for every $t \in [0, 1]$ the game $\gamma(t)$
lies in $U$, has $(a, a)$ as a strict equilibrium, and either has $(p, q) = (1, 1)$ as its only
mixed Nash equilibrium or satisfies the risk-dominance inequality, and such that in $\gamma(1)$
the action $a$ is strictly dominant for both players. Then there is $\bar \varepsilon > 0$ such
that for every $\varepsilon \in (0, \bar \varepsilon)$ every strategy of either player that
survives every round of iterated strict dominance in $G(\varepsilon)$ plays $a$ at the
observation $g^{\ast}$.

Sources: Hans Carlsson and Eric van Damme, *Global Games and Equilibrium Selection*,
*Econometrica* 61(5):989–1018, 1993, https://doi.org/10.2307/2951491, Section 2, risk
dominance (2.1) and the sets of games where an equilibrium is strict, dominance solvable or
risk-dominant, pp. 993–994, and Section 3, Theorem, p. 996 (not read; unverified). The interim
payoff above is unnormalized, that is, it omits division by the density of the observation,
which does not change any comparison of actions; this is this formalization's own
formulation. -/
public theorem_wanted carlsson_van_damme_global_games_selection
    (U : Set (Fin 2 → Fin 2 → Fin 2 → ℝ)) (φ : (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ)
    (f : Fin 2 → (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ) (gs : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    Bornology.IsBounded U → IsOpen U → IsConnected U →
    (∀ g ∉ U, φ g = 0) → (∀ g ∈ U, 0 < φ g) → BddAbove (Set.range φ) → ContDiffOn ℝ 1 φ U →
    ∫ g, φ g = 1 →
    (∀ i, Continuous (f i) ∧ (∀ e, 0 ≤ f i e) ∧ Bornology.IsBounded {e | f i e ≠ 0} ∧
      ∫ e, f i e = 1) →
    gs ∈ U → IsStrictAA gs → IsStrictBB gs → RiskDominatesAA gs →
    (∃ γ : ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = gs ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U ∧ IsStrictAA (γ t) ∧
        ((∀ p q, IsNash2 (γ t) p q → p = 1 ∧ q = 1) ∨ RiskDominatesAA (γ t))) ∧
      (∀ d, γ 1 0 1 d < γ 1 0 0 d) ∧ ∀ r, γ 1 1 r 1 < γ 1 1 r 0) →
    ∃ εb > 0, ∀ ε ∈ Set.Ioo 0 εb, ∀ i, ∀ s, (∀ k, s ∈ ggSurvivors φ f ε k i) → s gs = 0

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

-- The signal distribution under the mixed profile `α`.
private def sigProb (π : (∀ i, A i) → Y → ℝ) (α : ∀ i, A i → ℝ) (y : Y) : ℝ :=
  ∑ a, (∏ i, α i (a i)) * π a y

-- The expected stage payoff under the mixed profile `α`.
private def stagePayoff (π : (∀ i, A i) → Y → ℝ) (r : ∀ i, A i → Y → ℝ) (α : ∀ i, A i → ℝ)
    (i : ι) : ℝ :=
  ∑ a, (∏ j, α j (a j)) * ∑ y, π a y * r i (a i) y

-- The pure action profile `a` as a mixed profile.
private def pureProfile (a : ∀ i, A i) : ∀ i, A i → ℝ := fun i x => if x = a i then 1 else 0

-- The probability of the new signals `l` (newest first) after the public history `h`.
private def pathProb (π : (∀ i, A i) → Y → ℝ) (σ : List Y → ∀ i, A i → ℝ) (h : List Y) :
    List Y → ℝ
  | [] => 1
  | y :: l => pathProb π σ h l * sigProb π (σ (l ++ h)) y

-- The normalized discounted continuation value of a public strategy after `h`.
private noncomputable def contValue (π : (∀ i, A i) → Y → ℝ) (r : ∀ i, A i → Y → ℝ) (δ : ℝ)
    (σ : List Y → ∀ i, A i → ℝ) (h : List Y) (i : ι) : ℝ :=
  (1 - δ) * ∑' t : ℕ, δ ^ t * ∑ w : Fin t → Y,
    pathProb π σ h (List.ofFn w) * stagePayoff π r (σ (List.ofFn w ++ h)) i

-- The perfect public equilibrium payoffs.
private def ppePayoffs (π : (∀ i, A i) → Y → ℝ) (r : ∀ i, A i → Y → ℝ) (δ : ℝ) :
    Set (ι → ℝ) :=
  {v | ∃ σ : List Y → ∀ i, A i → ℝ, (∀ h i, σ h i ∈ stdSimplex ℝ (A i)) ∧
    (∀ h i (σ' : List Y → A i → ℝ), (∀ h', σ' h' ∈ stdSimplex ℝ (A i)) →
      contValue π r δ (fun h' => Function.update (σ h') i (σ' h')) h i ≤
        contValue π r δ σ h i) ∧ v = fun i => contValue π r δ σ [] i}

-- The feasible and strictly individually rational payoffs.
private def feasibleIR (π : (∀ i, A i) → Y → ℝ) (r : ∀ i, A i → Y → ℝ) : Set (ι → ℝ) :=
  {v | v ∈ convexHull ℝ (Set.range fun a => fun i => stagePayoff π r (pureProfile a) i) ∧
    ∀ i, sInf ((fun α => sSup (Set.range fun x : A i =>
      stagePayoff π r (Function.update α i (fun z => if z = x then 1 else 0)) i)) ''
        {α : ∀ j, A j → ℝ | ∀ j, α j ∈ stdSimplex ℝ (A j)}) < v i}

/-- **Fudenberg–Levine–Maskin folk theorem.** Fudenberg, Levine and Maskin (1994, Section 3,
Theorem 3.1, and Section 5, Theorem 5.1; not read; unverified) state that every smooth set of
locally self-decomposable payoff vectors consists of perfect public equilibrium payoffs for all
discount factors near $1$, and that, under individual and pairwise full rank and when the feasible
and strictly individually rational payoffs have full dimension, every smooth set in the interior of
those payoffs, and hence every interior payoff vector, is a perfect public equilibrium payoff for
all discount factors near $1$.

The statement to prove here: consider a stage game with a finite set $N$ of players, finite action
sets $A_i$, $A = \prod_i A_i$, a finite set $Y$ of public signals, signal distributions
$\pi(\cdot \mid a)$ on $Y$ for $a \in A$ (nonnegative and summing to $1$), and ex post payoffs
$r_i(a_i, y)$. Mixed actions are probability vectors $\alpha_i$ on $A_i$; for a mixed profile
$\alpha$, $\pi(y \mid \alpha) = \sum_a \prod_i \alpha_i(a_i) \, \pi(y \mid a)$ and the expected
stage payoff is $u_i(\alpha) = \sum_a \prod_j \alpha_j(a_j) \sum_y \pi(y \mid a) \, r_i(a_i, y)$;
$(x, \alpha_{-i})$ is the profile in which player $i$ plays the action $x$ and the others play
$\alpha$.

- A profile $\alpha$ has individual full rank for player $i$ if the vectors
  $\pi(\cdot \mid x, \alpha_{-i})$, $x \in A_i$, are linearly independent; here this is required
  at every pure profile $a$ for every player $i$.
- A mixed profile $\alpha$ has pairwise full rank for $i \ne j$ if the vectors
  $\pi(\cdot \mid x, \alpha_{-i})$, $x \in A_i$, and $\pi(\cdot \mid x', \alpha_{-j})$,
  $x' \in A_j$, together span a space of dimension $|A_i| + |A_j| - 1$.
- $V^{\ast}$ is the set of feasible and strictly individually rational payoffs: the vectors $v$
  in the convex hull of $\lbrace u(a) : a \in A \rbrace$ with
  $v_i > \inf_{\alpha} \max_{x \in A_i} u_i(x, \alpha_{-i})$ for every $i$, the infimum taken
  over mixed profiles $\alpha$.
- In the repeated game with discount factor $\delta$, a public strategy profile $\sigma$
  assigns a mixed profile $\sigma(h)$ to every public history $h$, a finite sequence of
  signals. After $h$, the signals of the next $t$ periods are $w_1, \dots, w_t$ with
  probability $P_{\sigma}(w \mid h) = \prod_{k=1}^{t} \pi(w_k \mid \sigma(h w_1 \cdots
  w_{k-1}))$, and the continuation value of player $i$ is
  $(1 - \delta) \sum_{t \ge 0} \delta^t \sum_{w \in Y^t} P_{\sigma}(w \mid h) \,
  u_i(\sigma(h w))$. $E(\delta)$ is the set of payoff vectors of perfect public equilibria: the
  vectors of continuation values after the empty history of public strategy profiles $\sigma$
  such that after every public history no player $i$ raises its continuation value by
  switching to another public strategy.

Suppose every pure profile has individual full rank for every player, every pair $i \ne j$ has a
mixed profile of pairwise full rank, and the affine span of $V^{\ast}$ is all of
$\mathbb{R}^N$. Then:

1. for every closed convex set $W$ with nonempty interior contained in the interior of
   $V^{\ast}$ that is smooth, in the sense that $W = \lbrace v : F(v) \le 0 \rbrace$ for a twice
   continuously differentiable function $F$ whose derivative is nonzero wherever $F(v) = 0$,
   there is $\underline{\delta} < 1$ with $W \subseteq E(\delta)$ for every
   $\delta \in (\underline{\delta}, 1)$;
2. for every $v$ in the interior of $V^{\ast}$ there is $\underline{\delta} < 1$ with
   $v \in E(\delta)$ for every $\delta \in (\underline{\delta}, 1)$.

Sources: Drew Fudenberg, David Levine, and Eric Maskin, *The Folk Theorem with Imperfect Public
Information*, *Econometrica* 62(5):997–1039, 1994, https://doi.org/10.2307/2951505, Section 3,
Theorem 3.1 (smooth sets of locally self-decomposable payoffs lie in $E(\delta)$ for $\delta$
near $1$), and Section 5, Theorem 5.1 (the folk theorem under individual and pairwise full rank,
clauses 1 and 2) (not read; unverified). The description of a smooth set by a defining function
$F$ is this formalization's own formulation. -/
public theorem_wanted fudenberg_levine_maskin_imperfect_public_folk_theorem
    (π : (∀ i, A i) → Y → ℝ) (r : ∀ i, A i → Y → ℝ) :
    (∀ a y, 0 ≤ π a y) → (∀ a, ∑ y, π a y = 1) →
    (∀ (a : ∀ i, A i) (i : ι),
      LinearIndependent ℝ fun x : A i => fun y => π (Function.update a i x) y) →
    (∀ i j, i ≠ j → ∃ α : ∀ k, A k → ℝ, (∀ k, α k ∈ stdSimplex ℝ (A k)) ∧
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range (fun x : A i => fun y => sigProb π
          (Function.update α i (fun z => if z = x then 1 else 0)) y) ∪
        Set.range (fun x : A j => fun y => sigProb π
          (Function.update α j (fun z => if z = x then 1 else 0)) y))) =
        Fintype.card (A i) + Fintype.card (A j) - 1) →
    affineSpan ℝ (feasibleIR π r) = ⊤ →
    (∀ (W : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ), IsClosed W → Convex ℝ W →
      W ⊆ interior (feasibleIR π r) → (interior W).Nonempty → W = {v | F v ≤ 0} →
      ContDiff ℝ 2 F → (∀ v, F v = 0 → fderiv ℝ F v ≠ 0) →
      ∃ δ₀ < 1, ∀ δ ∈ Set.Ioo δ₀ 1, W ⊆ ppePayoffs π r δ) ∧
    ∀ v ∈ interior (feasibleIR π r), ∃ δ₀ < 1, ∀ δ ∈ Set.Ioo δ₀ 1, v ∈ ppePayoffs π r δ

end WantedExt.GameTheory.IncompleteInfoRepeatedMonitoringWanted
