/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation

/-!
# Rolling a time-series graph

A relation on variable–time pairs can be projected to a directed graph on variables at a
specified maximum delay. For neural activity this is the graph operation underlying the rolled
causal functional connectome. We prove the acyclicity criterion, recover the union of the
input sets, and describe rolling after graph surgery. The structural equations and the local
Markov requirement are separate predicates; the graph results make no probabilistic claim.

## References

* [R. Biswas and E. Shlizerman, *Statistical perspective on functional and causal neural
  connectomics: the Time-Aware PC algorithm* (Definition 1, Eq. (5), Theorem 1 and
  Corollary 5.1)][biswas2022timeaware] (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels.TimeSeries

open MeasureTheory ProbabilityTheory Relation

variable {V : Type*} {T : ℕ}

/-- Nodes of the unrolled graph: a variable in $V$ and an observation time from $0$ to $T$
inclusive. -/
abbrev Node (V : Type*) (T : ℕ) := V × Fin (T + 1)

/-- An interaction from $x$ to $y$ has nonnegative delay at most $τ$ time steps. An interaction
of a variable with itself must have strictly positive delay. -/
def InWindow (τ : ℕ) (x y : Node V T) : Prop :=
  x.2 ≤ y.2 ∧ y.2.val ≤ x.2.val + τ ∧ (x.1 = y.1 → x.2 < y.2)

/-- **Rolled graph.** For a relation $G$ on variable–time pairs and a natural delay bound $τ$,
there is an edge from $u$ to $v$ if some edge of $G$ from $(u,s)$ to $(v,t)$ has
$s ≤ t ≤ s + τ$, with $s < t$ for $u = v$. Cycles and delayed self-loops are allowed.

Source: [R. Biswas and E. Shlizerman, *Statistical perspective on functional and causal neural
connectomics: the Time-Aware PC algorithm* (Definition 1)][biswas2022timeaware]
(not read; unverified) -/
def rolled (G : Node V T → Node V T → Prop) (τ : ℕ) (u v : V) : Prop :=
  ∃ s t, G (u, s) (v, t) ∧ InWindow τ (u, s) (v, t)

/-- Increasing the delay bound preserves every edge of the rolled graph of any relation $G$
on variable–time pairs. -/
theorem rolled_mono (G : Node V T → Node V T → Prop) : Monotone (rolled G) := by
  rintro τ σ h u v ⟨s, t, e, hst, hτ, hself⟩
  exact ⟨s, t, e, hst, hτ.trans (Nat.add_le_add_left h _), hself⟩

/-- A relation on variable–time pairs with no backward edges and no directed cycle within
any one time slice has no directed cycle. -/
theorem acyclic_of_slices {G : Node V T → Node V T → Prop}
    (ht : ∀ x y, G x y → x.2 ≤ y.2)
    (hs : ∀ t v, ¬TransGen (fun u w => G (u, t) (w, t)) v v)
    (x : Node V T) : ¬TransGen G x x := by
  have path {y : Node V T} (h : TransGen G x y) :
      x.2 ≤ y.2 ∧ (x.2 = y.2 → TransGen (fun u w => G (u, x.2) (w, x.2)) x.1 y.1) := by
    induction h with
    | @single z e =>
      refine ⟨ht _ _ e, fun he => .single ?_⟩
      simpa only [← he] using (show G (x.1, x.2) (z.1, z.2) from e)
    | @tail y z _ e ih =>
      have hyz := ht _ _ e
      refine ⟨ih.1.trans hyz, fun he => ?_⟩
      have hxy := le_antisymm ih.1 (hyz.trans_eq he.symm)
      apply (ih.2 hxy).tail
      simpa only [← hxy, ← he] using (show G (y.1, y.2) (z.1, z.2) from e)
  exact fun h => hs x.2 x.1 ((path h).2 rfl)

variable {p : Node V T → ℕ} (input : (y : Node V T) → Fin (p y) → Node V T)

/-- The unrolled input graph has exactly the listed inputs of each node as its parents.
The finite list length may vary by node, including zero at roots. -/
def inputGraph (x y : Node V T) : Prop := ∃ i, input y i = x

/-- If every listed input lies in the delay window, the parents of $v$ in the rolled input
graph are precisely the variables listed at some observation time for $v$. Repeated inputs
and time-dependent input lists are allowed. -/
theorem rolled_inputGraph {τ : ℕ} (hw : ∀ y i, InWindow τ (input y i) y) (u v : V) :
    rolled (inputGraph input) τ u v ↔ ∃ t i, (input (v, t) i).1 = u := by
  constructor
  · rintro ⟨s, t, ⟨i, hi⟩, _⟩
    exact ⟨t, i, congrArg Prod.fst hi⟩
  · rintro ⟨t, i, rfl⟩
    exact ⟨(input (v, t) i).2, t, ⟨i, rfl⟩, hw _ _⟩

variable (G : Node V T → Node V T → Prop) (S : Set V)

/-- Ablation of a set $S$ of variables deletes exactly the unrolled edges with at least one
endpoint in $S$ at any time. -/
def ablate (x y : Node V T) : Prop := G x y ∧ x.1 ∉ S ∧ y.1 ∉ S

/-- At every delay bound, rolling after ablation of $S$ keeps exactly the original rolled
edges whose endpoints both lie outside $S$. -/
theorem rolled_ablate (τ : ℕ) (u v : V) :
    rolled (ablate G S) τ u v ↔ rolled G τ u v ∧ u ∉ S ∧ v ∉ S := by
  constructor
  · rintro ⟨s, t, ⟨e, hu, hv⟩, hw⟩
    exact ⟨⟨s, t, e, hw⟩, hu, hv⟩
  · rintro ⟨⟨s, t, e, hw⟩, hu, hv⟩
    exact ⟨s, t, ⟨e, hu, hv⟩, hw⟩

/-- Control of the variables in $S$ at times in $I$ cuts exactly the incoming edges of
those variable–time pairs. -/
def control (I : Set (Fin (T + 1))) (x y : Node V T) : Prop :=
  G x y ∧ ¬(y.1 ∈ S ∧ y.2 ∈ I)

/-- After control of $S$ during $I$, an edge into $v$ survives rolling at delay $τ$ exactly
when it has an original witness in the window and either $v$ is outside $S$ or that witness
arrives outside $I$. -/
theorem rolled_control (I : Set (Fin (T + 1))) (τ : ℕ) (u v : V) :
    rolled (control G S I) τ u v ↔
      ∃ s t, G (u, s) (v, t) ∧ InWindow τ (u, s) (v, t) ∧ (v ∉ S ∨ t ∉ I) := by
  simp only [rolled, control, not_and_or, and_assoc, and_comm, and_left_comm]

variable {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
  (μ : Measure Ω) (X : Node V T → Ω → A)

/-- Structural time-series equations on a probability space with measurable activities $X$,
mutually independent measurable noises $ε$, and a measurable response $g$ at each node.
Every node has at least one listed input, all in the delay window. The equations hold
pointwise. We separately require acyclicity of each time slice of the input graph. Positive
arity excludes roots; the graph operations themselves also apply to systems with roots.

Source: [R. Biswas and E. Shlizerman, *Statistical perspective on functional and causal neural
connectomics: the Time-Aware PC algorithm* (Eq. (5))][biswas2022timeaware] (not read; unverified) -/
def IsStructuralSeries (τ : ℕ) (ε : Node V T → Ω → E)
    (g : (y : Node V T) → ((Fin (p y) → A) × E) → A) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ y, Measurable (X y)) ∧ (∀ y, Measurable (ε y)) ∧
  iIndepFun ε μ ∧ (∀ y, Measurable (g y)) ∧ (∀ y, 1 ≤ p y) ∧
  (∀ y i, InWindow τ (input y i) y) ∧
  (∀ t v, ¬TransGen (fun u w => inputGraph input (u, t) (w, t)) v v) ∧
  ∀ y ω, X y ω = g y ((fun i => X (input y i) ω), ε y ω)

/-- An unrolled causal graph for measurable activities $X$ under probability measure $μ$ is
acyclic, has no backward edges and satisfies the directed local Markov property. Given the
parent activities, each activity is conditionally independent of the joint activities at
its other non-descendants. Conditional probabilities of events factor almost surely. -/
def IsUnrolledCausalGraph : Prop :=
  IsProbabilityMeasure μ ∧ (∀ y, Measurable (X y)) ∧
  (∀ x y, G x y → x.2 ≤ y.2) ∧ (∀ x, ¬TransGen G x x) ∧
  ∀ x, let parents := fun ω (y : {y // G y x}) => X y.val ω
       let others := fun ω (y : {y // ¬ReflTransGen G x y ∧ ¬G y x}) => X y.val ω
       let m := MeasurableSpace.comap parents inferInstance
       ∀ a b : Set Ω, MeasurableSet[MeasurableSpace.comap (X x) inferInstance] a →
         MeasurableSet[MeasurableSpace.comap others inferInstance] b →
         μ⟦a ∩ b | m⟧ =ᵐ[μ] μ⟦a | m⟧ * μ⟦b | m⟧

end Cslib.MachineLearning.GraphicalModels.TimeSeries
