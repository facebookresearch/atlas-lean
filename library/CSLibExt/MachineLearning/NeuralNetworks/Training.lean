/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Ineq
public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# The neural network training problem

A network computes along the edges of a finite DAG. Its inputs are the roots, its outputs
are the leaves, and its hidden neurons are the remaining vertices. We index output tuples
by the leaves themselves, in vertex order. An isolated vertex is both input and output.

We model the decision problem on mathematical instances, not a particular bit encoding.
Arithmetic costs use rational constants, addition, subtraction and multiplication, represented
in polynomial form. The activation functions need not be polynomial.

## References

* [T. Hankala, M. Hannula, J. Kontinen and J. Virtema, *Complexity of Neural Network Training
  and ETR: Extensions with Effectively Continuous Functions* (arXiv v1,
  Definitions 14–18)][hankala2024training] (not read; unverified).
-/

@[expose] public section

noncomputable section

namespace CSLibExt.MachineLearning.NeuralNetworks.Training

open Classical in
/-- A feedforward architecture numbers its neurons by `Fin n`, connects them by a directed
acyclic graph and assigns one unary real activation to each non-input neuron. -/
structure Architecture where
  /-- Number of neurons, including inputs and outputs. -/
  n : ℕ
  /-- Directed connections on the numbered neurons. -/
  graph : Digraph (Fin n)
  /-- No positive-length directed walk returns to its start. -/
  acyclic : graph.IsAcyclic
  /-- Activation at each neuron with at least one incoming edge. -/
  activation : {v // v ∉ graph.roots} → ℝ → ℝ

/-- The directed edges of `A`, indexed by their ordered pairs of endpoints. -/
abbrev Architecture.Edge (A : Architecture) :=
  {e : Fin A.n × Fin A.n // A.graph.Adj e.1 e.2}

open Classical in
/-- An `R`-valued observation on the union of the inputs and outputs of `A`.
A vertex playing both roles receives just one value. -/
abbrev Architecture.DataPoint (A : Architecture) (R : Type) :=
  {v // v ∈ A.graph.roots ∨ v ∈ A.graph.leaves} → R

open Classical in
/-- A network on `A` gives each edge a real weight and each non-input neuron a real bias. -/
structure Network (A : Architecture) where
  /-- Weight of each directed connection. -/
  weight : A.Edge → ℝ
  /-- Additive bias at each neuron other than an input. -/
  bias : {v // v ∉ A.graph.roots} → ℝ

variable {A : Architecture}

open Classical in
/-- The neural function on a real data point `d`. An input reads its observation. Each other
neuron applies its activation to its bias plus the sum of predecessor values multiplied by
incoming weights. Recursion follows incoming edges, independently of the vertex numbering. -/
def Network.value (N : Network A) (d : A.DataPoint ℝ) : Fin A.n → ℝ :=
  (Digraph.isAcyclic_iff_wellFounded.mp A.acyclic).fix (C := fun _ => ℝ) fun v prev =>
    if h : v ∈ A.graph.roots then d ⟨v, Or.inl h⟩
    else A.activation ⟨v, h⟩ (N.bias ⟨v, h⟩ +
      ∑ u : {u // A.graph.Adj u v}, N.weight ⟨(u.val, v), u.property⟩ * prev u.val u.property)

open Classical in
/-- At `v` the neural value is the input datum if `v` is a root, and otherwise the
activation of the bias plus the weighted sum of the neural values of all parents of `v`. -/
theorem Network.value_eq (N : Network A) (d : A.DataPoint ℝ) (v : Fin A.n) :
    N.value d v = if h : v ∈ A.graph.roots then d ⟨v, Or.inl h⟩
      else A.activation ⟨v, h⟩ (N.bias ⟨v, h⟩ +
        ∑ u : {u // A.graph.Adj u v}, N.weight ⟨(u.val, v), u.property⟩ * N.value d u.val) := by
  unfold Network.value
  rw [WellFounded.fix_eq]

open Classical in
/-- An instance of training with activation set `τ`. The architecture uses only `id` and
members of `τ`. The instance specifies active edges and neurons, a finite set of rational
observations, a rational polynomial in the predicted and observed outputs, a comparison
(`=`, `≤` or `<`) and a rational threshold. -/
structure TrainingInstance (τ : Set (ℝ → ℝ)) where
  /-- The fixed graph and activations to train. -/
  arch : Architecture
  /-- Every non-input activation is the identity or belongs to `τ`. -/
  allowed : ∀ v, arch.activation v = id ∨ arch.activation v ∈ τ
  /-- Edges whose weights are free rather than fixed at one. -/
  activeEdges : Finset arch.Edge
  /-- Neurons whose biases, if present, are free rather than fixed at zero. -/
  activeNeurons : Finset (Fin arch.n)
  /-- Distinct rational assignments to the inputs and outputs. -/
  data : Finset (arch.DataPoint ℚ)
  /-- Arithmetic cost with one variable per predicted output on the left and one per
  target output on the right, both indexed by the same leaves. -/
  cost : MvPolynomial (↥arch.graph.leaves ⊕ ↥arch.graph.leaves) ℚ
  /-- Comparison of the summed cost with the threshold: equality, at most, or less than. -/
  relation : Mathlib.Ineq
  /-- Rational right-hand side of the comparison. -/
  threshold : ℚ

namespace TrainingInstance

variable {τ : Set (ℝ → ℝ)} (I : TrainingInstance τ)

/-- Sum over the training set of the cost evaluated at the network's output tuple and
then the observed output tuple, embedding all rational observations into the reals. -/
def totalCost (N : Network I.arch) : ℝ :=
  ∑ d ∈ I.data, MvPolynomial.eval₂Hom (Rat.castHom ℝ)
    (Sum.elim (fun v => N.value (fun i => (d i : ℝ)) v.val)
      (fun v => (d ⟨v.val, Or.inr v.property⟩ : ℝ))) I.cost

/-- `N` satisfies `I` if inactive edges have weight one, inactive non-inputs have bias
zero, and the total cost equals, is at most, or is strictly below the threshold according
to `I.relation`. -/
def Satisfies (N : Network I.arch) : Prop :=
  (∀ e ∉ I.activeEdges, N.weight e = 1) ∧
  (∀ v, v.val ∉ I.activeNeurons → N.bias v = 0) ∧
  match I.relation with
  | .eq => I.totalCost N = I.threshold
  | .le => I.totalCost N ≤ I.threshold
  | .lt => I.totalCost N < I.threshold

/-- The neural network training problem for `τ`: can real weights and biases be chosen
on `I.arch` so that every inactive edge has weight one, every inactive non-input neuron
has bias zero, and the sum of the costs of the predicted and observed output tuples over
`I.data` stands in relation `I.relation` (`=`, `≤` or `<`) to the rational threshold?

Source: [T. Hankala, M. Hannula, J. Kontinen and J. Virtema, *Complexity of Neural Network
Training and ETR: Extensions with Effectively Continuous Functions* (arXiv v1,
Definitions 14–18)][hankala2024training] (not read; unverified). -/
def Feasible : Prop := ∃ N : Network I.arch, I.Satisfies N

/-- Training with `f` as the only allowed activation besides the identity. -/
abbrev Single (f : ℝ → ℝ) := TrainingInstance {f}

/-- The strict training problem restricts the instances for `τ` to the comparison `<`.
Its decision predicate is `Feasible` on the underlying instance. -/
abbrev Strict (τ : Set (ℝ → ℝ)) := {J : TrainingInstance τ // J.relation = .lt}

end TrainingInstance

end CSLibExt.MachineLearning.NeuralNetworks.Training
