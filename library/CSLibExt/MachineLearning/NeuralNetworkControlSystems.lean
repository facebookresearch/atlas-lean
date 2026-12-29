/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Backpropagation
public import CSLibExt.MachineLearning.DepthSeparationConstruction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Neural-network control systems

A neural-network control system runs a feedback loop in discrete time: a deep neural network
with rational weights and identity or ReLU activations computes a control input from the current
state, and a plant, an arbitrary function, maps the state and the control input to the next
state. Its reachability problem asks whether some initial state in a rational polyhedron reaches
a target rational polyhedron after finitely many iterations.

## Main definitions

* `Activation`, `Neuron`, `Layer` and `DNN`: neurons `x ↦ σ(∑ i, c i * x i + b)` with rational
  weights and bias and `σ` the identity or the rectified linear unit, layers of neurons with a
  common input dimension, and deep neural networks, finite sequences of layers whose dimensions
  compose; `Neuron.apply`, `Layer.apply` and `DNN.apply` are the maps they compute.
* `NNCS`: a plant `f : ℝ^(d 0 + d L) → ℝ^(d 0)` and a deep neural network
  `N : ℝ^(d 0) → ℝ^(d L)` with `L` layers; `NNCS.step` is one iteration `x ↦ f(x, N(x))` and
  `NNCS.state` is the sequence of states from an initial state.
* `polyhedron`: the set cut out by finitely many rational linear constraints `⟪a, x⟫ ≤ b`.
* `NNCS.Reachable`: the yes-instances of the reachability problem.

## Main results

* `DNN.apply_eq_forward`: a deep neural network computes the forward pass through the first `L`
  layers of every feedforward network (`Net`) whose first `L` layers are its layers.
* `NNCS.state_eq_iterate`: the state after `t` iterations is `step^[t]` of the initial state.
* `NNCS.reachable_iff_exists_state`: reachability in terms of the sequence of states.
* `NNCS.reachable_of_nonempty_inter`: zero iterations are allowed, so an instance whose initial
  and target polyhedra meet is a yes-instance.

## Implementation notes

The dimensions of a network form a sequence `d : ℕ → ℕ`, as for `Net`, and only
`d 0, …, d L` matter. `DNN.apply` is the forward pass of the `Net` whose layers after the `L`-th
are zero maps; `DNN.apply_eq_forward` shows that these layers do not matter. The plant reads the
state and the control input through `EuclideanSpace.finAddEquivProd`, which lists the
coordinates of the state first. A polyhedron is given by a `Finset` of constraints, and the
empty set of constraints gives the whole space. The reachability problem allows any plant, as
in the source; an algorithm needs the plant in some finite form.

## References

* [C. Schilling and M. Zimmermann, *The Reachability Problem for Neural-Network Control Systems*
  (Definitions 1 and 2, Problem 1)][schilling2024reachability]
-/

@[expose] public section

set_option autoImplicit false

open Cslib.MachineLearning.Backpropagation

namespace Cslib.MachineLearning.NeuralNetworkControl

/-- **Activation of a neuron.** The activation of a neuron is either the identity
$y \mapsto y$ or the rectified linear unit $y \mapsto \max\{y, 0\}$ on $\mathbb{R}$.

Source: [C. Schilling and M. Zimmermann, *The Reachability Problem for Neural-Network Control
Systems* (Definition 1)][schilling2024reachability]. -/
inductive Activation where
  /-- The identity $y \mapsto y$. -/
  | identity
  /-- The rectified linear unit $y \mapsto \max\{y, 0\}$. -/
  | relu
  deriving DecidableEq

/-- **The map of an activation.** The identity activation sends $y \in \mathbb{R}$ to $y$, and
the rectified linear unit sends it to $\max\{y, 0\}$.

Source: [C. Schilling and M. Zimmermann, *The Reachability Problem for Neural-Network Control
Systems* (Definition 1)][schilling2024reachability]. -/
noncomputable def Activation.apply : Activation → ℝ → ℝ
  | identity, y => y
  | relu, y => DepthSeparation.relu y

/-- **Neuron.** A neuron with input dimension $m$ consists of rational weights
$c_1, \dots, c_m$, a rational bias $b$ and an activation $\sigma$, which is the identity
$y \mapsto y$ or the rectified linear unit $y \mapsto \max\{y, 0\}$.

Source: [C. Schilling and M. Zimmermann, *The Reachability Problem for Neural-Network Control
Systems* (Definition 1)][schilling2024reachability]. -/
structure Neuron (m : ℕ) where
  /-- The weights $c_1, \dots, c_m$. -/
  weight : Fin m → ℚ
  /-- The bias $b$. -/
  bias : ℚ
  /-- The activation $\sigma$. -/
  activation : Activation

/-- **The map of a neuron.** A neuron with input dimension $m$, rational weights
$c_1, \dots, c_m$, rational bias $b$ and activation $\sigma$, the identity or
$y \mapsto \max\{y, 0\}$, computes $\nu : \mathbb{R}^m \to \mathbb{R}$,

$$\nu(x) = \sigma\Bigl(\sum_{i=1}^m c_i x_i + b\Bigr).$$

Source: [C. Schilling and M. Zimmermann, *The Reachability Problem for Neural-Network Control
Systems* (Definition 1)][schilling2024reachability]. -/
noncomputable def Neuron.apply {m : ℕ} (ν : Neuron m) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ν.activation.apply (∑ i, (ν.weight i : ℝ) * x i + ν.bias)

/-- **Layer.** A layer with input dimension $m$ and output dimension $p$ is a sequence
$(\nu_1, \dots, \nu_p)$ of neurons with input dimension $m$, each given by rational weights, a
rational bias and an activation, the identity or $y \mapsto \max\{y, 0\}$.

Source: [C. Schilling and M. Zimmermann, *The Reachability Problem for Neural-Network Control
Systems* (Definition 1)][schilling2024reachability]. -/
abbrev Layer (m p : ℕ) : Type := Fin p → Neuron m

/-- **The map of a layer.** A layer $(\nu_1, \dots, \nu_p)$ of neurons with input dimension
$m$, where $\nu_j$ has rational weights $c_{j,1}, \dots, c_{j,m}$, rational bias $b_j$ and
activation $\sigma_j$, the identity or $y \mapsto \max\{y, 0\}$, computes
$\ell : \mathbb{R}^m \to \mathbb{R}^p$,

$$\ell(x) = \bigl(\nu_1(x), \dots, \nu_p(x)\bigr), \qquad
\nu_j(x) = \sigma_j\Bigl(\sum_{i=1}^m c_{j,i} x_i + b_j\Bigr).$$

Source: [C. Schilling and M. Zimmermann, *The Reachability Problem for Neural-Network Control
Systems* (Definition 1)][schilling2024reachability]. -/
noncomputable def Layer.apply {m p : ℕ} (ℓ : Layer m p) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => (ℓ j).apply x

/-- **Deep neural network.** Let $L \in \mathbb{N}$ and let $d_0, d_1, \dots$ be natural
numbers. A deep neural network with $L$ layers and dimensions $d_0, \dots, d_L$ is a sequence
$(\ell_1, \dots, \ell_L)$ of layers in which $\ell_i$ has input dimension $d_{i-1}$ and output
dimension $d_i$; a layer is a finite sequence of neurons with a common input dimension, each
given by rational weights, a rational bias and an activation, the identity or
$y \mapsto \max\{y, 0\}$. When $L \ge 1$, the layers $\ell_1, \dots, \ell_{L-1}$ are the hidden
layers and $\ell_L$ is the output layer; $L = 0$ is allowed.

Source: introduced here, with $L = 0$ allowed, for the deep neural networks of [C. Schilling and M.
Zimmermann, *The Reachability Problem for Neural-Network Control Systems* (Definition
1)][schilling2024reachability], which have at least one layer there. -/
structure DNN (d : ℕ → ℕ) (L : ℕ) where
  /-- The layer $\ell_{i+1}$, with input dimension $d_i$ and output dimension $d_{i+1}$. -/
  layer : (i : Fin L) → Layer (d i) (d (i + 1))

variable {d : ℕ → ℕ} {L : ℕ}

/-- **The map of a deep neural network.** A deep neural network $(\ell_1, \dots, \ell_L)$ in
which $\ell_i$ is a layer of neurons from $\mathbb{R}^{d_{i-1}}$ to $\mathbb{R}^{d_i}$, each
neuron computing $x \mapsto \sigma(\sum_i c_i x_i + b)$ with rational weights $c_i$, a rational
bias $b$ and $\sigma$ the identity or $y \mapsto \max\{y, 0\}$, computes
$N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$,

$$N(x) = \ell_L\bigl(\ell_{L-1}(\cdots \ell_1(x) \cdots)\bigr),$$

the identity when $L = 0$.

Source: introduced here, with $L = 0$ allowed, for the map of a deep neural network in [C. Schilling
and M. Zimmermann, *The Reachability Problem for Neural-Network Control Systems* (Definition
1)][schilling2024reachability], whose networks have at least one layer there. -/
noncomputable def DNN.apply (N : DNN d L) :
    EuclideanSpace ℝ (Fin (d 0)) → EuclideanSpace ℝ (Fin (d L)) :=
  (⟨fun i => if h : i < L then (N.layer ⟨i, h⟩).apply else fun _ => 0⟩ : Net d).forward L

/-- **A deep neural network computes a forward pass.** Let $N = (\ell_1, \dots, \ell_L)$ be a
deep neural network in which $\ell_i$ is a layer of neurons from $\mathbb{R}^{d_{i-1}}$ to
$\mathbb{R}^{d_i}$, each neuron computing $x \mapsto \sigma(\sum_i c_i x_i + b)$ with rational
weights $c_i$, a rational bias $b$ and $\sigma$ the identity or $y \mapsto \max\{y, 0\}$, so
that $N(x) = \ell_L(\cdots \ell_1(x) \cdots)$. Let $M$ be a feedforward network with layers
$f_j : \mathbb{R}^{d_j} \to \mathbb{R}^{d_{j+1}}$ for $j \in \mathbb{N}$ such that
$f_{i-1} = \ell_i$ for $1 \le i \le L$. Then $N$ equals the forward pass of $M$ through its
first $L$ layers, $N = f_{L-1} \circ \cdots \circ f_0$ (the identity when $L = 0$).

Source: derived here, for the deep neural networks of [C. Schilling and M. Zimmermann, *The
Reachability Problem for Neural-Network Control Systems* (Definition
1)][schilling2024reachability]. -/
theorem DNN.apply_eq_forward (N : DNN d L) (M : Net d)
    (hM : ∀ i (hi : i < L), M.layer i = (N.layer ⟨i, hi⟩).apply) :
    N.apply = M.forward L := by
  suffices h : ∀ n ≤ L,
      (⟨fun i => if h : i < L then (N.layer ⟨i, h⟩).apply else fun _ => 0⟩ : Net d).forward n =
        M.forward n from h L le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [Net.forward]
    rw [ih (Nat.le_of_succ_le hn), hM n hn]
    simp [Nat.lt_of_succ_le hn]

/-- **Neural-network control system.** Let $L \in \mathbb{N}$ and let $d_0, d_1, \dots$ be
natural numbers. A neural-network control system is a pair $(f, N)$ of a plant
$f : \mathbb{R}^{d_0 + d_L} \to \mathbb{R}^{d_0}$, an arbitrary function, and a controller $N$,
a deep neural network with $L$ layers and dimensions $d_0, \dots, d_L$: a sequence of layers
of neurons $x \mapsto \sigma(\sum_i c_i x_i + b)$ with rational weights $c_i$, a rational bias
$b$ and $\sigma$ the identity or $y \mapsto \max\{y, 0\}$, computing
$N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$. The states lie in $\mathbb{R}^{d_0}$ and the
control inputs in $\mathbb{R}^{d_L}$.

Source: introduced here, for controllers with any number $L$ of layers, $L = 0$ included, as the
neural-network control systems of [C. Schilling and M. Zimmermann, *The Reachability Problem for
Neural-Network Control Systems* (Definition 2)][schilling2024reachability], whose controllers have
at least one layer there. -/
structure NNCS (d : ℕ → ℕ) (L : ℕ) where
  /-- The plant $f$, which reads a state and then a control input. -/
  plant : EuclideanSpace ℝ (Fin (d 0 + d L)) → EuclideanSpace ℝ (Fin (d 0))
  /-- The controller $N$. -/
  controller : DNN d L

/-- **One iteration of a neural-network control system.** For a neural-network control system
with plant $f : \mathbb{R}^{d_0 + d_L} \to \mathbb{R}^{d_0}$ and controller
$N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$, the map of a deep neural network whose neurons
compute $x \mapsto \sigma(\sum_i c_i x_i + b)$ with rational $c_i$, $b$ and $\sigma$ the
identity or $y \mapsto \max\{y, 0\}$, one iteration sends a state $x \in \mathbb{R}^{d_0}$ to

$$\Phi(x) = f\bigl(x, N(x)\bigr),$$

where $(x, u) \in \mathbb{R}^{d_0 + d_L}$ lists the coordinates of $x$ and then those of $u$.

Source: introduced here, for controllers with any number $L$ of layers, $L = 0$ included, as the
one-step map of [C. Schilling and M. Zimmermann, *The Reachability Problem for Neural-Network
Control Systems* (Definition 2 and the text after it)][schilling2024reachability], whose controllers
have at least one layer there. -/
noncomputable def NNCS.step (S : NNCS d L) (x : EuclideanSpace ℝ (Fin (d 0))) :
    EuclideanSpace ℝ (Fin (d 0)) :=
  S.plant (EuclideanSpace.finAddEquivProd.symm (x, S.controller.apply x))

/-- **States of a neural-network control system.** For a neural-network control system with
plant $f : \mathbb{R}^{d_0 + d_L} \to \mathbb{R}^{d_0}$ and controller
$N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$, the map of a deep neural network whose neurons
compute $x \mapsto \sigma(\sum_i c_i x_i + b)$ with rational $c_i$, $b$ and $\sigma$ the
identity or $y \mapsto \max\{y, 0\}$, the states from an initial state
$x_0 \in \mathbb{R}^{d_0}$ are given for $t \ge 1$ by

$$u_t = N(x_{t-1}), \qquad x_t = f(x_{t-1}, u_t),$$

where $u_t$ is the control input and $(x, u) \in \mathbb{R}^{d_0 + d_L}$ lists the coordinates
of $x$ and then those of $u$.

Source: introduced here, for controllers with any number $L$ of layers, $L = 0$ included, as the
sequence of states of [C. Schilling and M. Zimmermann, *The Reachability Problem for Neural-Network
Control Systems* (Definition 2 and the text after it)][schilling2024reachability], whose controllers
have at least one layer there. -/
noncomputable def NNCS.state (S : NNCS d L) (x₀ : EuclideanSpace ℝ (Fin (d 0))) :
    ℕ → EuclideanSpace ℝ (Fin (d 0))
  | 0 => x₀
  | t + 1 =>
    S.plant (EuclideanSpace.finAddEquivProd.symm (S.state x₀ t, S.controller.apply (S.state x₀ t)))

/-- **The states are the iterates of one iteration.** For a neural-network control system with
plant $f : \mathbb{R}^{d_0 + d_L} \to \mathbb{R}^{d_0}$ and controller
$N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$, the map of a deep neural network whose neurons
compute $x \mapsto \sigma(\sum_i c_i x_i + b)$ with rational $c_i$, $b$ and $\sigma$ the
identity or $y \mapsto \max\{y, 0\}$, let $\Phi(x) = f(x, N(x))$ and let the states from
$x_0 \in \mathbb{R}^{d_0}$ be $x_t = f(x_{t-1}, N(x_{t-1}))$ for $t \ge 1$. Then
$x_t = \Phi^t(x_0)$ for every $t \in \mathbb{N}$, where $\Phi^0$ is the identity.

Source: derived here, for the neural-network control systems of [C. Schilling and M. Zimmermann,
*The Reachability Problem for Neural-Network Control Systems* (Definition
2)][schilling2024reachability]. -/
theorem NNCS.state_eq_iterate (S : NNCS d L) (x₀ : EuclideanSpace ℝ (Fin (d 0))) (t : ℕ) :
    S.state x₀ t = S.step^[t] x₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- **Rational polyhedron.** For a finite set $C$ of pairs $(a, b)$ with $a \in \mathbb{Q}^n$
and $b \in \mathbb{Q}$, the polyhedron of $C$ is

$$\{x \in \mathbb{R}^n : \sum_{i=1}^n a_i x_i \le b \text{ for all } (a, b) \in C\},$$

the intersection of the half-spaces $\{x : \langle a, x \rangle \le b\}$ for $(a, b) \in C$; it
is all of $\mathbb{R}^n$ when $C$ is empty.

Source: [C. Schilling and M. Zimmermann, *The Reachability Problem for Neural-Network Control
Systems* (§2)][schilling2024reachability]. -/
def polyhedron {n : ℕ} (C : Finset ((Fin n → ℚ) × ℚ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ c ∈ C, ∑ i, (c.1 i : ℝ) * x i ≤ c.2}

/-- **Reachability problem for neural-network control systems.** Let $(f, N)$ be a
neural-network control system with plant $f : \mathbb{R}^{d_0 + d_L} \to \mathbb{R}^{d_0}$ and
controller $N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$, the map of a deep neural network whose
neurons compute $x \mapsto \sigma(\sum_i c_i x_i + b)$ with rational $c_i$, $b$ and $\sigma$ the
identity or $y \mapsto \max\{y, 0\}$, and let $\Phi(x) = f(x, N(x))$. Let $X_0$ and $T$ be the
polyhedra $\{x \in \mathbb{R}^{d_0} : \sum_i a_i x_i \le b \text{ for all } (a, b) \in C\}$ of
finite sets $C_0$ and $C_T$ of pairs $(a, b) \in \mathbb{Q}^{d_0} \times \mathbb{Q}$. The
instance $(N, f, C_0, C_T)$ is a yes-instance if there are $x_0 \in X_0$ and $t \in \mathbb{N}$
with $\Phi^t(x_0) \in T$, where $\Phi^0$ is the identity. The reachability problem asks whether
a given instance is a yes-instance.

Source: introduced here, for controllers with any number $L$ of layers, $L = 0$ included, as the
reachability problem of [C. Schilling and M. Zimmermann, *The Reachability Problem for
Neural-Network Control Systems* (Problem 1)][schilling2024reachability], which is posed there for
controllers with at least one layer. -/
def NNCS.Reachable (S : NNCS d L) (C₀ Cₜ : Finset ((Fin (d 0) → ℚ) × ℚ)) : Prop :=
  ∃ x₀ ∈ polyhedron C₀, ∃ t : ℕ, S.step^[t] x₀ ∈ polyhedron Cₜ

/-- **Reachability along the states.** Let $(f, N)$ be a neural-network control system with
plant $f : \mathbb{R}^{d_0 + d_L} \to \mathbb{R}^{d_0}$ and controller
$N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$, the map of a deep neural network whose neurons
compute $x \mapsto \sigma(\sum_i c_i x_i + b)$ with rational $c_i$, $b$ and $\sigma$ the
identity or $y \mapsto \max\{y, 0\}$, and let $X_0$ and $T$ be the polyhedra
$\{x : \sum_i a_i x_i \le b \text{ for all } (a, b) \in C\}$ of finite sets $C_0$ and $C_T$ of
rational pairs $(a, b)$. Then there are $x_0 \in X_0$ and $t \in \mathbb{N}$ with
$\Phi^t(x_0) \in T$, where $\Phi(x) = f(x, N(x))$, if and only if there are $x_0 \in X_0$ and
$t \in \mathbb{N}$ whose state $x_t \in T$, where $x_t = f(x_{t-1}, N(x_{t-1}))$ for $t \ge 1$.

Source: derived here, for the reachability problem of [C. Schilling and M. Zimmermann, *The
Reachability Problem for Neural-Network Control Systems* (Problem 1)][schilling2024reachability]. -/
theorem NNCS.reachable_iff_exists_state (S : NNCS d L) (C₀ Cₜ : Finset ((Fin (d 0) → ℚ) × ℚ)) :
    S.Reachable C₀ Cₜ ↔ ∃ x₀ ∈ polyhedron C₀, ∃ t : ℕ, S.state x₀ t ∈ polyhedron Cₜ := by
  simp only [NNCS.Reachable, NNCS.state_eq_iterate]

/-- **Meeting polyhedra give a yes-instance.** Let $(f, N)$ be a neural-network control system
with plant $f : \mathbb{R}^{d_0 + d_L} \to \mathbb{R}^{d_0}$ and controller
$N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$, the map of a deep neural network whose neurons
compute $x \mapsto \sigma(\sum_i c_i x_i + b)$ with rational $c_i$, $b$ and $\sigma$ the
identity or $y \mapsto \max\{y, 0\}$, and let $X_0$ and $T$ be the polyhedra
$\{x : \sum_i a_i x_i \le b \text{ for all } (a, b) \in C\}$ of finite sets $C_0$ and $C_T$ of
rational pairs $(a, b)$. If $X_0 \cap T$ is nonempty, there are $x_0 \in X_0$ and
$t \in \mathbb{N}$ with $\Phi^t(x_0) \in T$, where $\Phi(x) = f(x, N(x))$.

Source: derived here, for the reachability problem of [C. Schilling and M. Zimmermann, *The
Reachability Problem for Neural-Network Control Systems* (Problem 1)][schilling2024reachability]. -/
theorem NNCS.reachable_of_nonempty_inter (S : NNCS d L) {C₀ Cₜ : Finset ((Fin (d 0) → ℚ) × ℚ)}
    (h : (polyhedron C₀ ∩ polyhedron Cₜ).Nonempty) : S.Reachable C₀ Cₜ := by
  obtain ⟨x, hx₀, hx⟩ := h
  exact ⟨x, hx₀, 0, hx⟩

end Cslib.MachineLearning.NeuralNetworkControl
