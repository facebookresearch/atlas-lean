/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.DepthSeparationConstruction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sigma

/-!
# Yarotsky's feedforward ReLU architectures

A feedforward ReLU architecture with `d` inputs is a finite sequence of layers of finitely many
units together with the connections between units, every connection running from a unit of an
earlier layer to a unit of a later one; the real weights are left unspecified. The first layer
holds the `d` inputs and the last layer a single output unit. Given a bias for every unit and a
weight for every connection, each unit outside the first layer forms the affine expression
`b + ∑ w_j z_j` of the values `z_j` it receives; a hidden unit returns the rectified linear unit
of it, and the output unit returns it unchanged. The depth is the number of layers, the
computation units are the units outside the first layer, and the weight count is the number of
connections plus the number of computation units.

## Main definitions

* `Cslib.MachineLearning.ReLUArchitecture d`: the architectures with `d` inputs.
* `ReLUArchitecture.Weights`: assignments of biases and weights.
* `ReLUArchitecture.unitValue`, `ReLUArchitecture.eval`: the value of each unit and the network
  function.
* `ReLUArchitecture.computationUnits`, `ReLUArchitecture.numConnections`,
  `ReLUArchitecture.weightCount`: the computation units, the connections and the weight count.

## Implementation notes

* Main's `CSLibExt.MachineLearning.NeuralNetworks.Training.Architecture` connects neurons by a
  finite directed acyclic graph with an activation at each non-input neuron, and its
  `Training.Network` puts a weight on each edge and a bias at each non-input neuron. It is not
  used: its inputs are the vertices without incoming edges and its outputs the vertices without
  outgoing edges, while here the inputs are the units of the first layer and the output is the
  single unit of the last layer, whatever the connections, and it has no layers, which the depth of
  an architecture counts.
* Main's `Cslib.MachineLearning.NeuralNetworkControl.DNN`,
  `Cslib.MachineLearning.TransformerRecognizer.ReLUNet` and
  `Cslib.MachineLearning.Backpropagation.Net` (with
  `Cslib.MachineLearning.DepthSeparationPieces.IsReluNetUpTo`) compose consecutive layers only,
  while a unit here can receive values from any earlier layer.

## References

* [D. Yarotsky, *Error bounds for approximations with deep ReLU networks*][yarotsky2017error],
  arXiv:1610.01145v3, the version read: §2, Figure 1 and equation (1), pp. 4–5, and §3.2 before
  Theorem 1, p. 9; published in Neural Networks 94 (2017), 103–114 (not read; unverified).
-/

public section

namespace Cslib.MachineLearning

/-- **Feedforward ReLU architectures.** For a natural number `d` (the page takes `d ≥ 1`; the
definition makes sense for every `d`), an architecture with `d` inputs consists of:

* a number `depth ≥ 2` of layers, numbered `0, …, depth - 1`, and for each layer `l` a number
  `width l` of units, the units of layer `l` being numbered `0, …, width l - 1`;
* `width 0 = d`: the first layer holds the `d` inputs;
* `width (depth - 1) = 1`: the last layer holds a single unit, the output unit;
* a relation `edge` between units, where `edge u v` says that unit `u` receives the value of
  unit `v`, and every connection runs from an earlier layer to a later one, so that a unit can
  receive values from any earlier layers.

Layers of width `0` between the first and the last are allowed. The real weights are not part of
an architecture (`ReLUArchitecture.Weights`).

Source: the ATLAS roadmap page *Yarotsky's feedforward ReLU architectures*; [D. Yarotsky, *Error
bounds for approximations with deep ReLU networks* (§2, Figure 1, pp. 4–5, and §3.2 before
Theorem 1, p. 9)][yarotsky2017error]. -/
structure ReLUArchitecture (d : ℕ) where
  /-- The number of layers, the first and the last included. -/
  depth : ℕ
  /-- The number of units of each layer. -/
  width : Fin depth → ℕ
  /-- There are at least two layers. -/
  two_le_depth : 2 ≤ depth
  /-- The first layer holds the `d` inputs. -/
  width_first : width ⟨0, by omega⟩ = d
  /-- The last layer holds a single unit. -/
  width_last : width ⟨depth - 1, by omega⟩ = 1
  /-- `edge u v`: unit `u` receives the value of unit `v`. -/
  edge : (Σ l : Fin depth, Fin (width l)) → (Σ l : Fin depth, Fin (width l)) → Prop
  /-- Every connection runs from an earlier layer to a later one. -/
  layer_lt_of_edge : ∀ {u v}, edge u v → v.1 < u.1

namespace ReLUArchitecture

variable {d : ℕ} (A : ReLUArchitecture d)

/-- **The units of an architecture.** A unit of an architecture `A` is a pair of a layer `l` and a
number below `width l`.

Source: the ATLAS roadmap page *Yarotsky's feedforward ReLU architectures*; [D. Yarotsky, *Error
bounds for approximations with deep ReLU networks* (§2, p. 5)][yarotsky2017error]. -/
abbrev Node : Type :=
  Σ l : Fin A.depth, Fin (A.width l)

/-- **Weight assignments.** A weight assignment for an architecture `A` gives every unit `u` a
real bias `bias u` and every pair of units `u, v` a real weight `weight u v`; only the biases of
units outside the first layer and the weights of connections (`edge u v`) are used.

Source: the ATLAS roadmap page *Yarotsky's feedforward ReLU architectures*; [D. Yarotsky, *Error
bounds for approximations with deep ReLU networks* (§2, equation (1), p. 5)][yarotsky2017error]. -/
structure Weights where
  /-- The bias of each unit. -/
  bias : A.Node → ℝ
  /-- The weight of each pair of units, used for the connections. -/
  weight : A.Node → A.Node → ℝ

/-- **The input coordinate of a first-layer unit.** A unit of the first layer with number `k`
stands for the input coordinate `k`, below `d`.

Source: the ATLAS roadmap page *Yarotsky's feedforward ReLU architectures*; [D. Yarotsky, *Error
bounds for approximations with deep ReLU networks* (§2, p. 5)][yarotsky2017error]. -/
def inputIndex (u : A.Node) (hu : u.1.val = 0) : Fin d :=
  ⟨u.2.val, by
    obtain ⟨⟨l, hl⟩, k⟩ := u
    simp only at hu
    subst hu
    exact lt_of_lt_of_eq k.isLt A.width_first⟩

open Classical in
/-- **The value of a unit.** For an architecture `A`, a weight assignment `W` and an input
`x : Fin d → ℝ`, a unit `u` of the first layer has the value of its input coordinate. Any other
unit forms `s = bias u + ∑_{v : edge u v} weight u v · z_v`, where `z_v` is the value of `v`, and
has the value `relu s = max s 0` when it is hidden and `s` when it is the output unit, in the last
layer.

Source: the ATLAS roadmap page *Yarotsky's feedforward ReLU architectures*; [D. Yarotsky, *Error
bounds for approximations with deep ReLU networks* (§2, equation (1) and the paragraph after it,
p. 5)][yarotsky2017error]. -/
noncomputable def unitValue (W : A.Weights) (x : Fin d → ℝ) (u : A.Node) : ℝ :=
  if hu : u.1.val = 0 then x (A.inputIndex u hu)
  else
    let s := W.bias u + ∑ v : {v : A.Node // A.edge u v}, W.weight u v * unitValue W x v.1
    if u.1.val = A.depth - 1 then s else DepthSeparation.relu s
termination_by u.1.val
decreasing_by exact A.layer_lt_of_edge v.2

/-- **The output unit.** The single unit of the last layer of an architecture.

Source: the ATLAS roadmap page *Yarotsky's feedforward ReLU architectures*; [D. Yarotsky, *Error
bounds for approximations with deep ReLU networks* (§2, p. 5)][yarotsky2017error]. -/
def outputUnit : A.Node :=
  ⟨⟨A.depth - 1, by have := A.two_le_depth; omega⟩, ⟨0, by rw [A.width_last]; exact one_pos⟩⟩

/-- **The network function.** For an architecture `A` and a weight assignment `W`, the function
`(Fin d → ℝ) → ℝ` whose value at `x` is the value of the output unit on the input `x`.

Source: the ATLAS roadmap page *Yarotsky's feedforward ReLU architectures*; [D. Yarotsky, *Error
bounds for approximations with deep ReLU networks* (§2, p. 5, and §3.2 before Theorem 1,
p. 9)][yarotsky2017error]. -/
noncomputable def eval (W : A.Weights) (x : Fin d → ℝ) : ℝ :=
  A.unitValue W x A.outputUnit

/-- **The computation units.** The computation units of an architecture are its hidden units and
its output unit: the units outside the first layer.

Source: the ATLAS roadmap page *Yarotsky's feedforward ReLU architectures*; [D. Yarotsky, *Error
bounds for approximations with deep ReLU networks* (§2, p. 5)][yarotsky2017error]. -/
noncomputable def computationUnits : Finset A.Node :=
  Finset.univ.filter fun u ↦ u.1.val ≠ 0

open Classical in
/-- **The number of connections.** The number of pairs of units `(u, v)` with `edge u v`.

Source: the ATLAS roadmap page *Yarotsky's feedforward ReLU architectures*; [D. Yarotsky, *Error
bounds for approximations with deep ReLU networks* (§2, p. 5)][yarotsky2017error]. -/
noncomputable def numConnections : ℕ :=
  (Finset.univ.filter fun p : A.Node × A.Node ↦ A.edge p.1 p.2).card

/-- **The weight count.** The weight count of an architecture is its number of connections plus
its number of computation units, whatever weights are assigned.

Source: the ATLAS roadmap page *Yarotsky's feedforward ReLU architectures*; [D. Yarotsky, *Error
bounds for approximations with deep ReLU networks* (§2 and Figure 1,
pp. 4–5)][yarotsky2017error]. -/
noncomputable def weightCount : ℕ :=
  A.numConnections + A.computationUnits.card

open Classical in
/-- **The value of a unit, unfolded.** A first-layer unit has the value of its input coordinate;
another unit has the value `s` or `relu s`, as it is the output unit or a hidden unit, where
`s = bias u + ∑_{v : edge u v} weight u v · z_v` and `z_v` is the value of `v`.

Source: derived here, from the definition. -/
theorem unitValue_eq (W : A.Weights) (x : Fin d → ℝ) (u : A.Node) :
    A.unitValue W x u =
      if hu : u.1.val = 0 then x (A.inputIndex u hu)
      else if u.1.val = A.depth - 1 then
        W.bias u + ∑ v : {v : A.Node // A.edge u v}, W.weight u v * A.unitValue W x v.1
      else DepthSeparation.relu
        (W.bias u + ∑ v : {v : A.Node // A.edge u v}, W.weight u v * A.unitValue W x v.1) := by
  rw [unitValue]

/-- **The input coordinate, unfolded.** The first-layer unit with number `k` stands for the input
coordinate `k`.

Source: derived here, from the definition. -/
theorem inputIndex_val (u : A.Node) (hu : u.1.val = 0) : (A.inputIndex u hu).val = u.2.val := by
  rfl

/-- **The output unit, unfolded.** The output unit lies in layer `depth - 1`, the last layer.

Source: derived here, from the definition. -/
theorem outputUnit_fst : A.outputUnit.1.val = A.depth - 1 := by
  rfl

/-- **The output unit is the only unit of the last layer.**

Source: derived here, from the definition of architectures. -/
theorem eq_outputUnit {u : A.Node} (hu : u.1.val = A.depth - 1) : u = A.outputUnit := by
  obtain ⟨⟨l, hl⟩, k⟩ := u
  simp only at hu
  subst hu
  have hk : k.val = 0 := by
    have := lt_of_lt_of_eq k.isLt A.width_last
    omega
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))

/-- **The network function, unfolded.** The network function at `x` is the value of the output
unit on the input `x`.

Source: derived here, from the definition. -/
theorem eval_eq (W : A.Weights) (x : Fin d → ℝ) : A.eval W x = A.unitValue W x A.outputUnit := by
  rfl

/-- **The computation units, unfolded.** A unit is a computation unit exactly when it lies outside
the first layer.

Source: derived here, from the definition. -/
theorem mem_computationUnits {u : A.Node} : u ∈ A.computationUnits ↔ u.1.val ≠ 0 := by
  simp [computationUnits]

open Classical in
/-- **The number of connections, unfolded.** It is the number of pairs `(u, v)` with `edge u v`.

Source: derived here, from the definition. -/
theorem numConnections_eq :
    A.numConnections = (Finset.univ.filter fun p : A.Node × A.Node ↦ A.edge p.1 p.2).card := by
  rfl

/-- **The weight count, unfolded.** It is the number of connections plus the number of
computation units.

Source: derived here, from the definition. -/
theorem weightCount_eq : A.weightCount = A.numConnections + A.computationUnits.card := by
  rfl

end ReLUArchitecture

end Cslib.MachineLearning
