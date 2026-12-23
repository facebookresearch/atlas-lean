/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.MultilayerDomination
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Restricted minimum multilayer domination

A reduction produces an explicit network and a bound, not a test for whether an arbitrary
string encodes an instance of the restricted class. Thus an optimiser needs to work only on the
promised networks: compare the size of any optimum it returns with the bound.
-/

@[expose] public section

namespace Cslib.Complexity.MultilayerDomination

open SimpleGraph MetaMathlibExt.BitstringEncoding

open Classical in
/-- Encode the number of labels, the ordered layers and the size bound using the canonical
bitstring encoding. Each layer records a presence bit for each label and a square adjacency
matrix in label order, with absent rows and columns zero. The presence bits distinguish
isolated vertices from missing ones. -/
noncomputable def encode {m n : ℕ} (L : Fin m → Layer (Fin n)) (k : ℕ) : List Bool :=
  bitEncode (n, List.ofFn (fun i =>
    (List.ofFn (fun v : Fin n => decide (v ∈ (L i).vertices)),
     List.ofFn (fun u : Fin n => List.ofFn (fun v : Fin n =>
       decide (((L i).graph.map Subtype.val).Adj u v))))), k)

/-- NP-hardness of computing a minimum multilayer dominating set for $m$ layers subject to a
layer restriction. Every language in NP has a polynomial-time many-one reduction to the size
threshold question. On every input, including no-instances, the output must encode a network
of the prescribed kind using all its labels, together with a natural bound $k$. The input is
accepted exactly when a minimum set has size at most $k$. -/
def IsHard (m : ℕ) (allowed : ∀ {V : Type} [Finite V], SimpleGraph V → Prop) : Prop :=
  ∀ A : DecisionProblem, A ∈ NP → ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, ∃ (n : ℕ) (L : Fin m → Layer (Fin n)) (k : ℕ),
      f x = encode L k ∧ (∀ v, ∃ i, v ∈ (L i).vertices) ∧
      (∀ i, allowed (L i).graph) ∧ (A x = true ↔ multilayerDominationNumber L ≤ k)

end Cslib.Complexity.MultilayerDomination
