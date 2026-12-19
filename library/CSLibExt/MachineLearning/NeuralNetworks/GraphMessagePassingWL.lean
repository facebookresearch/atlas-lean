/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

/-!
# Message-passing GNNs are at most as powerful as 1-WL

This file proves Lemma 2 of Xu, Hu, Leskovec, and Jegelka, *How Powerful are Graph
Neural Networks?*, ICLR 2019: if a message-passing GNN maps two graphs to different
embeddings after a fixed number of rounds, then the 1-WL test distinguishes them at
that round. The reason is a factorization: GNN node features are a graph-independent
function of the exact WL colors at every depth. Throughout, the GNN starts from
initial features obtained by applying one fixed encoder to the initial WL colours.
Lemma 2, `wlDistinguishesAt_of_graphEmbedding_ne`, is proved through its
contrapositive, `graphEmbedding_eq_of_wlColors_eq`.

No injectivity hypothesis on `aggregate` or `combine` is needed, and no countability
hypothesis on the color type is needed.

## Main results

- `wlDecode`: the graph-independent decoder from WL colors to GNN features.
- `nodeFeatures_eq_wlDecode_comp`: node features equal the decoder applied to WL colors.
- `wlDistinguishesAt_of_graphEmbedding_ne`: distinct embeddings imply WL distinguishes.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph-independent decoder from exact WL colors to GNN features, defined by
recursion on depth. -/
def wlDecode {C : Type u} {F : ℕ → Type u}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0) :
    (k : ℕ) → WLColor C k → F k
  | 0 => φ0
  | k + 1 => fun c => (layers k).combine (wlDecode layers φ0 k c.1)
      ((layers k).aggregate (c.2.map (wlDecode layers φ0 k)))

/-- Node features factor through exact WL colors, as an equality of functions at every
depth. The initial features are obtained by applying one fixed encoder to the
initial WL colours. -/
theorem nodeFeatures_eq_wlDecode_comp {C : Type u} {F : ℕ → Type u}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    (initial : V → C) (k : ℕ) :
    nodeFeatures G layers (φ0 ∘ initial) k = wlDecode layers φ0 k ∘ wlColor G initial k
  := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    simp only [nodeFeatures, Layer.step, neighborFeatures, wlColor, wlDecode,
      Function.comp_apply, id, ih, Multiset.map_map]

variable {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]

/- Equal color multisets force equal embeddings for every readout. The initial
features are obtained by applying one fixed encoder to the initial WL colours, and
both graphs use the same layers, the same round, and the same multiset readout. -/
theorem graphEmbedding_eq_of_wlColors_eq {C : Type u} {F : ℕ → Type u} {O : Type*}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    (initialG : V → C) (initialH : W → C) (depth : ℕ)
    (readout : Multiset (F depth) → O)
    (h : wlColors G initialG depth = wlColors H initialH depth) :
    graphEmbedding G layers (φ0 ∘ initialG) depth readout =
      graphEmbedding H layers (φ0 ∘ initialH) depth readout
  := by
  have eG := nodeFeatures_eq_wlDecode_comp G layers φ0 initialG depth
  have eH := nodeFeatures_eq_wlDecode_comp H layers φ0 initialH depth
  simp only [wlColors] at h
  simp only [graphEmbedding, eG, eH, ← Multiset.map_map, h]

/-- Lemma 2: different embeddings imply 1-WL distinguishes the graphs. The initial
features are obtained by applying one fixed encoder to the initial WL colours, and
both graphs use the same layers, the same round, and the same multiset readout. -/
theorem wlDistinguishesAt_of_graphEmbedding_ne {C : Type u} {F : ℕ → Type u} {O : Type*}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    (initialG : V → C) (initialH : W → C) (depth : ℕ)
    (readout : Multiset (F depth) → O)
    (h : graphEmbedding G layers (φ0 ∘ initialG) depth readout ≠
      graphEmbedding H layers (φ0 ∘ initialH) depth readout) :
    wlDistinguishesAt G H initialG initialH depth
  := by
  intro heq
  exact h (graphEmbedding_eq_of_wlColors_eq G H layers φ0 initialG initialH depth readout heq)

end CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
