/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWL

/-!
# Injective message-passing GNNs match 1-WL at fixed depth

This file proves the fixed-depth form of Theorem 3 of Xu, Hu, Leskovec, and Jegelka,
*How Powerful are Graph Neural Networks?*, ICLR 2019: if a message-passing GNN has an
injective initial feature encoder, layers with injective `aggregate` and jointly injective
`combine` on rounds `0, ..., depth - 1`, and an injective graph-level `readout`, then it
matches the discriminative power of the 1-WL test at round `depth`.

No countability hypothesis on the color or feature types is needed at fixed depth;
countability is used in the paper only to construct concrete sum-based injective multiset
encodings (Lemma 5 and Corollary 6), which are outside the scope of this module.

## Main results

- `wlDecode_injective`: the graph-independent decoder `wlDecode` is injective at depth `k`
  when `φ0` and the first `k` layers are injective.
- `wlColor_eq_of_nodeFeatures_eq`: equal GNN node features at depth `k` imply equal exact
  1-WL colors (across possibly distinct graphs).
- `wlColors_eq_of_graphEmbedding_eq`: equal GNN graph embeddings at depth `depth` imply
  equal 1-WL color multisets.
- `graphEmbedding_ne_of_wlDistinguishesAt`: Theorem 3 (fixed depth): if 1-WL distinguishes
  two graphs at round `depth`, the GNN maps them to different embeddings.
- `graphEmbedding_ne_iff_wlDistinguishesAt`: combining Lemma 2 and Theorem 3, an injective
  GNN distinguishes two graphs at fixed depth if and only if 1-WL does.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u

/-- When the initial encoder `φ0` is injective and every layer `i < k` has injective
`aggregate` and jointly injective `combine`, the graph-independent WL decoder `wlDecode`
is injective at depth `k`. -/
theorem wlDecode_injective {C : Type u} {F : ℕ → Type u}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0) (k : ℕ)
    (hφ0 : Function.Injective φ0)
    (hagg : ∀ i < k, Function.Injective (layers i).aggregate)
    (hcomb : ∀ i < k, Function.Injective (Function.uncurry (layers i).combine)) :
    Function.Injective (wlDecode layers φ0 k) := by
  revert hagg hcomb
  induction k with
  | zero =>
    intro _ _
    exact hφ0
  | succ k ih =>
    intro hagg hcomb
    have haggk : Function.Injective (layers k).aggregate :=
      hagg k (Nat.lt_succ_self k)
    have hcombk : Function.Injective (Function.uncurry (layers k).combine) :=
      hcomb k (Nat.lt_succ_self k)
    have hagg' : ∀ i < k, Function.Injective (layers i).aggregate :=
      fun i hi => hagg i (by omega)
    have hcomb' : ∀ i < k, Function.Injective (Function.uncurry (layers i).combine) :=
      fun i hi => hcomb i (by omega)
    have ihD : Function.Injective (wlDecode layers φ0 k) := ih hagg' hcomb'
    intro a b hab
    simp only [wlDecode] at hab
    have hpair : (wlDecode layers φ0 k a.1,
        (layers k).aggregate (a.2.map (wlDecode layers φ0 k))) =
        (wlDecode layers φ0 k b.1,
          (layers k).aggregate (b.2.map (wlDecode layers φ0 k))) :=
      hcombk hab
    have h1 : wlDecode layers φ0 k a.1 = wlDecode layers φ0 k b.1 :=
      congrArg Prod.fst hpair
    have h2 : (layers k).aggregate (a.2.map (wlDecode layers φ0 k)) =
        (layers k).aggregate (b.2.map (wlDecode layers φ0 k)) :=
      congrArg Prod.snd hpair
    have h1' : a.1 = b.1 := ihD h1
    have hmap : a.2.map (wlDecode layers φ0 k) = b.2.map (wlDecode layers φ0 k) :=
      haggk h2
    have h2' : a.2 = b.2 := Multiset.map_injective ihD hmap
    exact Prod.ext_iff.mpr ⟨h1', h2'⟩

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- Node-level injectivity transfer: equal GNN node features at depth `k` force equal exact
1-WL colors when the initial encoder `φ0` is injective and every layer `i < k` has injective
`aggregate` and jointly injective `combine` (jointly in both arguments; separate injectivity
in each curried argument is insufficient: with the identity `aggregate` and a cons
`combine`, vertex `0` of the four-cycle labeled `0 1 0 1` and vertex `2` of the
four-cycle labeled `0 0 1 1` receive the same depth-one feature multiset while their
round-one colors differ, and at graph level the two labelings receive equal depth-one
embeddings while their round-one color multisets differ).
Both graphs use the same layers, with initial
features from one fixed encoder `φ0` applied to the initial WL colors. Applies across
possibly distinct graphs `G` and `H`. -/
theorem wlColor_eq_of_nodeFeatures_eq {C : Type u} {F : ℕ → Type u}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    (initialG : V → C) (initialH : W → C) (k : ℕ)
    (hφ0 : Function.Injective φ0)
    (hagg : ∀ i < k, Function.Injective (layers i).aggregate)
    (hcomb : ∀ i < k, Function.Injective (Function.uncurry (layers i).combine))
    {v : V} {w : W}
    (h : nodeFeatures G layers (φ0 ∘ initialG) k v =
      nodeFeatures H layers (φ0 ∘ initialH) k w) :
    wlColor G initialG k v = wlColor H initialH k w := by
  have eG := congrFun (nodeFeatures_eq_wlDecode_comp G layers φ0 initialG k) v
  have eH := congrFun (nodeFeatures_eq_wlDecode_comp H layers φ0 initialH k) w
  simp only [Function.comp_apply] at eG eH
  rw [eG, eH] at h
  exact wlDecode_injective layers φ0 k hφ0 hagg hcomb h

/-- Graph-level embedding transfer: equal GNN graph embeddings at fixed `depth` force equal
1-WL color multisets when the initial encoder `φ0` is injective, every layer `i < depth`
has injective `aggregate` and jointly injective `combine` (jointly in both arguments;
separate injectivity in each curried argument is insufficient: with the identity
`aggregate` and a cons `combine`, vertex `0` of the four-cycle labeled `0 1 0 1`
and vertex `2` of the four-cycle labeled `0 0 1 1` receive the same depth-one feature
multiset while their round-one colors differ, and at graph level the two labelings
receive equal depth-one embeddings while their round-one color multisets differ),
and `readout` is injective.
Both graphs use the same layers, the same fixed encoder `φ0` on initial colors, and the
same `readout`. -/
theorem wlColors_eq_of_graphEmbedding_eq {C : Type u} {F : ℕ → Type u} {O : Type*}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    (initialG : V → C) (initialH : W → C) (depth : ℕ)
    (readout : Multiset (F depth) → O)
    (hφ0 : Function.Injective φ0)
    (hagg : ∀ i < depth, Function.Injective (layers i).aggregate)
    (hcomb : ∀ i < depth, Function.Injective (Function.uncurry (layers i).combine))
    (hreadout : Function.Injective readout)
    (h : graphEmbedding G layers (φ0 ∘ initialG) depth readout =
      graphEmbedding H layers (φ0 ∘ initialH) depth readout) :
    wlColors G initialG depth = wlColors H initialH depth := by
  have eG := nodeFeatures_eq_wlDecode_comp G layers φ0 initialG depth
  have eH := nodeFeatures_eq_wlDecode_comp H layers φ0 initialH depth
  simp only [graphEmbedding] at h
  have hmap := hreadout h
  rw [eG, eH, ← Multiset.map_map, ← Multiset.map_map] at hmap
  have hinjD := wlDecode_injective layers φ0 depth hφ0 hagg hcomb
  have hinjMap := Multiset.map_injective hinjD
  simpa [wlColors] using hinjMap hmap

/-- Theorem 3 (fixed depth): if 1-WL distinguishes two graphs at round `depth`, then any GNN
with an injective initial encoder, injective `aggregate` and jointly injective `combine` on
the first `depth` layers, and an injective `readout` assigns them distinct embeddings at
depth `depth`. Both graphs use the same layers, the same fixed encoder `φ0` on initial
colors, and the same `readout`. -/
theorem graphEmbedding_ne_of_wlDistinguishesAt {C : Type u} {F : ℕ → Type u} {O : Type*}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    (initialG : V → C) (initialH : W → C) (depth : ℕ)
    (readout : Multiset (F depth) → O)
    (hφ0 : Function.Injective φ0)
    (hagg : ∀ i < depth, Function.Injective (layers i).aggregate)
    (hcomb : ∀ i < depth, Function.Injective (Function.uncurry (layers i).combine))
    (hreadout : Function.Injective readout)
    (h : wlDistinguishesAt G H initialG initialH depth) :
    graphEmbedding G layers (φ0 ∘ initialG) depth readout ≠
      graphEmbedding H layers (φ0 ∘ initialH) depth readout := by
  intro heq
  exact h (wlColors_eq_of_graphEmbedding_eq G H layers φ0 initialG initialH depth
    readout hφ0 hagg hcomb hreadout heq)

/-- Combining Lemma 2 and fixed-depth Theorem 3: a GNN with an injective initial encoder,
injective `aggregate` and jointly injective `combine` on every layer `i < depth`, and an
injective `readout` separates two graphs at depth `depth` if and only if 1-WL distinguishes
them at round `depth`. Both graphs use the same layers, the same fixed encoder `φ0` on
initial colors, and the same `readout`. -/
theorem graphEmbedding_ne_iff_wlDistinguishesAt {C : Type u} {F : ℕ → Type u} {O : Type*}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    (initialG : V → C) (initialH : W → C) (depth : ℕ)
    (readout : Multiset (F depth) → O)
    (hφ0 : Function.Injective φ0)
    (hagg : ∀ i < depth, Function.Injective (layers i).aggregate)
    (hcomb : ∀ i < depth, Function.Injective (Function.uncurry (layers i).combine))
    (hreadout : Function.Injective readout) :
    graphEmbedding G layers (φ0 ∘ initialG) depth readout ≠
        graphEmbedding H layers (φ0 ∘ initialH) depth readout ↔
      wlDistinguishesAt G H initialG initialH depth := by
  constructor
  · exact wlDistinguishesAt_of_graphEmbedding_ne G H layers φ0 initialG initialH
      depth readout
  · exact graphEmbedding_ne_of_wlDistinguishesAt G H layers φ0 initialG initialH
      depth readout hφ0 hagg hcomb hreadout

end CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
