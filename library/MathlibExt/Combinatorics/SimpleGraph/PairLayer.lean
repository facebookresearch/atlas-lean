/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`CompactnessAndDegeneracy.lean`, lines 11979–11981 and 12075–12076 (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: the type definitions `PairLayer` and `PairLayerVertex` (from `PairLayer` and
`PairVertex`); the graph, its instances and all proofs are written independently.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

/-!
# Pair-layer graphs

Fix a type `α` of base labels and a depth `d`. The pair-layer graph has layers `L₀, …, L_d`:
layer `L₀` is `α`, and each layer `L_{i+1}` consists of the unordered two-element subsets of
`L_i`, regarded as the vertices of a new layer, disjoint from the earlier ones. A vertex of
`L_{i+1}` is adjacent to each of its two elements, its *parents* in `L_i`, and every edge of the
graph joins a vertex to one of its parents. When `α` has `m` elements, this is the pair-layer
graph of initial order `m` and depth `d`. As a `SimpleGraph`, it is simple by construction.

## Main definitions

* `SimpleGraph.PairLayer α i`: the layer `L_i`.
* `SimpleGraph.PairLayer.parents`: the two parents of a vertex of a positive layer.
* `SimpleGraph.PairLayerVertex α d`: the vertices of the layers `0, …, d`.
* `SimpleGraph.pairLayerGraph α d`: the pair-layer graph.
* `SimpleGraph.PairLayer.relabel` and `SimpleGraph.Iso.pairLayerGraph`: the equivalences of the
  layers and the graph isomorphism induced by a bijection of base labels.

## Main statements

* `SimpleGraph.PairLayer.card_succ`: `|L_{i+1}| = (|L_i| choose 2)`; see
  `SimpleGraph.PairLayer.card_eq_iterate` for the closed form.
* `SimpleGraph.pairLayerGraph_adj_succ_iff`: a vertex of `L_i` and a vertex of `L_{i+1}` are
  adjacent if and only if the first is a parent of the second, and
  `SimpleGraph.pairLayerGraph_adj_level`: every edge joins two consecutive layers.
* `SimpleGraph.pairLayerGraph_isBipartiteWith` and `SimpleGraph.pairLayerGraph_isBipartite`: the
  graph is bipartite, its sides being the layers of even and of odd index.
* `SimpleGraph.Iso.pairLayerGraph`: the graph does not depend on the labelling of its vertices, as
  every bijection of base labels extends to a graph isomorphism.

## Implementation notes

The layers are defined by recursion on the layer index, layer `i + 1` being the type of finite
sets of vertices of layer `i` of cardinality two; the vertices of the graph form the dependent sum
of the layers `0, …, d`, which keeps the layers disjoint. Finiteness of `α` is assumed only to
count vertices.

## References

* The pair-layer constructors, parents and adjacency in `CompactnessAndDegeneracy.lean`, lines
  11979–12153, of openai/ten-proofs at commit `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`:
  <https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11979-L12153>.
  This file formalizes the construction independently, apart from the type definitions
  `PairLayer` and `PairLayerVertex`, adapted from it (see the notice at the top of the file).
-/

@[expose] public section

open Finset

universe u v

namespace SimpleGraph

/-- **Layers of the pair-layer construction.** For a type $\alpha$ of base labels, layer $0$ is
$\alpha$, and layer $i + 1$ consists of the two-element finite sets of vertices of layer $i$. -/
def PairLayer (α : Type u) : ℕ → Type u
  | 0 => α
  | i + 1 => {s : Finset (PairLayer α i) // #s = 2}

namespace PairLayer

variable {α : Type u} {β : Type v}

instance instDecidableEq [DecidableEq α] : ∀ i, DecidableEq (PairLayer α i)
  | 0 => inferInstanceAs (DecidableEq α)
  | i + 1 =>
    letI := instDecidableEq i
    inferInstanceAs (DecidableEq {s : Finset (PairLayer α i) // #s = 2})

instance instFintype [Fintype α] : ∀ i, Fintype (PairLayer α i)
  | 0 => inferInstanceAs (Fintype α)
  | i + 1 =>
    letI := instFintype i
    inferInstanceAs (Fintype {s : Finset (PairLayer α i) // #s = 2})

/-- **Parents of a pair-layer vertex.** The parents of a vertex of layer $i + 1$ of the pair-layer
construction are the two vertices of layer $i$ that it consists of. -/
def parents {i : ℕ} (y : PairLayer α (i + 1)) : Finset (PairLayer α i) :=
  Subtype.val (p := fun s : Finset (PairLayer α i) ↦ #s = 2) y

/-- **Every vertex above layer zero has two parents.** Every vertex of a positive layer of the
pair-layer construction has exactly two parents. -/
@[simp]
theorem card_parents {i : ℕ} (y : PairLayer α (i + 1)) : #y.parents = 2 :=
  Subtype.property (p := fun s : Finset (PairLayer α i) ↦ #s = 2) y

theorem parents_injective {i : ℕ} : Function.Injective (parents (α := α) (i := i)) :=
  Subtype.val_injective (p := fun s : Finset (PairLayer α i) ↦ #s = 2)

@[simp]
theorem parents_inj {i : ℕ} {y z : PairLayer α (i + 1)} : y.parents = z.parents ↔ y = z :=
  parents_injective.eq_iff

theorem card_zero [Fintype α] : Fintype.card (PairLayer α 0) = Fintype.card α :=
  rfl

/-- **Layer sizes of the pair-layer construction.** If the type $\alpha$ of base labels is
finite, then layer $i + 1$ has $\binom{n}{2}$ vertices, where $n$ is the number of vertices of
layer $i$. -/
theorem card_succ [Fintype α] (i : ℕ) :
    Fintype.card (PairLayer α (i + 1)) = (Fintype.card (PairLayer α i)).choose 2 :=
  Fintype.card_finset_len 2

/-- **Closed form for the layer sizes.** If the type $\alpha$ of base labels is finite with $m$
elements, then layer $i$ has $f^{i}(m)$ vertices, where $f^{i}$ is the $i$-th iterate of
$f(n) = \binom{n}{2}$. -/
theorem card_eq_iterate [Fintype α] (i : ℕ) :
    Fintype.card (PairLayer α i) = (fun n ↦ n.choose 2)^[i] (Fintype.card α) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [card_succ, ih, Function.iterate_succ_apply']

/-- **Relabelling the layers.** A bijection $e : \alpha \to \beta$ of base labels induces a
bijection of every layer of the pair-layer construction: it is $e$ on layer $0$, and it sends a
vertex of layer $i + 1$, a two-element set of vertices of layer $i$, to the image of that set. -/
def relabel (e : α ≃ β) : ∀ i, PairLayer α i ≃ PairLayer β i
  | 0 => e
  | i + 1 => (relabel e i).finsetCongr.subtypeEquiv fun s ↦ by simp

@[simp]
theorem relabel_zero_apply (e : α ≃ β) (a : PairLayer α 0) : relabel e 0 a = e a :=
  rfl

@[simp]
theorem parents_relabel (e : α ≃ β) {i : ℕ} (y : PairLayer α (i + 1)) :
    (relabel e (i + 1) y).parents = y.parents.map (relabel e i).toEmbedding :=
  rfl

theorem mem_parents_relabel (e : α ≃ β) {i : ℕ} {x : PairLayer α i}
    {y : PairLayer α (i + 1)} : relabel e i x ∈ (relabel e (i + 1) y).parents ↔ x ∈ y.parents :=
  Finset.mem_map' (relabel e i).toEmbedding

theorem relabel_symm (e : α ≃ β) : ∀ i, relabel e.symm i = (relabel e i).symm
  | 0 => rfl
  | i + 1 => by
    ext y : 1
    apply parents_injective
    change y.parents.map (relabel e.symm i).toEmbedding =
      y.parents.map (relabel e i).symm.toEmbedding
    rw [relabel_symm e i]

end PairLayer

/-- **Vertices of a pair-layer graph.** A vertex of the pair-layer graph of depth $d$ over the
base labels $\alpha$ is a pair $(i, x)$ of a layer index $i \le d$ and a vertex $x$ of layer $i$,
so that distinct layers are disjoint. -/
abbrev PairLayerVertex (α : Type u) (d : ℕ) : Type u :=
  Σ i : Fin (d + 1), PairLayer α i

/-- **Pair-layer graph.** For a type $\alpha$ of base labels and a depth $d$, the pair-layer
graph has layers $L_0, \ldots, L_d$: $L_0 = \alpha$, and $L_{i+1}$ consists of the two-element
subsets of $L_i$, regarded as vertices of a new layer, disjoint from the others. Two vertices are
adjacent exactly when one of them lies in a layer $L_{i+1}$ with $i < d$ and the other is one of
its two elements in $L_i$: every edge joins a vertex to one of its two parents. When $\alpha$ has
$m$ elements, this is the pair-layer graph of initial order $m$ and depth $d$. -/
def pairLayerGraph (α : Type u) (d : ℕ) : SimpleGraph (PairLayerVertex α d) where
  Adj u v := ∃ (i : ℕ) (hi : i < d) (x : PairLayer α i) (y : PairLayer α (i + 1)),
    x ∈ y.parents ∧
      (u = ⟨⟨i, by omega⟩, x⟩ ∧ v = ⟨⟨i + 1, by omega⟩, y⟩ ∨
        u = ⟨⟨i + 1, by omega⟩, y⟩ ∧ v = ⟨⟨i, by omega⟩, x⟩)
  symm := ⟨by
    rintro u v ⟨i, hi, x, y, hxy, h⟩
    exact ⟨i, hi, x, y, hxy, h.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨by
    rintro v ⟨i, _, x, y, -, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;>
    · have h := congrArg (fun w : PairLayerVertex α d ↦ (w.1 : ℕ)) (h₁.symm.trans h₂)
      simp at h⟩

variable {α : Type u} {β : Type v}

theorem pairLayerGraph_adj {d : ℕ} {u v : PairLayerVertex α d} :
    (pairLayerGraph α d).Adj u v ↔ ∃ (i : ℕ) (hi : i < d) (x : PairLayer α i)
      (y : PairLayer α (i + 1)), x ∈ y.parents ∧
        (u = ⟨⟨i, by omega⟩, x⟩ ∧ v = ⟨⟨i + 1, by omega⟩, y⟩ ∨
          u = ⟨⟨i + 1, by omega⟩, y⟩ ∧ v = ⟨⟨i, by omega⟩, x⟩) :=
  Iff.rfl

/-- **Edges of a pair-layer graph join consecutive layers.** If two vertices of a pair-layer
graph are adjacent, then the layer index of one of them is one more than that of the other. -/
theorem pairLayerGraph_adj_level {d : ℕ} {u v : PairLayerVertex α d}
    (h : (pairLayerGraph α d).Adj u v) : (u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1 := by
  obtain ⟨i, _, x, y, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pairLayerGraph_not_adj_of_level_eq {d : ℕ} {u v : PairLayerVertex α d}
    (h : (u.1 : ℕ) = v.1) : ¬(pairLayerGraph α d).Adj u v := fun hadj ↦ by
  have := pairLayerGraph_adj_level hadj
  omega

/-- **Adjacency between consecutive layers of a pair-layer graph.** For $i < d$, a vertex $x$ of
layer $i$ and a vertex $y$ of layer $i + 1$ of the pair-layer graph of depth $d$ are adjacent if
and only if $x$ is one of the two parents of $y$. -/
theorem pairLayerGraph_adj_succ_iff {d i : ℕ} (hi : i < d) (x : PairLayer α i)
    (y : PairLayer α (i + 1)) :
    (pairLayerGraph α d).Adj ⟨⟨i, by omega⟩, x⟩ ⟨⟨i + 1, by omega⟩, y⟩ ↔ x ∈ y.parents := by
  refine ⟨?_, fun h ↦ ⟨i, hi, x, y, h, Or.inl ⟨rfl, rfl⟩⟩⟩
  rintro ⟨j, _, x', y', hxy, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · obtain ⟨hij, hx⟩ := Sigma.mk.inj_iff.mp h₁
    obtain rfl : i = j := congrArg Fin.val hij
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
    exact hxy
  · have h₁' := congrArg (fun w : PairLayerVertex α d ↦ (w.1 : ℕ)) h₁
    have h₂' := congrArg (fun w : PairLayerVertex α d ↦ (w.1 : ℕ)) h₂
    simp only at h₁' h₂'
    omega

/-- **A pair-layer graph of depth zero has no edges.** For every type $\alpha$ of base labels,
the pair-layer graph of depth $0$ over $\alpha$, whose vertices form the single layer $L_0$, is
the empty graph. -/
@[simp]
theorem pairLayerGraph_zero (α : Type u) : pairLayerGraph α 0 = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  rintro ⟨i, hi, -⟩
  omega

/-- **Pair-layer graphs are bipartite by parity.** In a pair-layer graph, every edge joins a
vertex of a layer of even index to a vertex of a layer of odd index. -/
theorem pairLayerGraph_isBipartiteWith (α : Type u) (d : ℕ) :
    (pairLayerGraph α d).IsBipartiteWith {v | Even (v.1 : ℕ)} {v | Odd (v.1 : ℕ)} where
  disjoint := Set.disjoint_left.mpr fun _ he ho ↦ Nat.not_even_iff_odd.mpr ho he
  mem_of_adj u v h := by
    simp only [Set.mem_ofPred_eq]
    rcases pairLayerGraph_adj_level h with h' | h' <;> rw [← h'] <;>
      rcases Nat.even_or_odd (u.1 : ℕ) with he | ho
    all_goals grind

/-- **Pair-layer graphs are bipartite.** Every pair-layer graph is $2$-colourable. -/
theorem pairLayerGraph_isBipartite (α : Type u) (d : ℕ) : (pairLayerGraph α d).IsBipartite :=
  (pairLayerGraph_isBipartiteWith α d).isBipartite

theorem card_pairLayerVertex [Fintype α] (d : ℕ) :
    Fintype.card (PairLayerVertex α d) = ∑ i : Fin (d + 1), Fintype.card (PairLayer α i) :=
  Fintype.card_sigma

private theorem pairLayerGraph_adj_relabel (e : α ≃ β) {d : ℕ} {u v : PairLayerVertex α d}
    (h : (pairLayerGraph α d).Adj u v) :
    (pairLayerGraph β d).Adj ⟨u.1, PairLayer.relabel e u.1 u.2⟩
      ⟨v.1, PairLayer.relabel e v.1 v.2⟩ := by
  obtain ⟨i, hi, x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨i, hi, _, _, (PairLayer.mem_parents_relabel e).2 hxy, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨i, hi, _, _, (PairLayer.mem_parents_relabel e).2 hxy, Or.inr ⟨rfl, rfl⟩⟩

/-- **Relabelling invariance of pair-layer graphs.** A bijection $e : \alpha \to \beta$ of base
labels extends to an isomorphism between the pair-layer graphs of depth $d$ over $\alpha$ and over
$\beta$: it acts as $e$ on layer $0$, and it sends a vertex of layer $i + 1$ to the vertex whose
parents are the images of its parents. -/
protected def Iso.pairLayerGraph (e : α ≃ β) (d : ℕ) :
    pairLayerGraph α d ≃g pairLayerGraph β d where
  toEquiv := Equiv.sigmaCongrRight fun i ↦ PairLayer.relabel e i
  map_rel_iff' {u v} := by
    obtain ⟨a, x⟩ := u
    obtain ⟨b, y⟩ := v
    change (pairLayerGraph β d).Adj ⟨a, PairLayer.relabel e a x⟩ ⟨b, PairLayer.relabel e b y⟩ ↔ _
    refine ⟨fun h ↦ ?_, pairLayerGraph_adj_relabel e⟩
    have h' := pairLayerGraph_adj_relabel e.symm h
    simp only [PairLayer.relabel_symm, Equiv.symm_apply_apply] at h'
    exact h'

@[simp]
theorem Iso.pairLayerGraph_apply (e : α ≃ β) (d : ℕ) (v : PairLayerVertex α d) :
    Iso.pairLayerGraph e d v = ⟨v.1, PairLayer.relabel e v.1 v.2⟩ :=
  rfl

/-- **The relabelling isomorphism extends the bijection of base labels.** The isomorphism of
pair-layer graphs induced by a bijection $e$ of base labels acts as $e$ on layer $0$. -/
theorem Iso.pairLayerGraph_apply_zero (e : α ≃ β) (d : ℕ) (a : α) :
    Iso.pairLayerGraph e d ⟨0, a⟩ = ⟨0, e a⟩ :=
  rfl

/-- **Finite pair-layer graphs of fixed depth and equal initial order are isomorphic.**
Two pair-layer graphs of the same depth over finite base types of equal cardinality are
isomorphic. -/
theorem nonempty_iso_pairLayerGraph [Fintype α] [Fintype β]
    (h : Fintype.card α = Fintype.card β) (d : ℕ) :
    Nonempty (pairLayerGraph α d ≃g pairLayerGraph β d) :=
  ⟨Iso.pairLayerGraph (Fintype.equivOfCardEq h) d⟩

end SimpleGraph
