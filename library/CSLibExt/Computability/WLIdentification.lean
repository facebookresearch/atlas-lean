/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/WLIdentification.lean`, lines 7–71
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
The source file and the repository's license file name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portions: `Graph`, `TupleColor`, `tupleColor`, `tupleHistogram`, `Equivalent`,
`Identifies`, `WLdim`, `binaryValue`, `matrixWord`, `inputWord` and `dimensionLanguage`. This
version uses `SimpleGraph`, graph isomorphisms (`≃g`), the existing one-dimensional refinement
`wlColors` and `Language Bool`.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Lattice.Nat

/-!
# Weisfeiler–Leman identification of finite graphs

Finite simple graphs on `Fin n`, the `k`-dimensional Weisfeiler–Leman tuple refinement, the
equivalence and identification notions built from it and from the 1-dimensional refinement
`CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing.wlColors`, the identification
dimension, and the binary encoding of a graph together with a dimension. These are the objects
of the decision problem "is the Weisfeiler–Leman identification dimension of `G` at most `k`?".

The refinements keep each round's old color and use exact structured colors, so colors of
different graphs are directly comparable.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.Computability.WLIdentification

open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

/-- **Finite simple graphs on `Fin n`.** A vertex count `order` and a simple graph (symmetric,
loop-free adjacency) on the vertices `Fin order`, with decidable adjacency so that colorings and
encodings compute. -/
structure Graph where
  /-- The number of vertices. -/
  order : ℕ
  /-- The simple graph on the vertices `Fin order`. -/
  graph : SimpleGraph (Fin order)
  /-- Adjacency is decidable. -/
  [decAdj : DecidableRel graph.Adj]

attribute [instance] Graph.decAdj

/-- **Tuple colors of `k`-dimensional Weisfeiler–Leman refinement.** For fixed `k`, the colors
at round `0` are the pairs of Boolean `k × k` tables, `T₀ = (Fin k → Fin k → Bool) ×
(Fin k → Fin k → Bool)`, and the colors at round `s + 1` are
`Tₛ₊₁ = Tₛ × Multiset (Fin k → Tₛ)`. The type has no graph or vertex argument; which of its
elements a graph realizes is given by `tupleColor`. -/
def TupleColor (k : ℕ) : ℕ → Type
  | 0 => (Fin k → Fin k → Bool) × (Fin k → Fin k → Bool)
  | s + 1 => TupleColor k s × Multiset (Fin k → TupleColor k s)

/-- **`k`-dimensional Weisfeiler–Leman tuple coloring.** At round `0` a `k`-tuple `v` of
vertices of `G` gets the pair of tables `(i, j) ↦ (v i = v j)` and
`(i, j) ↦ (v i is adjacent to v j)`. At round `s + 1` it gets its round-`s` color together
with the multiset, over all vertices `z`, of the whole vector
`i ↦ (round-s color of v with its i-th entry replaced by z)`. -/
def tupleColor (G : Graph) (k : ℕ) : (s : ℕ) → (Fin k → Fin G.order) → TupleColor k s
  | 0, v => (fun i j => decide (v i = v j), fun i j => decide (G.graph.Adj (v i) (v j)))
  | s + 1, v => (tupleColor G k s v,
      Finset.univ.val.map (fun z => fun i => tupleColor G k s (Function.update v i z)))

/-- **Tuple histogram.** The multiset of round-`s` colors of all ordered `k`-tuples of
vertices of `G`, one entry per tuple, repeated vertices included; for `k = 0` the empty tuple
contributes one entry, even when `G` has no vertices. -/
def tupleHistogram (G : Graph) (k s : ℕ) : Multiset (TupleColor k s) :=
  Finset.univ.val.map (tupleColor G k s)

/-- **Weisfeiler–Leman equivalence.** For `k = 1`, graphs `G` and `H` are equivalent when, at
every round `s`, their multisets of 1-dimensional colors from uniform initial colors agree
(`wlColors` with the initial coloring `fun _ => ()`). For every other `k`, `0` included, they
are equivalent when their `k`-tuple histograms agree at every round. -/
def Equivalent (k : ℕ) (G H : Graph) : Prop :=
  if k = 1 then ∀ s, wlColors G.graph (fun _ => ()) s = wlColors H.graph (fun _ => ()) s
  else ∀ s, tupleHistogram G k s = tupleHistogram H k s

/-- **Identification.** Dimension `k` identifies `G` when every graph `H`, of any order, that
is `k`-equivalent to `G` is isomorphic to `G`: there is a graph isomorphism
`G.graph ≃g H.graph`. -/
def Identifies (k : ℕ) (G : Graph) : Prop :=
  ∀ H : Graph, Equivalent k G H → Nonempty (G.graph ≃g H.graph)

/-- **Weisfeiler–Leman identification dimension.** The infimum, in `ℕ`, of the positive
dimensions that identify `G`; by the convention for `sInf` on `ℕ` it is `0` when no positive
dimension identifies `G`. -/
noncomputable def WLdim (G : Graph) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Identifies k G}

/-- **Binary value.** The natural number that a bit word denotes, read most-significant bit
first: starting from `0`, each bit `b` replaces the value `z` by `2 * z + b`. The empty word
denotes `0`. -/
def binaryValue (bits : List Bool) : ℕ :=
  bits.foldl (fun z b => 2 * z + if b then 1 else 0) 0

/-- **Adjacency word.** The rows of the adjacency matrix of `G` concatenated in order, the
entry in row `i` and column `j` being whether `i` is adjacent to `j`; the diagonal and both
symmetric entries are included, and a graph with no vertices gives the empty word. -/
def matrixWord (G : Graph) : List Bool :=
  (List.ofFn fun i : Fin G.order => List.ofFn fun j => decide (G.graph.Adj i j)).flatten

/-- **Input encoding.** `G.order` ones, then a zero, then `matrixWord G`, then the word `bits`
unchanged; the encoder does not check that `bits` is a canonical binary numeral. -/
def inputWord (G : Graph) (bits : List Bool) : List Bool :=
  List.replicate G.order true ++ [false] ++ matrixWord G ++ bits

/-- **The identification-dimension language.** The words `inputWord G bits` where `G` has
positive order, `bits` begins with `1` and denotes a positive number, and
`WLdim G ≤ binaryValue bits`. Every other word, a malformed one included, is outside the
language. -/
def dimensionLanguage : Language Bool :=
  {w | ∃ (G : Graph) (bits : List Bool),
    0 < G.order ∧ (∃ tail, bits = true :: tail) ∧ 0 < binaryValue bits ∧
    w = inputWord G bits ∧ WLdim G ≤ binaryValue bits}

/-- **Length of the adjacency word.** The adjacency word of `G` has `G.order * G.order` bits. -/
theorem length_matrixWord (G : Graph) : (matrixWord G).length = G.order * G.order := by
  simp [matrixWord, List.length_flatten, Function.comp_def, List.ofFn_const, List.sum_replicate]

private theorem replicate_append_false_inj {a b : ℕ} {l l' : List Bool}
    (h : List.replicate a true ++ false :: l = List.replicate b true ++ false :: l') :
    a = b ∧ l = l' := by
  induction a generalizing b with
  | zero => cases b <;> simp_all [List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact (ih h).imp (congrArg (· + 1)) id

/-- **Decoding an input word.** Equal input words have graphs of the same order and the same
dimension bits. -/
theorem order_eq_and_bits_eq_of_inputWord_eq {G H : Graph} {bits bits' : List Bool}
    (h : inputWord G bits = inputWord H bits') : G.order = H.order ∧ bits = bits' := by
  simp only [inputWord, List.append_assoc, List.singleton_append] at h
  obtain ⟨hn, hrest⟩ := replicate_append_false_inj h
  refine ⟨hn, (List.append_inj hrest ?_).2⟩
  rw [length_matrixWord, length_matrixWord, hn]

/-- **A dimension suffix beginning with `0` is rejected.** If `bits` begins with `0`, then
`inputWord G bits` is not in `dimensionLanguage`, whatever `G` is. -/
theorem inputWord_not_mem_dimensionLanguage_of_head_false (G : Graph) {bits tail : List Bool}
    (hbits : bits = false :: tail) : inputWord G bits ∉ dimensionLanguage := by
  rintro ⟨H, bits', -, ⟨tail', rfl⟩, -, hw, -⟩
  have := (order_eq_and_bits_eq_of_inputWord_eq hw).2
  simp [hbits] at this

end CSLibExt.Computability.WLIdentification
