/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnIndex
public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Data.List.Chain
import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn

/-!
# The compressed de Bruijn graph of a pan-genome

Let `S` be a finite string, typically the concatenation `S¹#S²#⋯#Sᵈ$` of several genomes separated
by a character `#` whose occurrences are treated as distinct characters and ended by a unique
sentinel `$`. The de Bruijn graph of order `k` of `S` (Beller and Ohlebusch 2016) has a node for
each distinct `k`-mer of `S` and an edge `(u, v)` when `u = S[i..i+k-1]` and `v = S[i+1..i+k]` for
some `i`: edges record consecutive occurrence in `S`, not a mere overlap of `k - 1` letters. Here
the edges are those of the de Bruijn multigraph `DeBruijn.deBruijnEdges (k + 1) S`. The compressed
de Bruijn graph merges every step from `u` to `v` in which `u` is the only predecessor of `v` and
`v` is the only successor of `u`; its nodes are the maximal chains of merged steps
(`IsCompressedNode`), each labeled by the string that its chain spells, and it has an edge from one
node to another when the last `k`-mer of the first and the first `k`-mer of the second form an
edge. A node whose label occurs once in `S` is a unique node, one whose label occurs at least twice
a repeat node.

Positions are zero-based, and the separators `#` are distinct letters of the alphabet. Left- and
right-maximal repeats (`IsLeftMaximal`, `IsRightMaximal`) are those of
`CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnIndex`, with a virtual character before an
occurrence at position `0` and after one that ends `S`.

## Main results

* `two_le_card_preds_iff`, `two_le_card_succs_iff`: Lemma 1 for `k`-mers. For `k ≥ 1`, a `k`-mer
  that is not a prefix of `S` has at least two distinct predecessors exactly when it is a
  left-maximal repeat, and a `k`-mer that is not a suffix of `S` has at least two distinct
  successors exactly when it is a right-maximal repeat; `two_le_card_succs_iff_of_hasEndSentinel`
  drops the suffix condition when `S` ends with a unique sentinel.
* `exists_two_preds_iff` (Lemma 1): for `k ≥ 1`, a node of the compressed graph other than the
  start node has at least two distinct predecessors exactly when the length-`k` prefix of its label
  is a left-maximal repeat. `exists_two_succs_iff`: a node other than the stop node has at least
  two distinct successors exactly when the length-`k` suffix of its label is a right-maximal
  repeat; `exists_two_succs_iff_of_hasEndSentinel` states this for every node when `S` ends with a
  unique sentinel.
* `IsCompressedNode.eq_of_head`, `IsCompressedNode.eq_of_getLast`: a node of the compressed graph is
  determined by its first `k`-mer and by its last one. `exists_isCompressedNode_getLast`,
  `exists_isCompressedNode_head`: a `k`-mer of `S` without a merged successor ends a node, and one
  without a merged predecessor starts a node.
* `take_label`, `drop_label`: the label `spell P` of a node `P` starts with its first `k`-mer and,
  for `k ≥ 1`, ends with its last one. When `S` ends with a unique sentinel and `k ≥ 1`, the label
  is a substring of `S` (`label_isInfix`), so every node is a unique node or a repeat node and not
  both (`isUniqueNode_or_isRepeatNode`).

## Notes

* Without an end sentinel the successor half needs its stop-node condition: in `ACAC` the last
  `2`-mer `AC` is a right-maximal repeat only through the virtual end character and has one
  successor. Merged steps may then also form a cycle, as `AC → CA → AC` in `ACAC`, where neither
  `[AC, CA]` nor `[CA]` is a node (see the tests).
* The implicit representation, the bit vector `B_r` and Lemma 2 are in
  `CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnIndex`; no construction algorithm and no
  running time is formalized.
* `CSLibExt.Bioinformatics.Assembly.DeBruijnJunctions` builds the graph `G(S, k)` of a set of
  strings from the same multigraphs `deBruijnEdges (k + 1) s`. Its compaction keeps the junctions as
  vertices and makes each maximal non-branching path between them an edge, while the compressed
  graph here makes each maximal chain of merged steps a node.

## References

* T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome
  analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de
  Bruijn graph" and Lemma 1, <https://doi.org/10.1186/s13015-016-0083-7>.
-/

open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (mem_kmers_iff)

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.CompressedDeBruijn

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Assembly.DeBruijn
open Cslib.Bioinformatics.Indexing.MaximalRepeats
open Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex

/-! ### Maximal chains of a deterministic relation -/

section Chains

variable {β : Type*} {M : β → β → Prop}

-- A nonempty `M`-chain that no `M`-step extends at either end.
private def IsMaxChain (M : β → β → Prop) (P : List β) : Prop :=
  P ≠ [] ∧ P.IsChain M ∧ (∀ x ∈ P.head?, ∀ u, ¬M u x) ∧ ∀ x ∈ P.getLast?, ∀ w, ¬M x w

private theorem IsMaxChain.reverse {P : List β} (h : IsMaxChain M P) :
    IsMaxChain (fun a b => M b a) P.reverse := by
  obtain ⟨hne, hc, hh, hl⟩ := h
  refine ⟨by simpa using hne, List.isChain_reverse.mpr hc, ?_, ?_⟩
  · intro x hx u hu
    rw [List.head?_reverse] at hx
    exact hl x hx u hu
  · intro x hx w hw
    rw [List.getLast?_reverse] at hx
    exact hh x hx w hw

-- Two chains of a forward-deterministic relation from one start: one is a prefix of the other.
private theorem prefix_or_prefix (hdet : ∀ {a b c : β}, M a b → M a c → b = c) :
    ∀ (x : β) (l₁ l₂ : List β), (x :: l₁).IsChain M → (x :: l₂).IsChain M →
      x :: l₁ <+: x :: l₂ ∨ x :: l₂ <+: x :: l₁
  | x, [], l₂, _, _ => Or.inl ((List.prefix_cons_inj x).mpr (List.nil_prefix))
  | x, _ :: _, [], _, _ => Or.inr ((List.prefix_cons_inj x).mpr (List.nil_prefix))
  | x, a :: l₁, b :: l₂, h₁, h₂ => by
    obtain ⟨hxa, ha⟩ := List.isChain_cons_cons.mp h₁
    obtain ⟨hxb, hb⟩ := List.isChain_cons_cons.mp h₂
    obtain rfl := hdet hxa hxb
    exact (prefix_or_prefix hdet a l₁ l₂ ha hb).imp (List.prefix_cons_inj x).mpr
      (List.prefix_cons_inj x).mpr

private theorem IsMaxChain.eq_of_prefix {P Q : List β} (hP : IsMaxChain M P) (hQ : Q.IsChain M)
    (h : P <+: Q) : P = Q := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp
  | cons z t =>
    exfalso
    have hz := hQ.rel_getLast_head_of_append hP.1 (List.cons_ne_nil z t)
    exact hP.2.2.2 _ (List.getLast?_eq_some_getLast hP.1) _ hz

private theorem IsMaxChain.eq_of_head (hdet : ∀ {a b c : β}, M a b → M a c → b = c)
    {P Q : List β} (hP : IsMaxChain M P) (hQ : IsMaxChain M Q) (h : P.head? = Q.head?) :
    P = Q := by
  obtain ⟨x, l₁, rfl⟩ := List.exists_cons_of_ne_nil hP.1
  obtain ⟨y, l₂, rfl⟩ := List.exists_cons_of_ne_nil hQ.1
  simp only [List.head?_cons, Option.some.injEq] at h
  subst h
  rcases prefix_or_prefix (M := M) hdet x l₁ l₂ hP.2.1 hQ.2.1 with h | h
  · exact hP.eq_of_prefix hQ.2.1 h
  · exact (hQ.eq_of_prefix hP.2.1 h).symm

private theorem IsMaxChain.eq_of_getLast (hdet : ∀ {a b c : β}, M a c → M b c → a = b)
    {P Q : List β} (hP : IsMaxChain M P) (hQ : IsMaxChain M Q) (h : P.getLast? = Q.getLast?) :
    P = Q := by
  have := IsMaxChain.eq_of_head (M := fun a b => M b a) (fun h₁ h₂ => hdet h₁ h₂) hP.reverse
    hQ.reverse (by rw [List.head?_reverse, List.head?_reverse, h])
  simpa using congrArg List.reverse this

-- Walking backwards along a forward-deterministic relation from an element without a successor
-- never revisits an element, so it ends, within a finite set, at a maximal chain.
private theorem exists_isMaxChain_getLast
    (hdet : ∀ {a b c : β}, M a b → M a c → b = c) (V : Finset β)
    (hV : ∀ {a b : β}, M a b → a ∈ V) {u : β} (hu : u ∈ V) (hend : ∀ w, ¬M u w) :
    ∃ P, IsMaxChain M P ∧ (∀ x ∈ P, x ∈ V) ∧ P.getLast? = some u := by
  classical
  induction V using Finset.strongInduction generalizing M u with
  | H V ih =>
    by_cases hp : ∃ p, M p u
    · obtain ⟨p, hpu⟩ := hp
      have hmem : ∀ {a b}, M a b → a ∈ V.erase u := fun h =>
        Finset.mem_erase.mpr ⟨fun e => hend _ (e ▸ h), hV h⟩
      -- Without `u` and the steps into it, a maximal chain ends at `p`; append `u` to it.
      obtain ⟨P, ⟨hP, hc, hh, -⟩, hPV, hl⟩ := ih _ (Finset.erase_ssubset hu)
        (M := fun a b => M a b ∧ b ≠ u) (fun h₁ h₂ => hdet h₁.1 h₂.1) (fun h => hmem h.1)
        (hmem hpu) fun w h => h.2 (hdet h.1 hpu)
      refine ⟨P ++ [u], ⟨by simp, ?_, ?_, by simpa using hend⟩, ?_, by simp⟩
      · refine List.isChain_append.mpr ⟨hc.imp fun _ _ h => h.1, .singleton u, ?_⟩
        simpa [hl] using hpu
      · intro x hx w hw
        rw [List.head?_append_of_ne_nil _ hP] at hx
        exact hh x hx w ⟨hw, Finset.ne_of_mem_erase (hPV x (List.mem_of_mem_head? hx))⟩
      · simpa [hu, or_imp, forall_and] using fun x hx => Finset.mem_of_mem_erase (hPV x hx)
    · exact ⟨[u], ⟨by simp, .singleton u, by simpa using hp, by simpa using hend⟩, by simpa, rfl⟩

end Chains

variable {α : Type*}

/-! ### The de Bruijn graph of a string -/

section Graph

variable [DecidableEq α]

/-- **Nodes of the de Bruijn graph of a string.** For an order `k` and a finite string `S` over an
alphabet with decidable equality, the nodes of the de Bruijn graph of order `k` of `S` are the
distinct `k`-mers of `S`: the words `S[i..i+k-1]` (zero-based) for `i + k ≤ |S|`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
def nodes (k : ℕ) (S : List α) : Finset (List α) :=
  (kmers k S).toFinset

/-- **Edges of the de Bruijn graph of a string.** For an order `k`, a finite string `S` over an
alphabet with decidable equality and words `u` and `v`, there is an edge `(u, v)` when `u` and `v`
occur consecutively in `S`: some `(k + 1)`-mer `w` of `S` has `u` as its first `k` letters and `v`
as its last `k` letters (the edge `kmerEdge w` of the de Bruijn multigraph
`deBruijnEdges (k + 1) S`), that is, `u = S[i..i+k-1]` and `v = S[i+1..i+k]` for some `i`
(`adj_iff`). A mere overlap of `k - 1` letters does not make an edge.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
def Adj (k : ℕ) (S u v : List α) : Prop :=
  (u, v) ∈ deBruijnEdges (k + 1) S

instance (k : ℕ) (S : List α) : DecidableRel (Adj k S) := fun u v => by
  unfold Adj
  infer_instance

/-- **Predecessors of a node.** For an order `k`, a finite string `S` over an alphabet with
decidable equality and a word `v`, the distinct words `u` with an edge `(u, v)` in the de Bruijn
graph of order `k` of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
def preds (k : ℕ) (S v : List α) : Finset (List α) :=
  (((deBruijnEdges (k + 1) S).filter fun e => decide (e.2 = v)).map Prod.fst).toFinset

/-- **Successors of a node.** For an order `k`, a finite string `S` over an alphabet with
decidable equality and a word `u`, the distinct words `v` with an edge `(u, v)` in the de Bruijn
graph of order `k` of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
def succs (k : ℕ) (S u : List α) : Finset (List α) :=
  (((deBruijnEdges (k + 1) S).filter fun e => decide (e.1 = u)).map Prod.snd).toFinset

/-- **Membership in the predecessors.** For an order `k`, a finite string `S` over an alphabet with
decidable equality and words `u` and `v`, `u` is a predecessor of `v` exactly when `(u, v)` is an
edge of the de Bruijn graph of order `k` of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem mem_preds {k : ℕ} {S u v : List α} : u ∈ preds k S v ↔ Adj k S u v := by
  simp [preds, Adj]

/-- **Membership in the successors.** For an order `k`, a finite string `S` over an alphabet with
decidable equality and words `u` and `v`, `v` is a successor of `u` exactly when `(u, v)` is an
edge of the de Bruijn graph of order `k` of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem mem_succs {k : ℕ} {S u v : List α} : v ∈ succs k S u ↔ Adj k S u v := by
  simp [succs, Adj]

/-- **Membership in the nodes.** For an order `k`, a finite string `S` over an alphabet with
decidable equality and a word `x`, `x` is a node of the de Bruijn graph of order `k` of `S` exactly
when it has length `k` and is a substring of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem mem_nodes {k : ℕ} {S x : List α} : x ∈ nodes k S ↔ x.length = k ∧ x <:+: S := by
  rw [nodes, List.mem_toFinset, mem_kmers_iff]

omit [DecidableEq α] in
/-- **Edges are consecutive occurrences.** For an order `k`, a finite string `S` over an alphabet
with decidable equality and words `u` and `v`, there is an edge `(u, v)` in the de Bruijn graph of
order `k` of `S` exactly when `u = S[i..i+k-1]` and `v = S[i+1..i+k]` for some zero-based `i`
with `i + k < |S|`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem adj_iff {k : ℕ} {S u v : List α} :
    Adj k S u v ↔ ∃ i, i + k < S.length ∧ u = (S.drop i).take k ∧ v = (S.drop (i + 1)).take k := by
  simp only [Adj, deBruijnEdges, kmers, List.mem_map, List.mem_range, kmerEdge, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl, rfl⟩
    refine ⟨i, by omega, ?_, ?_⟩
    · rw [List.dropLast_take (by simp; omega)]
      simp
    · rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.tail_cons]
  · rintro ⟨i, hi, rfl, rfl⟩
    refine ⟨_, ⟨i, by omega, rfl⟩, ?_, ?_⟩
    · rw [List.dropLast_take (by simp; omega)]
      simp
    · rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.tail_cons]

-- An edge into a word of length `k` comes from a letter left of an occurrence of it.
omit [DecidableEq α] in
private theorem adj_iff_cons {k : ℕ} {S u v : List α} (hv : v.length = k) :
    Adj k S u v ↔ ∃ c, c :: v <:+: S ∧ u = (c :: v).dropLast := by
  simp only [Adj, deBruijnEdges, List.mem_map, kmerEdge, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    obtain ⟨hlen, hinf⟩ := mem_kmers_iff.mp hw
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by rintro rfl; simp at hlen)
    exact ⟨c, hinf, rfl⟩
  · rintro ⟨c, hinf, rfl⟩
    exact ⟨c :: v, mem_kmers_iff.mpr ⟨by simp [hv], hinf⟩, rfl, rfl⟩

-- An edge out of a word of length `k` goes to a letter right of an occurrence of it.
omit [DecidableEq α] in
private theorem adj_iff_concat {k : ℕ} {S u v : List α} (hu : u.length = k) :
    Adj k S u v ↔ ∃ c, u ++ [c] <:+: S ∧ v = (u ++ [c]).tail := by
  simp only [Adj, deBruijnEdges, List.mem_map, kmerEdge, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    obtain ⟨hlen, hinf⟩ := mem_kmers_iff.mp hw
    have hne : w ≠ [] := by rintro rfl; simp at hlen
    refine ⟨w.getLast hne, by rwa [List.dropLast_append_getLast hne], ?_⟩
    rw [List.dropLast_append_getLast hne]
  · rintro ⟨c, hinf, rfl⟩
    exact ⟨u ++ [c], mem_kmers_iff.mpr ⟨by simp [hu], hinf⟩, by simp, rfl⟩

/-- **The ends of an edge are nodes.** For an order `k`, a finite string `S` over an alphabet
with decidable equality and an edge `(u, v)` of the de Bruijn graph of order `k` of `S`, both `u`
and `v` are nodes.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem mem_nodes_of_adj {k : ℕ} {S u v : List α} (h : Adj k S u v) :
    u ∈ nodes k S ∧ v ∈ nodes k S := by
  obtain ⟨i, hi, rfl, rfl⟩ := adj_iff.mp h
  refine ⟨mem_nodes.mpr ⟨by simp; omega, ?_⟩, mem_nodes.mpr ⟨by simp; omega, ?_⟩⟩
  · exact (List.take_prefix k (S.drop i)).isInfix.trans (List.drop_suffix i S).isInfix
  · exact (List.take_prefix k (S.drop (i + 1))).isInfix.trans (List.drop_suffix (i + 1) S).isInfix

/-! ### Branching nodes and maximal repeats (`k`-mer level) -/

private theorem none_mem_leftChars_iff {S v : List α} : none ∈ leftChars S v ↔ v <+: S := by
  rw [mem_leftChars]
  constructor
  · rintro ⟨p, hp, hl⟩
    cases p with
    | zero => simpa using hp.2
    | succ p =>
      have hp' : p < S.length := by have := hp.1; omega
      simp [leftChar_succ, List.getElem?_eq_getElem hp'] at hl
  · intro h
    exact ⟨0, ⟨Nat.zero_le _, by simpa using h⟩, rfl⟩

private theorem none_mem_rightChars_iff {S u : List α} : none ∈ rightChars S u ↔ u <:+ S := by
  rw [mem_rightChars]
  constructor
  · rintro ⟨p, hp, hr⟩
    simp only [rightChar, List.getElem?_eq_none_iff] at hr
    have hlen := hp.2.length_le
    simp only [List.length_drop] at hlen
    rw [hp.2.eq_of_length (by simp; omega)]
    exact List.drop_suffix p S
  · intro h
    have hl := h.length_le
    refine ⟨S.length - u.length, ⟨by omega, ?_⟩, ?_⟩
    · rw [← List.suffix_iff_eq_drop.mp h]
    · simp only [rightChar, List.getElem?_eq_none_iff]
      omega

-- If an injective `f` maps the characters in `C` onto `s` and `C` lacks the virtual character, then
-- `s` and `C` have the same size.
omit [DecidableEq α] in
private theorem card_eq_of_mem_iff {s : Finset (List α)} {C : Finset (Option α)}
    {f : α → List α} (hf : Function.Injective f) (hnone : none ∉ C)
    (h : ∀ x, x ∈ s ↔ ∃ c, some c ∈ C ∧ x = f c) : s.card = C.card := by
  classical
  rw [show s = C.eraseNone.image f by ext; simp [h, eq_comm], Finset.card_image_of_injective _ hf,
    Finset.card_eraseNone_of_notMem hnone]

/-- **Predecessors and left characters.** For an order `k ≥ 1`, a finite string `S` over an
alphabet with decidable equality and a word `v` of length `k` that is not a prefix of `S` (so it
is not the first `k`-mer of `S`), the number of distinct predecessors of `v` in the de Bruijn graph
of order `k` of `S` is the number of distinct characters left of the occurrences of `v`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, the `k`-mer
counting step behind Lemma 1. -/
theorem card_preds_eq {k : ℕ} {S v : List α} (hk : 1 ≤ k) (hv : v.length = k)
    (hstart : ¬v <+: S) : (preds k S v).card = (leftChars S v).card := by
  have hne : v ≠ [] := by rintro rfl; simp at hv; omega
  refine card_eq_of_mem_iff (f := fun c => (c :: v).dropLast) (fun a b h => ?_)
    (mt none_mem_leftChars_iff.mp hstart) fun u => ?_
  · simpa [List.dropLast_cons_of_ne_nil hne] using h
  · simp only [mem_preds, adj_iff_cons hv, some_mem_leftChars]

/-- **Successors and right characters.** For an order `k ≥ 1`, a finite string `S` over an
alphabet with decidable equality and a word `u` of length `k` that is not a suffix of `S` (so it is
not the last `k`-mer of `S`), the number of distinct successors of `u` in the de Bruijn graph of
order `k` of `S` is the number of distinct characters right of the occurrences of `u`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, the `k`-mer
counting step behind Lemma 1. -/
theorem card_succs_eq {k : ℕ} {S u : List α} (hk : 1 ≤ k) (hu : u.length = k)
    (hstop : ¬u <:+ S) : (succs k S u).card = (rightChars S u).card := by
  have hne : u ≠ [] := by rintro rfl; simp at hu; omega
  refine card_eq_of_mem_iff (f := fun c => (u ++ [c]).tail) (fun a b h => ?_)
    (mt none_mem_rightChars_iff.mp hstop) fun v => ?_
  · simpa [List.tail_append_of_ne_nil hne] using h
  · simp only [mem_succs, adj_iff_concat hu, some_mem_rightChars]

/-- **Lemma 1 for `k`-mers: two predecessors.** For an order `k ≥ 1`, a finite string `S` over an
alphabet with decidable equality and a word `v` of length `k` that is not a prefix of `S`, the node
`v` has at least two distinct predecessors in the de Bruijn graph of order `k` of `S` exactly when
`v` is a left-maximal repeat of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, Lemma 1. -/
theorem two_le_card_preds_iff {k : ℕ} {S v : List α} (hk : 1 ≤ k) (hv : v.length = k)
    (hstart : ¬v <+: S) : 2 ≤ (preds k S v).card ↔ IsLeftMaximal S v := by
  rw [card_preds_eq hk hv hstart]
  rfl

/-- **Lemma 1 for `k`-mers: two successors.** For an order `k ≥ 1`, a finite string `S` over an
alphabet with decidable equality and a word `u` of length `k` that is not a suffix of `S`, the node
`u` has at least two distinct successors in the de Bruijn graph of order `k` of `S` exactly when
`u` is a right-maximal repeat of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, Lemma 1. -/
theorem two_le_card_succs_iff {k : ℕ} {S u : List α} (hk : 1 ≤ k) (hu : u.length = k)
    (hstop : ¬u <:+ S) : 2 ≤ (succs k S u).card ↔ IsRightMaximal S u := by
  rw [card_succs_eq hk hu hstop]
  rfl

/-- **Unique end sentinel.** A finite string `S` ends with a sentinel when its last letter occurs
nowhere else in `S`, as the end character `$` of a pan-genome string `S¹#S²#⋯#Sᵈ$` does.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Preliminaries" (`S` has the sentinel character at the end and nowhere else). -/
def HasEndSentinel (S : List α) : Prop :=
  ∃ T z, S = T ++ [z] ∧ z ∉ T

-- With an end sentinel, a nonempty suffix of `S` occurs only at the end of `S`.
private theorem rightChars_subset_of_suffix {S u : List α} (hS : HasEndSentinel S)
    (hu : u ≠ []) (h : u <:+ S) : rightChars S u ⊆ {none} := by
  intro c hc
  obtain ⟨p, hp, rfl⟩ := mem_rightChars.mp hc
  rw [Finset.mem_singleton]
  simp only [rightChar, List.getElem?_eq_none_iff]
  by_contra hlt
  obtain ⟨T, z, rfl, hz⟩ := hS
  have hlast : u.getLast hu = z := by
    obtain ⟨t, ht⟩ := h
    have := congrArg List.getLast? ht
    rw [List.getLast?_append_of_ne_nil _ hu, List.getLast?_eq_some_getLast hu] at this
    simpa using this
  have hlen : 0 < u.length := List.length_pos_of_ne_nil hu
  have hi : u.length - 1 < u.length := by omega
  have hpre := hp.2.getElem hi
  rw [List.getElem_drop] at hpre
  have hidx : p + (u.length - 1) < T.length := by simp at hlt; omega
  rw [List.getElem_append_left hidx, ← List.getLast_eq_getElem hu, hlast] at hpre
  exact hz (hpre ▸ List.getElem_mem hidx)

-- With an end sentinel, the last `k`-mer of `S` has no successor.
private theorem succs_eq_empty_of_suffix {k : ℕ} {S u : List α} (hS : HasEndSentinel S)
    (hk : 1 ≤ k) (hu : u.length = k) (h : u <:+ S) : succs k S u = ∅ := by
  have hne : u ≠ [] := by rintro rfl; simp at hu; omega
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  obtain ⟨c, hc, -⟩ := (adj_iff_concat hu).mp (mem_succs.mp hv)
  have := rightChars_subset_of_suffix hS hne h (some_mem_rightChars.mpr hc)
  simp at this

-- With an end sentinel, a nonempty suffix of `S` is not a right-maximal repeat.
private theorem not_isRightMaximal_of_suffix {S u : List α} (hS : HasEndSentinel S)
    (hu : u ≠ []) (h : u <:+ S) : ¬IsRightMaximal S u := by
  intro hR
  have := Finset.card_le_card (rightChars_subset_of_suffix hS hu h)
  unfold IsRightMaximal at hR
  simp at this
  omega

/-- **Lemma 1 for `k`-mers with an end sentinel: two successors.** For an order `k ≥ 1`, a finite
string `S` over an alphabet with decidable equality that ends with a unique sentinel, and a word
`u` of length `k`, the node `u` has at least two distinct successors in the de Bruijn graph of
order `k` of `S` exactly when `u` is a right-maximal repeat of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, Lemma 1. -/
theorem two_le_card_succs_iff_of_hasEndSentinel {k : ℕ} {S u : List α} (hk : 1 ≤ k)
    (hS : HasEndSentinel S) (hu : u.length = k) :
    2 ≤ (succs k S u).card ↔ IsRightMaximal S u := by
  by_cases h : u <:+ S
  · have hne : u ≠ [] := by rintro rfl; simp at hu; omega
    rw [succs_eq_empty_of_suffix hS hk hu h]
    exact iff_of_false (by simp) (not_isRightMaximal_of_suffix hS hne h)
  · exact two_le_card_succs_iff hk hu h

end Graph

/-! ### The compressed de Bruijn graph -/

section Compressed

variable [DecidableEq α]

/-- **Merge step.** For an order `k`, a finite string `S` over an alphabet with decidable equality
and nodes `u` and `v`, the step from `u` to `v` is merged by compression when `u` is the only
predecessor of `v` and `v` is the only successor of `u` (there may be several edges `(u, v)`).

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
def Merges (k : ℕ) (S u v : List α) : Prop :=
  preds k S v = {u} ∧ succs k S u = {v}

instance (k : ℕ) (S : List α) : DecidableRel (Merges k S) := fun u v => by
  unfold Merges
  infer_instance

/-- **Node of the compressed de Bruijn graph.** For an order `k`, a finite string `S` over an
alphabet with decidable equality and a list `P` of words, `P` is a node of the compressed de Bruijn
graph of order `k` of `S` when it is a maximal non-branching chain: a nonempty list of nodes of the
de Bruijn graph of order `k` of `S` in which every step is merged (`Merges`), whose first node is
not entered by a merged step and whose last node is not left by one. The node is labeled by the
string `spell P` that its chain spells (`DeBruijn.spell`): its first `k`-mer followed by the last
letter of each later one.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (merging non-branching chains of nodes). -/
def IsCompressedNode (k : ℕ) (S : List α) (P : List (List α)) : Prop :=
  P ≠ [] ∧ (∀ x ∈ P, x ∈ nodes k S) ∧ P.IsChain (Merges k S) ∧
    (∀ x ∈ P.head?, ∀ u, ¬Merges k S u x) ∧ ∀ x ∈ P.getLast?, ∀ w, ¬Merges k S x w

instance (k : ℕ) (S : List α) (P : List (List α)) : Decidable (IsCompressedNode k S P) :=
  decidable_of_iff (P ≠ [] ∧ (∀ x ∈ P, x ∈ nodes k S) ∧ P.IsChain (Merges k S) ∧
      (∀ x ∈ P.head?, ∀ u ∈ preds k S x, ¬Merges k S u x) ∧
        ∀ x ∈ P.getLast?, ∀ w ∈ succs k S x, ¬Merges k S x w) <| by
    unfold IsCompressedNode
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
    · refine forall₂_congr fun x _ => ⟨fun h u hu => ?_, fun h u _ => h u⟩
      exact h u (by rw [hu.1]; exact Finset.mem_singleton_self u) hu
    · refine forall₂_congr fun x _ => ⟨fun h w hw => ?_, fun h w _ => h w⟩
      exact h w (by rw [hw.2]; exact Finset.mem_singleton_self w) hw

/-- **Edges of the compressed de Bruijn graph.** For an order `k`, a finite string `S` over an
alphabet with decidable equality and compressed nodes `P` and `Q`, there is an edge from `P` to `Q`
when the last `k`-mer of `P` and the first `k`-mer of `Q` form an edge of the de Bruijn graph of
order `k` of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (a merged node has the predecessors of `u` and the successors of
`v`). -/
def CompressedAdj (k : ℕ) (S : List α) (P Q : List (List α)) : Prop :=
  ∃ x ∈ P.getLast?, ∃ y ∈ Q.head?, Adj k S x y

instance (k : ℕ) (S : List α) : DecidableRel (CompressedAdj k S) := fun P Q => by
  unfold CompressedAdj
  infer_instance

private theorem merges_fdet {k : ℕ} {S : List α} {u v w : List α} (h₁ : Merges k S u v)
    (h₂ : Merges k S u w) : v = w :=
  Finset.singleton_inj.mp (h₁.2.symm.trans h₂.2)

private theorem merges_bdet {k : ℕ} {S : List α} {u v w : List α} (h₁ : Merges k S u w)
    (h₂ : Merges k S v w) : u = v :=
  Finset.singleton_inj.mp (h₁.1.symm.trans h₂.1)

private theorem adj_of_merges {k : ℕ} {S u v : List α} (h : Merges k S u v) : Adj k S u v :=
  mem_preds.mp (by rw [h.1]; exact Finset.mem_singleton_self u)

private theorem IsCompressedNode.isMaxChain {k : ℕ} {S : List α} {P : List (List α)}
    (h : IsCompressedNode k S P) : IsMaxChain (Merges k S) P :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **A compressed node is determined by its last `k`-mer.** For an order `k`, a finite string `S`
over an alphabet with decidable equality and compressed nodes `P` and `Q` of the compressed de
Bruijn graph of order `k` of `S` with the same last `k`-mer, `P = Q`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem IsCompressedNode.eq_of_getLast {k : ℕ} {S : List α} {P Q : List (List α)}
    (hP : IsCompressedNode k S P) (hQ : IsCompressedNode k S Q)
    (h : P.getLast? = Q.getLast?) : P = Q :=
  IsMaxChain.eq_of_getLast (M := Merges k S) (fun h₁ h₂ => merges_bdet h₁ h₂) hP.isMaxChain
    hQ.isMaxChain h

/-- **A compressed node is determined by its first `k`-mer.** For an order `k`, a finite string
`S` over an alphabet with decidable equality and compressed nodes `P` and `Q` of the compressed de
Bruijn graph of order `k` of `S` with the same first `k`-mer, `P = Q`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem IsCompressedNode.eq_of_head {k : ℕ} {S : List α} {P Q : List (List α)}
    (hP : IsCompressedNode k S P) (hQ : IsCompressedNode k S Q) (h : P.head? = Q.head?) :
    P = Q :=
  IsMaxChain.eq_of_head (M := Merges k S) (fun h₁ h₂ => merges_fdet h₁ h₂) hP.isMaxChain
    hQ.isMaxChain h

/-- **A node without a merged successor ends a compressed node.** For an order `k`, a finite string
`S` over an alphabet with decidable equality and a node `u` of the de Bruijn graph of order `k` of
`S` that no merged step leaves, some compressed node ends with `u`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem exists_isCompressedNode_getLast {k : ℕ} {S u : List α} (hu : u ∈ nodes k S)
    (hend : ∀ w, ¬Merges k S u w) : ∃ P, IsCompressedNode k S P ∧ P.getLast? = some u := by
  obtain ⟨P, hP, hV, hl⟩ := exists_isMaxChain_getLast (M := Merges k S)
    (fun h₁ h₂ => merges_fdet h₁ h₂) (nodes k S)
    (fun h => (mem_nodes_of_adj (adj_of_merges h)).1) hu hend
  exact ⟨P, ⟨hP.1, hV, hP.2.1, hP.2.2.1, hP.2.2.2⟩, hl⟩

/-- **A node without a merged predecessor starts a compressed node.** For an order `k`, a finite
string `S` over an alphabet with decidable equality and a node `u` of the de Bruijn graph of order
`k` of `S` that no merged step enters, some compressed node starts with `u`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem exists_isCompressedNode_head {k : ℕ} {S u : List α} (hu : u ∈ nodes k S)
    (hstart : ∀ w, ¬Merges k S w u) : ∃ P, IsCompressedNode k S P ∧ P.head? = some u := by
  obtain ⟨P, hP, hV, hl⟩ := exists_isMaxChain_getLast (M := fun a b => Merges k S b a)
    (fun h₁ h₂ => merges_bdet h₁ h₂) (nodes k S)
    (fun h => (mem_nodes_of_adj (adj_of_merges h)).2) hu hstart
  have hR := hP.reverse
  refine ⟨P.reverse, ⟨hR.1, fun x hx => hV x (List.mem_reverse.mp hx), hR.2.1, hR.2.2.1,
    hR.2.2.2⟩, by rw [List.head?_reverse, hl]⟩

-- Consecutive nodes of an edge overlap in `k - 1` letters.
omit [DecidableEq α] in
private theorem tail_eq_dropLast_of_adj {k : ℕ} {S u v : List α} (hk : 1 ≤ k)
    (h : Adj k S u v) : u ≠ [] ∧ v ≠ [] ∧ u.tail = v.dropLast := by
  obtain ⟨i, hi, -, hv⟩ := adj_iff.mp h
  have hlv : v.length = k := by rw [hv]; simp; omega
  have hvne : v ≠ [] := by rintro rfl; simp at hlv; omega
  obtain ⟨c, -, rfl⟩ := (adj_iff_cons hlv).mp h
  refine ⟨by simp [List.dropLast_cons_of_ne_nil hvne], hvne, ?_⟩
  simp [List.dropLast_cons_of_ne_nil hvne]

-- Along an edge, the spelled string gains the first letter of the earlier node.
omit [DecidableEq α] in
private theorem spell_cons_cons {k : ℕ} {S u v : List α} (hk : 1 ≤ k) (h : Adj k S u v)
    (W : List (List α)) : spell (u :: v :: W) = u.take 1 ++ spell (v :: W) := by
  obtain ⟨hu, hv, ht⟩ := tail_eq_dropLast_of_adj hk h
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hu
  simp only [List.tail_cons] at ht
  subst ht
  simp only [spell, List.flatMap_cons, List.getLast?_eq_some_getLast hv, Option.toList_some,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  conv_rhs => rw [← List.dropLast_append_getLast hv]
  simp

private theorem spell_eq_append_getLast {k : ℕ} {S : List α} (hk : 1 ≤ k) :
    ∀ (x : List α) (W : List (List α)), (x :: W).IsChain (Merges k S) →
      ∃ pre, spell (x :: W) = pre ++ (x :: W).getLast (List.cons_ne_nil x W)
  | x, [], _ => ⟨[], by simp [spell]⟩
  | x, y :: W, h => by
    obtain ⟨hxy, hW⟩ := List.isChain_cons_cons.mp h
    obtain ⟨pre, hpre⟩ := spell_eq_append_getLast hk y W hW
    refine ⟨x.take 1 ++ pre, ?_⟩
    rw [spell_cons_cons hk (adj_of_merges hxy), hpre, List.append_assoc,
      List.getLast_cons (List.cons_ne_nil y W)]

/-- **The label starts with the first `k`-mer.** For an order `k`, a finite string `S` over an
alphabet with decidable equality and a compressed node `P` of the compressed de Bruijn graph of
order `k` of `S`, the length-`k` prefix of the label `spell P` of `P` is the first `k`-mer of `P`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem take_label {k : ℕ} {S : List α} {P : List (List α)} (hP : IsCompressedNode k S P) :
    (spell P).take k = P.head hP.1 := by
  obtain ⟨x, W, rfl⟩ := List.exists_cons_of_ne_nil hP.1
  have hx := (mem_nodes.mp (hP.2.1 x List.mem_cons_self)).1
  simp only [spell, List.head_cons]
  exact List.take_left' hx

/-- **The label ends with the last `k`-mer.** For an order `k ≥ 1`, a finite string `S` over an
alphabet with decidable equality and a compressed node `P` of the compressed de Bruijn graph of
order `k` of `S`, the length-`k` suffix of the label `spell P` of `P` is the last `k`-mer of `P`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph". -/
theorem drop_label {k : ℕ} {S : List α} (hk : 1 ≤ k) {P : List (List α)}
    (hP : IsCompressedNode k S P) :
    (spell P).drop ((spell P).length - k) = P.getLast hP.1 := by
  obtain ⟨x, W, rfl⟩ := List.exists_cons_of_ne_nil hP.1
  obtain ⟨pre, hpre⟩ := spell_eq_append_getLast hk x W hP.2.2.1
  have hl := (mem_nodes.mp (hP.2.1 _ (List.getLast_mem (List.cons_ne_nil x W)))).1
  simp only [hpre, List.length_append, hl, Nat.add_sub_cancel]
  exact List.drop_left' rfl

/-! ### Lemma 1 for the compressed de Bruijn graph -/

-- The common core of both halves of Lemma 1, where `e Q` is the first or the last `k`-mer of `Q`.
-- Let `e` determine a compressed node and `C Q` say that `e Q` is in `N`. If each element of an `N`
-- with at least two elements is `e Q` for some node `Q`, then two distinct nodes satisfy `C`
-- exactly when `N` has at least two elements.
private theorem exists_two_iff {k : ℕ} {S : List α} {N : Finset (List α)}
    {e : List (List α) → Option (List α)} {C : List (List α) → Prop}
    (hC : ∀ Q, C Q ↔ ∃ y ∈ e Q, y ∈ N)
    (hinj : ∀ {P Q}, IsCompressedNode k S P → IsCompressedNode k S Q → e P = e Q → P = Q)
    (hex : 2 ≤ N.card → ∀ y ∈ N, ∃ Q, IsCompressedNode k S Q ∧ e Q = some y) :
    (∃ Q₁ Q₂, IsCompressedNode k S Q₁ ∧ IsCompressedNode k S Q₂ ∧ Q₁ ≠ Q₂ ∧ C Q₁ ∧ C Q₂) ↔
      2 ≤ N.card := by
  simp only [hC]
  constructor
  · rintro ⟨Q₁, Q₂, h₁, h₂, hne, ⟨y₁, hy₁, hN₁⟩, ⟨y₂, hy₂, hN₂⟩⟩
    refine Finset.one_lt_card.mpr ⟨y₁, hN₁, y₂, hN₂, ?_⟩
    rintro rfl
    exact hne (hinj h₁ h₂ (hy₁.trans hy₂.symm))
  · intro h2
    obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Finset.one_lt_card.mp h2
    obtain ⟨Q₁, h₁, hl₁⟩ := hex h2 y₁ hy₁
    obtain ⟨Q₂, h₂, hl₂⟩ := hex h2 y₂ hy₂
    exact ⟨Q₁, Q₂, h₁, h₂, fun h => hy (Option.some.inj (hl₁.symm.trans (h ▸ hl₂))),
      ⟨y₁, hl₁, hy₁⟩, y₂, hl₂, hy₂⟩

/-- **Lemma 1: two predecessors.** For an order `k ≥ 1`, a finite string `S` over an alphabet with
decidable equality and a node `P` of the compressed de Bruijn graph of order `k` of `S` other than
the start node (`P` does not contain the first `k` letters of `S`), `P` has at least two distinct
predecessors in the compressed graph exactly when the length-`k` prefix of the label `spell P` of
`P` is a left-maximal repeat of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, Lemma 1. -/
theorem exists_two_preds_iff {k : ℕ} {S : List α} (hk : 1 ≤ k) {P : List (List α)}
    (hP : IsCompressedNode k S P) (hstart : S.take k ∉ P) :
    (∃ Q₁ Q₂, IsCompressedNode k S Q₁ ∧ IsCompressedNode k S Q₂ ∧ Q₁ ≠ Q₂ ∧
        CompressedAdj k S Q₁ P ∧ CompressedAdj k S Q₂ P) ↔
      IsLeftMaximal S ((spell P).take k) := by
  rw [take_label hP]
  have hxP := List.head_mem hP.1
  have hxlen := (mem_nodes.mp (hP.2.1 _ hxP)).1
  rw [← two_le_card_preds_iff hk hxlen fun h => hstart
    (by rwa [List.prefix_iff_eq_take.mp h, hxlen] at hxP)]
  refine exists_two_iff (e := List.getLast?)
    (fun Q => by simp [CompressedAdj, List.head?_eq_some_head hP.1, mem_preds])
    IsCompressedNode.eq_of_getLast fun h2 y hy => ?_
  refine exists_isCompressedNode_getLast (mem_nodes_of_adj (mem_preds.mp hy)).1 fun w hw => ?_
  obtain rfl := Finset.mem_singleton.mp (hw.2 ▸ mem_succs.mpr (mem_preds.mp hy))
  simp [hw.1] at h2

-- The successor half, for a last `k`-mer that is not a suffix of `S`.
private theorem exists_two_succs_iff_aux {k : ℕ} {S : List α} (hk : 1 ≤ k) {P : List (List α)}
    (hP : IsCompressedNode k S P) (hys : ¬P.getLast hP.1 <:+ S) :
    (∃ Q₁ Q₂, IsCompressedNode k S Q₁ ∧ IsCompressedNode k S Q₂ ∧ Q₁ ≠ Q₂ ∧
        CompressedAdj k S P Q₁ ∧ CompressedAdj k S P Q₂) ↔
      IsRightMaximal S (P.getLast hP.1) := by
  have hylen := (mem_nodes.mp (hP.2.1 _ (List.getLast_mem hP.1))).1
  rw [← two_le_card_succs_iff hk hylen hys]
  refine exists_two_iff (e := List.head?)
    (fun Q => by simp [CompressedAdj, List.getLast?_eq_some_getLast hP.1, mem_succs])
    IsCompressedNode.eq_of_head fun h2 x hx => ?_
  refine exists_isCompressedNode_head (mem_nodes_of_adj (mem_succs.mp hx)).2 fun w hw => ?_
  obtain rfl := Finset.mem_singleton.mp (hw.1 ▸ mem_preds.mpr (mem_succs.mp hx))
  simp [hw.2] at h2

/-- **Lemma 1: two successors.** For an order `k ≥ 1`, a finite string `S` over an alphabet with
decidable equality and a node `P` of the compressed de Bruijn graph of order `k` of `S` other than
the stop node (`P` does not contain the last `k` letters of `S`), `P` has at least two distinct
successors in the compressed graph exactly when the length-`k` suffix of the label `spell P` of `P`
is a right-maximal repeat of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, Lemma 1. -/
theorem exists_two_succs_iff {k : ℕ} {S : List α} (hk : 1 ≤ k) {P : List (List α)}
    (hP : IsCompressedNode k S P) (hstop : S.drop (S.length - k) ∉ P) :
    (∃ Q₁ Q₂, IsCompressedNode k S Q₁ ∧ IsCompressedNode k S Q₂ ∧ Q₁ ≠ Q₂ ∧
        CompressedAdj k S P Q₁ ∧ CompressedAdj k S P Q₂) ↔
      IsRightMaximal S ((spell P).drop ((spell P).length - k)) := by
  rw [drop_label hk hP]
  refine exists_two_succs_iff_aux hk hP fun h => hstop ?_
  have hyP : P.getLast hP.1 ∈ P := List.getLast_mem hP.1
  have hylen := (mem_nodes.mp (hP.2.1 _ hyP)).1
  rw [List.suffix_iff_eq_drop.mp h, hylen] at hyP
  exact hyP

/-- **Lemma 1 with an end sentinel: two successors.** For an order `k ≥ 1`, a finite string `S`
over an alphabet with decidable equality that ends with a unique sentinel, and a node `P` of the
compressed de Bruijn graph of order `k` of `S`, `P` has at least two distinct successors in the
compressed graph exactly when the length-`k` suffix of the label `spell P` of `P` is a
right-maximal repeat of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, Lemma 1. -/
theorem exists_two_succs_iff_of_hasEndSentinel {k : ℕ} {S : List α} (hk : 1 ≤ k)
    (hS : HasEndSentinel S) {P : List (List α)} (hP : IsCompressedNode k S P) :
    (∃ Q₁ Q₂, IsCompressedNode k S Q₁ ∧ IsCompressedNode k S Q₂ ∧ Q₁ ≠ Q₂ ∧
        CompressedAdj k S P Q₁ ∧ CompressedAdj k S P Q₂) ↔
      IsRightMaximal S ((spell P).drop ((spell P).length - k)) := by
  rw [drop_label hk hP]
  by_cases h : P.getLast hP.1 <:+ S
  · have hyP : P.getLast hP.1 ∈ P := List.getLast_mem hP.1
    have hylen := (mem_nodes.mp (hP.2.1 _ hyP)).1
    have hne : P.getLast hP.1 ≠ [] := by
      intro e
      rw [e] at hylen
      simp at hylen
      omega
    refine iff_of_false ?_ (not_isRightMaximal_of_suffix hS hne h)
    rintro ⟨Q₁, -, -, -, -, ⟨y, hy, x, -, ha⟩, -⟩
    rw [List.getLast?_eq_some_getLast hP.1, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have := mem_succs.mpr ha
    rw [succs_eq_empty_of_suffix hS hk hylen h] at this
    simp at this
  · exact exists_two_succs_iff_aux hk hP h

/-! ### Labels, unique nodes and repeat nodes -/

omit [DecidableEq α] in
private theorem spell_append_singleton {P : List (List α)} (hP : P ≠ []) (z : List α) :
    spell (P ++ [z]) = spell P ++ z.getLast?.toList := by
  obtain ⟨x, W, rfl⟩ := List.exists_cons_of_ne_nil hP
  simp [spell, List.flatMap_append]

-- With an end sentinel, the string spelled by a chain of merged steps occurs in `S`.
private theorem spell_isInfix {k : ℕ} {S : List α} (hk : 1 ≤ k) (hS : HasEndSentinel S) :
    ∀ P : List (List α), P ≠ [] → P.IsChain (Merges k S) → (∀ x ∈ P, x ∈ nodes k S) →
      spell P <:+: S := by
  intro P
  induction P using List.reverseRecOn with
  | nil => exact fun h => absurd rfl h
  | append_singleton L z ih =>
    intro _ hc hV
    by_cases hL : L = []
    · subst hL
      simpa [spell] using (mem_nodes.mp (hV z (by simp))).2
    have hLz : Merges k S (L.getLast hL) z :=
      hc.rel_getLast_head_of_append hL (List.cons_ne_nil z [])
    have ihL := ih hL (hc.left_of_append) fun x hx => hV x (List.mem_append_left _ hx)
    obtain ⟨x, W, rfl⟩ := List.exists_cons_of_ne_nil hL
    obtain ⟨pre, hpre⟩ := spell_eq_append_getLast hk x W hc.left_of_append
    set y := (x :: W).getLast (List.cons_ne_nil x W) with hy
    have hylen := (mem_nodes.mp (hV y (List.mem_append_left _ (List.getLast_mem _)))).1
    have hyne : y ≠ [] := by
      intro e
      rw [e] at hylen
      simp at hylen
      omega
    obtain ⟨s, t, hst⟩ := ihL
    rw [hpre] at hst
    cases t with
    | nil =>
      exfalso
      have hsuf : y <:+ S := ⟨s ++ pre, by rw [← hst]; simp⟩
      obtain ⟨c, hcS, -⟩ := (adj_iff_concat hylen).mp (adj_of_merges hLz)
      have := rightChars_subset_of_suffix hS hyne hsuf (some_mem_rightChars.mpr hcS)
      simp at this
    | cons c t =>
      have hcS : y ++ [c] <:+: S := ⟨s ++ pre, t, by rw [← hst]; simp⟩
      have hz : z = (y ++ [c]).tail := by
        have := mem_succs.mpr ((adj_iff_concat hylen).mpr ⟨c, hcS, rfl⟩)
        rw [hLz.2, Finset.mem_singleton] at this
        exact this.symm
      rw [spell_append_singleton (List.cons_ne_nil x W), hpre, hz,
        List.tail_append_of_ne_nil hyne]
      exact ⟨s, t, by rw [← hst]; simp⟩

/-- **The label of a compressed node occurs in the string.** For an order `k ≥ 1`, a finite string
`S` over an alphabet with decidable equality that ends with a unique sentinel, and a node `P` of
the compressed de Bruijn graph of order `k` of `S`, the label `spell P` of `P` is a substring of
`S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (each node corresponds to a substring `ω` of `S`). -/
theorem label_isInfix {k : ℕ} {S : List α} (hk : 1 ≤ k) (hS : HasEndSentinel S)
    {P : List (List α)} (hP : IsCompressedNode k S P) : spell P <:+: S :=
  spell_isInfix hk hS P hP.1 hP.2.2.1 hP.2.1

/-- **Unique node.** For a finite string `S` over an alphabet with decidable equality and a node
`P` of the compressed de Bruijn graph of `S`, `P` is a unique node when its label `spell P` occurs
exactly once in `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (uniqueNode). -/
def IsUniqueNode (S : List α) (P : List (List α)) : Prop :=
  (occurrences (spell P) S).length = 1

/-- **Repeat node.** For a finite string `S` over an alphabet with decidable equality and a node
`P` of the compressed de Bruijn graph of `S`, `P` is a repeat node when its label `spell P` occurs
at least twice in `S`, as a repeat in one genome or as a segment shared by several genomes.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (repeatNode). -/
def IsRepeatNode (S : List α) (P : List (List α)) : Prop :=
  2 ≤ (occurrences (spell P) S).length

instance (S : List α) (P : List (List α)) : Decidable (IsUniqueNode S P) := by
  unfold IsUniqueNode
  infer_instance

instance (S : List α) (P : List (List α)) : Decidable (IsRepeatNode S P) := by
  unfold IsRepeatNode
  infer_instance

/-- **Every compressed node is a unique node or a repeat node.** For an order `k ≥ 1`, a finite
string `S` over an alphabet with decidable equality that ends with a unique sentinel, and a node
`P` of the compressed de Bruijn graph of order `k` of `S`, `P` is a unique node or a repeat node,
and not both.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (the categories uniqueNode and repeatNode). -/
theorem isUniqueNode_or_isRepeatNode {k : ℕ} {S : List α} (hk : 1 ≤ k)
    (hS : HasEndSentinel S) {P : List (List α)} (hP : IsCompressedNode k S P) :
    (IsUniqueNode S P ∨ IsRepeatNode S P) ∧ ¬(IsUniqueNode S P ∧ IsRepeatNode S P) := by
  obtain ⟨p, hp⟩ := (exists_matchAt_iff_isInfix _ S).mpr (label_isInfix hk hS hP)
  have hpos : 0 < (occurrences (spell P) S).length :=
    List.length_pos_of_mem ((mem_occurrences_iff _ S p).mpr hp)
  unfold IsUniqueNode IsRepeatNode
  omega

end Compressed

end Cslib.Bioinformatics.Assembly.CompressedDeBruijn
