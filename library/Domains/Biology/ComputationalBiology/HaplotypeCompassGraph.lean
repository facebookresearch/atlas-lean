/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Compass graphs and conflicting cycles in haplotype assembly

D. Aguiar and S. Istrail, *Haplotype assembly in polyploid genomes and identical by descent
shared tracts*, Bioinformatics 29 (2013), i352–i360,
<https://doi.org/10.1093/bioinformatics/btt213>,
PMCID PMC3694639: Section 2 (equation (1)), Section 2.1 and Section 3.1.

An SNP–fragment matrix with fragments `F` and SNPs `S` is a function `M : F → S → Option Bool`:
`M i k = some a` is the allele `a` (`false` for `0`, `true` for `1`) read by fragment `i` at SNP
`k`, and `M i k = none` is the entry `-` (fragment `i` does not cover SNP `k`). A phasing is
`h : S → Bool`, the alleles of one haplotype; SNPs `k` and `l` are in phase under `h` when
`h k = h l`.

* `conflictGraph M` is the fragment conflict graph `G_F` and `compassGraph M` the compass graph
  `G_C`; `weight M k l = (n₀₀ + n₁₁) - (n₀₁ + n₁₀)` is the compass edge weight and
  `majorityPhase M k l` its majority-rule phasing (`none` for weight `0`).
* `IsConflicting M c` says that no phasing agrees with the majority-rule phasing of every edge of
  the walk `c`.
* `isConflicting_iff`: a cycle is conflicting if and only if it has an edge of weight `0` or an
  odd number of edges of negative weight.
* `forall_not_isConflicting_iff_exists_phasing` and `exists_phasing_and_eq_or_eq_not_of_isTree`: if
  every edge of a graph `H` on the SNPs has nonzero weight, then no cycle of `H` is conflicting
  exactly when one phasing agrees with every edge of `H`; for a tree that phasing is unique up to
  complementation.
* `conflictGraph_conflictMatrix` (Lemma 1), `compassGraph_conflictMatrix` and
  `weight_conflictMatrix` (Lemma 4), `forall_not_isConflicting_conflictMatrix_iff`
  (Corollary 1): every graph `G` with linearly ordered vertices is the fragment conflict graph
  of `conflictMatrix G`, whose compass graph is the line graph of `G`. When `G` also has finitely
  many vertices, two edges with a common vertex have compass weight `1` or `-1`, and that compass
  graph has no conflicting cycle exactly when every cycle of `G` has even length.
* `IsMWERFeasible` and `IsMWVRFeasible` are the feasibility conditions of the minimum weighted
  edge and vertex removal problems with a cost bound.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

open Finset SimpleGraph

variable {F S : Type*}

section Matrix

variable (M : F → S → Option Bool)

/-- **Fragment conflict.** Fragments `i` and `j` of an SNP–fragment matrix `M` are in fragment
conflict when some SNP `k` is covered by both and read with different alleles:
`∃ k, M i k ≠ none ∧ M j k ≠ none ∧ M i k ≠ M j k`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2, equation (1). -/
def FragmentConflict (i j : F) : Prop :=
  ∃ k, M i k ≠ none ∧ M j k ≠ none ∧ M i k ≠ M j k

/-- **Fragment conflict graph.** The fragment conflict graph `G_F` of `M` has the fragments as
vertices, with `i` adjacent to `j` exactly when `FragmentConflict M i j`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2. -/
def conflictGraph : SimpleGraph F where
  Adj := FragmentConflict M
  symm.symm _ _ := fun ⟨k, h₁, h₂, h₃⟩ => ⟨k, h₂, h₁, Ne.symm h₃⟩
  loopless.irrefl _ := fun ⟨_, _, _, h⟩ => h rfl

/-- **Feasible SNP–fragment matrix.** `M` is feasible when its fragment conflict graph is
bipartite: `(conflictGraph M).IsBipartite`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2. -/
def IsFeasible : Prop := (conflictGraph M).IsBipartite

/-- **Compass graph.** The compass graph `G_C` of `M` has the SNPs as vertices; distinct SNPs
`k` and `l` are adjacent when some fragment covers both:
`k ≠ l ∧ ∃ i, M i k ≠ none ∧ M i l ≠ none`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1. -/
def compassGraph : SimpleGraph S where
  Adj k l := k ≠ l ∧ ∃ i, M i k ≠ none ∧ M i l ≠ none
  symm.symm _ _ := fun ⟨h, i, h₁, h₂⟩ => ⟨Ne.symm h, i, h₂, h₁⟩
  loopless.irrefl _ := fun h => h.1 rfl

variable [Fintype F]

/-- **Two-SNP phasing counts.** `pairCount M k l a b` is the number of fragments reading allele
`a` at SNP `k` and allele `b` at SNP `l`: `#{i | M i k = some a ∧ M i l = some b}`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1, Concept 1. -/
def pairCount (k l : S) (a b : Bool) : ℕ := #{i | M i k = some a ∧ M i l = some b}

/-- **Compass edge weight.** For SNPs `k` and `l`, with `n_ab = pairCount M k l a b`,
`weight M k l = (n₀₀ + n₁₁) - (n₀₁ + n₁₀)`, where `0` is `false` and `1` is `true`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1, Concept 1 (`f_MWER`). -/
def weight (k l : S) : ℤ :=
  (pairCount M k l false false + pairCount M k l true true : ℤ) -
    (pairCount M k l false true + pairCount M k l true false)

/-- **Phasing counts of the reversed pair.** For all SNPs `k`, `l` and alleles `a`, `b`,
`pairCount M k l a b = pairCount M l k b a`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1, Concept 1. -/
theorem pairCount_comm (k l : S) (a b : Bool) : pairCount M k l a b = pairCount M l k b a := by
  unfold pairCount
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, and_comm]

/-- **Symmetry of compass weights.** For all SNPs `k` and `l`, `weight M k l = weight M l k`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1, Concept 1. -/
theorem weight_comm (k l : S) : weight M k l = weight M l k := by
  unfold weight
  rw [pairCount_comm M k l false false, pairCount_comm M k l true true,
    pairCount_comm M k l false true, pairCount_comm M k l true false]
  omega

/-- **Weight of an unordered SNP pair.** `edgeWeight M s(k, l) = weight M k l`, well defined by
`weight_comm`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1. -/
def edgeWeight : Sym2 S → ℤ := Sym2.lift ⟨weight M, fun k l => weight_comm M k l⟩

/-- **Majority-rule phasing of an SNP pair.** `majorityPhase M k l` is `some true` (in phase) if
`0 < weight M k l`, `some false` (out of phase) if `weight M k l < 0`, and `none` (no
majority-rule phasing) if `weight M k l = 0`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1 and Section 3.1. -/
def majorityPhase (k l : S) : Option Bool :=
  if 0 < weight M k l then some true else if weight M k l < 0 then some false else none

/-- **Conflicting walk.** For a graph `H` on the SNPs, a walk `c` of `H` is conflicting for `M`
when no phasing `h : S → Bool` satisfies
`majorityPhase M d.fst d.snd = some (h d.fst == h d.snd)` for every dart `d` of `c`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1. -/
def IsConflicting {H : SimpleGraph S} {u v : S} (c : H.Walk u v) : Prop :=
  ¬ ∃ h : S → Bool, ∀ d ∈ c.darts, majorityPhase M d.fst d.snd = some (h d.fst == h d.snd)

private theorem majorityPhase_eq_some_iff (k l : S) (h : S → Bool) :
    majorityPhase M k l = some (h k == h l) ↔
      weight M k l ≠ 0 ∧ decide (weight M k l < 0) = (h k ^^ h l) := by
  unfold majorityPhase
  cases h k <;> cases h l <;> split_ifs <;> simp <;> omega

/-- **Conflicting cycles.** Let `H` be any graph on the SNPs, for example the compass graph of
`M`, and let `c` be a cycle of `H`. Then `c` is conflicting if and only if some edge of `c` has
weight `0` or an odd number of edges of `c` have negative weight.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1 (citing D. Aguiar and S. Istrail,
HapCompass, J. Comput. Biol. 19 (2012), 577–590). -/
theorem isConflicting_iff {H : SimpleGraph S} {u : S} {c : H.Walk u u} (hc : c.IsCycle) :
    IsConflicting M c ↔ (∃ e ∈ c.edges, edgeWeight M e = 0) ∨
      Odd (c.edges.countP fun e => decide (edgeWeight M e < 0)) := by
  have key : (∃ h : S → Bool, ∀ d ∈ c.darts,
      majorityPhase M d.fst d.snd = some (h d.fst == h d.snd)) ↔
      (∀ e ∈ c.edges, edgeWeight M e ≠ 0) ∧
        Even (c.edges.countP fun e => decide (edgeWeight M e < 0)) := by
    rw [← hc.exists_side_iff_even (fun e => decide (edgeWeight M e < 0))]
    simp only [majorityPhase_eq_some_iff, Walk.edges, List.forall_mem_map]
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨fun d hd => (hh d hd).1, h, fun d hd => (hh d hd).2⟩
    · rintro ⟨hz, h, hh⟩
      exact ⟨h, fun d hd => ⟨hz d hd, hh d hd⟩⟩
  rw [IsConflicting, key, not_and_or, Nat.not_even_iff_odd]
  simp only [not_forall, not_not, exists_prop]

/-- **Consistent phasings of a compass subgraph.** Let `H` be a graph on the SNPs every edge of
which has nonzero weight. No cycle of `H` is conflicting if and only if some phasing
`h : S → Bool` satisfies `majorityPhase M k l = some (h k == h l)` for every edge `kl` of `H`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1 and Section 3.1. -/
theorem forall_not_isConflicting_iff_exists_phasing {H : SimpleGraph S}
    (hH : ∀ ⦃k l : S⦄, H.Adj k l → weight M k l ≠ 0) :
    (∀ (u : S) (c : H.Walk u u), c.IsCycle → ¬ IsConflicting M c) ↔
      ∃ h : S → Bool, ∀ ⦃k l : S⦄, H.Adj k l → majorityPhase M k l = some (h k == h l) := by
  have hr : (∃ h : S → Bool, ∀ ⦃k l : S⦄, H.Adj k l →
      majorityPhase M k l = some (h k == h l)) ↔
      ∃ h : S → Bool, ∀ ⦃k l : S⦄, H.Adj k l →
        decide (edgeWeight M s(k, l) < 0) = (h k ^^ h l) := by
    simp only [majorityPhase_eq_some_iff]
    exact exists_congr fun h => ⟨fun hh k l hkl => (hh hkl).2,
      fun hh k l hkl => ⟨hH hkl, hh hkl⟩⟩
  rw [hr, exists_side_iff_forall_isCycle_even (fun e => decide (edgeWeight M e < 0))]
  refine forall₂_congr fun u c => imp_congr_right fun hc => ?_
  have hz : ¬ ∃ e ∈ c.edges, edgeWeight M e = 0 := by
    rintro ⟨e, he, h0⟩
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 he
    exact hH d.adj h0
  rw [isConflicting_iff M hc, not_or, Nat.not_odd_iff_even]
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

/-- **A spanning tree determines a phasing, unique up to complementation.** Let `T` be a tree on the
SNPs every edge of which has nonzero weight. Some phasing `h` satisfies
`majorityPhase M k l = some (h k == h l)` for every edge `kl` of `T`, and every phasing with this
property is `h` or its complement.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1. -/
theorem exists_phasing_and_eq_or_eq_not_of_isTree {T : SimpleGraph S} (hT : T.IsTree)
    (hTM : ∀ ⦃k l : S⦄, T.Adj k l → weight M k l ≠ 0) :
    ∃ h : S → Bool, (∀ ⦃k l : S⦄, T.Adj k l → majorityPhase M k l = some (h k == h l)) ∧
      ∀ h' : S → Bool, (∀ ⦃k l : S⦄, T.Adj k l → majorityPhase M k l = some (h' k == h' l)) →
        h' = h ∨ h' = fun k => !h k := by
  obtain ⟨h, hh⟩ := (forall_not_isConflicting_iff_exists_phasing M hTM).1
    fun _ c hc => absurd hc (hT.isAcyclic c)
  refine ⟨h, hh, fun h' hh' => ?_⟩
  simp only [majorityPhase_eq_some_iff] at hh hh'
  exact eq_or_eq_not_of_forall_adj hT.connected (σ := fun e => decide (edgeWeight M e < 0))
    (fun k l hkl => (hh hkl).2) (fun k l hkl => (hh' hkl).2)

/-- **Minimum weighted edge removal, feasibility.** `IsMWERFeasible M K` holds when some finite set
`R` of edges of the compass graph has total weight `∑ e ∈ R, |edgeWeight M e| ≤ K` and no cycle
of `(compassGraph M).deleteEdges R` is conflicting.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1 and Section 3.1. -/
def IsMWERFeasible (K : ℕ) : Prop :=
  ∃ R : Finset (Sym2 S), (↑R : Set (Sym2 S)) ⊆ (compassGraph M).edgeSet ∧
    (∑ e ∈ R, |edgeWeight M e|) ≤ K ∧
    ∀ (u : S) (c : ((compassGraph M).deleteEdges ↑R).Walk u u), c.IsCycle → ¬ IsConflicting M c

/-- **Minimum weighted vertex removal, feasibility.** For SNP weights `w : S → ℕ`,
`IsMWVRFeasible M w K` holds when some finite set `L` of SNPs has `∑ k ∈ L, w k ≤ K` and some
phasing `h` satisfies `majorityPhase M k l = some (h k == h l)` for all adjacent SNPs `k`, `l`
of the compass graph outside `L`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (conditions (i)–(iii) of MWVR). -/
def IsMWVRFeasible (w : S → ℕ) (K : ℕ) : Prop :=
  ∃ L : Finset S, ∑ k ∈ L, w k ≤ K ∧ ∃ h : S → Bool, ∀ ⦃k l : S⦄, k ∉ L → l ∉ L →
    (compassGraph M).Adj k l → majorityPhase M k l = some (h k == h l)

end Matrix

section Gadget

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V)

/-- **SNP–fragment matrix of a graph.** For a graph `G` with linearly ordered vertices, the matrix
`conflictMatrix G` has a fragment for each vertex and an SNP for each edge. Fragment `v` covers
SNP `e` exactly when `v ∈ e`, and then reads allele `1` (`true`) when `v` is the larger endpoint
`Sym2.lift ⟨max, max_comm⟩ e` and allele `0` otherwise.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, proof of Lemma 1. -/
def conflictMatrix (v : V) (e : G.edgeSet) : Option Bool :=
  if v ∈ (e : Sym2 V) then some (decide (v = Sym2.lift ⟨max, max_comm⟩ (e : Sym2 V))) else none

private theorem conflictMatrix_eq_none_iff (v : V) (e : G.edgeSet) :
    conflictMatrix G v e = none ↔ v ∉ (e : Sym2 V) := by
  unfold conflictMatrix
  split_ifs with h <;> simp [h]

private theorem conflictMatrix_of_mem {v : V} {e : G.edgeSet} (hv : v ∈ (e : Sym2 V)) :
    conflictMatrix G v e = some (decide (v = Sym2.lift ⟨max, max_comm⟩ (e : Sym2 V))) := by
  simp [conflictMatrix, hv]

private theorem decide_ne_of_mem {v w : V} {e : Sym2 V} (hv : v ∈ e) (hw : w ∈ e) (hvw : v ≠ w) :
    decide (v = Sym2.lift ⟨max, max_comm⟩ e) ≠ decide (w = Sym2.lift ⟨max, max_comm⟩ e) := by
  revert hv hw
  refine Sym2.ind (fun a b => ?_) e
  intro hv hw
  have hwv : w ≠ v := Ne.symm hvw
  rw [Sym2.mem_iff] at hv hw
  simp only [Sym2.lift_mk]
  rcases le_total a b with hab | hab
  · simp only [max_eq_right hab]
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all
  · simp only [max_eq_left hab]
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

private theorem lift_max_mem (e : Sym2 V) : Sym2.lift ⟨max, max_comm⟩ e ∈ e := by
  refine Sym2.ind (fun a b => ?_) e
  simp only [Sym2.lift_mk, Sym2.mem_iff]
  rcases le_total a b with hab | hab
  · exact Or.inr (max_eq_right hab)
  · exact Or.inl (max_eq_left hab)

/-- **Every graph is a fragment conflict graph.** For every graph `G` with linearly ordered
vertices, `conflictGraph (conflictMatrix G) = G`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, Lemma 1 (from R. Lippert,
R. Schwartz, G. Lancia and S. Istrail, Brief. Bioinform. 3 (2002), 23–31). -/
theorem conflictGraph_conflictMatrix : conflictGraph (conflictMatrix G) = G := by
  ext u v
  change FragmentConflict _ u v ↔ G.Adj u v
  constructor
  · rintro ⟨⟨e, he⟩, hu, hv, hne⟩
    have hu' : u ∈ e := by
      by_contra h
      exact hu ((conflictMatrix_eq_none_iff G u ⟨e, he⟩).2 h)
    have hv' : v ∈ e := by
      by_contra h
      exact hv ((conflictMatrix_eq_none_iff G v ⟨e, he⟩).2 h)
    have huv : u ≠ v := by
      rintro rfl
      exact hne rfl
    rw [(Sym2.mem_and_mem_iff huv).1 ⟨hu', hv'⟩] at he
    exact he
  · intro h
    refine ⟨⟨s(u, v), h⟩, by simp [conflictMatrix], by simp [conflictMatrix], ?_⟩
    rw [conflictMatrix_of_mem G (Sym2.mem_mk_left u v), conflictMatrix_of_mem G
      (Sym2.mem_mk_right u v)]
    simpa using decide_ne_of_mem (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v) h.ne

/-- **The compass graph is the line graph.** For every graph `G` with linearly ordered vertices,
`compassGraph (conflictMatrix G) = G.lineGraph`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, Lemma 4. -/
theorem compassGraph_conflictMatrix : compassGraph (conflictMatrix G) = G.lineGraph := by
  ext e f
  rw [lineGraph_adj_iff_exists]
  change (e ≠ f ∧ ∃ v, conflictMatrix G v e ≠ none ∧ conflictMatrix G v f ≠ none) ↔ _
  simp only [ne_eq, conflictMatrix_eq_none_iff, not_not]

private theorem eq_of_mem_of_mem {e f : G.edgeSet} (hef : e ≠ f) {v w : V}
    (hve : v ∈ (e : Sym2 V)) (hvf : v ∈ (f : Sym2 V)) (hwe : w ∈ (e : Sym2 V))
    (hwf : w ∈ (f : Sym2 V)) : w = v := by
  by_contra hwv
  apply hef
  apply Subtype.ext
  rw [(Sym2.mem_and_mem_iff hwv).1 ⟨hwe, hve⟩, (Sym2.mem_and_mem_iff hwv).1 ⟨hwf, hvf⟩]

private theorem mem_of_conflictMatrix_eq_some {w : V} {e : G.edgeSet} {a : Bool}
    (h : conflictMatrix G w e = some a) : w ∈ (e : Sym2 V) := by
  by_contra hw
  rw [(conflictMatrix_eq_none_iff G w e).2 hw] at h
  simp at h

/-- **Compass weights of the graph matrix.** Let `G` have finitely many, linearly ordered
vertices, and let `e ≠ f` be edges of `G` with a common vertex `v`. Then
`weight (conflictMatrix G) e f` is `1` if fragment `v` reads the same allele at `e` and `f`, and
`-1` otherwise.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, Lemma 4. -/
theorem weight_conflictMatrix [Fintype V] {e f : G.edgeSet} (hef : e ≠ f) {v : V}
    (he : v ∈ (e : Sym2 V)) (hf : v ∈ (f : Sym2 V)) :
    weight (conflictMatrix G) e f =
      if conflictMatrix G v e = conflictMatrix G v f then 1 else -1 := by
  have hpc : ∀ a b, pairCount (conflictMatrix G) e f a b =
      if conflictMatrix G v e = some a ∧ conflictMatrix G v f = some b then 1 else 0 := by
    intro a b
    unfold pairCount
    split_ifs with hab
    · rw [Finset.card_eq_one]
      refine ⟨v, ?_⟩
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact eq_of_mem_of_mem G hef he hf (mem_of_conflictMatrix_eq_some G h1)
          (mem_of_conflictMatrix_eq_some G h2)
      · rintro rfl
        exact hab
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro w - ⟨h1, h2⟩
      obtain rfl := eq_of_mem_of_mem G hef he hf (mem_of_conflictMatrix_eq_some G h1)
        (mem_of_conflictMatrix_eq_some G h2)
      exact hab ⟨h1, h2⟩
  rw [weight, hpc, hpc, hpc, hpc, conflictMatrix_of_mem G he, conflictMatrix_of_mem G hf]
  cases decide (v = Sym2.lift ⟨max, max_comm⟩ (e : Sym2 V)) <;>
    cases decide (v = Sym2.lift ⟨max, max_comm⟩ (f : Sym2 V)) <;> simp

private theorem majorityPhase_conflictMatrix [Fintype V] {e f : G.edgeSet} (hef : e ≠ f) {v : V}
    (he : v ∈ (e : Sym2 V)) (hf : v ∈ (f : Sym2 V)) :
    majorityPhase (conflictMatrix G) e f =
      some (decide (v = Sym2.lift ⟨max, max_comm⟩ (e : Sym2 V)) ==
        decide (v = Sym2.lift ⟨max, max_comm⟩ (f : Sym2 V))) := by
  unfold majorityPhase
  rw [weight_conflictMatrix G hef he hf, conflictMatrix_of_mem G he, conflictMatrix_of_mem G hf]
  cases decide (v = Sym2.lift ⟨max, max_comm⟩ (e : Sym2 V)) <;>
    cases decide (v = Sym2.lift ⟨max, max_comm⟩ (f : Sym2 V)) <;> simp

/-- **No conflicting cycles exactly when there are no odd cycles.** Let `G` have finitely many,
linearly ordered vertices. No cycle of the compass graph of `conflictMatrix G` is conflicting if
and only if every cycle of `G` has even length.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, Corollary 1. -/
theorem forall_not_isConflicting_conflictMatrix_iff [Fintype V] :
    (∀ (e : G.edgeSet) (c : (compassGraph (conflictMatrix G)).Walk e e), c.IsCycle →
        ¬ IsConflicting (conflictMatrix G) c) ↔
      ∀ (v : V) (c : G.Walk v v), c.IsCycle → Even c.length := by
  set top : Sym2 V → V := Sym2.lift ⟨max, max_comm⟩ with htop
  have hadj : ∀ {e f : G.edgeSet}, (compassGraph (conflictMatrix G)).Adj e f ↔
      e ≠ f ∧ ∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) := by
    intro e f
    rw [compassGraph_conflictMatrix, lineGraph_adj_iff_exists]
  have hnz : ∀ ⦃e f : G.edgeSet⦄, (compassGraph (conflictMatrix G)).Adj e f →
      weight (conflictMatrix G) e f ≠ 0 := by
    intro e f h
    obtain ⟨hef, v, he, hf⟩ := hadj.1 h
    rw [weight_conflictMatrix G hef he hf]
    split_ifs <;> decide
  rw [forall_not_isConflicting_iff_exists_phasing _ hnz, ← isBipartite_iff_forall_isCycle_even]
  have hph : ∀ (h : G.edgeSet → Bool) {e f : G.edgeSet}, e ≠ f → ∀ {v : V},
      v ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) →
      (majorityPhase (conflictMatrix G) e f = some (h e == h f) ↔
        (h e ^^ decide (v = top e)) = (h f ^^ decide (v = top f))) := by
    intro h e f hef v he hf
    rw [majorityPhase_conflictMatrix G hef he hf, Option.some.injEq]
    cases h e <;> cases h f <;> cases decide (v = top e) <;> cases decide (v = top f) <;> simp
  constructor
  · rintro ⟨h, hh⟩
    have hcons : ∀ {v : V} {e f : G.edgeSet}, v ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) →
        (h e ^^ decide (v = top e)) = (h f ^^ decide (v = top f)) := by
      intro v e f he hf
      by_cases hef : e = f
      · subst hef
        rfl
      · exact (hph h hef he hf).1 (hh (hadj.2 ⟨hef, v, he, hf⟩))
    classical
    let col : V → Bool := fun v =>
      if hv : ∃ e : G.edgeSet, v ∈ (e : Sym2 V) then h hv.choose ^^ decide (v = top hv.choose)
      else false
    have hcol : ∀ {v : V} {e : G.edgeSet}, v ∈ (e : Sym2 V) →
        col v = (h e ^^ decide (v = top e)) := by
      intro v e he
      have hv : ∃ e : G.edgeSet, v ∈ (e : Sym2 V) := ⟨e, he⟩
      simp only [col, hv, ↓reduceDIte]
      exact hcons hv.choose_spec he
    refine (Coloring.mk (fun v => col v) fun {u v} huv => ?_).colorable.mono (by simp)
    let e0 : G.edgeSet := ⟨s(u, v), huv⟩
    change col u ≠ col v
    rw [hcol (e := e0) (Sym2.mem_mk_left u v), hcol (e := e0) (Sym2.mem_mk_right u v)]
    have : decide (u = top e0) ≠ decide (v = top e0) :=
      decide_ne_of_mem (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v) huv.ne
    revert this
    cases h e0 <;> cases decide (u = top e0) <;> cases decide (v = top e0) <;> simp
  · rintro ⟨C⟩
    let col : V → Bool := fun v => decide (C v = 0)
    have hcol : ∀ {u v : V}, G.Adj u v → col u ≠ col v := by
      intro u v huv
      have hne := C.valid huv
      change decide (C u = 0) ≠ decide (C v = 0)
      revert hne
      generalize C u = x
      generalize C v = y
      revert x y
      decide
    refine ⟨fun e => !col (top e), fun e f hef => ?_⟩
    obtain ⟨hne, v, he, hf⟩ := hadj.1 hef
    refine (hph (fun e => !col (top e)) hne he hf).2 ?_
    have side : ∀ {e : G.edgeSet}, v ∈ (e : Sym2 V) → (!col (top e) ^^ decide (v = top e)) =
        col v := by
      intro e hve
      by_cases hvt : v = top e
      · simp [hvt]
      · have htm : top e ∈ (e : Sym2 V) := lift_max_mem (e : Sym2 V)
        have hadj' : G.Adj v (top e) := by
          have := (Sym2.mem_and_mem_iff hvt).1 ⟨hve, htm⟩
          have hmem := e.2
          rw [this] at hmem
          exact hmem
        have := hcol hadj'
        simp only [hvt, decide_false, Bool.xor_false]
        revert this
        cases col v <;> cases col (top e) <;> simp
    rw [side he, side hf]

end Gadget

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
