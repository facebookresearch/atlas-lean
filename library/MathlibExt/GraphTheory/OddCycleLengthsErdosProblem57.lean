/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/57.lean` (google-deepmind/formal-conjectures, commit
b82b08faa9006484021c12005ab41287fb2ffb69):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import MathlibExt.Combinatorics.SimpleGraph.Circumference
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.LinkedPartition
import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.ResilientSubgraph

/-!
# Erdős Problem 57

The theorem `conjecture_holds` proves the statement `conjecture`: the reciprocals of the odd cycle
lengths of a graph of infinite chromatic number are not summable.
-/

@[expose] public section

open SimpleGraph

namespace MathlibExt.GraphTheory

namespace ErdosProblem57Wanted

/-! Source record `FC-ErdosProblem57`, ported from FormalConjectures
`ErdosProblems/57.lean` (`theorem erdos_57`) and checked against
erdosproblems.com/57. `oddCycleLengths` is MathlibExt's (ported from FC's
`FormalConjecturesForMathlib`); `chromaticNumber` and `Summable` are
Mathlib's. The statement is given as stated. Status: resolved true
(Erdős–Hajnal conjecture, proved by Liu and Montgomery [LiMo20]). -/

/-- **Odd cycle lengths and infinite chromatic number (Erdős Problem 57).** Let $G$ be a graph on
an arbitrary vertex set that has no proper colouring with finitely many colours. Then the family
$(1/\ell)$, indexed by the odd cycle lengths $\ell$ of $G$ (the odd numbers $\ell$ such that $G$
contains a cycle of length $\ell$), is not summable; that is, $\sum_\ell 1/\ell = \infty$. -/
def conjecture : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V), G.chromaticNumber = ⊤ →
    ¬ Summable (fun (a : G.oddCycleLengths) ↦ 1 / (a : ℝ))

end ErdosProblem57Wanted

namespace OddCycleLengths

open Finset SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {s : Set V}

/-! ### Richly linked subsets -/

/-- An accessible triple of a subset of $s$ is one of $s$. -/
private lemma AccessibleTriple.mono {t : Set V} {D : ℕ} (h : AccessibleTriple G t D) (hst : t ⊆ s) :
    AccessibleTriple G s D := by
  obtain ⟨X, Y, Z, R, live, xy, xz, yz, hr, sub, h⟩ := h
  exact ⟨X, Y, Z, R, live, xy, xz, yz, hr, sub.trans hst, h⟩

/-- For every $k$ there is $n$ such that every finite set whose induced graph is not $n$-colourable
contains an accessible triple of a subgraph of $G$ with a parity colouring, with a parameter $D \ge
4$ such that $k < D^2$. -/
private lemma exists_accessibleTriple (G : SimpleGraph V) (k : ℕ) :
    ∃ n : ℕ, ∀ s : Set V, s.Finite → ¬ (G.induce s).Colorable n →
      ∃ H ≤ G, ∃ f D, IsParityColoring H f ∧ 4 ≤ D ∧ k < D ^ 2 ∧ AccessibleTriple H s D := by
  obtain ⟨n, hn⟩ := exists_resilientlyExpanding G k
  refine ⟨n, fun s hs h ↦ ?_⟩
  obtain ⟨H, hle, f, m, p, t, ht, hf, hp, hk, big, hg, hr⟩ := hn s hs h
  exact ⟨H, hle, f, routeScale m p, hf, by unfold routeScale; omega, hk,
    (hr.accessibleTriple (hs.subset ht) hp big hg).mono ht⟩

/-- For every $k$ there is $n$ such that every finite set whose induced graph is not $n$-colourable
contains a path triangle, with parameters $k$ and some $L$, of a subgraph of $G$ with a parity
colouring. -/
private lemma exists_pathTriangle (G : SimpleGraph V) (k : ℕ) :
    ∃ n : ℕ, ∀ s : Set V, s.Finite → ¬ (G.induce s).Colorable n →
      ∃ H ≤ G, ∃ f L, IsParityColoring H f ∧ PathTriangle H k L s := by
  obtain ⟨n, hn⟩ := exists_accessibleTriple G k
  refine ⟨n, fun s hs h ↦ ?_⟩
  obtain ⟨H, hle, f, D, hf, hd, hk, ht⟩ := hn s hs h
  exact ⟨H, hle, f, _, hf, ht.pathTriangle hf hs hd hk⟩

/-- If a set is richly linked in a subgraph of $G$ on the same vertices, then it is richly linked in
$G$, with the same threshold. -/
private lemma RichlyLinked.mono_graph {H : SimpleGraph V} (h : RichlyLinked H k s) (hle : H ≤ G) :
    RichlyLinked G k s := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun x hx y hy hn ↦ ?_⟩
  obtain ⟨I, hi, hk, H⟩ := hf x hx y hy hn
  refine ⟨I, hi, hk, fun i hmem ↦ ?_⟩
  obtain ⟨hb, he, w, hw, hl, hs⟩ := H i hmem
  exact ⟨hb, he, w.mapLe hle, hw.mapLe hle, by simpa, by simpa [support_mapLe_eq_support] using hs⟩

/-- For every $k$ there is $n$ such that every finite set whose induced graph is not $n$-colourable
has a subset with at least two vertices that is richly linked with threshold $k$. -/
private lemma exists_richlyLinked (G : SimpleGraph V) (k : ℕ) :
    ∃ n : ℕ, ∀ s : Set V, s.Finite → ¬ (G.induce s).Colorable n →
      ∃ u ⊆ s, u.Nontrivial ∧ RichlyLinked G k u := by
  obtain ⟨n, hn⟩ := exists_pathTriangle G k
  refine ⟨n, fun s hs h ↦ ?_⟩
  obtain ⟨H, hle, f, L, hf, hT⟩ := hn s hs h
  obtain ⟨t, ht, hne, hr⟩ := hT.exists_richlyLinked hf
  exact ⟨t, ht, hne, hr.mono_graph hle⟩

/-! ### Sparse odd cycle lengths and compactness -/

/-- If the reciprocals of the odd cycle lengths of $G$ are summable, then the odd cycle lengths are
sparse with some threshold. -/
private lemma exists_sparseOddCycles_of_summable
    (h : Summable (fun a : G.oddCycleLengths ↦ 1 / (a : ℝ))) : ∃ k, SparseOddCycles G k := by
  classical
  obtain ⟨v, hv⟩ := summable_iff_vanishing_norm.mp h (1 / 2002) (by norm_num)
  refine ⟨2 * v.card + 2, fun s hs hk ↦ ?_⟩
  by_contra! hle
  let emb : ↥s ↪ ↥G.oddCycleLengths := ⟨fun i ↦ ⟨i.val, hs i.property⟩,
    fun i j he ↦ Subtype.ext (congrArg (fun z : G.oddCycleLengths ↦ z.val) he)⟩
  let t := s.attach.map emb
  have ht : t.card = s.card := by simp [t]
  let u := t \ v
  have hu : s.card ≤ 2 * u.card := by
    have : t.card - v.card ≤ u.card := le_card_sdiff v t
    omega
  have hsc : 0 < (s.card : ℝ) := by exact_mod_cast (show 0 < s.card by omega)
  have hl : (1 : ℝ) / 2002 ≤ ∑ i ∈ u, 1 / (i.val : ℝ) := by
    calc
      _ ≤ u.card • ((1 : ℝ) / (1001 * s.card)) := by
        rw [nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by norm_num) (by positivity)]
        have hh : (s.card : ℝ) ≤ 2 * u.card := by exact_mod_cast hu
        linarith
      _ = ∑ _i ∈ u, (1 : ℝ) / (1001 * s.card) := (sum_const _).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hmem : i.val ∈ s := by
          obtain ⟨j, _, rfl⟩ := mem_map.mp (mem_sdiff.mp hi).1
          exact j.property
        have hp : 0 < i.val := by obtain ⟨l, hl⟩ := (mem_oddCycleLengths.mp i.property).2; omega
        exact one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast hle _ hmem)
  have hv' := hv u sdiff_disjoint
  rw [Real.norm_eq_abs] at hv'
  exact (not_lt.mpr (hl.trans (le_abs_self _))) hv'

/-- A graph is $n$-colourable if the graph induced on every finite set of vertices is. -/
private lemma colorable_of_forall_finite_induce {n : ℕ}
    (h : ∀ s : Set V, s.Finite → (G.induce s).Colorable n) : G.Colorable n :=
  nonempty_hom_of_forall_finite_subgraph_hom fun G' hG' ↦
    (h _ hG').some.comp ⟨id, fun h ↦ G'.adj_sub h⟩

end OddCycleLengths

namespace ErdosProblem57Wanted

open OddCycleLengths

/-- **Resolution of the Erdős–Hajnal odd cycle problem (Liu–Montgomery).** Let $G$ be a graph on
an arbitrary vertex set that has no proper colouring with finitely many colours. Then the family
$(1/\ell)$, indexed by the odd cycle lengths $\ell$ of $G$ (the odd numbers $\ell$ such that $G$
contains a cycle of length $\ell$), is not summable; that is, $\sum_\ell 1/\ell = \infty$.

Source:
Hong Liu and Richard Montgomery, A solution to Erdős and Hajnal's odd cycle problem,
arXiv:2010.15802 (J. Amer. Math. Soc., doi:10.1090/jams/1018), https://arxiv.org/abs/2010.15802.
Moved from `OpenConjectures/GraphTheory/ErdosProblem57`.
-/
theorem conjecture_holds : conjecture := by
  intro V G hG hsum
  obtain ⟨k, hs⟩ := exists_sparseOddCycles_of_summable hsum
  obtain ⟨n, hn⟩ := exists_richlyLinked G k
  exact (chromaticNumber_ne_top_iff_exists.mpr
    ⟨_, colorable_of_forall_finite_induce (colorable_induce_of_sparseOddCycles hs hn)⟩) hG

end ErdosProblem57Wanted

end MathlibExt.GraphTheory
