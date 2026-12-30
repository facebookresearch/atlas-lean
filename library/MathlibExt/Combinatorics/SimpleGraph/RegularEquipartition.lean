/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import Mathlib.Tactic.Linarith

/-!
# Regular pairs and regular equipartitions

The vocabulary of Szemerédi's regularity lemma in the form used to characterize the testable
graph properties: $\gamma$-regular pairs of disjoint vertex sets of a simple graph, and
$\gamma$-regular equipartitions of the vertex set of a finite simple graph.

The densities, partitions and equipartitions are Mathlib's:

* $e(A, B)$ is the size of `G.interedges A B` and $d(A, B)$ is `G.edgeDensity A B`, a rational
  number in $[0, 1]$ (`SimpleGraph.edgeDensity_nonneg`, `SimpleGraph.edgeDensity_le_one`);
  `SimpleGraph.card_interedges_eq_ncard_edges` identifies `#(G.interedges A B)` with the number of
  edges with one end in $A$ and the other in $B$ when $A$ and $B$ are disjoint;
* a partition of the vertex set is a `Finpartition` of `Finset.univ`, whose classes are nonempty;
  it is an equipartition when `Finpartition.IsEquipartition` holds, its order is `#P.parts`, and
  `P` refines `Q` when `P ≤ Q`, that is, when each class of `P` lies inside a class of `Q`.

Mathlib's `SimpleGraph.IsUniform` and `Finpartition.IsUniform` are close to the notions here but not
equal to them: they ask for density deviations strictly less than the parameter, for arbitrary
pairs of finite sets, while a $\gamma$-regular pair allows a deviation of exactly $\gamma$.
`SimpleGraph.IsRegularPair.of_isUniform`, `SimpleGraph.IsRegularPair.isUniform`,
`SimpleGraph.IsRegularEquipartition.of_isUniform` and
`SimpleGraph.IsRegularEquipartition.isUniform` pass between the two.

## Main definitions

* `SimpleGraph.IsRegularPair`: $\gamma$-regular pairs.
* `SimpleGraph.irregularPairs`: the unordered pairs of distinct classes of a partition that are not
  $\gamma$-regular.
* `SimpleGraph.IsRegularEquipartition`: $\gamma$-regular equipartitions.

## Main results

* `SimpleGraph.isRegularPair_of_one_le`: for $\gamma \ge 1$ every pair of nonempty disjoint sets is
  $\gamma$-regular.
* `SimpleGraph.isRegularEquipartition_iff_of_equiv`: the definition in terms of an enumeration
  $V_1, \dots, V_k$ of the classes and the pairs $(V_i, V_j)$ with $i < j$.
* `SimpleGraph.isRegularEquipartition_of_card_parts_eq_one`: a partition of order $1$ is a
  $\gamma$-regular equipartition.
* `Finpartition.exists_isEquipartition_card_parts_eq_iff`: which orders equipartitions have.

## References

* N. Alon, E. Fischer, I. Newman and A. Shapira, *A combinatorial characterization of the testable
  graph properties: it's all about regularity*, SIAM Journal on Computing 39(1), 2009,
  pp. 143–167, Section 2.1, with Definitions 2.1 and 2.2 in the numbering of the authors' full
  version (not read; unverified).
-/

@[expose] public section

open Finset

/-- **Orders of equipartitions.** Let $V$ be a finite set with $n$ elements and let $k$ be a natural
number. There is a partition of $V$ into $k$ nonempty classes, with at least one class, whose sizes
pairwise differ by at most $1$, if and only if $1 \le k \le n$. In particular, the empty set has no
such partition. -/
theorem Finpartition.exists_isEquipartition_card_parts_eq_iff {V : Type*} [Fintype V]
    [DecidableEq V] {k : ℕ} :
    (∃ P : Finpartition (univ : Finset V),
      P.IsEquipartition ∧ P.parts.Nonempty ∧ #P.parts = k) ↔ 1 ≤ k ∧ k ≤ Fintype.card V := by
  constructor
  · rintro ⟨P, -, hP, rfl⟩
    exact ⟨hP.card_pos, P.card_parts_le_card⟩
  · rintro ⟨hk, hkV⟩
    obtain ⟨P, hP, hPk⟩ := Finpartition.exists_equipartition_card_eq (univ : Finset V)
      (Nat.one_le_iff_ne_zero.mp hk) hkV
    exact ⟨P, hP, card_pos.mp (hPk ▸ hk), hPk⟩

/-- Let $\gamma > 0$ be a real number and $A$ a nonempty finite set. Every finite set $A'$ with
$|A'| \ge \gamma |A|$ is nonempty. So for $\gamma > 0$ the densities compared in the definition of a
$\gamma$-regular pair are densities of nonempty sets. -/
theorem Finset.nonempty_of_mul_card_le {V : Type*} {γ : ℝ} (hγ : 0 < γ) {A A' : Finset V}
    (hA : A.Nonempty) (h : γ * #A ≤ #A') : A'.Nonempty := by
  have hpos : (0 : ℝ) < #A' := (mul_pos hγ (Nat.cast_pos.mpr hA.card_pos)).trans_le h
  exact card_pos.mp (Nat.cast_pos.mp hpos)

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {γ δ : ℝ} {A B : Finset V}

/-! ### Regular pairs -/

/-- **Edges between disjoint sets.** Let $A$ and $B$ be disjoint finite sets of vertices of a simple
graph $G$. The number of ordered pairs $(a, b)$ with $a \in A$, $b \in B$ and $ab$ an edge of $G$,
which is the numerator of Mathlib's edge density of $(A, B)$, equals the number $e(A, B)$ of edges
of $G$ with one end in $A$ and the other in $B$. -/
theorem card_interedges_eq_ncard_edges (hAB : Disjoint A B) :
    #(G.interedges A B) = {e ∈ G.edgeSet | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)}.ncard := by
  have himage : {e ∈ G.edgeSet | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)} =
      Sym2.mk.uncurry '' (G.interedges A B : Set (V × V)) := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, Prod.exists, mk_mem_interedges_iff,
      Function.uncurry_apply_pair]
    constructor
    · rintro ⟨he, a, ha, b, hb, rfl⟩
      exact ⟨a, b, ⟨ha, hb, he⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
      exact ⟨hab, a, ha, b, hb, rfl⟩
  rw [himage, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  rw [mem_coe, mk_mem_interedges_iff] at hab hcd
  simp only [Function.uncurry_apply_pair, Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hcd.2.1 (Finset.disjoint_left.mp hAB hab.1)

/-- A **$\gamma$-regular pair** of a simple graph $G$: two nonempty disjoint finite sets $A$ and $B$
of vertices such that all $A' \subseteq A$ and $B' \subseteq B$ with $|A'| \ge \gamma |A|$ and
$|B'| \ge \gamma |B|$ satisfy $|d(A', B') - d(A, B)| \le \gamma$. Here
$d(X, Y) = e(X, Y) / (|X| |Y|)$ is the edge density, $e(X, Y)$ being the number of edges of $G$
between $X$ and $Y$, and a density with an empty side is $0$.

The parameter $\gamma$ is any real number; the notion is meant for $\gamma > 0$, when the sets $A'$
and $B'$ above are nonempty (`Finset.nonempty_of_mul_card_le`). For $\gamma \ge 1$ every pair
of nonempty disjoint finite sets is $\gamma$-regular (`SimpleGraph.isRegularPair_of_one_le`).
The deviation may equal $\gamma$, unlike in Mathlib's `SimpleGraph.IsUniform`, which asks for a
deviation less than the parameter.

Source: N. Alon, E. Fischer, I. Newman and A. Shapira, *A combinatorial characterization of the
testable graph properties: it's all about regularity*, SIAM Journal on Computing 39(1), 2009,
pp. 143–167, Definition 2.1 in the numbering of the authors' full version (not read; unverified). -/
structure IsRegularPair (γ : ℝ) (A B : Finset V) : Prop where
  /-- The first set is nonempty. -/
  left_nonempty : A.Nonempty
  /-- The second set is nonempty. -/
  right_nonempty : B.Nonempty
  /-- The two sets are disjoint. -/
  disjoint : Disjoint A B
  /-- Subsets containing at least a proportion `γ` of each side have density within `γ` of the
  density of the pair. -/
  abs_edgeDensity_sub_le : ∀ ⦃A' : Finset V⦄, A' ⊆ A → ∀ ⦃B' : Finset V⦄, B' ⊆ B →
    γ * #A ≤ #A' → γ * #B ≤ #B' →
      |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| ≤ γ

variable {G}

/-- Let $\gamma$ be a real number. If $(A, B)$ is a $\gamma$-regular pair of a simple graph, then so
is $(B, A)$. -/
theorem IsRegularPair.symm (h : G.IsRegularPair γ A B) : G.IsRegularPair γ B A where
  left_nonempty := h.right_nonempty
  right_nonempty := h.left_nonempty
  disjoint := h.disjoint.symm
  abs_edgeDensity_sub_le B' hB' A' hA' hB hA := by
    rw [G.edgeDensity_comm B' A', G.edgeDensity_comm B A]
    exact h.abs_edgeDensity_sub_le hA' hB' hA hB

/-- For a real number $\gamma$ and two finite sets $A$ and $B$ of vertices of a simple graph,
$(A, B)$ is a $\gamma$-regular pair if and only if $(B, A)$ is. -/
theorem isRegularPair_comm : G.IsRegularPair γ A B ↔ G.IsRegularPair γ B A :=
  ⟨IsRegularPair.symm, IsRegularPair.symm⟩

/-- For real numbers $\gamma \le \delta$, every $\gamma$-regular pair of a simple graph is
$\delta$-regular. -/
theorem IsRegularPair.mono (h : G.IsRegularPair γ A B) (hγδ : γ ≤ δ) : G.IsRegularPair δ A B where
  left_nonempty := h.left_nonempty
  right_nonempty := h.right_nonempty
  disjoint := h.disjoint
  abs_edgeDensity_sub_le _ hA' _ hB' hA hB :=
    (h.abs_edgeDensity_sub_le hA' hB' ((by gcongr : γ * (#A : ℝ) ≤ δ * #A).trans hA)
      ((by gcongr : γ * (#B : ℝ) ≤ δ * #B).trans hB)).trans hγδ

/-- For a real number $\gamma \ge 1$, every pair of nonempty disjoint finite sets of vertices of a
simple graph is $\gamma$-regular. -/
theorem isRegularPair_of_one_le (hγ : 1 ≤ γ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) : G.IsRegularPair γ A B where
  left_nonempty := hA
  right_nonempty := hB
  disjoint := hAB
  abs_edgeDensity_sub_le A' hA' B' hB' hcA hcB := by
    have eq_of_le {S S' : Finset V} (hS : S' ⊆ S) (h : γ * #S ≤ #S') : S' = S := by
      refine eq_of_subset_of_card_le hS (Nat.cast_le (α := ℝ).mp ?_)
      exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hγ).trans h
    rw [eq_of_le hA' hcA, eq_of_le hB' hcB, sub_self, abs_zero]
    exact zero_le_one.trans hγ

/-- For a real number $\gamma$, two nonempty disjoint finite sets $A$ and $B$ of vertices of a
simple graph that are $\gamma$-uniform in Mathlib's sense (the densities of $(A', B')$ and $(A, B)$
differ by less than $\gamma$ for all $A' \subseteq A$ and $B' \subseteq B$ with
$|A'| \ge \gamma |A|$ and $|B'| \ge \gamma |B|$) form a $\gamma$-regular pair. -/
theorem IsRegularPair.of_isUniform (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (h : G.IsUniform γ A B) : G.IsRegularPair γ A B where
  left_nonempty := hA
  right_nonempty := hB
  disjoint := hAB
  abs_edgeDensity_sub_le _ hA' _ hB' hcA hcB :=
    (h hA' hB' (by rwa [mul_comm]) (by rwa [mul_comm])).le

/-- For real numbers $\gamma < \delta$, a $\gamma$-regular pair $(A, B)$ of a simple graph is
$\delta$-uniform in Mathlib's sense: the densities of $(A', B')$ and $(A, B)$ differ by less than
$\delta$ for all $A' \subseteq A$ and $B' \subseteq B$ with $|A'| \ge \delta |A|$ and
$|B'| \ge \delta |B|$. -/
theorem IsRegularPair.isUniform (h : G.IsRegularPair γ A B) (hγδ : γ < δ) :
    G.IsUniform δ A B := fun _ hA' _ hB' hcA hcB =>
  (h.abs_edgeDensity_sub_le hA' hB' ((by rw [mul_comm]; gcongr : γ * (#A : ℝ) ≤ #A * δ).trans hcA)
    ((by rw [mul_comm]; gcongr : γ * (#B : ℝ) ≤ #B * δ).trans hcB)).trans_lt hγδ

/-! ### Regular equipartitions -/

variable [Fintype V] [DecidableEq V] {P : Finpartition (univ : Finset V)}

variable (G)

open scoped Classical in
/-- The **irregular pairs** of a partition $P$ of the vertex set of a finite simple graph $G$, for a
real number $\gamma$: the unordered pairs $\{A, B\}$ of distinct classes of $P$ for which $(A, B)$
is not a $\gamma$-regular pair. By symmetry of $\gamma$-regularity the order of $A$ and $B$ does not
matter. -/
noncomputable def irregularPairs (γ : ℝ) (P : Finpartition (univ : Finset V)) :
    Finset (Sym2 (Finset V)) :=
  {p ∈ P.parts.offDiag | ¬ G.IsRegularPair γ p.1 p.2}.image Sym2.mk.uncurry

/-- A **$\gamma$-regular equipartition** of a finite simple graph $G$, for a real number $\gamma$: a
partition $P = \{V_1, \dots, V_k\}$ of the vertex set into $k \ge 1$ nonempty classes such that

* the sizes of the classes pairwise differ by at most $1$, that is, $P$ is an equipartition; the
  number $k$ of classes is its order;
* all but at most $\gamma \binom{k}{2}$ of the unordered pairs of distinct classes are
  $\gamma$-regular (`SimpleGraph.IsRegularPair`).

The notion is meant for $\gamma > 0$. The condition $k \ge 1$ excludes only the partition of an
empty vertex set, which has no class. `SimpleGraph.isRegularEquipartition_iff_of_equiv` states the
definition for an enumeration $V_1, \dots, V_k$ of the classes and the pairs $(V_i, V_j)$ with
$i < j$.

Source: N. Alon, E. Fischer, I. Newman and A. Shapira, *A combinatorial characterization of the
testable graph properties: it's all about regularity*, SIAM Journal on Computing 39(1), 2009,
pp. 143–167, Section 2.1, Definition 2.2 in the numbering of the authors' full version (not read;
unverified). -/
structure IsRegularEquipartition (γ : ℝ) (P : Finpartition (univ : Finset V)) : Prop where
  /-- The partition has at least one class. -/
  parts_nonempty : P.parts.Nonempty
  /-- The sizes of the classes pairwise differ by at most `1`. -/
  isEquipartition : P.IsEquipartition
  /-- At most `γ * k.choose 2` pairs of distinct classes are not `γ`-regular, where `k` is the
  number of classes. -/
  card_irregularPairs_le : (#(G.irregularPairs γ P) : ℝ) ≤ γ * (#P.parts).choose 2

variable {G}

/-- Let $P$ be a partition of the vertex set of a finite simple graph $G$ and $\gamma$ a real
number. An unordered pair $\{A, B\}$ of finite sets of vertices is an irregular pair of $P$ if and
only if $A$ and $B$ are distinct classes of $P$ and $(A, B)$ is not a $\gamma$-regular pair. -/
@[simp]
theorem mk_mem_irregularPairs : s(A, B) ∈ G.irregularPairs γ P ↔
    A ∈ P.parts ∧ B ∈ P.parts ∧ A ≠ B ∧ ¬ G.IsRegularPair γ A B := by
  simp only [irregularPairs, mem_image, mem_filter, mem_offDiag, Prod.exists,
    Function.uncurry_apply_pair, Sym2.eq_iff]
  constructor
  · rintro ⟨C, D, ⟨⟨hC, hD, hCD⟩, h⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hC, hD, hCD, h⟩
    · exact ⟨hD, hC, hCD.symm, fun h' => h h'.symm⟩
  · rintro ⟨hA, hB, hne, h⟩
    exact ⟨A, B, ⟨⟨hA, hB, hne⟩, h⟩, Or.inl ⟨rfl, rfl⟩⟩

open scoped Classical in
/-- Let $V_1, \dots, V_k$ be an enumeration without repetition of the classes of a partition $P$ of
the vertex set of a finite simple graph, and $\gamma$ a real number. The number of irregular pairs
of $P$ equals the number of pairs $(i, j)$ with $i < j$ for which $(V_i, V_j)$ is not a
$\gamma$-regular pair. -/
theorem card_irregularPairs_eq_card_filter_lt {k : ℕ} (W : Fin k ≃ P.parts) :
    #(G.irregularPairs γ P) =
      #{p : Fin k × Fin k | p.1 < p.2 ∧ ¬ G.IsRegularPair γ (W p.1 : Finset V) (W p.2)} := by
  symm
  refine card_bij (fun p _ => s((W p.1 : Finset V), (W p.2 : Finset V))) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    simp only [mem_filter, mem_univ, true_and] at hij
    refine mk_mem_irregularPairs.mpr ⟨(W i).2, (W j).2, fun h => ?_, hij.2⟩
    exact hij.1.ne (W.injective (Subtype.ext h))
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    simp only [mem_filter, mem_univ, true_and] at hij hij'
    simp only [Sym2.eq_iff, SetLike.coe_eq_coe, W.apply_eq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hij.1 hij'.1.asymm
  · intro e he
    induction e with
    | _ A B =>
      obtain ⟨hA, hB, hne, h⟩ := mk_mem_irregularPairs.mp he
      have hWA : (W (W.symm ⟨A, hA⟩) : Finset V) = A := by simp
      have hWB : (W (W.symm ⟨B, hB⟩) : Finset V) = B := by simp
      have hij : W.symm ⟨A, hA⟩ ≠ W.symm ⟨B, hB⟩ := fun h' =>
        hne (congrArg Subtype.val (W.symm.injective h'))
      rcases hij.lt_or_gt with hlt | hlt
      · refine ⟨(W.symm ⟨A, hA⟩, W.symm ⟨B, hB⟩), ?_, by simp only [hWA, hWB]⟩
        simpa only [mem_filter, mem_univ, true_and, hWA, hWB] using ⟨hlt, h⟩
      · refine ⟨(W.symm ⟨B, hB⟩, W.symm ⟨A, hA⟩), ?_, by simp only [hWA, hWB, Sym2.eq_swap]⟩
        simpa only [mem_filter, mem_univ, true_and, hWA, hWB] using
          ⟨hlt, fun h' => h h'.symm⟩

open scoped Classical in
/-- **Regular equipartitions by enumeration.** Let $V_1, \dots, V_k$ be an enumeration without
repetition of the classes of a partition $P$ of the vertex set of a finite simple graph, and
$\gamma$ a real number. Then $P$ is a $\gamma$-regular equipartition if and only if $k \ge 1$,
$|V_i| \le |V_j| + 1$ for all $i$ and $j$, and at most $\gamma \binom{k}{2}$ of the pairs
$(V_i, V_j)$ with $1 \le i < j \le k$ are not $\gamma$-regular. -/
theorem isRegularEquipartition_iff_of_equiv {k : ℕ} (W : Fin k ≃ P.parts) :
    G.IsRegularEquipartition γ P ↔ 1 ≤ k ∧
      (∀ i j, #(W i : Finset V) ≤ #(W j : Finset V) + 1) ∧
      (#{p : Fin k × Fin k | p.1 < p.2 ∧ ¬ G.IsRegularPair γ (W p.1 : Finset V) (W p.2)} : ℝ) ≤
        γ * k.choose 2 := by
  have hk : #P.parts = k := by simpa using (Fintype.card_congr W).symm
  have hsizes : P.IsEquipartition ↔ ∀ i j, #(W i : Finset V) ≤ #(W j : Finset V) + 1 := by
    refine ⟨fun h i j => h (W i).2 (W j).2, fun h A B hA hB => ?_⟩
    simpa using h (W.symm ⟨A, hA⟩) (W.symm ⟨B, hB⟩)
  rw [← card_irregularPairs_eq_card_filter_lt W, ← hsizes]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨hk ▸ h₁.card_pos, h₂, hk ▸ h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨card_pos.mp (hk ▸ h₁), h₂, hk ▸ h₃⟩

/-- **Order one.** A partition of the vertex set of a finite simple graph with exactly one class is
a $\gamma$-regular equipartition for every real number $\gamma$: it has no pair of distinct
classes. -/
theorem isRegularEquipartition_of_card_parts_eq_one (hP : #P.parts = 1) :
    G.IsRegularEquipartition γ P where
  parts_nonempty := card_pos.mp (hP ▸ one_pos)
  isEquipartition := Set.Subsingleton.isEquipartition (card_le_one_iff_subsingleton.mp hP.le)
  card_irregularPairs_le := by
    obtain ⟨A, hA⟩ := card_eq_one.mp hP
    simp [irregularPairs, hA]

/-! ### Comparison with Mathlib's uniform partitions -/

open scoped Classical in
/-- Each irregular pair is counted twice among the ordered pairs of distinct classes. -/
private lemma two_mul_card_irregularPairs :
    2 * #(G.irregularPairs γ P) = #{p ∈ P.parts.offDiag | ¬ G.IsRegularPair γ p.1 p.2} := by
  rw [irregularPairs, card_eq_sum_card_image (Sym2.mk.uncurry : Finset V × Finset V → _),
    sum_const_nat (m := 2), mul_comm]
  intro e he
  induction e with
  | _ A B =>
    obtain ⟨hA, hB, hne, h⟩ := mk_mem_irregularPairs.mp he
    have hpair : {p ∈ {p ∈ P.parts.offDiag | ¬ G.IsRegularPair γ p.1 p.2} |
        Sym2.mk.uncurry p = s(A, B)} = {(A, B), (B, A)} := by
      ext ⟨C, D⟩
      simp only [mem_filter, mem_offDiag, Function.uncurry_apply_pair, Sym2.eq_iff, mem_insert,
        mem_singleton, Prod.mk.injEq]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hA, hB, hne⟩, h⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hB, hA, hne.symm⟩, fun h' => h h'.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hpair, card_pair]
    simp [hne]

private lemma two_mul_choose_two (k : ℕ) : (2 * k.choose 2 : ℝ) = (k * (k - 1) : ℕ) := by
  rw [Nat.choose_two_right]
  exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd

/-- Let $P$ be an equipartition of the vertex set of a finite simple graph with at least one class,
and let $\gamma$ be a real number. If $P$ is $\gamma$-uniform in Mathlib's sense (at most a
proportion $\gamma$ of the ordered pairs of distinct classes fail to be $\gamma$-uniform), then $P$
is a $\gamma$-regular equipartition. -/
theorem IsRegularEquipartition.of_isUniform (hne : P.parts.Nonempty) (hP : P.IsEquipartition)
    (h : P.IsUniform G γ) : G.IsRegularEquipartition γ P where
  parts_nonempty := hne
  isEquipartition := hP
  card_irregularPairs_le := by
    classical
    have hsub : {p ∈ P.parts.offDiag | ¬ G.IsRegularPair γ p.1 p.2} ⊆ P.nonUniforms G γ := by
      rintro ⟨A, B⟩ hAB
      obtain ⟨hAB, hreg⟩ := mem_filter.mp hAB
      obtain ⟨hA, hB, hABne⟩ := mem_offDiag.mp hAB
      exact (P.mk_mem_nonUniforms G).mpr ⟨hA, hB, hABne, fun hu => hreg <|
        .of_isUniform (P.nonempty_of_mem_parts hA) (P.nonempty_of_mem_parts hB)
          (P.disjoint hA hB hABne) hu⟩
    have hle : (2 * #(G.irregularPairs γ P) : ℝ) ≤ #(P.nonUniforms G γ) := by
      exact_mod_cast two_mul_card_irregularPairs.trans_le (card_le_card hsub)
    have := hle.trans h
    rw [← two_mul_choose_two] at this
    linarith

/-- For real numbers $\gamma < \delta$, a $\gamma$-regular equipartition of a finite simple graph is
$\delta$-uniform in Mathlib's sense: at most a proportion $\delta$ of the ordered pairs of distinct
classes fail to be $\delta$-uniform. -/
theorem IsRegularEquipartition.isUniform (h : G.IsRegularEquipartition γ P) (hγδ : γ < δ) :
    P.IsUniform G δ := by
  classical
  have hsub : P.nonUniforms G δ ⊆ {p ∈ P.parts.offDiag | ¬ G.IsRegularPair γ p.1 p.2} := by
    rintro ⟨A, B⟩ hAB
    obtain ⟨hA, hB, hABne, hu⟩ := (P.mk_mem_nonUniforms G).mp hAB
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hA, hB, hABne⟩, fun hreg => hu (hreg.isUniform hγδ)⟩
  have hle : (#(P.nonUniforms G δ) : ℝ) ≤ 2 * #(G.irregularPairs γ P) := by
    exact_mod_cast (card_le_card hsub).trans_eq two_mul_card_irregularPairs.symm
  have hchoose : γ * (#P.parts).choose 2 ≤ δ * (#P.parts).choose 2 := by gcongr
  rw [Finpartition.IsUniform, ← two_mul_choose_two]
  linarith [h.card_irregularPairs_le]

end SimpleGraph
