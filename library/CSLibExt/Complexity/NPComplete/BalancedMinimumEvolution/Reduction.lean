/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedMinimumEvolutionDefs
public import CSLibExt.Computability.Complexity.Karp.Color
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pure reduction from 3-COLOR to BALANCED MINIMUM EVOLUTION

This module defines the reduction map `reduceBME` from 3-COLOR (`Cslib.Complexity.Karp.col3Dec`) to
BALANCED MINIMUM EVOLUTION (`balancedMinimumEvolutionDec`) and proves its decision-preservation
property on every bit string (`col3Dec_eq_balancedMinimumEvolutionDec_reduceBME`), together with the
bit-level expansion of its canonical encoding (`bitEncode_bmeOfGraph`, `bitEncode_noBME`) used by
the polynomial-time machine.

Given a graph `G` on `p₀` vertices, the reduction adds a disjoint triangle on three fresh vertices
to form an augmented graph `G'` on `p = p₀ + 3` vertices, adjoins `15 * p` dummy species to obtain
`n = 16 * p` species in total, assigns dissimilarity `1` to edges of `G'` and `0` to all other
pairs, and sets the length bound to `L = 1 / 2 ^ (8 * p)`. Malformed inputs and graphs with
out-of-range edge endpoints are mapped to the well-formed no-instance `(0, [], (0, 1))`.

One triangle, the `15 * p` dummy species, the threshold `2 ^ (-8 * p)`, and the yes-tree with
`5 * p` dummy leaves per branch are chosen here rather than the source's two triangles,
`n = p + k` species (`k ≥ p / (2 * λ - 1)`, `k ≡ 1 (mod 3)`), small-graph brute force, and gap
threshold; each colour class still holds one triangle vertex, and the soundness argument follows
the source's steps (7)-(9).

Source: S. Fiorini and G. Joret, "Approximating the balanced minimum evolution problem",
arXiv:1104.1080v1, Section 3, Theorem 3.1 (published in Operations Research Letters 40 (2012),
31-35, doi:10.1016/j.orl.2011.10.003 (not read; unverified)).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution (RTree UTree pauplinCoeff)

/-! ### Reduction definition -/

/-- **Augmented directed edge list.** For a natural number $p_0$ and a list $es$ of pairs of
natural numbers, the list consisting of the six directed edges of the triangle on
$\{p_0, p_0 + 1, p_0 + 2\}$ followed by both orientations $(u, v)$ and $(v, u)$ of each pair
$(u, v) \in es$ with $u \ne v$. -/
def augEdges (p₀ : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  [(p₀, p₀ + 1), (p₀ + 1, p₀), (p₀, p₀ + 2), (p₀ + 2, p₀),
    (p₀ + 1, p₀ + 2), (p₀ + 2, p₀ + 1)] ++
    (es.filter fun e => decide (e.1 ≠ e.2)).flatMap fun e => [(e.1, e.2), (e.2, e.1)]

/-- Augmented vertex count $p_0 + 3$. -/
private abbrev augVerts (p₀ : ℕ) : ℕ := p₀ + 3

/-- **Number of species in the reduced instance.** For a natural number $p_0$, the species count
$16(p_0 + 3)$, comprising $p_0 + 3$ graph vertices and $15(p_0 + 3)$ dummy species. -/
abbrev numSpecies (p₀ : ℕ) : ℕ := 16 * (p₀ + 3)

/-- **Distance bound exponent.** For a natural number $p_0$, the exponent $8(p_0 + 3)$ giving the
length bound $1 / 2^{8(p_0 + 3)}$ in the reduced instance. -/
abbrev distBound (p₀ : ℕ) : ℕ := 8 * (p₀ + 3)

/-- **Matrix cell of the reduced instance.** For natural numbers $p_0, i, j$ and a list $es$ of
pairs of natural numbers, the rational pair $(1, 1)$ when $(i, j)$ belongs to the augmented
directed edge list `augEdges p₀ es`, and $(0, 1)$ otherwise. -/
def bmeCell (p₀ : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) : ℕ × ℕ :=
  if (i, j) ∈ augEdges p₀ es then (1, 1) else (0, 1)

/-- **Dissimilarity matrix of the reduced instance.** For a natural number $p_0$ and a list $es$
of pairs of natural numbers, the $n \times n$ matrix for $n = 16(p_0 + 3)$ whose $(i, j)$ entry
($0 \le i, j < n$) is `bmeCell p₀ es i j`. -/
def bmeMatrix (p₀ : ℕ) (es : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  (List.range (numSpecies p₀)).map fun i =>
    (List.range (numSpecies p₀)).map fun j => bmeCell p₀ es i j

/-- **BALANCED MINIMUM EVOLUTION instance of a graph.** For a natural number $p_0$ and a list $es$
of pairs of natural numbers, the instance with $16(p_0 + 3)$ species, dissimilarity matrix
`bmeMatrix p₀ es`, and rational length bound $(1, 2^{8(p_0 + 3)})$. -/
def bmeOfGraph (p₀ : ℕ) (es : List (ℕ × ℕ)) : BalancedMinimumEvolutionInstance :=
  (numSpecies p₀, bmeMatrix p₀ es, (1, 2 ^ distBound p₀))

/-- **Fixed no-instance for BALANCED MINIMUM EVOLUTION.** The well-formed instance $(0, [], (0, 1))$
with $0$ species, empty matrix, and bound $0 / 1$; it has no feasible cubic tree because every
`UTree` has at least two leaves. -/
def noBME : BalancedMinimumEvolutionInstance := (0, [], (0, 1))

/-- **The 3-COLOR to BALANCED MINIMUM EVOLUTION reduction map on bit strings.** Given a bit string
$x$, if `decodeE x` yields a pair $(p_0, es)$ such that every edge $(u, v) \in es$ satisfies
$u < p_0$ and $v < p_0$, return the canonical bitstring encoding of `bmeOfGraph p₀ es`; otherwise
return the canonical bitstring encoding of `noBME`. -/
def reduceBME (x : List Bool) : List Bool :=
  match decodeE x with
  | some (p₀, es) =>
    if es.all (fun e => decide (e.1 < p₀ ∧ e.2 < p₀)) then
      bitEncode (bmeOfGraph p₀ es)
    else
      bitEncode noBME
  | none => bitEncode noBME

/-! ### Augmented edge list properties -/

private theorem not_mem_augEdges_self (p₀ : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) :
    (i, i) ∉ augEdges p₀ es := by
  simp only [augEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq, not_or, not_exists, not_and]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, fun e he => ?_⟩
  exact ⟨fun h1 h2 => he.2 (h1.symm.trans h2), fun h1 h2 => he.2 (h2.symm.trans h1)⟩

private theorem mem_augEdges_symm {p₀ : ℕ} {es : List (ℕ × ℕ)} {i j : ℕ} :
    (i, j) ∈ augEdges p₀ es ↔ (j, i) ∈ augEdges p₀ es := by
  simp only [augEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      ⟨e, ⟨he, hne⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact Or.inr ⟨e, ⟨he, hne⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨e, ⟨he, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      ⟨e, ⟨he, hne⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact Or.inr ⟨e, ⟨he, hne⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨e, ⟨he, hne⟩, Or.inl ⟨rfl, rfl⟩⟩

private theorem mem_augEdges_iff {p₀ : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < p₀ ∧ e.2 < p₀) {i j : ℕ} :
    (i, j) ∈ augEdges p₀ es ↔
      i ≠ j ∧ ((i < p₀ ∧ j < p₀ ∧ ((i, j) ∈ es ∨ (j, i) ∈ es)) ∨
        (p₀ ≤ i ∧ i < p₀ + 3 ∧ p₀ ≤ j ∧ j < p₀ + 3)) := by
  simp only [augEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      ⟨e, ⟨he, hne⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
    · obtain ⟨h1, h2⟩ := hb e he
      exact ⟨hne, Or.inl ⟨h1, h2, Or.inl he⟩⟩
    · obtain ⟨h1, h2⟩ := hb e he
      exact ⟨hne.symm, Or.inl ⟨h2, h1, Or.inr he⟩⟩
  · rintro ⟨hne, ⟨_, _, h | h⟩ | ⟨hi1, hi2, hj1, hj2⟩⟩
    · exact Or.inr ⟨(i, j), ⟨h, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨(j, i), ⟨h, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    · have : (i = p₀ ∧ j = p₀ + 1) ∨ (i = p₀ + 1 ∧ j = p₀) ∨ (i = p₀ ∧ j = p₀ + 2) ∨
          (i = p₀ + 2 ∧ j = p₀) ∨ (i = p₀ + 1 ∧ j = p₀ + 2) ∨ (i = p₀ + 2 ∧ j = p₀ + 1) := by
        omega
      exact Or.inl this

private theorem mem_augEdges_lt {p₀ : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < p₀ ∧ e.2 < p₀) {i j : ℕ} (h : (i, j) ∈ augEdges p₀ es) :
    i < augVerts p₀ ∧ j < augVerts p₀ := by
  dsimp only [augVerts]
  obtain ⟨_, ⟨h1, h2, _⟩ | ⟨_, h1, _, h2⟩⟩ := (mem_augEdges_iff hb).1 h <;>
    exact ⟨by omega, by omega⟩

/-! ### Well-formedness and entries -/

private theorem entry_bmeOfGraph (p₀ : ℕ) (es : List (ℕ × ℕ)) (i j : Fin (bmeOfGraph p₀ es).1) :
    entry (bmeOfGraph p₀ es) i j = bmeCell p₀ es i.val j.val := by
  have hi : i.val < numSpecies p₀ := i.isLt
  have hj : j.val < numSpecies p₀ := j.isLt
  simp only [entry, bmeOfGraph, bmeMatrix, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

private theorem dissim_bmeOfGraph (p₀ : ℕ) (es : List (ℕ × ℕ)) (i j : Fin (bmeOfGraph p₀ es).1) :
    dissim (bmeOfGraph p₀ es) i j = if (i.val, j.val) ∈ augEdges p₀ es then 1 else 0 := by
  simp only [dissim, entry_bmeOfGraph, bmeCell]
  split_ifs <;> norm_num

private theorem wellFormed_bmeOfGraph (p₀ : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (bmeOfGraph p₀ es) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [bmeOfGraph, bmeMatrix]
  · intro r hr
    simp only [bmeOfGraph, bmeMatrix, List.mem_map, List.mem_range] at hr
    obtain ⟨i, _, rfl⟩ := hr
    refine ⟨by simp [bmeOfGraph], fun q hq => ?_⟩
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨j, _, rfl⟩ := hq
    unfold bmeCell
    split_ifs <;> decide
  · intro i
    rw [entry_bmeOfGraph, bmeCell, ite_eq_right (not_mem_augEdges_self p₀ es i.val)]
  · intro i j
    rw [entry_bmeOfGraph, entry_bmeOfGraph]
    have hs : bmeCell p₀ es i.val j.val = bmeCell p₀ es j.val i.val := by
      simp only [bmeCell, mem_augEdges_symm]
    rw [hs]
  · exact Nat.two_pow_pos _

private theorem not_feasible_noBME : ¬ BalancedMinimumEvolutionFeasible noBME := by
  rintro ⟨T, _, _⟩
  have hpos : 0 < T.left.leaves.length := by
    induction T.left with
    | leaf x => exact Fin.elim0 x
    | node _ _ _ _ ihl _ => simp [RTree.leaves]; omega
  obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos hpos
  exact Fin.elim0 p.1

private theorem balancedMinimumEvolutionDec_noBME :
    balancedMinimumEvolutionDec (bitEncode noBME) = false := by
  simp only [balancedMinimumEvolutionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => not_feasible_noBME h.2

/-! ### Tree structure and re-rooting lemmas -/

private def leafLabels {X : Type*} (t : RTree X) : List X :=
  t.leaves.map Prod.fst

private def internalCount {X : Type*} : RTree X → ℕ
  | .leaf _ => 0
  | .node _ l _ r => internalCount l + internalCount r + 1

private theorem leaves_length_eq {X : Type*} (t : RTree X) :
    t.leaves.length = internalCount t + 1 := by
  induction t with
  | leaf _ => rfl
  | node _ l _ r ihl ihr =>
    simp [RTree.leaves, internalCount, ihl, ihr]
    omega

private theorem leafLabels_length {X : Type*} (t : RTree X) :
    (leafLabels t).length = internalCount t + 1 := by
  simp [leafLabels, leaves_length_eq]

private theorem leafLabels_node {X : Type*} (a : ℝ) (l : RTree X) (b : ℝ) (r : RTree X) :
    leafLabels (.node a l b r) = leafLabels l ++ leafLabels r := by
  simp [leafLabels, RTree.leaves, List.map_append, List.map_map, Function.comp_def]

private theorem mem_leafLabels_iff {X : Type*} {t : RTree X} {x : X} :
    x ∈ leafLabels t ↔ ∃ w d, (x, w, d) ∈ t.leaves := by
  simp [leafLabels]

private theorem depth_le_internalCount {X : Type*} {t : RTree X} {x : X} {w : ℝ} {d : ℕ}
    (h : (x, w, d) ∈ t.leaves) : d ≤ internalCount t := by
  induction t generalizing x w d with
  | leaf y =>
    simp only [RTree.leaves, List.mem_singleton, Prod.mk.injEq] at h
    omega
  | node a l b r ihl ihr =>
    simp only [RTree.leaves, List.mem_append, List.mem_map, Prod.exists] at h
    rcases h with ⟨x', w', d', hm, heq⟩ | ⟨x', w', d', hm, heq⟩
    · simp only [Prod.mk.injEq] at heq
      have := ihl hm
      simp only [internalCount]; omega
    · simp only [Prod.mk.injEq] at heq
      have := ihr hm
      simp only [internalCount]; omega

private theorem rtree_pair_dist_le {X : Type*} {t : RTree X} {x y : X} {w : ℝ} {τ : ℕ}
    (h : (x, y, w, τ) ∈ t.pairs) : τ ≤ internalCount t + 1 := by
  induction t generalizing x y w τ with
  | leaf _ => simp [RTree.pairs] at h
  | node a l b r ihl ihr =>
    simp only [RTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map, Prod.exists] at h
    rcases h with (hl | hr) | ⟨x', w₁, d₁, hm₁, y', w₂, d₂, hm₂, heq⟩
    · have := ihl hl; simp only [internalCount]; omega
    · have := ihr hr; simp only [internalCount]; omega
    · simp only [Prod.mk.injEq] at heq
      have h1 := depth_le_internalCount hm₁
      have h2 := depth_le_internalCount hm₂
      simp only [internalCount]; omega

private theorem exists_rtree_pair {X : Type*} {t : RTree X} {x y : X}
    (hx : x ∈ leafLabels t) (hy : y ∈ leafLabels t) (hne : x ≠ y) :
    ∃ w τ, (x, y, w, τ) ∈ t.pairs ∨ (y, x, w, τ) ∈ t.pairs := by
  induction t with
  | leaf z =>
    simp only [leafLabels, RTree.leaves, List.map_cons, List.map_nil, List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  | node a l b r ihl ihr =>
    rw [leafLabels_node, List.mem_append] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · obtain ⟨w, τ, h | h⟩ := ihl hx hy
      · exact ⟨w, τ, Or.inl (by simp [RTree.pairs, h])⟩
      · exact ⟨w, τ, Or.inr (by simp [RTree.pairs, h])⟩
    · obtain ⟨w₁, d₁, h₁⟩ := mem_leafLabels_iff.1 hx
      obtain ⟨w₂, d₂, h₂⟩ := mem_leafLabels_iff.1 hy
      refine ⟨w₁ + a + b + w₂, d₁ + d₂ + 2, Or.inl ?_⟩
      simp only [RTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨(x, w₁, d₁), h₁, (y, w₂, d₂), h₂, rfl⟩
    · obtain ⟨w₁, d₁, h₁⟩ := mem_leafLabels_iff.1 hy
      obtain ⟨w₂, d₂, h₂⟩ := mem_leafLabels_iff.1 hx
      refine ⟨w₁ + a + b + w₂, d₁ + d₂ + 2, Or.inr ?_⟩
      simp only [RTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨(y, w₁, d₁), h₁, (x, w₂, d₂), h₂, rfl⟩
    · obtain ⟨w, τ, h | h⟩ := ihr hx hy
      · exact ⟨w, τ, Or.inl (by simp [RTree.pairs, h])⟩
      · exact ⟨w, τ, Or.inr (by simp [RTree.pairs, h])⟩

private def HasDepth {X : Type*} (t : RTree X) (x : X) (d : ℕ) : Prop :=
  ∃ w, (x, w, d) ∈ t.leaves

private def HasRPair {X : Type*} (t : RTree X) (x y : X) (τ : ℕ) : Prop :=
  (∃ w, (x, y, w, τ) ∈ t.pairs) ∨ (∃ w, (y, x, w, τ) ∈ t.pairs)

private def HasCross {X : Type*} (t₁ t₂ : RTree X) (x y : X) (τ : ℕ) : Prop :=
  ∃ d₁ d₂, ((HasDepth t₁ x d₁ ∧ HasDepth t₂ y d₂) ∨ (HasDepth t₁ y d₁ ∧ HasDepth t₂ x d₂)) ∧
    τ = d₁ + d₂ + 2

private def HasPairDist {X : Type*} (T : UTree X) (x y : X) (τ : ℕ) : Prop :=
  (∃ w, (x, y, w, τ) ∈ T.pairs) ∨ (∃ w, (y, x, w, τ) ∈ T.pairs)

private theorem hasDepth_node_iff {X : Type*} {a b : ℝ} {l r : RTree X} {x : X} {d : ℕ} :
    HasDepth (.node a l b r) x d ↔
      ∃ d', (HasDepth l x d' ∨ HasDepth r x d') ∧ d = d' + 1 := by
  simp only [HasDepth, RTree.leaves, List.mem_append, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨w, ⟨x', w', d', hm, heq⟩ | ⟨x', w', d', hm, heq⟩⟩
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨d', Or.inl ⟨w', hm⟩, rfl⟩
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨d', Or.inr ⟨w', hm⟩, rfl⟩
  · rintro ⟨d', ⟨w', hm⟩ | ⟨w', hm⟩, rfl⟩
    · exact ⟨w' + a, Or.inl ⟨x, w', d', hm, rfl⟩⟩
    · exact ⟨w' + b, Or.inr ⟨x, w', d', hm, rfl⟩⟩

private theorem hasRPair_node_iff {X : Type*} {a b : ℝ} {l r : RTree X} {x y : X} {τ : ℕ} :
    HasRPair (.node a l b r) x y τ ↔
      HasRPair l x y τ ∨ HasRPair r x y τ ∨ HasCross l r x y τ := by
  simp only [HasRPair, HasCross, HasDepth, RTree.pairs, List.mem_append, List.mem_flatMap,
    List.mem_map, Prod.exists]
  constructor
  · rintro (⟨w, (hl | hr) | ⟨x', w₁, d₁, hm₁, y', w₂, d₂, hm₂, heq⟩⟩ |
      ⟨w, (hl | hr) | ⟨x', w₁, d₁, hm₁, y', w₂, d₂, hm₂, heq⟩⟩)
    · exact Or.inl (Or.inl ⟨w, hl⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨w, hr⟩))
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact Or.inr (Or.inr ⟨d₁, d₂, Or.inl ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨w, hl⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨w, hr⟩))
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact Or.inr (Or.inr ⟨d₁, d₂, Or.inr ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩, rfl⟩)
  · rintro ((⟨w, hl⟩ | ⟨w, hl⟩) | (⟨w, hr⟩ | ⟨w, hr⟩) |
      ⟨d₁, d₂, (⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩ | ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩), rfl⟩)
    · exact Or.inl ⟨w, Or.inl (Or.inl hl)⟩
    · exact Or.inr ⟨w, Or.inl (Or.inl hl)⟩
    · exact Or.inl ⟨w, Or.inl (Or.inr hr)⟩
    · exact Or.inr ⟨w, Or.inl (Or.inr hr)⟩
    · exact Or.inl ⟨w₁ + a + b + w₂, Or.inr ⟨x, w₁, d₁, hm₁, y, w₂, d₂, hm₂, rfl⟩⟩
    · exact Or.inr ⟨w₁ + a + b + w₂, Or.inr ⟨y, w₁, d₁, hm₁, x, w₂, d₂, hm₂, rfl⟩⟩

private theorem hasPairDist_mk_iff {X : Type*} {L R : RTree X} {len : ℝ} {x y : X} {τ : ℕ} :
    HasPairDist ⟨L, len, R⟩ x y τ ↔
      HasRPair L x y τ ∨ HasRPair R x y τ ∨
        ∃ d₁ d₂, ((HasDepth L x d₁ ∧ HasDepth R y d₂) ∨
          (HasDepth L y d₁ ∧ HasDepth R x d₂)) ∧ τ = d₁ + d₂ + 1 := by
  simp only [HasPairDist, HasRPair, HasDepth, UTree.pairs, List.mem_append, List.mem_flatMap,
    List.mem_map, Prod.exists]
  constructor
  · rintro (⟨w, (hl | hr) | ⟨x', w₁, d₁, hm₁, y', w₂, d₂, hm₂, heq⟩⟩ |
      ⟨w, (hl | hr) | ⟨x', w₁, d₁, hm₁, y', w₂, d₂, hm₂, heq⟩⟩)
    · exact Or.inl (Or.inl ⟨w, hl⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨w, hr⟩))
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact Or.inr (Or.inr ⟨d₁, d₂, Or.inl ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨w, hl⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨w, hr⟩))
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact Or.inr (Or.inr ⟨d₁, d₂, Or.inr ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩, rfl⟩)
  · rintro ((⟨w, hl⟩ | ⟨w, hl⟩) | (⟨w, hr⟩ | ⟨w, hr⟩) |
      ⟨d₁, d₂, (⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩ | ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩), rfl⟩)
    · exact Or.inl ⟨w, Or.inl (Or.inl hl)⟩
    · exact Or.inr ⟨w, Or.inl (Or.inl hl)⟩
    · exact Or.inl ⟨w, Or.inl (Or.inr hr)⟩
    · exact Or.inr ⟨w, Or.inl (Or.inr hr)⟩
    · exact Or.inl ⟨w₁ + len + w₂, Or.inr ⟨x, w₁, d₁, hm₁, y, w₂, d₂, hm₂, rfl⟩⟩
    · exact Or.inr ⟨w₁ + len + w₂, Or.inr ⟨y, w₁, d₁, hm₁, x, w₂, d₂, hm₂, rfl⟩⟩

private theorem hasPairDist_tri_iff {X : Type*} {A B C : RTree X} {a b len : ℝ} {x y : X} {τ : ℕ} :
    HasPairDist ⟨A, len, .node a B b C⟩ x y τ ↔
      HasRPair A x y τ ∨ HasRPair B x y τ ∨ HasRPair C x y τ ∨
        HasCross A B x y τ ∨ HasCross A C x y τ ∨ HasCross B C x y τ := by
  rw [hasPairDist_mk_iff, hasRPair_node_iff]
  constructor
  · rintro (hA | (hB | hC | hBC) | ⟨d₁, d₂, h, rfl⟩)
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr (Or.inl hC))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hBC))))
    · rcases h with ⟨hAx, hBCy⟩ | ⟨hAy, hBCx⟩
      · obtain ⟨d₂', hB | hC, rfl⟩ := hasDepth_node_iff.1 hBCy
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d₁, d₂', Or.inl ⟨hAx, hB⟩, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d₁, d₂', Or.inl ⟨hAx, hC⟩, by omega⟩))))
      · obtain ⟨d₂', hB | hC, rfl⟩ := hasDepth_node_iff.1 hBCx
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d₁, d₂', Or.inr ⟨hAy, hB⟩, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d₁, d₂', Or.inr ⟨hAy, hC⟩, by omega⟩))))
  · rintro (hA | hB | hC | ⟨d₁, d₂, hAB, rfl⟩ | ⟨d₁, d₂, hAC, rfl⟩ | hBC)
    · exact Or.inl hA
    · exact Or.inr (Or.inl (Or.inl hB))
    · exact Or.inr (Or.inl (Or.inr (Or.inl hC)))
    · refine Or.inr (Or.inr ⟨d₁, d₂ + 1, ?_, by omega⟩)
      rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, hasDepth_node_iff.2 ⟨d₂, Or.inl h2, rfl⟩⟩
      · exact Or.inr ⟨h1, hasDepth_node_iff.2 ⟨d₂, Or.inl h2, rfl⟩⟩
    · refine Or.inr (Or.inr ⟨d₁, d₂ + 1, ?_, by omega⟩)
      rcases hAC with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, hasDepth_node_iff.2 ⟨d₂, Or.inr h2, rfl⟩⟩
      · exact Or.inr ⟨h1, hasDepth_node_iff.2 ⟨d₂, Or.inr h2, rfl⟩⟩
    · exact Or.inr (Or.inl (Or.inr (Or.inr hBC)))

private theorem hasCross_comm {X : Type*} {A B : RTree X} {x y : X} {τ : ℕ} :
    HasCross A B x y τ ↔ HasCross B A x y τ := by
  constructor
  · rintro ⟨d₁, d₂, ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl⟩
    · exact ⟨d₂, d₁, Or.inr ⟨h2, h1⟩, by omega⟩
    · exact ⟨d₂, d₁, Or.inl ⟨h2, h1⟩, by omega⟩
  · rintro ⟨d₁, d₂, ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl⟩
    · exact ⟨d₂, d₁, Or.inr ⟨h2, h1⟩, by omega⟩
    · exact ⟨d₂, d₁, Or.inl ⟨h2, h1⟩, by omega⟩

private theorem hasPairDist_swap {X : Type*} (T : UTree X) (x y : X) (τ : ℕ) :
    HasPairDist ⟨T.right, T.len, T.left⟩ x y τ ↔ HasPairDist T x y τ := by
  rcases T with ⟨L, len, R⟩
  simp only [hasPairDist_mk_iff]
  constructor
  · rintro (hR | hL | ⟨d₁, d₂, ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl⟩)
    · exact Or.inr (Or.inl hR)
    · exact Or.inl hL
    · exact Or.inr (Or.inr ⟨d₂, d₁, Or.inr ⟨h2, h1⟩, by omega⟩)
    · exact Or.inr (Or.inr ⟨d₂, d₁, Or.inl ⟨h2, h1⟩, by omega⟩)
  · rintro (hL | hR | ⟨d₁, d₂, ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl⟩)
    · exact Or.inr (Or.inl hL)
    · exact Or.inl hR
    · exact Or.inr (Or.inr ⟨d₂, d₁, Or.inr ⟨h2, h1⟩, by omega⟩)
    · exact Or.inr (Or.inr ⟨d₂, d₁, Or.inl ⟨h2, h1⟩, by omega⟩)

private theorem hasPairDist_rotLeft {X : Type*} {a b len : ℝ} {l₁ l₂ r : RTree X}
    {x y : X} {τ : ℕ} :
    HasPairDist ⟨l₁, a, .node b l₂ len r⟩ x y τ ↔
      HasPairDist ⟨.node a l₁ b l₂, len, r⟩ x y τ := by
  rw [← hasPairDist_swap ⟨.node a l₁ b l₂, len, r⟩, hasPairDist_tri_iff, hasPairDist_tri_iff]
  simp only [hasCross_comm (A := r) (B := l₁), hasCross_comm (A := r) (B := l₂)]
  tauto

private theorem hasPairDist_rotRight {X : Type*} {a b len : ℝ} {l₁ l₂ r : RTree X}
    {x y : X} {τ : ℕ} :
    HasPairDist ⟨l₂, b, .node a l₁ len r⟩ x y τ ↔
      HasPairDist ⟨.node a l₁ b l₂, len, r⟩ x y τ := by
  rw [← hasPairDist_swap ⟨.node a l₁ b l₂, len, r⟩, hasPairDist_tri_iff, hasPairDist_tri_iff]
  simp only [hasCross_comm (A := r) (B := l₁), hasCross_comm (A := r) (B := l₂),
    hasCross_comm (A := l₂) (B := l₁)]
  tauto

private def countIn {X : Type*} [DecidableEq X] (l : List X) (v₁ v₂ v₃ : X) : ℕ :=
  (if v₁ ∈ l then 1 else 0) + (if v₂ ∈ l then 1 else 0) + (if v₃ ∈ l then 1 else 0)

private theorem countIn_append {X : Type*} [DecidableEq X] {l₁ l₂ : List X}
    (hdisj : List.Disjoint l₁ l₂) (v₁ v₂ v₃ : X) :
    countIn (l₁ ++ l₂) v₁ v₂ v₃ = countIn l₁ v₁ v₂ v₃ + countIn l₂ v₁ v₂ v₃ := by
  have hmem : ∀ v, (if v ∈ l₁ ++ l₂ then 1 else 0) =
      (if v ∈ l₁ then 1 else 0) + (if v ∈ l₂ then 1 else 0) := by
    intro v
    by_cases h1 : v ∈ l₁
    · have h2 : v ∉ l₂ := hdisj h1
      simp [h1, h2]
    · by_cases h2 : v ∈ l₂ <;> simp [h1, h2]
  simp only [countIn, hmem]
  omega

private theorem utree_labels_eq {X : Type*} (T : UTree X) :
    T.labels = leafLabels T.left ++ leafLabels T.right := rfl

private theorem median_split_aux {X : Type*} [DecidableEq X] {v₁ v₂ v₃ : X}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    ∀ (k : ℕ) (L R : RTree X) (len : ℝ),
      internalCount L ≤ k →
      (leafLabels L ++ leafLabels R).Nodup →
      v₁ ∈ leafLabels L ++ leafLabels R →
      v₂ ∈ leafLabels L ++ leafLabels R →
      v₃ ∈ leafLabels L ++ leafLabels R →
      2 ≤ countIn (leafLabels L) v₁ v₂ v₃ →
      ∃ A B C : RTree X,
        (leafLabels A ++ leafLabels B ++ leafLabels C).Perm (leafLabels L ++ leafLabels R) ∧
        (∀ x y τ, HasPairDist ⟨A, 0, .node 0 B 0 C⟩ x y τ ↔ HasPairDist ⟨L, len, R⟩ x y τ) ∧
        countIn (leafLabels A) v₁ v₂ v₃ = 1 ∧
        countIn (leafLabels B) v₁ v₂ v₃ = 1 ∧
        countIn (leafLabels C) v₁ v₂ v₃ = 1 := by
  intro k
  induction k with
  | zero =>
    intro L R len hk hnd _ _ _ hge
    cases L with
    | leaf z =>
      have hle : countIn (leafLabels (.leaf z)) v₁ v₂ v₃ ≤ 1 := by
        simp only [countIn, leafLabels, RTree.leaves, List.map_cons, List.map_nil,
          List.mem_singleton]
        split_ifs <;> first | omega | (exfalso; subst_vars; exact h12 rfl) |
          (exfalso; subst_vars; exact h13 rfl) | (exfalso; subst_vars; exact h23 rfl)
      omega
    | node _ _ _ _ => simp [internalCount] at hk
  | succ k ih =>
    intro L R len hk hnd hm1 hm2 hm3 hge
    cases L with
    | leaf z =>
      have hle : countIn (leafLabels (.leaf z)) v₁ v₂ v₃ ≤ 1 := by
        simp only [countIn, leafLabels, RTree.leaves, List.map_cons, List.map_nil,
          List.mem_singleton]
        split_ifs <;> first | omega | (exfalso; subst_vars; exact h12 rfl) |
          (exfalso; subst_vars; exact h13 rfl) | (exfalso; subst_vars; exact h23 rfl)
      omega
    | node a l₁ b l₂ =>
      simp only [internalCount] at hk
      rw [leafLabels_node] at hnd hm1 hm2 hm3 hge
      have hndL : (leafLabels l₁ ++ leafLabels l₂).Nodup := (List.nodup_append.1 hnd).1
      have hdisj12 : List.Disjoint (leafLabels l₁) (leafLabels l₂) :=
        fun x hx1 hx2 => (List.nodup_append.1 hndL).2.2 x hx1 x hx2 rfl
      have hdisjLR : List.Disjoint (leafLabels l₁ ++ leafLabels l₂) (leafLabels R) :=
        fun x hx1 hx2 => (List.nodup_append.1 hnd).2.2 x hx1 x hx2 rfl
      have hcntL := countIn_append hdisj12 v₁ v₂ v₃
      have hcntTot : countIn ((leafLabels l₁ ++ leafLabels l₂) ++ leafLabels R) v₁ v₂ v₃ = 3 := by
        simp only [countIn, hm1, hm2, hm3, ite_true]
      have hcntSplit := countIn_append hdisjLR v₁ v₂ v₃
      by_cases h1 : 2 ≤ countIn (leafLabels l₁) v₁ v₂ v₃
      · have hnd' : (leafLabels l₁ ++ leafLabels (.node b l₂ len R)).Nodup := by
          rw [leafLabels_node, ← List.append_assoc]; exact hnd
        have hm1' : v₁ ∈ leafLabels l₁ ++ leafLabels (.node b l₂ len R) := by
          rw [leafLabels_node, ← List.append_assoc]; exact hm1
        have hm2' : v₂ ∈ leafLabels l₁ ++ leafLabels (.node b l₂ len R) := by
          rw [leafLabels_node, ← List.append_assoc]; exact hm2
        have hm3' : v₃ ∈ leafLabels l₁ ++ leafLabels (.node b l₂ len R) := by
          rw [leafLabels_node, ← List.append_assoc]; exact hm3
        obtain ⟨A, B, C, hperm, hdist, hcA, hcB, hcC⟩ :=
          ih l₁ (.node b l₂ len R) a (by omega) hnd' hm1' hm2' hm3' h1
        refine ⟨A, B, C, ?_, ?_, hcA, hcB, hcC⟩
        · rw [leafLabels_node]
          rw [leafLabels_node, ← List.append_assoc] at hperm
          exact hperm
        · intro x y τ
          rw [hdist x y τ, hasPairDist_rotLeft]
      · by_cases h2 : 2 ≤ countIn (leafLabels l₂) v₁ v₂ v₃
        · have hpermBase : (leafLabels l₂ ++ leafLabels (.node a l₁ len R)).Perm
              ((leafLabels l₁ ++ leafLabels l₂) ++ leafLabels R) := by
            rw [leafLabels_node, ← List.append_assoc]
            exact (List.perm_append_comm.append_right _)
          have hnd' : (leafLabels l₂ ++ leafLabels (.node a l₁ len R)).Nodup :=
            hpermBase.nodup_iff.2 hnd
          obtain ⟨A, B, C, hperm, hdist, hcA, hcB, hcC⟩ :=
            ih l₂ (.node a l₁ len R) b (by omega) hnd'
              (hpermBase.mem_iff.2 hm1) (hpermBase.mem_iff.2 hm2) (hpermBase.mem_iff.2 hm3) h2
          refine ⟨A, B, C, ?_, ?_, hcA, hcB, hcC⟩
          · rw [leafLabels_node]
            exact hperm.trans hpermBase
          · intro x y τ
            rw [hdist x y τ, hasPairDist_rotRight]
        · refine ⟨R, l₁, l₂, ?_, ?_, by omega, by omega, by omega⟩
          · rw [leafLabels_node, List.append_assoc]
            exact List.perm_append_comm
          · intro x y τ
            rw [← hasPairDist_swap ⟨.node a l₁ b l₂, len, R⟩, hasPairDist_tri_iff,
              hasPairDist_tri_iff]

private theorem hasPairDist_tri_perm {X : Type*} {A B C : RTree X} {x y : X} {τ : ℕ} :
    (HasPairDist ⟨A, 0, .node 0 B 0 C⟩ x y τ ↔ HasPairDist ⟨A, 0, .node 0 C 0 B⟩ x y τ) ∧
    (HasPairDist ⟨A, 0, .node 0 B 0 C⟩ x y τ ↔ HasPairDist ⟨B, 0, .node 0 A 0 C⟩ x y τ) := by
  constructor <;>
  · rw [hasPairDist_tri_iff, hasPairDist_tri_iff]
    simp only [hasCross_comm (A := C) (B := B), hasCross_comm (A := B) (B := A)]
    tauto

private theorem exists_median_split {X : Type*} (T : UTree X)
    (hnd : T.labels.Nodup) {v₁ v₂ v₃ : X}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hm1 : v₁ ∈ T.labels) (hm2 : v₂ ∈ T.labels) (hm3 : v₃ ∈ T.labels) :
    ∃ T₁ T₂ T₃ : RTree X,
      (leafLabels T₁ ++ leafLabels T₂ ++ leafLabels T₃).Perm T.labels ∧
      (∀ x y τ, HasPairDist ⟨T₁, 0, .node 0 T₂ 0 T₃⟩ x y τ ↔ HasPairDist T x y τ) ∧
      v₁ ∈ leafLabels T₁ ∧ v₂ ∈ leafLabels T₂ ∧ v₃ ∈ leafLabels T₃ := by
  classical
  obtain ⟨A, B, C, hperm, hdist, hcA, hcB, hcC⟩ :
      ∃ A B C : RTree X,
        (leafLabels A ++ leafLabels B ++ leafLabels C).Perm T.labels ∧
        (∀ x y τ, HasPairDist ⟨A, 0, .node 0 B 0 C⟩ x y τ ↔ HasPairDist T x y τ) ∧
        countIn (leafLabels A) v₁ v₂ v₃ = 1 ∧
        countIn (leafLabels B) v₁ v₂ v₃ = 1 ∧
        countIn (leafLabels C) v₁ v₂ v₃ = 1 := by
    have hdisj : List.Disjoint (leafLabels T.left) (leafLabels T.right) :=
      fun x hx1 hx2 => (List.nodup_append.1 hnd).2.2 x hx1 x hx2 rfl
    have htot :
        countIn (leafLabels T.left) v₁ v₂ v₃ + countIn (leafLabels T.right) v₁ v₂ v₃ = 3 := by
      rw [← countIn_append hdisj]
      simp only [countIn]
      rw [utree_labels_eq] at hm1 hm2 hm3
      simp only [hm1, hm2, hm3, ite_true]
    by_cases hL : 2 ≤ countIn (leafLabels T.left) v₁ v₂ v₃
    · exact median_split_aux h12 h13 h23 (internalCount T.left) T.left T.right T.len le_rfl
        hnd hm1 hm2 hm3 hL
    · have hR : 2 ≤ countIn (leafLabels T.right) v₁ v₂ v₃ := by omega
      have hswapPerm : (leafLabels T.right ++ leafLabels T.left).Perm T.labels :=
        List.perm_append_comm
      obtain ⟨A, B, C, hp, hd, hA, hB, hC⟩ :=
        median_split_aux h12 h13 h23 (internalCount T.right) T.right T.left T.len le_rfl
          (hswapPerm.nodup_iff.2 hnd) (hswapPerm.mem_iff.2 hm1)
          (hswapPerm.mem_iff.2 hm2) (hswapPerm.mem_iff.2 hm3) hR
      refine ⟨A, B, C, hp.trans hswapPerm, fun x y τ => ?_, hA, hB, hC⟩
      rw [hd x y τ, hasPairDist_swap]
  have hndABC : (leafLabels A ++ leafLabels B ++ leafLabels C).Nodup := hperm.nodup_iff.2 hnd
  have hdisjAB : List.Disjoint (leafLabels A) (leafLabels B) :=
    fun x hx1 hx2 => (List.nodup_append.1 (List.nodup_append.1 hndABC).1).2.2 x hx1 x hx2 rfl
  have hdisjAC : List.Disjoint (leafLabels A) (leafLabels C) :=
    fun x hx1 hx2 => (List.nodup_append.1 hndABC).2.2 x (List.mem_append_left _ hx1) x hx2 rfl
  have hdisjBC : List.Disjoint (leafLabels B) (leafLabels C) :=
    fun x hx1 hx2 => (List.nodup_append.1 hndABC).2.2 x (List.mem_append_right _ hx1) x hx2 rfl
  have hexcl : ∀ (S : List X), countIn S v₁ v₂ v₃ = 1 →
      (v₁ ∈ S ∧ v₂ ∉ S ∧ v₃ ∉ S) ∨ (v₁ ∉ S ∧ v₂ ∈ S ∧ v₃ ∉ S) ∨ (v₁ ∉ S ∧ v₂ ∉ S ∧ v₃ ∈ S) := by
    intro S hS
    simp only [countIn] at hS
    by_cases a : v₁ ∈ S <;> by_cases b : v₂ ∈ S <;> by_cases c : v₃ ∈ S <;> simp_all
  rcases hexcl _ hcA with ⟨hA1, _, _⟩ | ⟨_, hA2, _⟩ | ⟨_, _, hA3⟩ <;>
    rcases hexcl _ hcB with ⟨hB1, _, _⟩ | ⟨_, hB2, _⟩ | ⟨_, _, hB3⟩ <;>
    rcases hexcl _ hcC with ⟨hC1, _, _⟩ | ⟨_, hC2, _⟩ | ⟨_, _, hC3⟩
  all_goals
    try (exfalso; exact hdisjAB hA1 hB1)
    try (exfalso; exact hdisjAB hA2 hB2)
    try (exfalso; exact hdisjAB hA3 hB3)
    try (exfalso; exact hdisjAC hA1 hC1)
    try (exfalso; exact hdisjAC hA2 hC2)
    try (exfalso; exact hdisjAC hA3 hC3)
    try (exfalso; exact hdisjBC hB1 hC1)
    try (exfalso; exact hdisjBC hB2 hC2)
    try (exfalso; exact hdisjBC hB3 hC3)
  · exact ⟨A, B, C, hperm, hdist, hA1, hB2, hC3⟩
  · refine ⟨A, C, B, ?_, fun x y τ => ?_, hA1, hC2, hB3⟩
    · refine List.Perm.trans ?_ hperm
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · rw [← hasPairDist_tri_perm.1, hdist]
  · refine ⟨B, A, C, ?_, fun x y τ => ?_, hB1, hA2, hC3⟩
    · exact (List.perm_append_comm.append_right _).trans hperm
    · rw [← hasPairDist_tri_perm.2, hdist]
  · refine ⟨C, A, B, ?_, fun x y τ => ?_, hC1, hA2, hB3⟩
    · refine List.Perm.trans ?_ hperm
      rw [List.append_assoc]
      exact List.perm_append_comm
    · rw [hasPairDist_tri_perm.2, ← hasPairDist_tri_perm.1, hdist]
  · refine ⟨B, C, A, ?_, fun x y τ => ?_, hB1, hC2, hA3⟩
    · refine List.Perm.trans ?_ hperm
      exact List.perm_append_comm.trans (by rw [List.append_assoc])
    · rw [hasPairDist_tri_perm.1, ← hasPairDist_tri_perm.2, hdist]
  · refine ⟨C, B, A, ?_, fun x y τ => ?_, hC1, hB2, hA3⟩
    · refine List.Perm.trans ?_ hperm
      have h1 : (leafLabels C ++ leafLabels B ++ leafLabels A).Perm
          (leafLabels A ++ (leafLabels C ++ leafLabels B)) := List.perm_append_comm
      have h2 : (leafLabels A ++ (leafLabels C ++ leafLabels B)).Perm
          (leafLabels A ++ (leafLabels B ++ leafLabels C)) :=
        List.Perm.append_left _ List.perm_append_comm
      exact (h1.trans h2).trans (by rw [List.append_assoc])
    · rw [hasPairDist_tri_perm.2, hasPairDist_tri_perm.1, ← hasPairDist_tri_perm.2, hdist]

/-! ### Soundness: small BME length implies 3-colorability -/

private theorem pauplinCoeff_pos (τ : ℕ) : (0 : ℝ) < pauplinCoeff τ := by
  unfold pauplinCoeff
  positivity

private theorem dissim_nonneg (p₀ : ℕ) (es : List (ℕ × ℕ)) (i j : Fin (bmeOfGraph p₀ es).1) :
    0 ≤ dissim (bmeOfGraph p₀ es) i j := by
  rw [dissim_bmeOfGraph]
  split_ifs <;> norm_num

private theorem bmeLength_term_nonneg (p₀ : ℕ) (es : List (ℕ × ℕ))
    (t : Fin (bmeOfGraph p₀ es).1 × Fin (bmeOfGraph p₀ es).1 × ℝ × ℕ) :
    0 ≤ pauplinCoeff t.2.2.2 *
      (dissim (bmeOfGraph p₀ es) t.1 t.2.1 + dissim (bmeOfGraph p₀ es) t.2.1 t.1) / 2 := by
  have h1 := (pauplinCoeff_pos t.2.2.2).le
  have h2 := dissim_nonneg p₀ es t.1 t.2.1
  have h3 := dissim_nonneg p₀ es t.2.1 t.1
  nlinarith

private theorem edge_dist_gt_of_bmeLength_le {p₀ : ℕ} {es : List (ℕ × ℕ)}
    {T : UTree (Fin (bmeOfGraph p₀ es).1)}
    (hle : T.bmeLength (dissim (bmeOfGraph p₀ es)) ≤ (1 : ℝ) / (2 ^ distBound p₀ : ℕ))
    {u v : Fin (bmeOfGraph p₀ es).1} {τ : ℕ}
    (hdist : HasPairDist T u v τ) (hedge : (u.val, v.val) ∈ augEdges p₀ es) :
    distBound p₀ < τ := by
  have hterm : pauplinCoeff τ ≤ T.bmeLength (dissim (bmeOfGraph p₀ es)) := by
    let g : Fin (bmeOfGraph p₀ es).1 × Fin (bmeOfGraph p₀ es).1 × ℝ × ℕ → ℝ := fun p =>
      pauplinCoeff p.2.2.2 *
        (dissim (bmeOfGraph p₀ es) p.1 p.2.1 + dissim (bmeOfGraph p₀ es) p.2.1 p.1) / 2
    have hnn : ∀ r ∈ T.pairs.map g, 0 ≤ r := by
      intro r hr
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hr
      exact bmeLength_term_nonneg p₀ es p
    rcases hdist with ⟨w, hm⟩ | ⟨w, hm⟩
    · have hle1 := List.single_le_sum hnn (g (u, v, w, τ)) (List.mem_map_of_mem hm)
      have hd1 : dissim (bmeOfGraph p₀ es) u v = 1 := by rw [dissim_bmeOfGraph, ite_eq_left hedge]
      have hd2 : dissim (bmeOfGraph p₀ es) v u = 1 := by
        rw [dissim_bmeOfGraph, ite_eq_left (mem_augEdges_symm.1 hedge)]
      have heq : g (u, v, w, τ) = pauplinCoeff τ := by dsimp only [g]; rw [hd1, hd2]; ring
      simpa [UTree.bmeLength, g, heq] using hle1
    · have hle1 := List.single_le_sum hnn (g (v, u, w, τ)) (List.mem_map_of_mem hm)
      have hd1 : dissim (bmeOfGraph p₀ es) v u = 1 := by
        rw [dissim_bmeOfGraph, ite_eq_left (mem_augEdges_symm.1 hedge)]
      have hd2 : dissim (bmeOfGraph p₀ es) u v = 1 := by rw [dissim_bmeOfGraph, ite_eq_left hedge]
      have heq : g (v, u, w, τ) = pauplinCoeff τ := by dsimp only [g]; rw [hd1, hd2]; ring
      simpa [UTree.bmeLength, g, heq] using hle1
  have hcomb : (2 : ℝ) / (2 : ℝ) ^ τ ≤ 1 / (2 ^ distBound p₀ : ℕ) := by
    simpa [pauplinCoeff] using hterm.trans hle
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ τ := by positivity
  have hpos2 : (0 : ℝ) < ((2 ^ distBound p₀ : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2] at hcomb
  have hpow : ((2 ^ (distBound p₀ + 1) : ℕ) : ℝ) ≤ ((2 ^ τ : ℕ) : ℝ) := by
    push_cast at hcomb ⊢
    rw [pow_succ]
    linarith
  have hnat : 2 ^ (distBound p₀ + 1) ≤ 2 ^ τ := Nat.cast_le.1 hpow
  have hle' : distBound p₀ + 1 ≤ τ := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hnat
  omega

private theorem colorable_of_feasible {p₀ : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < p₀ ∧ e.2 < p₀)
    (hf : BalancedMinimumEvolutionFeasible (bmeOfGraph p₀ es)) :
    (edgeGraph p₀ es).Colorable 3 := by
  classical
  obtain ⟨T, hperm, hle⟩ := hf
  have hle' : T.bmeLength (dissim (bmeOfGraph p₀ es)) ≤ (1 : ℝ) / (2 ^ distBound p₀ : ℕ) := by
    simpa [bmeOfGraph] using hle
  have hnd : T.labels.Nodup := hperm.nodup_iff.2 (List.nodup_finRange _)
  have hfst : (bmeOfGraph p₀ es).1 = 16 * (p₀ + 3) := rfl
  let v₁ : Fin (bmeOfGraph p₀ es).1 := ⟨p₀, by rw [hfst]; omega⟩
  let v₂ : Fin (bmeOfGraph p₀ es).1 := ⟨p₀ + 1, by rw [hfst]; omega⟩
  let v₃ : Fin (bmeOfGraph p₀ es).1 := ⟨p₀ + 2, by rw [hfst]; omega⟩
  have hm1 : v₁ ∈ T.labels := hperm.mem_iff.2 (List.mem_finRange _)
  have hm2 : v₂ ∈ T.labels := hperm.mem_iff.2 (List.mem_finRange _)
  have hm3 : v₃ ∈ T.labels := hperm.mem_iff.2 (List.mem_finRange _)
  obtain ⟨T₁, T₂, T₃, hperm', hdist, hv1, hv2, hv3⟩ :=
    exists_median_split T hnd (by simp [v₁, v₂, Fin.ext_iff]) (by simp [v₁, v₃, Fin.ext_iff])
      (by simp [v₂, v₃, Fin.ext_iff]) hm1 hm2 hm3
  obtain ⟨w₁, d₁, hd1⟩ := mem_leafLabels_iff.1 hv1
  obtain ⟨w₂, d₂, hd2⟩ := mem_leafLabels_iff.1 hv2
  obtain ⟨w₃, d₃, hd3⟩ := mem_leafLabels_iff.1 hv3
  have hi1 : d₁ ≤ internalCount T₁ := depth_le_internalCount hd1
  have hi2 : d₂ ≤ internalCount T₂ := depth_le_internalCount hd2
  have hi3 : d₃ ≤ internalCount T₃ := depth_le_internalCount hd3
  have hsum : internalCount T₁ + internalCount T₂ + internalCount T₃ + 3 = 16 * (p₀ + 3) := by
    have hl := (hperm'.trans hperm).length_eq
    simp only [List.length_append, leafLabels_length, List.length_finRange, hfst] at hl
    omega
  have h12 : distBound p₀ < d₁ + d₂ + 2 := by
    apply edge_dist_gt_of_bmeLength_le hle' (u := v₁) (v := v₂)
    · rw [← hdist, hasPairDist_tri_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d₁, d₂, Or.inl ⟨⟨w₁, hd1⟩, ⟨w₂, hd2⟩⟩, rfl⟩)))
    · exact (mem_augEdges_iff hb).2 ⟨by dsimp [v₁, v₂]; omega,
        Or.inr ⟨by dsimp [v₁]; omega, by dsimp [v₁]; omega,
          by dsimp [v₂]; omega, by dsimp [v₂]; omega⟩⟩
  have h13 : distBound p₀ < d₁ + d₃ + 2 := by
    apply edge_dist_gt_of_bmeLength_le hle' (u := v₁) (v := v₃)
    · rw [← hdist, hasPairDist_tri_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d₁, d₃, Or.inl ⟨⟨w₁, hd1⟩, ⟨w₃, hd3⟩⟩, rfl⟩))))
    · exact (mem_augEdges_iff hb).2 ⟨by dsimp [v₁, v₃]; omega,
        Or.inr ⟨by dsimp [v₁]; omega, by dsimp [v₁]; omega,
          by dsimp [v₃]; omega, by dsimp [v₃]; omega⟩⟩
  have h23 : distBound p₀ < d₂ + d₃ + 2 := by
    apply edge_dist_gt_of_bmeLength_le hle' (u := v₂) (v := v₃)
    · rw [← hdist, hasPairDist_tri_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d₂, d₃, Or.inl ⟨⟨w₂, hd2⟩, ⟨w₃, hd3⟩⟩, rfl⟩))))
    · exact (mem_augEdges_iff hb).2 ⟨by dsimp [v₂, v₃]; omega,
        Or.inr ⟨by dsimp [v₂]; omega, by dsimp [v₂]; omega,
          by dsimp [v₃]; omega, by dsimp [v₃]; omega⟩⟩
  have hI1 : internalCount T₁ + 1 ≤ distBound p₀ := by dsimp only [distBound] at *; omega
  have hI2 : internalCount T₂ + 1 ≤ distBound p₀ := by dsimp only [distBound] at *; omega
  have hI3 : internalCount T₃ + 1 ≤ distBound p₀ := by dsimp only [distBound] at *; omega
  have no_edge_in : ∀ (S : RTree (Fin (bmeOfGraph p₀ es).1)),
      (∀ x y τ, HasRPair S x y τ → HasPairDist T x y τ) →
      internalCount S + 1 ≤ distBound p₀ →
      ∀ x y : Fin (bmeOfGraph p₀ es).1, x ∈ leafLabels S → y ∈ leafLabels S →
        (x.val, y.val) ∉ augEdges p₀ es := by
    intro S hS hbound x y hx hy hedge
    have hne : x ≠ y := fun hxy => not_mem_augEdges_self p₀ es x.val (hxy ▸ hedge)
    obtain ⟨w, τ, hp⟩ := exists_rtree_pair hx hy hne
    have hτle : τ ≤ internalCount S + 1 := by
      rcases hp with hp | hp <;> exact rtree_pair_dist_le hp
    have hτgt : distBound p₀ < τ := edge_dist_gt_of_bmeLength_le hle'
      (hS x y τ (match hp with | Or.inl h => Or.inl ⟨w, h⟩ | Or.inr h => Or.inr ⟨w, h⟩)) hedge
    omega
  have no1 := no_edge_in T₁
    (fun x y τ h => (hdist x y τ).1 (by rw [hasPairDist_tri_iff]; exact Or.inl h)) hI1
  have no2 := no_edge_in T₂
    (fun x y τ h => (hdist x y τ).1 (by rw [hasPairDist_tri_iff]; exact Or.inr (Or.inl h))) hI2
  have no3 := no_edge_in T₃
    (fun x y τ h => (hdist x y τ).1 (by rw [hasPairDist_tri_iff]; exact Or.inr (Or.inr (Or.inl h))))
    hI3
  let emb : Fin p₀ → Fin (bmeOfGraph p₀ es).1 := fun u => ⟨u.val, by rw [hfst]; omega⟩
  let col : Fin p₀ → Fin 3 := fun u =>
    if emb u ∈ leafLabels T₁ then 0 else if emb u ∈ leafLabels T₂ then 1 else 2
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v hadj
  rw [edgeGraph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hne, hmem⟩ := hadj
  have hedge : ((emb u).val, (emb v).val) ∈ augEdges p₀ es :=
    (mem_augEdges_iff hb).2 ⟨fun h => hne (Fin.ext h), Or.inl ⟨u.isLt, v.isLt, hmem⟩⟩
  have hmemU : emb u ∈ leafLabels T₁ ++ leafLabels T₂ ++ leafLabels T₃ :=
    (hperm'.trans hperm).mem_iff.2 (List.mem_finRange _)
  have hmemV : emb v ∈ leafLabels T₁ ++ leafLabels T₂ ++ leafLabels T₃ :=
    (hperm'.trans hperm).mem_iff.2 (List.mem_finRange _)
  simp only [List.mem_append] at hmemU hmemV
  dsimp only [col]
  split_ifs with hu1 hv1 hv2 hu2 hv1' hv2'
  · exact absurd hedge (no1 _ _ hu1 hv1)
  · decide
  · decide
  · decide
  · exact absurd hedge (no2 _ _ hu2 hv2')
  · decide
  · decide
  · decide
  · have hu3 : emb u ∈ leafLabels T₃ := by tauto
    have hv3 : emb v ∈ leafLabels T₃ := by tauto
    exact absurd hedge (no3 _ _ hu3 hv3)

/-! ### Completeness: 3-colorability implies small BME length -/

private def combTree {X : Type*} : X → List X → RTree X
  | a, [] => .leaf a
  | a, b :: bs => .node 0 (.leaf a) 0 (combTree b bs)

private theorem leafLabels_combTree {X : Type*} (a : X) (bs : List X) :
    leafLabels (combTree a bs) = a :: bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [combTree, leafLabels_node, ih]
    rfl

private def prependDummies {X : Type*} : List X → RTree X → RTree X
  | [], sub => sub
  | d :: ds, sub => .node 0 (.leaf d) 0 (prependDummies ds sub)

private theorem leafLabels_prependDummies {X : Type*} (ds : List X) (sub : RTree X) :
    leafLabels (prependDummies ds sub) = ds ++ leafLabels sub := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [prependDummies, leafLabels_node, ih]
    rfl

private theorem depth_ge_of_not_mem_dummies {X : Type*} {ds : List X} {sub : RTree X}
    {x : X} {w : ℝ} {d : ℕ}
    (h : (x, w, d) ∈ (prependDummies ds sub).leaves) (hnd : x ∉ ds) :
    ds.length ≤ d := by
  induction ds generalizing d w with
  | nil => exact Nat.zero_le _
  | cons a ds ih =>
    simp only [List.mem_cons, not_or] at hnd
    simp only [prependDummies, RTree.leaves, List.mem_append, List.mem_map, Prod.exists] at h
    rcases h with ⟨x', w', d', hm, heq⟩ | ⟨x', w', d', hm, heq⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm heq
      obtain ⟨rfl, _, _⟩ := hm
      obtain ⟨rfl, _, _⟩ := heq
      exact absurd rfl hnd.1
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, _, rfl⟩ := heq
      have := ih hm hnd.2
      simp only [List.length_cons]; omega

private theorem rtree_pairs_mem_leafLabels {X : Type*} {t : RTree X} {x y : X} {w : ℝ} {τ : ℕ}
    (h : (x, y, w, τ) ∈ t.pairs) : x ∈ leafLabels t ∧ y ∈ leafLabels t := by
  induction t generalizing x y w τ with
  | leaf _ => simp [RTree.pairs] at h
  | node a l b r ihl ihr =>
    rw [leafLabels_node]
    simp only [RTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map, Prod.exists] at h
    rcases h with (hl | hr) | ⟨x', w₁, d₁, hm₁, y', w₂, d₂, hm₂, heq⟩
    · obtain ⟨h1, h2⟩ := ihl hl
      exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩
    · obtain ⟨h1, h2⟩ := ihr hr
      exact ⟨List.mem_append_right _ h1, List.mem_append_right _ h2⟩
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, _, _⟩ := heq
      exact ⟨List.mem_append_left _ (mem_leafLabels_iff.2 ⟨w₁, d₁, hm₁⟩),
        List.mem_append_right _ (mem_leafLabels_iff.2 ⟨w₂, d₂, hm₂⟩)⟩

private theorem rtree_pairs_nodup {X : Type*} {t : RTree X} (hnd : (leafLabels t).Nodup) :
    (t.pairs.map fun p => (p.1, p.2.1)).Nodup := by
  induction t with
  | leaf _ => simp [RTree.pairs]
  | node a l b r ihl ihr =>
    rw [leafLabels_node, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    simp only [RTree.pairs, List.map_append, List.nodup_append]
    have hcross :
        (((l.leaves.flatMap fun p => r.leaves.map fun q =>
          (p.1, q.1, p.2.1 + a + b + q.2.1, p.2.2 + q.2.2 + 2)).map
          fun p => (p.1, p.2.1))).Nodup := by
      have heq :
          ((l.leaves.flatMap fun p => r.leaves.map fun q =>
            (p.1, q.1, p.2.1 + a + b + q.2.1, p.2.2 + q.2.2 + 2)).map
            fun p => (p.1, p.2.1)) =
          (leafLabels l).flatMap fun x => (leafLabels r).map fun y => (x, y) := by
        simp [leafLabels, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
      rw [heq, List.nodup_flatMap]
      refine ⟨fun x _ => hndr.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
      exact hndl.imp fun hxy => List.disjoint_left.2 fun p hp1 hp2 => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp1
        obtain ⟨_, _, he⟩ := List.mem_map.1 hp2
        exact hxy (Prod.mk.inj he).1.symm
    refine ⟨⟨ihl hndl, ihr hndr, fun p hp1 q hp2 heq => ?_⟩, hcross, fun p hp1 q hp2 heq => ?_⟩
    · subst heq
      obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.1 hp1
      obtain ⟨t₂, ht₂, he⟩ := List.mem_map.1 hp2
      have h1 := (rtree_pairs_mem_leafLabels ht₁).1
      have h2 := (rtree_pairs_mem_leafLabels ht₂).1
      rw [(Prod.mk.inj he).1] at h2
      exact hdisj _ h1 _ h2 rfl
    · subst heq
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 hp2
      simp only [List.mem_flatMap, List.mem_map, Prod.exists] at ht₂
      obtain ⟨x₁, w₁, d₁, hm₁, y₂, w₂, d₂, hm₂, rfl⟩ := ht₂
      have hx₁ : x₁ ∈ leafLabels l := mem_leafLabels_iff.2 ⟨w₁, d₁, hm₁⟩
      have hy₂ : y₂ ∈ leafLabels r := mem_leafLabels_iff.2 ⟨w₂, d₂, hm₂⟩
      rcases List.mem_append.1 hp1 with hp1 | hp1
      · obtain ⟨t₁, ht₁, he⟩ := List.mem_map.1 hp1
        have := (rtree_pairs_mem_leafLabels ht₁).2
        rw [(Prod.mk.inj he).2] at this
        exact hdisj _ this _ hy₂ rfl
      · obtain ⟨t₁, ht₁, he⟩ := List.mem_map.1 hp1
        have := (rtree_pairs_mem_leafLabels ht₁).1
        rw [(Prod.mk.inj he).1] at this
        exact hdisj _ hx₁ _ this rfl

private theorem utree_pairs_nodup {X : Type*} {T : UTree X} (hnd : T.labels.Nodup) :
    (T.pairs.map fun p => (p.1, p.2.1)).Nodup := by
  rcases T with ⟨l, len, r⟩
  rw [utree_labels_eq, List.nodup_append] at hnd
  obtain ⟨hndl, hndr, hdisj⟩ := hnd
  simp only [UTree.pairs, List.map_append, List.nodup_append]
  have hcross :
      (((l.leaves.flatMap fun p => r.leaves.map fun q =>
        (p.1, q.1, p.2.1 + len + q.2.1, p.2.2 + q.2.2 + 1)).map
        fun p => (p.1, p.2.1))).Nodup := by
    have heq :
        ((l.leaves.flatMap fun p => r.leaves.map fun q =>
          (p.1, q.1, p.2.1 + len + q.2.1, p.2.2 + q.2.2 + 1)).map
          fun p => (p.1, p.2.1)) =
        (leafLabels l).flatMap fun x => (leafLabels r).map fun y => (x, y) := by
      simp [leafLabels, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    rw [heq, List.nodup_flatMap]
    refine ⟨fun x _ => hndr.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact hndl.imp fun hxy => List.disjoint_left.2 fun p hp1 hp2 => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp1
      obtain ⟨_, _, he⟩ := List.mem_map.1 hp2
      exact hxy (Prod.mk.inj he).1.symm
  refine ⟨⟨rtree_pairs_nodup hndl, rtree_pairs_nodup hndr, fun p hp1 q hp2 heq => ?_⟩, hcross,
    fun p hp1 q hp2 heq => ?_⟩
  · subst heq
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.1 hp1
    obtain ⟨t₂, ht₂, he⟩ := List.mem_map.1 hp2
    have h1 := (rtree_pairs_mem_leafLabels ht₁).1
    have h2 := (rtree_pairs_mem_leafLabels ht₂).1
    rw [(Prod.mk.inj he).1] at h2
    exact hdisj _ h1 _ h2 rfl
  · subst heq
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 hp2
    simp only [List.mem_flatMap, List.mem_map, Prod.exists] at ht₂
    obtain ⟨x₁, w₁, d₁, hm₁, y₂, w₂, d₂, hm₂, rfl⟩ := ht₂
    have hx₁ : x₁ ∈ leafLabels l := mem_leafLabels_iff.2 ⟨w₁, d₁, hm₁⟩
    have hy₂ : y₂ ∈ leafLabels r := mem_leafLabels_iff.2 ⟨w₂, d₂, hm₂⟩
    rcases List.mem_append.1 hp1 with hp1 | hp1
    · obtain ⟨t₁, ht₁, he⟩ := List.mem_map.1 hp1
      have := (rtree_pairs_mem_leafLabels ht₁).2
      rw [(Prod.mk.inj he).2] at this
      exact hdisj _ this _ hy₂ rfl
    · obtain ⟨t₁, ht₁, he⟩ := List.mem_map.1 hp1
      have := (rtree_pairs_mem_leafLabels ht₁).1
      rw [(Prod.mk.inj he).1] at this
      exact hdisj _ hx₁ _ this rfl

private theorem list_sum_map_le_count {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ)
    (c : ℝ) (hbound : ∀ x ∈ l, f x ≤ if p x then c else 0) :
    (l.map f).sum ≤ ((l.filter p).length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    have ha := hbound a (by simp)
    have hih := ih (fun x hx => hbound x (by simp [hx]))
    cases hp : p a
    · simp only [hp, Bool.false_eq_true, ite_false] at ha ⊢
      linarith
    · simp only [hp, ite_true, List.length_cons, Nat.cast_add, Nat.cast_one] at ha ⊢
      linarith

private theorem sq_le_two_pow_two_mul_add_one (p : ℕ) : p * p ≤ 2 ^ (2 * p + 1) := by
  have h1 : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
  have h2 : p * p ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul h1 h1
  rw [← pow_add, show p + p = 2 * p by omega] at h2
  exact h2.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem feasible_of_colorable {p₀ : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < p₀ ∧ e.2 < p₀)
    (hc : (edgeGraph p₀ es).Colorable 3) :
    BalancedMinimumEvolutionFeasible (bmeOfGraph p₀ es) := by
  obtain ⟨C⟩ := hc
  let p := augVerts p₀
  let q := 5 * p
  let n := (bmeOfGraph p₀ es).1
  have hp_eq : p = p₀ + 3 := rfl
  have hq_eq : q = 5 * (p₀ + 3) := rfl
  have hn_eq : n = 16 * (p₀ + 3) := rfl
  let extCol : Fin p → Fin 3 := fun v =>
    if h : v.val < p₀ then C ⟨v.val, h⟩
    else if v.val = p₀ then 0
    else if v.val = p₀ + 1 then 1
    else 2
  have hext_valid : ∀ u v : Fin p, (u.val, v.val) ∈ augEdges p₀ es → extCol u ≠ extCol v := by
    intro u v h
    obtain ⟨hne, ⟨hu, hv, hor⟩ | ⟨hu1, hu2, hv1, hv2⟩⟩ := (mem_augEdges_iff hb).1 h
    · dsimp only [extCol]
      rw [dite_eq_left hu, dite_eq_left hv]
      exact C.valid ((SimpleGraph.fromRel_adj ..).2
        ⟨fun heq => hne (congrArg (Fin.val (n := p₀)) heq), hor⟩)
    · dsimp only [extCol]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      split_ifs <;> first | decide | omega
  let cls : Fin 3 → List (Fin n) := fun c =>
    ((List.finRange p).filter fun v => decide (extCol v = c)).map fun v =>
      ⟨v.val, by have := v.isLt; omega⟩
  have hcls_nonempty : ∀ c : Fin 3, cls c ≠ [] := by
    intro c
    let v : Fin p := ⟨p₀ + c.val, by have := c.isLt; omega⟩
    have hv : extCol v = c := by
      fin_cases c <;> simp [extCol, v]
    have hmem : (⟨v.val, by have := v.isLt; omega⟩ : Fin n) ∈ cls c := by
      simp only [cls, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨v, hv, rfl⟩
    exact List.ne_nil_of_mem hmem
  let dum : Fin 3 → List (Fin n) := fun c =>
    (List.finRange q).map fun k =>
      ⟨p + c.val * q + k.val, by
        have hcq : c.val * q ≤ 2 * q := Nat.mul_le_mul_right q (by have := c.isLt; omega)
        have hk := k.isLt
        omega⟩
  let branch : Fin 3 → RTree (Fin n) := fun c =>
    match h : cls c with
    | [] => absurd h (hcls_nonempty c)
    | a :: as => prependDummies (dum c) (combTree a as)
  have hbranch_labels : ∀ c : Fin 3, leafLabels (branch c) = dum c ++ cls c := by
    intro c
    dsimp only [branch]
    split
    · next h => exact absurd h (hcls_nonempty c)
    · next a as h => rw [leafLabels_prependDummies, leafLabels_combTree, ← h]
  have hmem_cls : ∀ c : Fin 3, ∀ x : Fin n,
      x ∈ cls c ↔ ∃ h : x.val < p, extCol ⟨x.val, h⟩ = c := by
    intro c x
    simp only [cls, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, hx⟩
      have hxval : v.val = x.val := congrArg Fin.val hx
      refine ⟨hxval ▸ v.isLt, ?_⟩
      have hfin : (⟨x.val, hxval ▸ v.isLt⟩ : Fin p) = v := Fin.ext hxval.symm
      rw [hfin]
      exact hv
    · rintro ⟨hx, hcol⟩
      exact ⟨⟨x.val, hx⟩, hcol, Fin.ext rfl⟩
  have hmem_dum : ∀ c : Fin 3, ∀ x : Fin n,
      x ∈ dum c ↔ p + c.val * q ≤ x.val ∧ x.val < p + (c.val + 1) * q := by
    intro c x
    simp only [dum, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, hx⟩
      have hk := k.isLt
      have : x.val = p + c.val * q + k.val := (congrArg Fin.val hx).symm
      rw [Nat.add_one_mul]; omega
    · rintro ⟨h1, h2⟩
      rw [Nat.add_one_mul] at h2
      refine ⟨⟨x.val - (p + c.val * q), by omega⟩, Fin.ext (by dsimp only; omega)⟩
  have hcls_nodup : ∀ c : Fin 3, (cls c).Nodup := by
    intro c
    exact ((List.nodup_finRange p).filter _).map fun _ _ h =>
      Fin.ext (by simpa using congrArg Fin.val h)
  have hdum_nodup : ∀ c : Fin 3, (dum c).Nodup := by
    intro c
    exact (List.nodup_finRange q).map fun a b h => by
      have := congrArg Fin.val h
      dsimp only at this
      exact Fin.ext (by omega)
  have hbranch_nodup : ∀ c : Fin 3, (leafLabels (branch c)).Nodup := by
    intro c
    rw [hbranch_labels, List.nodup_append]
    refine ⟨hdum_nodup c, hcls_nodup c, fun x hx1 y hx2 heq => ?_⟩
    subst heq
    obtain ⟨h1, _⟩ := (hmem_dum c x).1 hx1
    obtain ⟨h2, _⟩ := (hmem_cls c x).1 hx2
    omega
  have hbranch_disj : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ →
      List.Disjoint (leafLabels (branch c₁)) (leafLabels (branch c₂)) := by
    intro c₁ c₂ hne x hx1 hx2
    rw [hbranch_labels, List.mem_append] at hx1 hx2
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · obtain ⟨a1, b1⟩ := (hmem_dum c₁ x).1 h1
      obtain ⟨a2, b2⟩ := (hmem_dum c₂ x).1 h2
      have hne' : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · have : (c₁.val + 1) * q ≤ c₂.val * q := Nat.mul_le_mul_right q hlt
        omega
      · have : (c₂.val + 1) * q ≤ c₁.val * q := Nat.mul_le_mul_right q hgt
        omega
    · obtain ⟨h1', _⟩ := (hmem_dum c₁ x).1 h1
      obtain ⟨h2', _⟩ := (hmem_cls c₂ x).1 h2
      omega
    · obtain ⟨h1', _⟩ := (hmem_cls c₁ x).1 h1
      obtain ⟨h2', _⟩ := (hmem_dum c₂ x).1 h2
      omega
    · obtain ⟨hx, h1'⟩ := (hmem_cls c₁ x).1 h1
      obtain ⟨_, h2'⟩ := (hmem_cls c₂ x).1 h2
      exact hne (h1'.symm.trans h2')
  let T : UTree (Fin n) := ⟨branch 0, 0, .node 0 (branch 1) 0 (branch 2)⟩
  have hT_labels : T.labels =
      leafLabels (branch 0) ++ (leafLabels (branch 1) ++ leafLabels (branch 2)) := by
    rw [utree_labels_eq, leafLabels_node]
  have hT_nodup : T.labels.Nodup := by
    rw [hT_labels, List.nodup_append, List.nodup_append]
    refine ⟨hbranch_nodup 0,
      ⟨hbranch_nodup 1, hbranch_nodup 2, fun x hx1 y hx2 heq =>
        hbranch_disj 1 2 (by decide) hx1 (heq ▸ hx2)⟩,
      fun x hx0 y hx12 heq => ?_⟩
    subst heq
    rcases List.mem_append.1 hx12 with hx1 | hx2
    · exact hbranch_disj 0 1 (by decide) hx0 hx1
    · exact hbranch_disj 0 2 (by decide) hx0 hx2
  have hT_perm : T.labels.Perm (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup hT_nodup (List.nodup_finRange n)]
    intro x
    simp only [List.mem_finRange, iff_true, hT_labels, List.mem_append, hbranch_labels]
    by_cases hx : x.val < p
    · have hm : x ∈ cls (extCol ⟨x.val, hx⟩) := (hmem_cls _ x).2 ⟨hx, rfl⟩
      generalize extCol ⟨x.val, hx⟩ = c at hm
      fin_cases c
      · exact Or.inl (Or.inr hm)
      · exact Or.inr (Or.inl (Or.inr hm))
      · exact Or.inr (Or.inr (Or.inr hm))
    · have hxlt : x.val < p + 3 * q := by
        have := x.isLt; omega
      by_cases h0 : x.val < p + q
      · exact Or.inl (Or.inl ((hmem_dum 0 x).2 ⟨by omega, by simp; omega⟩))
      · by_cases h1 : x.val < p + 2 * q
        · exact Or.inr (Or.inl (Or.inl ((hmem_dum 1 x).2 ⟨by simp; omega, by simp; omega⟩)))
        · exact Or.inr (Or.inr (Or.inl ((hmem_dum 2 x).2 ⟨by simp; omega, by simp; omega⟩)))
  refine ⟨T, hT_perm, ?_⟩
  have hdepth_cls : ∀ (c : Fin 3) (x : Fin n) (w : ℝ) (d : ℕ),
      (x, w, d) ∈ (branch c).leaves → x.val < p → q ≤ d := by
    intro c x w d hmem hx
    dsimp only [branch] at hmem
    split at hmem
    · next h => exact absurd h (hcls_nonempty c)
    · next a as _ =>
      have hnd : x ∉ dum c := by
        intro hd
        have := (hmem_dum c x).1 hd
        omega
      have hd := depth_ge_of_not_mem_dummies hmem hnd
      have hlen : (dum c).length = q := by simp [dum]
      omega
  have hpair_dist : ∀ t ∈ T.pairs, (t.1.val, t.2.1.val) ∈ augEdges p₀ es →
      2 * q + 2 ≤ t.2.2.2 := by
    intro ⟨u, v, w, τ⟩ hmem hedge
    dsimp only at hedge ⊢
    obtain ⟨hu, hv⟩ := mem_augEdges_lt hb hedge
    have hneqCol : extCol ⟨u.val, hu⟩ ≠ extCol ⟨v.val, hv⟩ :=
      hext_valid ⟨u.val, hu⟩ ⟨v.val, hv⟩ hedge
    have hnot_same : ∀ c : Fin 3, ¬ (u ∈ leafLabels (branch c) ∧ v ∈ leafLabels (branch c)) := by
      intro c ⟨hu', hv'⟩
      rw [hbranch_labels, List.mem_append] at hu' hv'
      have hu'' : u ∈ cls c := hu'.resolve_left (fun hd => by have := (hmem_dum c u).1 hd; omega)
      have hv'' : v ∈ cls c := hv'.resolve_left (fun hd => by have := (hmem_dum c v).1 hd; omega)
      obtain ⟨_, hc1⟩ := (hmem_cls c u).1 hu''
      obtain ⟨_, hc2⟩ := (hmem_cls c v).1 hv''
      exact hneqCol (hc1.trans hc2.symm)
    have hdist : HasPairDist T u v τ := Or.inl ⟨w, hmem⟩
    rw [hasPairDist_tri_iff] at hdist
    rcases hdist with h0 | h1 | h2 | ⟨d₁, d₂, h01, rfl⟩ | ⟨d₁, d₂, h02, rfl⟩ |
        ⟨d₁, d₂, h12, rfl⟩
    · rcases h0 with ⟨w', hp⟩ | ⟨w', hp⟩
      · exact absurd (rtree_pairs_mem_leafLabels hp) (hnot_same 0)
      · exact absurd (rtree_pairs_mem_leafLabels hp).symm (hnot_same 0)
    · rcases h1 with ⟨w', hp⟩ | ⟨w', hp⟩
      · exact absurd (rtree_pairs_mem_leafLabels hp) (hnot_same 1)
      · exact absurd (rtree_pairs_mem_leafLabels hp).symm (hnot_same 1)
    · rcases h2 with ⟨w', hp⟩ | ⟨w', hp⟩
      · exact absurd (rtree_pairs_mem_leafLabels hp) (hnot_same 2)
      · exact absurd (rtree_pairs_mem_leafLabels hp).symm (hnot_same 2)
    · rcases h01 with ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩ | ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩
      · have := hdepth_cls 0 u w₁ d₁ hm₁ hu; have := hdepth_cls 1 v w₂ d₂ hm₂ hv; omega
      · have := hdepth_cls 0 v w₁ d₁ hm₁ hv; have := hdepth_cls 1 u w₂ d₂ hm₂ hu; omega
    · rcases h02 with ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩ | ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩
      · have := hdepth_cls 0 u w₁ d₁ hm₁ hu; have := hdepth_cls 2 v w₂ d₂ hm₂ hv; omega
      · have := hdepth_cls 0 v w₁ d₁ hm₁ hv; have := hdepth_cls 2 u w₂ d₂ hm₂ hu; omega
    · rcases h12 with ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩ | ⟨⟨w₁, hm₁⟩, ⟨w₂, hm₂⟩⟩
      · have := hdepth_cls 1 u w₁ d₁ hm₁ hu; have := hdepth_cls 2 v w₂ d₂ hm₂ hv; omega
      · have := hdepth_cls 1 v w₁ d₁ hm₁ hv; have := hdepth_cls 2 u w₂ d₂ hm₂ hu; omega
  let isSmall : (Fin n × Fin n × ℝ × ℕ) → Bool := fun t => decide (t.1.val < p ∧ t.2.1.val < p)
  have hterm_le : ∀ t ∈ T.pairs,
      pauplinCoeff t.2.2.2 *
        (dissim (bmeOfGraph p₀ es) t.1 t.2.1 + dissim (bmeOfGraph p₀ es) t.2.1 t.1) / 2 ≤
        if isSmall t then (1 : ℝ) / (2 ^ (2 * q + 1) : ℕ) else 0 := by
    intro t ht
    by_cases hedge : (t.1.val, t.2.1.val) ∈ augEdges p₀ es
    · obtain ⟨hu, hv⟩ := mem_augEdges_lt hb hedge
      have hsm : isSmall t = true := by
        simp only [isSmall, decide_eq_true_eq]
        exact ⟨hu, hv⟩
      rw [hsm]
      simp only [ite_true]
      have hd1 : dissim (bmeOfGraph p₀ es) t.1 t.2.1 = 1 := by
        rw [dissim_bmeOfGraph, ite_eq_left hedge]
      have hd2 : dissim (bmeOfGraph p₀ es) t.2.1 t.1 = 1 := by
        rw [dissim_bmeOfGraph, ite_eq_left (mem_augEdges_symm.1 hedge)]
      rw [hd1, hd2]
      have hτ := hpair_dist t ht hedge
      have hpow : (2 : ℝ) ^ (2 * q + 2) ≤ (2 : ℝ) ^ t.2.2.2 :=
        pow_le_pow_right₀ (by norm_num) hτ
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (2 * q + 2) := by positivity
      have hdiv : (2 : ℝ) / (2 : ℝ) ^ t.2.2.2 ≤ (2 : ℝ) / (2 : ℝ) ^ (2 * q + 2) :=
        div_le_div_of_nonneg_left (by norm_num) hpos1 hpow
      have hsimp : (2 : ℝ) / (2 : ℝ) ^ (2 * q + 2) = 1 / ((2 ^ (2 * q + 1) : ℕ) : ℝ) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        push_cast
        rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, pow_succ]
        ring
      calc pauplinCoeff t.2.2.2 * (1 + 1) / 2
          = (2 : ℝ) / (2 : ℝ) ^ t.2.2.2 := by unfold pauplinCoeff; ring
        _ ≤ (2 : ℝ) / (2 : ℝ) ^ (2 * q + 2) := hdiv
        _ = 1 / ((2 ^ (2 * q + 1) : ℕ) : ℝ) := hsimp
    · have hd1 : dissim (bmeOfGraph p₀ es) t.1 t.2.1 = 0 := by
        rw [dissim_bmeOfGraph, ite_eq_right hedge]
      have hd2 : dissim (bmeOfGraph p₀ es) t.2.1 t.1 = 0 := by
        rw [dissim_bmeOfGraph, ite_eq_right (fun h => hedge (mem_augEdges_symm.1 h))]
      rw [hd1, hd2]
      simp only [add_zero, mul_zero, zero_div]
      split_ifs <;> positivity
  have hsum_le := list_sum_map_le_count T.pairs isSmall
    (fun t => pauplinCoeff t.2.2.2 *
      (dissim (bmeOfGraph p₀ es) t.1 t.2.1 + dissim (bmeOfGraph p₀ es) t.2.1 t.1) / 2)
    ((1 : ℝ) / (2 ^ (2 * q + 1) : ℕ)) hterm_le
  have hcount_le : (T.pairs.filter isSmall).length ≤ p * p := by
    have hnd_pairs : ((T.pairs.filter isSmall).map fun t => (t.1, t.2.1)).Nodup :=
      (utree_pairs_nodup hT_nodup).sublist ((List.filter_sublist).map _)
    let f : Fin (T.pairs.filter isSmall).length → Fin p × Fin p := fun i =>
      let t := (T.pairs.filter isSmall)[i]
      have ht : isSmall t = true := (List.mem_filter.1 (List.getElem_mem i.isLt)).2
      (⟨t.1.val, (of_decide_eq_true ht).1⟩, ⟨t.2.1.val, (of_decide_eq_true ht).2⟩)
    have hfinj : Function.Injective f := by
      intro i j hij
      have hpair : ((T.pairs.filter isSmall).map fun t => (t.1, t.2.1))[i.val]'(by simp) =
          ((T.pairs.filter isSmall).map fun t => (t.1, t.2.1))[j.val]'(by simp) := by
        simp only [List.getElem_map]
        have h1 := congrArg (fun x => x.1.val) hij
        have h2 := congrArg (fun x => x.2.val) hij
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_pairs).1 hpair)
    have hcard := Fintype.card_le_of_injective f hfinj
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard
  have hfinal : ((T.pairs.filter isSmall).length : ℝ) * ((1 : ℝ) / (2 ^ (2 * q + 1) : ℕ)) ≤
      ((1 : ℕ) : ℝ) / ((2 ^ distBound p₀ : ℕ) : ℝ) := by
    have h1 : ((T.pairs.filter isSmall).length : ℝ) ≤ (p * p : ℕ) := Nat.cast_le.2 hcount_le
    have h2 : (p * p : ℕ) ≤ 2 ^ (2 * p + 1) := sq_le_two_pow_two_mul_add_one p
    have h3 : ((T.pairs.filter isSmall).length : ℝ) ≤ ((2 ^ (2 * p + 1) : ℕ) : ℝ) :=
      h1.trans (Nat.cast_le.2 h2)
    have hexp : 2 * q + 1 = distBound p₀ + (2 * p + 1) := by
      dsimp only [q, distBound, p, augVerts]; omega
    calc ((T.pairs.filter isSmall).length : ℝ) * (1 / ((2 ^ (2 * q + 1) : ℕ) : ℝ))
        ≤ ((2 ^ (2 * p + 1) : ℕ) : ℝ) * (1 / ((2 ^ (2 * q + 1) : ℕ) : ℝ)) := by
          gcongr
      _ = ((1 : ℕ) : ℝ) / ((2 ^ distBound p₀ : ℕ) : ℝ) := by
          rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), hexp, pow_add]
          push_cast
          ring
  exact hsum_le.trans (by simpa [bmeOfGraph] using hfinal)

/-! ### Correctness of `reduceBME` -/

/-- **Correctness of the 3-COLOR to BALANCED MINIMUM EVOLUTION reduction.** For every bit string
$x$, `col3Dec x` equals `balancedMinimumEvolutionDec (reduceBME x)`. -/
theorem col3Dec_eq_balancedMinimumEvolutionDec_reduceBME (x : List Bool) :
    col3Dec x = balancedMinimumEvolutionDec (reduceBME x) := by
  unfold reduceBME
  cases hx : decodeE x with
  | none =>
    rw [balancedMinimumEvolutionDec_noBME, Bool.eq_false_iff]
    intro h
    simp only [col3Dec, decide_eq_true_eq] at h
    obtain ⟨n, es, rfl, _, _⟩ := h
    simp [decodeE_encodeE] at hx
  | some p =>
    obtain ⟨p₀, es⟩ := p
    have henc : encodeE p₀ es = x := encodeE_of_decodeE hx
    subst henc
    by_cases hb : ∀ e ∈ es, e.1 < p₀ ∧ e.2 < p₀
    · have hall : es.all (fun e => decide (e.1 < p₀ ∧ e.2 < p₀)) = true := by
        simp only [List.all_eq_true, decide_eq_true_eq]
        exact hb
      dsimp only
      simp only [hall, ite_true]
      rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
      simp only [balancedMinimumEvolutionDec, bitDecode_bitEncode, decide_eq_true_eq]
      exact ⟨fun h => ⟨wellFormed_bmeOfGraph p₀ es, feasible_of_colorable hb h.2⟩,
        fun h => ⟨hb, colorable_of_feasible hb h.2⟩⟩
    · have hall : es.all (fun e => decide (e.1 < p₀ ∧ e.2 < p₀)) = false := by
        rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
        simpa only [decide_eq_true_eq] using hb
      dsimp only
      simp only [hall, Bool.false_eq_true, ite_false]
      rw [balancedMinimumEvolutionDec_noBME, Bool.eq_false_iff]
      intro h
      exact hb (col3Dec_encodeE_eq_true.1 h).1

/-! ### Canonical bitstring expansion for the polynomial-time machine -/

/-- **Double-framed encoding of the zero dissimilarity entry.** The bit list obtained by taking
the self-delimiting frame of the canonical bitstring encoding of `(0, 1)` and applying the
doubling escape $b \mapsto (\mathrm{true}, b)$ twice. -/
def zeroCellBits : List Bool :=
  ((delimit (bitEncode ((0, 1) : ℕ × ℕ))).flatMap fun b => [true, b]).flatMap fun b => [true, b]

/-- **Double-framed encoding of the unit dissimilarity entry.** The bit list obtained by taking
the self-delimiting frame of the canonical bitstring encoding of `(1, 1)` and applying the
doubling escape $b \mapsto (\mathrm{true}, b)$ twice. -/
def oneCellBits : List Bool :=
  ((delimit (bitEncode ((1, 1) : ℕ × ℕ))).flatMap fun b => [true, b]).flatMap fun b => [true, b]

/-- **Canonical bitstring encoding of `noBME`.** The encoding of `(0, [], (0, 1))` is the four-bit
list `[false, false, false, true]`. -/
theorem bitEncode_noBME : bitEncode noBME = [false, false, false, true] := rfl

/-- **Canonical bitstring encoding of `bmeOfGraph p₀ es`.** Unfolds the nested self-delimiting
list encoding into a flat sequence of constant cell blocks `zeroCellBits` and `oneCellBits`,
row terminators `[true, false]`, matrix and numerator markers `[false, true, true, false]`, and
the binary power of two `2 ^ distBound p₀`. -/
theorem bitEncode_bmeOfGraph (p₀ : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (bmeOfGraph p₀ es) =
      delimit (Computability.encodeNat (numSpecies p₀)) ++
        ((List.range (numSpecies p₀)).flatMap fun i =>
          ((List.range (numSpecies p₀)).flatMap fun j =>
            if (i, j) ∈ augEdges p₀ es then oneCellBits else zeroCellBits) ++ [true, false]) ++
        ([false, true, true, false] ++ List.replicate (distBound p₀) false ++ [true]) := by
  have h1 : bitEncode (bmeOfGraph p₀ es) =
      delimit (Computability.encodeNat (numSpecies p₀)) ++
        (delimit (bitEncode (bmeMatrix p₀ es)) ++ bitEncode ((1, 2 ^ distBound p₀) : ℕ × ℕ)) := rfl
  have hL : bitEncode ((1, 2 ^ distBound p₀) : ℕ × ℕ) =
      [true, true, false] ++ List.replicate (distBound p₀) false ++ [true] := by
    have hpair : bitEncode ((1, 2 ^ distBound p₀) : ℕ × ℕ) =
        delimit (bitEncode (1 : ℕ)) ++ bitEncode (2 ^ distBound p₀) := rfl
    have h1' : delimit (bitEncode (1 : ℕ)) = [true, true, false] := rfl
    rw [hpair, h1', BinaryNatEncoding.bitEncode_nat, Emit3.encodeNat_two_pow, List.append_assoc]
  have hM : delimit (bitEncode (bmeMatrix p₀ es)) =
      ((List.range (numSpecies p₀)).flatMap fun i =>
        ((List.range (numSpecies p₀)).flatMap fun j =>
          if (i, j) ∈ augEdges p₀ es then oneCellBits else zeroCellBits) ++ [true, false]) ++
        [false] := by
    have hlist : ∀ {α : Type} [BitstringEncoding α] (l : List α),
        bitEncode l = l.flatMap fun a => delimit (bitEncode a) := fun l => by
      change ((l.map bitEncode).map delimit).flatten = _
      rw [List.map_map, ← List.flatMap_def]
      rfl
    rw [Cslib.Complexity.DenseSAT.Converter.delimit_eq, hlist, List.flatMap_assoc]
    congr 1
    simp only [bmeMatrix, List.flatMap_map]
    congr 1
    funext i
    rw [Cslib.Complexity.DenseSAT.Converter.delimit_eq, List.flatMap_append, hlist,
      List.flatMap_assoc, List.flatMap_assoc]
    simp only [List.flatMap_map]
    congr 1
    · congr 1
      funext j
      unfold bmeCell
      split_ifs <;> rfl
  rw [h1, hM, hL]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution
