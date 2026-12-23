/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# POLARITY OF CLAW-FREE GRAPHS is NP-complete

Source:
R. Churchley and J. Huang, "On the polarity and monopolarity of graphs", Journal of Graph Theory
76 (2014), 138-148, doi:10.1002/jgt.21755 (recognizing polarity is NP-complete for claw-free
graphs).
-/
module

public import CSLibExt.Complexity.NPComplete.PolarityClawFree
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# POLARITY OF CLAW-FREE GRAPHS is NP-complete

INSTANCE: a claw-free graph `G = (V, E)` (no induced subgraph isomorphic to the claw `K₁,₃`; ISGCI
class `gc_62`).
QUESTION: is `G` polar, i.e. can `V` be partitioned into `A` and `B` such that `G[A]` is a complete
multipartite graph (its complement is a disjoint union of cliques) and `G[B]` is a disjoint union of
cliques?

Churchley and Huang prove that recognizing polarity is NP-complete for claw-free graphs (while
monopolarity is polynomial there). Membership in NP: the partition is a polynomial certificate.

The instance type, the graph and the question are reused from `PolarityDefs`
(`PolarityTwoKTwoCFiveFree.PolarityTwoKTwoCFiveFreeInstance`, `PolarityTwoKTwoCFiveFree.Graph`,
`PolarityTwoKTwoCFiveFree.PolarityTwoKTwoCFiveFreeFeasible`, which says only that the graph is
polar in the sense of `PolarityTriangleFree.IsPolar`); this module replaces the `(2K₂, C₅)`-freeness
by claw-freeness, MathlibExt's `SimpleGraph.IsClawFree` (no vertex with three pairwise non-adjacent
distinct neighbors, equivalent to the claw not being an induced subgraph,
`SimpleGraph.isClawFree_iff_not_isIndContained`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

`CSLibExt.Complexity.NPComplete.PolarityClawFree` proves membership in NP
(`polarityClawFree_mem_NP`). This module proves a polynomial-time many-one reduction from SAT.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PolarityClawFree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Logic.LegacyPL (CNF CNFClause)
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec MonotoneThreeSatFeasible)
open PolarityTwoKTwoCFiveFree
  (PolarityTwoKTwoCFiveFreeInstance Graph PolarityTwoKTwoCFiveFreeFeasible)

/-! ### Graphs on the positions of a list -/

section Positions

variable {α : Type} {r : α → α → Bool} {V : List α}

-- The pairs of positions `i < j` of `V` whose entries do not clash, where `r` says which entries
-- clash.
private def links (r : α → α → Bool) (V : List α) : List (ℕ × ℕ) :=
  ((V.zipIdx ×ˢ V.zipIdx).filter fun q => decide (q.1.2 < q.2.2) && !r q.1.1 q.2.1).map
    fun q => (q.1.2, q.2.2)

private theorem mem_links {i j : ℕ} : (i, j) ∈ links r V ↔
    i < j ∧ ∃ a b, V[i]? = some a ∧ V[j]? = some b ∧ r a b = false := by
  simp only [links, List.mem_map, List.mem_filter, Prod.exists, List.mem_product,
    List.mem_zipIdx_iff_getElem?, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨a, _, b, _, ⟨⟨ha, hb⟩, hlt, hab⟩, rfl, rfl⟩
    exact ⟨hlt, a, b, ha, hb, hab⟩
  · rintro ⟨hlt, a, b, ha, hb, hab⟩
    exact ⟨a, i, b, j, ⟨⟨ha, hb⟩, hlt, hab⟩, rfl, rfl⟩

private theorem nodup_positions (l : List α) : (l.zipIdx.map Prod.snd).Nodup :=
  List.zipIdx_map_snd 0 l ▸ List.nodup_range'

private theorem nodup_links : (links r V).Nodup := by
  have hz := nodup_positions V
  refine List.Nodup.map_on ?_ (((hz.of_map _).product (hz.of_map _)).filter _)
  rintro ⟨a, b⟩ hx ⟨c, d⟩ hy h
  obtain ⟨ha, hb⟩ := List.mem_product.mp (List.mem_filter.mp hx).1
  obtain ⟨hc, hd⟩ := List.mem_product.mp (List.mem_filter.mp hy).1
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext (List.inj_on_of_nodup_map hz ha hc h₁) (List.inj_on_of_nodup_map hz hb hd h₂)

variable (hr : ∀ a b, r a b = r b a)
include hr

private theorem adj_iff (u v : Fin V.length) :
    (Graph (V.length, links r V)).Adj u v ↔ u ≠ v ∧ r (V.get u) (V.get v) = false := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun huv => ?_
  simp only [mem_links, List.get_eq_getElem, List.getElem?_eq_getElem u.2,
    List.getElem?_eq_getElem v.2, Option.some.injEq, exists_and_left, exists_eq_left']
  rw [hr V[v.1] V[u.1]]
  constructor
  · rintro (h | h) <;> exact h.2
  · intro h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hlt
    exacts [.inl ⟨hlt, h⟩, .inr ⟨hlt, h⟩]

variable (h3 : ∀ a b c, r a b = true → r a c = true → r b c = false)
include h3

private theorem wellFormed_links : WellFormed (V.length, links r V) := by
  refine ⟨⟨nodup_links, ?_⟩, ?_⟩
  · rintro ⟨i, j⟩ he
    obtain ⟨hlt, a, b, ha, hb, -⟩ := mem_links.mp he
    exact ⟨(List.getElem?_eq_some_iff.mp ha).1, (List.getElem?_eq_some_iff.mp hb).1, hlt.ne,
      fun h => absurd (mem_links.mp h).1 hlt.asymm⟩
  · rintro ⟨c, u, v, w, -, -, -, huv, huw, hvw, -, -, -, h₁, h₂, h₃⟩
    rw [adj_iff hr, not_and, Bool.not_eq_false] at h₁ h₂ h₃
    exact Bool.ne_true_of_eq_false (h3 _ _ _ (h₁ huv) (h₂ huw)) (h₃ hvw)

-- Polarity in terms of the entries, where `P` describes the part that induces cliques: no two
-- entries in this part clash, and every entry outside it clashes with at most one entry outside
-- it. The hypothesis `hpad` gives, for every two clashing entries, three entries that clash along
-- a path and with neither of the two.
private theorem polar_iff (hV : V.Nodup)
    (hpad : ∀ a ∈ V, ∀ b ∈ V, r a b = true → ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, y ≠ z ∧
      r x y = true ∧ r x z = true ∧ ∀ w, w = x ∨ w = y ∨ w = z → r a w = false ∧ r w b = false) :
    PolarityTwoKTwoCFiveFreeFeasible (V.length, links r V) ↔
      ∃ P : α → Prop, (∀ a ∈ V, ∀ b ∈ V, P a → P b → r a b = false) ∧
        ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ¬ P a → ¬ P b → ¬ P c →
          r a b = true → r a c = true → b = c := by
  constructor
  · rintro ⟨A, ⟨hA⟩, hB⟩
    let P (a : α) : Prop := ∃ u ∉ A, V.get u = a
    have out {a : α} (ha : a ∈ V) (h : ¬ P a) : ∃ u ∈ A, V.get u = a := by
      obtain ⟨u, rfl⟩ := List.get_of_mem ha
      exact ⟨u, by_contra fun hu => h ⟨u, hu, rfl⟩, rfl⟩
    have two : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ¬ P a → ¬ P b → ¬ P c →
        r a b = true → r a c = true → b = c := by
      intro a ha b hb c hc na nb nc hab hac
      obtain ⟨u, hu, rfl⟩ := out ha na
      obtain ⟨v, hv, rfl⟩ := out hb nb
      obtain ⟨w, hw, rfl⟩ := out hc nc
      by_contra hne
      exact hA ⟨v, hv⟩ ⟨u, hu⟩ ⟨w, hw⟩
        (fun h => Bool.ne_true_of_eq_false ((adj_iff hr v u).mp h).2 ((hr _ _).trans hab))
        (fun h => Bool.ne_true_of_eq_false ((adj_iff hr u w).mp h).2 hac)
        ((adj_iff hr v w).mpr ⟨fun h => hne (congrArg V.get h), h3 _ _ _ hab hac⟩)
    refine ⟨P, ?_, two⟩
    rintro _ ha _ hb ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    by_contra h
    rw [Bool.not_eq_false] at h
    -- One of three entries away from the clash is in the clique part and joins its two ends.
    obtain ⟨x, hx, y, hy, z, hz, hne, hxy, hxz, hfree⟩ := hpad _ ha _ hb h
    obtain ⟨w, hw, t, ht, rfl⟩ : ∃ w, (w = x ∨ w = y ∨ w = z) ∧ P w := by
      by_contra hc
      exact hne (two x hx y hy z hz (fun h => hc ⟨x, .inl rfl, h⟩)
        (fun h => hc ⟨y, .inr (.inl rfl), h⟩) (fun h => hc ⟨z, .inr (.inr rfl), h⟩) hxy hxz)
    obtain ⟨h₁, h₂⟩ := hfree _ hw
    have a₁ : ((Graph (V.length, links r V)).induce Aᶜ).Adj ⟨u, hu⟩ ⟨t, ht⟩ :=
      (adj_iff hr u t).mpr ⟨by rintro rfl; exact Bool.ne_true_of_eq_false h₂ h, h₁⟩
    have a₂ : ((Graph (V.length, links r V)).induce Aᶜ).Adj ⟨t, ht⟩ ⟨v, hv⟩ :=
      (adj_iff hr t v).mpr ⟨by rintro rfl; exact Bool.ne_true_of_eq_false h₁ h, h₂⟩
    refine Bool.ne_true_of_eq_false ((adj_iff hr u v).mp (hB ⟨u, hu⟩ ⟨v, hv⟩ (fun e => ?_)
      (a₁.reachable.trans a₂.reachable))).2 h
    obtain rfl : u = v := congrArg Subtype.val e
    exact Bool.ne_true_of_eq_false (h3 _ _ _ h h) h
  · rintro ⟨P, h₁, h₂⟩
    refine ⟨{u | ¬ P (V.get u)}, ⟨?_⟩, ?_⟩
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv hvw huw
      by_cases e₁ : u = v
      · subst e₁
        exact hvw huw
      by_cases e₂ : v = w
      · subst e₂
        exact huv huw
      have huv := mt (adj_iff hr u v).mpr huv
      have hvw := mt (adj_iff hr v w).mpr hvw
      rw [not_and, Bool.not_eq_false] at huv hvw
      exact ((adj_iff hr u w).mp huw).1 (hV.injective_get (h₂ _ (V.get_mem v) _ (V.get_mem u) _
        (V.get_mem w) hv hu hw ((hr _ _).trans (huv e₁)) (hvw e₂)))
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv -
      exact (adj_iff hr u v).mpr ⟨fun e => huv (Subtype.ext e),
        h₁ _ (V.get_mem u) _ (V.get_mem v) (not_not.mp hu) (not_not.mp hv)⟩

end Positions

/-! ### The vertices of a formula -/

-- A vertex is given by a kind, the number of a clause, a position in this clause, and a literal.
-- Every occurrence of a literal has a vertex of kind `0`, which can select it, and two vertices of
-- kind `1`, one for each truth value of its variable. The six vertices of kind `2` do not depend
-- on the formula.
private abbrev Label := (ℕ × ℕ × ℕ) × (ℕ × Bool)

-- Two vertices clash when they are not joined. The three selecting vertices of a clause clash along
-- a path, and so do the three vertices of kind `2` with the same number. The two truth values of a
-- variable clash for any two of its occurrences, and a selecting vertex clashes with the truth
-- value that makes its literal false.
private def clash : Label → Label → Bool
  | ((k, j, p), x, b), ((k', j', p'), x', b') =>
    decide (k = k') && !decide (k = 1) && decide (j = j') &&
        (decide (p + 1 = p') || decide (p' + 1 = p)) ||
      (b ^^ b') && (decide (k = 1) && decide (k' = 1) && decide (x = x') ||
        (decide (k = 0) && decide (k' = 1) || decide (k = 1) && decide (k' = 0)) &&
          (decide (j = j') && decide (p = p')))

-- The vertices of a formula, numbered by their positions in this list.
private def vertices (φ : CNF) : List Label :=
  (φ.zipIdx.flatMap fun cj => cj.1.zipIdx.flatMap fun lp =>
    [((0, cj.2, lp.2), lp.1), ((1, cj.2, lp.2), lp.1.1, true),
      ((1, cj.2, lp.2), lp.1.1, false)]) ++
    [((2, 0, 0), 0, true), ((2, 0, 1), 0, true), ((2, 0, 2), 0, true),
      ((2, 1, 0), 0, true), ((2, 1, 1), 0, true), ((2, 1, 2), 0, true)]

-- The literal at position `p` of the clause `j`.
private def lit (φ : CNF) (j p : ℕ) : Option (ℕ × Bool) := φ[j]?.bind fun c => c[p]?

private theorem clash_iff {k j p x k' j' p' x' : ℕ} {b b' : Bool} :
    clash ((k, j, p), x, b) ((k', j', p'), x', b') = true ↔
      k = k' ∧ k ≠ 1 ∧ j = j' ∧ (p + 1 = p' ∨ p' + 1 = p) ∨
        b ≠ b' ∧ (k = 1 ∧ k' = 1 ∧ x = x' ∨
          (k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0) ∧ j = j' ∧ p = p') := by
  simp [clash, and_assoc]

private theorem clash_comm (u v : Label) : clash u v = clash v u := by
  rcases u with ⟨⟨k, j, p⟩, x, b⟩
  rcases v with ⟨⟨k', j', p'⟩, x', b'⟩
  rw [Bool.eq_iff_iff, clash_iff, clash_iff]
  grind

-- No three vertices clash pairwise.
private theorem clash_triple (u v w : Label) (h₁ : clash u v = true) (h₂ : clash u w = true) :
    clash v w = false := by
  rcases u with ⟨⟨k, j, p⟩, x, b⟩
  rcases v with ⟨⟨k', j', p'⟩, x', b'⟩
  rcases w with ⟨⟨k'', j'', p''⟩, x'', b''⟩
  rw [clash_iff] at h₁ h₂
  rw [Bool.eq_false_iff, ne_eq, clash_iff]
  grind [cases Bool]

private theorem mem_vertices {φ : CNF} {v : Label} : v ∈ vertices φ ↔
    (∃ j p l, lit φ j p = some l ∧ (v = ((0, j, p), l) ∨ ∃ b, v = ((1, j, p), l.1, b))) ∨
      ∃ e < 2, ∃ p < 3, v = ((2, e, p), 0, true) := by
  rw [vertices, List.mem_append]
  refine or_congr ?_ ?_
  · simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_cons, List.not_mem_nil,
      or_false, lit, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨c, j⟩, hc, ⟨l, p⟩, hl, h⟩
      refine ⟨j, p, l, ⟨c, hc, hl⟩, ?_⟩
      rcases h with rfl | rfl | rfl
      exacts [.inl rfl, .inr ⟨true, rfl⟩, .inr ⟨false, rfl⟩]
    · rintro ⟨j, p, l, ⟨c, hc, hl⟩, h⟩
      refine ⟨(c, j), hc, (l, p), hl, ?_⟩
      rcases h with rfl | ⟨_ | _, rfl⟩
      exacts [.inl rfl, .inr (.inr rfl), .inr (.inl rfl)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, by decide, _, by decide, rfl⟩
    · rintro ⟨e, he, p, hp, rfl⟩
      interval_cases e <;> interval_cases p <;> simp

-- A list made of one part for each position of `l` has no repeated entry if no part has one and
-- every entry determines its position.
private theorem nodup_byPosition {α β : Type} (key : β → ℕ) {f : α × ℕ → List β}
    (hf : ∀ a, (f a).Nodup) (hk : ∀ a, ∀ b ∈ f a, key b = a.2) (l : List α) :
    (l.zipIdx.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨fun a _ => hf a, (List.pairwise_map.mp (nodup_positions l)).imp
    fun hab x hx hy => hab ((hk _ x hx).symm.trans (hk _ x hy))⟩

private theorem nodup_vertices (φ : CNF) : (vertices φ).Nodup := by
  rw [vertices, List.nodup_append]
  refine ⟨nodup_byPosition (fun v => v.1.2.1) (fun cj => nodup_byPosition (fun v => v.1.2.2)
    (by simp) (by simp) _) ?_ _, by decide, ?_⟩
  · intro cj v hv
    obtain ⟨lp, -, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> rfl
  · rintro v hv w hw rfl
    obtain ⟨cj, -, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨lp, -, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
    rcases hv with rfl | rfl | rfl <;> simp at hw

section Formula

variable {φ : CNF} (hφ : ∀ c ∈ φ, c.length = 3)
include hφ

private theorem exists_lit {j p : ℕ} (hj : j < φ.length) (hp : p < 3) :
    ∃ l ∈ φ[j], lit φ j p = some l := by
  have h : p < φ[j].length := by rwa [hφ _ (List.getElem_mem hj)]
  exact ⟨φ[j][p], List.getElem_mem h, by simp [lit, hj, h]⟩

-- The condition of `polar_iff` for the vertices of a formula.
private theorem partition_iff_satisfiable :
    (∃ P : Label → Prop, (∀ a ∈ vertices φ, ∀ b ∈ vertices φ, P a → P b → clash a b = false) ∧
      ∀ a ∈ vertices φ, ∀ b ∈ vertices φ, ∀ c ∈ vertices φ, ¬ P a → ¬ P b → ¬ P c →
        clash a b = true → clash a c = true → b = c) ↔
      ∃ σ : ℕ → Bool, φ.Satisfies σ := by
  classical
  have sel {j p : ℕ} {l : ℕ × Bool} (h : lit φ j p = some l) : ((0, j, p), l) ∈ vertices φ :=
    mem_vertices.mpr (.inl ⟨j, p, l, h, .inl rfl⟩)
  have val {j p : ℕ} {l : ℕ × Bool} (h : lit φ j p = some l) (b : Bool) :
      ((1, j, p), l.1, b) ∈ vertices φ :=
    mem_vertices.mpr (.inl ⟨j, p, l, h, .inr ⟨b, rfl⟩⟩)
  constructor
  · rintro ⟨P, h₁, h₂⟩
    have free {a b : Label} (ha : a ∈ vertices φ) (hb : b ∈ vertices φ) (hP : P a) (hP' : P b) :
        ¬ clash a b = true := Bool.eq_false_iff.mp (h₁ a ha b hb hP hP')
    refine ⟨fun x => decide (∃ j p, lit φ j p = some (x, true) ∧ P ((0, j, p), x, true)),
      fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    -- The selecting vertices of the clause clash along a path, so one is in the clique part.
    obtain ⟨p, ⟨x, b⟩, hl, e, hP⟩ : ∃ p, ∃ l ∈ φ[j], lit φ j p = some l ∧ P ((0, j, p), l) := by
      by_contra h
      obtain ⟨l₀, m₀, e₀⟩ := exists_lit hφ hj (p := 0) (by decide)
      obtain ⟨l₁, m₁, e₁⟩ := exists_lit hφ hj (p := 1) (by decide)
      obtain ⟨l₂, m₂, e₂⟩ := exists_lit hφ hj (p := 2) (by decide)
      have := h₂ _ (sel e₁) _ (sel e₀) _ (sel e₂) (fun hP => h ⟨_, _, m₁, e₁, hP⟩)
        (fun hP => h ⟨_, _, m₀, e₀, hP⟩) (fun hP => h ⟨_, _, m₂, e₂, hP⟩)
        (clash_iff.mpr (by simp)) (clash_iff.mpr (by simp))
      simp at this
    refine ⟨_, hl, ?_⟩
    -- A selected literal keeps the opposite truth value out of the clique part.
    have out {j p : ℕ} {b : Bool} (e : lit φ j p = some (x, b)) (hP : P ((0, j, p), x, b)) :
        ¬ P ((1, j, p), x, !b) := fun h =>
      free (sel e) (val e !b) hP h (clash_iff.mpr (by simp))
    cases b with
    | true => exact decide_eq_true ⟨j, p, e, hP⟩
    | false =>
      -- Two occurrences of `x` with opposite signs are not both selected.
      refine decide_eq_false ?_
      rintro ⟨j', p', e', hP'⟩
      have n₁ := out e hP
      have n₂ := out e' hP'
      have ne : ¬ (j = j' ∧ p = p') := by
        rintro ⟨rfl, rfl⟩
        simp [e] at e'
      by_cases h : P ((1, j, p), x, false)
      · have n₃ : ¬ P ((1, j', p'), x, true) := fun h' =>
          free (val e false) (val e' true) h h' (clash_iff.mpr (by simp))
        have := h₂ _ (val e' false) _ (val e true) _ (val e' true) n₂ n₁ n₃
          (clash_iff.mpr (by simp)) (clash_iff.mpr (by simp))
        exact ne (by simpa using this)
      · have := h₂ _ (val e true) _ (val e false) _ (val e' false) n₁ h n₂
          (clash_iff.mpr (by simp)) (clash_iff.mpr (by simp))
        exact ne (by simpa using this)
  · rintro ⟨σ, hσ⟩
    have pos {j p : ℕ} {l : ℕ × Bool} (e : lit φ j p = some l) : p < 3 := by
      obtain ⟨c, hc, hl⟩ := Option.bind_eq_some_iff.mp e
      exact hφ c (List.mem_of_getElem? hc) ▸ (List.getElem?_eq_some_iff.mp hl).1
    have sat {j p : ℕ} {l : ℕ × Bool} (e : lit φ j p = some l) :
        ∃ q < 3, ∃ l', lit φ j q = some l' ∧ σ l'.1 = l'.2 := by
      obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨l', hl', h⟩ := hσ c (List.mem_of_getElem? hc)
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl'
      exact ⟨q, hφ c (List.mem_of_getElem? hc) ▸ hq, _, by simp [lit, hc, hq], h⟩
    -- Select the middle literal of a clause if it is true, and otherwise all its true literals.
    refine ⟨fun v => v.1.1 = 0 ∧ σ v.2.1 = v.2.2 ∧
        (v.1.2.2 = 1 ∨ ∀ l, lit φ v.1.2.1 1 = some l → σ l.1 ≠ l.2) ∨
      v.1.1 = 1 ∧ σ v.2.1 = v.2.2 ∨ v.1.1 = 2 ∧ v.1.2.2 = 1, ?_, ?_⟩
    · intro a ha b hb hPa hPb
      rw [Bool.eq_false_iff]
      intro h
      rcases mem_vertices.mp ha with ⟨j, p, ⟨x, t⟩, e, rfl | ⟨s, rfl⟩⟩ | ⟨j, -, p, hp, rfl⟩ <;>
      rcases mem_vertices.mp hb with
        ⟨j', p', ⟨x', t'⟩, e', rfl | ⟨s', rfl⟩⟩ | ⟨j', -, p', hp', rfl⟩ <;>
      rw [clash_iff] at h <;> grind
    · intro a ha b hb c hc nPa nPb nPc h h'
      replace sat : a.1.1 = 0 → ∃ q < 3, ∃ l, lit φ a.1.2.1 q = some l ∧ σ l.1 = l.2 := by
        rcases mem_vertices.mp ha with ⟨j, p, l, e, rfl | ⟨s, rfl⟩⟩ | ⟨j, -, p, hp, rfl⟩
        exacts [fun _ => sat e, nofun, nofun]
      rcases mem_vertices.mp ha with ⟨j, p, ⟨x, t⟩, e, rfl | ⟨s, rfl⟩⟩ | ⟨j, -, p, hp, rfl⟩ <;>
      rcases mem_vertices.mp hb with
        ⟨j', p', ⟨x', t'⟩, e', rfl | ⟨s', rfl⟩⟩ | ⟨j', -, p', hp', rfl⟩ <;>
      rcases mem_vertices.mp hc with
        ⟨j'', p'', ⟨x'', t''⟩, e'', rfl | ⟨s'', rfl⟩⟩ | ⟨j'', -, p'', hp'', rfl⟩ <;>
      rw [clash_iff] at h h' <;> grind [cases Bool]

private theorem polar_vertices_iff :
    PolarityTwoKTwoCFiveFreeFeasible ((vertices φ).length, links clash (vertices φ)) ↔
      ∃ σ : ℕ → Bool, φ.Satisfies σ := by
  rw [← partition_iff_satisfiable hφ]
  refine polar_iff clash_comm clash_triple (nodup_vertices φ) ?_
  rintro ⟨⟨k, j, p⟩, x, b⟩ - ⟨⟨k', j', p'⟩, x', b'⟩ - h
  rw [clash_iff] at h
  -- One of the two paths of kind `2` is away from the clash.
  obtain ⟨e, he, hfree⟩ : ∃ e < 2, ∀ q, clash ((k, j, p), x, b) ((2, e, q), 0, true) = false ∧
      clash ((2, e, q), 0, true) ((k', j', p'), x', b') = false := by
    by_cases hk : k = 2 ∧ j = 0
    · exact ⟨1, by decide, fun q => by simp only [Bool.eq_false_iff, ne_eq, clash_iff]; grind⟩
    · exact ⟨0, by decide, fun q => by simp only [Bool.eq_false_iff, ne_eq, clash_iff]; grind⟩
  have hm (q) (hq : q < 3) : ((2, e, q), 0, true) ∈ vertices φ :=
    mem_vertices.mpr (.inr ⟨e, he, q, hq, rfl⟩)
  refine ⟨_, hm 1 (by decide), _, hm 0 (by decide), _, hm 2 (by decide), by simp,
    clash_iff.mpr (by simp), clash_iff.mpr (by simp), ?_⟩
  rintro w (rfl | rfl | rfl) <;> exact hfree _

end Formula

/-! ### The reduction preserves the decision -/

-- One entry for every clause that does not have three literals, every variable out of range and
-- every pair of literals of one clause with different signs.
private def faults (i : MonotoneThreeSatInstance) : List ℕ :=
  i.2.flatMap fun c => (if decide (c.length = 3) then [] else [0]) ++
    c.flatMap fun l => (if decide (l.1 < i.1) then [] else [0]) ++
      c.flatMap fun m => if l.2 ^^ m.2 then [0] else []

-- A malformed formula goes to an edge list with a loop, which is malformed.
private def toGraph (i : MonotoneThreeSatInstance) : PolarityTwoKTwoCFiveFreeInstance :=
  if decide ((faults i).length = 0) then ((vertices i.2).length, links clash (vertices i.2))
  else (0, [(0, 0)])

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim (0, [(0, 0)]) toGraph)

private theorem faults_iff (i : MonotoneThreeSatInstance) :
    (faults i).length = 0 ↔ MonotoneThreeSat.WellFormed i := by
  rw [List.length_eq_zero_iff, faults, List.flatMap_eq_nil_iff]
  refine forall₂_congr fun c _ => ?_
  simp only [decide_eq_true_eq, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
    ite_eq_left_iff, ite_eq_right_iff, List.cons_ne_nil, imp_false, not_not, bne_iff_ne]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun l hl => (h l hl).1, ?_⟩, fun h l hl =>
    ⟨h.1 l hl, fun m hm => ?_⟩⟩
  · rcases c with _ | ⟨a, c⟩
    · exact .inl (by simp)
    · have := fun l hl => (h l hl).2 a (by simp)
      cases ha : a.2 <;> simp_all
  · rcases h.2 with h | h <;> simp [h l hl, h m hm]

private theorem toGraph_correct (i : MonotoneThreeSatInstance) :
    MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i ↔
      WellFormed (toGraph i) ∧ PolarityTwoKTwoCFiveFreeFeasible (toGraph i) := by
  by_cases hw : MonotoneThreeSat.WellFormed i
  · rw [show toGraph i = _ from ite_eq_left (decide_eq_true ((faults_iff i).mpr hw)),
      polar_vertices_iff fun c hc => (hw c hc).1]
    refine ⟨fun ⟨_, a, _, h⟩ => ⟨wellFormed_links clash_comm clash_triple, _, h⟩,
      fun ⟨_, σ, h⟩ => ⟨hw, (List.range i.1).map σ, by simp, fun c hc => ?_⟩⟩
    obtain ⟨l, hl, h⟩ := h c hc
    refine ⟨l, hl, ?_⟩
    have := (hw c hc).2.1 l hl
    simpa [List.getD_eq_getElem?_getD, this] using h
  · rw [show toGraph i = (0, [(0, 0)]) from
      ite_eq_right fun h => hw ((faults_iff i).mp (of_decide_eq_true h))]
    exact iff_of_false (fun h => hw h.1) (fun h => by simpa using h.1.1.2 (0, 0) (by simp))

private theorem reduce_correct (x : List Bool) :
    monotoneThreeSatDec x = polarityClawFreeDec (reduce x) := by
  simp only [monotoneThreeSatDec, polarityClawFreeDec, reduce, bitDecode_bitEncode]
  cases bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [WellFormed]
  | some i => exact decide_eq_decide.mpr (toGraph_correct i)

/-! ### The reduction is polynomial-time -/

section PolyTime

variable {β : Type} [BitstringEncoding β] {f g : β → ℕ}

private theorem polyRaw_eq (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun b => decide (f b = g b) := (hf.pair hg).comp PolyRaw.natEq

private theorem polyRaw_lt (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun b => decide (f b < g b) := (hf.pair hg).comp PolyRaw.natLt

private theorem polyRaw_links {r : β → β → Bool} (hr : PolyRaw fun q : β × β => r q.1 q.2) :
    PolyRaw (links r) := by
  have map_filter {X Y : Type} (t : X → Bool) (g : X → Y) (L : List X) :
      (L.flatMap fun x => if t x then [g x] else []) = (L.filter t).map g := by
    induction L with
    | nil => rfl
    | cons x L ih => cases h : t x <;> simp [h, ih]
  have hpairs : PolyRaw fun V : List β => V.zipIdx ×ˢ V.zipIdx :=
    PolyRaw.listFlatMap (h := fun V : List β => V.zipIdx) (f := fun V a => V.zipIdx.map (Prod.mk a))
      PolyRaw.zipIdx (PolyRaw.listMap (h := fun q : List β × (β × ℕ) => q.1.zipIdx)
        (f := fun q b => (q.2, b)) (PolyRaw.fst.comp PolyRaw.zipIdx)
        ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))
  have hq : PolyRaw fun q : List β × ((β × ℕ) × (β × ℕ)) => q.2 := PolyRaw.snd
  have ha := hq.comp PolyRaw.fst
  have hb := hq.comp PolyRaw.snd
  have hi := ha.comp PolyRaw.snd
  have hj := hb.comp PolyRaw.snd
  exact (PolyRaw.listFlatMap (f := fun _ q => if decide (q.1.2 < q.2.2) && !r q.1.1 q.2.1
      then [(q.1.2, q.2.2)] else []) hpairs
    (PolyRaw.ite (PolyRaw.boolOp (fun s t => s && !t) (polyRaw_lt hi hj)
      (((ha.comp PolyRaw.fst).pair (hb.comp PolyRaw.fst)).comp hr))
      (hi.pair hj).singleton PolyRaw.nil)).congr fun V => map_filter _ _ _

end PolyTime

private theorem polyRaw_clash : PolyRaw fun q : Label × Label => clash q.1 q.2 := by
  have fields {β : Type} [BitstringEncoding β] {f : β → Label} (hf : PolyRaw f) :
      (PolyRaw fun b => (f b).1.1) ∧ (PolyRaw fun b => (f b).1.2.1) ∧
        (PolyRaw fun b => (f b).1.2.2) ∧ (PolyRaw fun b => (f b).2.1) ∧
          PolyRaw fun b => (f b).2.2 :=
    ⟨(hf.comp PolyRaw.fst).comp PolyRaw.fst,
      ((hf.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.fst,
      ((hf.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.snd,
      (hf.comp PolyRaw.snd).comp PolyRaw.fst, (hf.comp PolyRaw.snd).comp PolyRaw.snd⟩
  obtain ⟨k, j, p, x, b⟩ := fields (PolyRaw.fst (α := Label) (β := Label))
  obtain ⟨k', j', p', x', b'⟩ := fields (PolyRaw.snd (α := Label) (β := Label))
  have kind (n : ℕ) := polyRaw_eq k (PolyRaw.const n)
  have kind' (n : ℕ) := polyRaw_eq k' (PolyRaw.const n)
  have and {s t : Label × Label → Bool} (hs : PolyRaw s) (ht : PolyRaw t) :=
    PolyRaw.boolOp (· && ·) hs ht
  have or {s t : Label × Label → Bool} (hs : PolyRaw s) (ht : PolyRaw t) :=
    PolyRaw.boolOp (· || ·) hs ht
  exact (or
    (and (and (PolyRaw.boolOp (fun s t => s && !t) (polyRaw_eq k k') (kind 1)) (polyRaw_eq j j'))
      (or (polyRaw_eq (p.comp PolyRaw.succ) p') (polyRaw_eq (p'.comp PolyRaw.succ) p)))
    (and (PolyRaw.boolOp xor b b') (or (and (and (kind 1) (kind' 1)) (polyRaw_eq x x'))
      (and (or (and (kind 0) (kind' 1)) (and (kind 1) (kind' 0)))
        (and (polyRaw_eq j j') (polyRaw_eq p p')))))).congr fun q => rfl

private theorem polyRaw_vertices : PolyRaw vertices := by
  refine PolyRaw.append (PolyRaw.listFlatMapIdx (h := fun φ : CNF => φ)
    (f := fun _ cj => cj.1.zipIdx.flatMap fun lp => [((0, cj.2, lp.2), lp.1),
      ((1, cj.2, lp.2), lp.1.1, true), ((1, cj.2, lp.2), lp.1.1, false)]) PolyRaw.id
    (PolyRaw.listFlatMapIdx (h := fun q : CNF × (CNFClause × ℕ) => q.2.1)
      (f := fun q lp => [((0, q.2.2, lp.2), lp.1), ((1, q.2.2, lp.2), lp.1.1, true),
        ((1, q.2.2, lp.2), lp.1.1, false)]) (PolyRaw.snd.comp PolyRaw.fst) ?_)) (PolyRaw.const _)
  have hj : PolyRaw fun r : (CNF × (CNFClause × ℕ)) × ((ℕ × Bool) × ℕ) => r.1.2.2 :=
    (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd
  have hl : PolyRaw fun r : (CNF × (CNFClause × ℕ)) × ((ℕ × Bool) × ℕ) => r.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have hv (b : Bool) := (hl.comp PolyRaw.fst).pair (PolyRaw.const b)
  have label (k : ℕ) := (PolyRaw.const k).pair (hj.pair (PolyRaw.snd.comp PolyRaw.snd))
  exact ((label 0).pair hl).cons (((label 1).pair (hv true)).cons
    ((label 1).pair (hv false)).singleton)

private theorem polyRaw_faults : PolyRaw faults := by
  have fault := PolyRaw.const (α := (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool)) [0]
  refine PolyRaw.listFlatMap (h := fun i : MonotoneThreeSatInstance => i.2)
    (f := fun i c => (if decide (c.length = 3) then [] else [0]) ++
      c.flatMap fun l => (if decide (l.1 < i.1) then [] else [0]) ++
        c.flatMap fun m => if l.2 ^^ m.2 then [0] else []) PolyRaw.snd
    (PolyRaw.append (PolyRaw.ite (polyRaw_eq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3))
        PolyRaw.nil (PolyRaw.const [0]))
      (PolyRaw.listFlatMap (h := fun q : MonotoneThreeSatInstance × CNFClause => q.2)
        (f := fun q l => (if decide (l.1 < q.1.1) then [] else [0]) ++
          q.2.flatMap fun m => if l.2 ^^ m.2 then [0] else []) PolyRaw.snd
        (PolyRaw.append (PolyRaw.ite (polyRaw_lt (PolyRaw.snd.comp PolyRaw.fst)
          ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst)) PolyRaw.nil fault) ?_)))
  exact PolyRaw.listFlatMap
    (h := fun q : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) => q.1.2)
    (f := fun q m => if q.2.2 ^^ m.2 then [0] else []) (PolyRaw.fst.comp PolyRaw.snd)
    (PolyRaw.ite (PolyRaw.boolOp xor ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd)
      (PolyRaw.snd.comp PolyRaw.snd)) (PolyRaw.const [0]) PolyRaw.nil)

private theorem polyRaw_toGraph : PolyRaw toGraph := by
  have hv : PolyRaw fun i : MonotoneThreeSatInstance => vertices i.2 :=
    PolyRaw.snd.comp polyRaw_vertices
  exact PolyRaw.ite (polyRaw_eq (polyRaw_faults.comp PolyRaw.length) (PolyRaw.const 0))
    ((hv.comp PolyRaw.length).pair (hv.comp (polyRaw_links polyRaw_clash))) (PolyRaw.const _)

private theorem polyTime_reduce : IsPolyTime reduce := by
  have canonical : PolyCanonical CNF := polyCanonical_list
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_bool))
  have decodable : FrameLoop.PolyDecodable CNF := FrameLoop.polyDecodable_list
    (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_bool))
  exact (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat canonical)
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat decodable) polyRaw_toGraph _).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to POLARITY OF CLAW-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Churchley and Huang (2014). -/
public theorem satDec_polyManyOneRed_polarityClawFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec polarityClawFreeDec :=
  (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨reduce, polyTime_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PolarityClawFree
