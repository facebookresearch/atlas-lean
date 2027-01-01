/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Streaming.RuzsaSzemeredi
public import Mathlib.Combinatorics.Extremal.RuzsaSzemeredi
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import MathlibExt.Combinatorics.Additive.AP.Three.ImprovedBehrend
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

/-!
# Ruzsa–Szemerédi graphs from progression-free sets

`dense_graphs` gives the cyclic tripartite construction, the partition of its last two
parts into induced matchings and the two quantitative existence statements.
-/

@[expose] public noncomputable section

open Finset Real
open SimpleGraph.TripartiteFromTriangles

namespace SimpleGraph.BehrendGraph

/-- Each part of the graph has one vertex per residue modulo `2N + 1`. -/
abbrev Part (N : ℕ) := ZMod (2 * N + 1)

variable {N : ℕ} {A : Finset ℕ}

/-- A starting vertex and a step in `A` specify the three vertices of a triangle. -/
def triples (N : ℕ) (A : Finset ℕ) : Finset (Part N × Part N × Part N) :=
  (univ ×ˢ A).image fun p : Part N × ℕ ↦ (p.1, p.1 + p.2, p.1 + 2 * p.2)

/-- The tripartite graph obtained by joining each pair of vertices in each listed triple. -/
def tripartite (N : ℕ) (A : Finset ℕ) := graph (triples N A)

/-- The restriction of the tripartite graph to its last two parts, on their disjoint sum. -/
def bipartite (N : ℕ) (A : Finset ℕ) : SimpleGraph (Part N ⊕ Part N) :=
  (tripartite N A).comap Sum.inr

/-- The subgraph induced on the last two endpoints of all triples starting at `x`. -/
def matching (A : Finset ℕ) (x : Part N) : (bipartite N A).Subgraph :=
  (⊤ : (bipartite N A).Subgraph).induce
    {v | ∃ a ∈ A, v = Sum.inl (x + a) ∨ v = Sum.inr (x + 2 * a)}

private lemma mem_triples {x y z : Part N} :
    (x, y, z) ∈ triples N A ↔ ∃ a ∈ A, y = x + a ∧ z = x + 2 * a := by
  simp [triples, eq_comm]

private lemma yz {y z : Part N} :
    (bipartite N A).Adj (.inl y) (.inr z) ↔ ∃ a ∈ A, z = y + a := by
  rw [bipartite, comap_adj, tripartite, Graph.in₁₂_iff]
  simp only [mem_triples]
  constructor
  · rintro ⟨x, a, ha, rfl, rfl⟩
    exact ⟨a, ha, by ring⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨y - a, a, ha, by ring, by ring⟩

private lemma lift_eq {a b : ℕ} (ha : a ≤ 2 * N) (hb : b ≤ 2 * N)
    (e : (a : Part N) = (b : Part N)) : a = b := by
  have h := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt (Nat.lt_succ_of_le ha),
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_le hb)] at h

private lemma double_inj (hA : A ⊆ Icc 1 N) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (h : 2 * (a : Part N) = 2 * (b : Part N)) : a = b := by
  have he : a + a = b + b := lift_eq (N := N)
    (by have := (mem_Icc.mp (hA ha)).2; omega) (by have := (mem_Icc.mp (hA hb)).2; omega)
    (by simpa only [two_mul, Nat.cast_add] using h)
  omega

-- A crossing edge from step a to step b has step c with a+c=2b. Both sums are below
-- the modulus, so progression-freeness in the naturals applies without wraparound.
private lemma diagonal (hA : A ⊆ Icc 1 N) (hf : ThreeAPFree (A : Set ℕ))
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (h : (a : Part N) + c = 2 * b) : a = b := by
  have h₁ := (mem_Icc.mp (hA ha)).2
  have h₂ := (mem_Icc.mp (hA hb)).2
  have h₃ := (mem_Icc.mp (hA hc)).2
  exact hf ha hb hc (lift_eq (N := N) (by omega) (by omega)
    (by simpa only [Nat.cast_add, two_mul] using h))

private lemma matching_adj (hA : A ⊆ Icc 1 N) (hf : ThreeAPFree (A : Set ℕ)) (x : Part N)
    {u v : Part N ⊕ Part N} : (matching A x).Adj u v ↔
      ∃ a ∈ A, (u = .inl (x + a) ∧ v = .inr (x + 2 * a)) ∨
        (u = .inr (x + 2 * a) ∧ v = .inl (x + a)) := by
  have cross {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
      (h : (bipartite N A).Adj (.inl (x + a)) (.inr (x + 2 * b))) : a = b := by
    obtain ⟨c, hc, he⟩ := yz.mp h
    exact diagonal hA hf ha hb hc (by linear_combination -he)
  have edge {a : ℕ} (ha : a ∈ A) :
      (matching A x).Adj (.inl (x + a)) (.inr (x + 2 * a)) :=
    ⟨⟨a, ha, .inl rfl⟩, ⟨a, ha, .inr rfl⟩, yz.mpr ⟨a, ha, by ring⟩⟩
  constructor
  · rintro ⟨⟨a, ha, rfl | rfl⟩, ⟨b, hb, rfl | rfl⟩, h⟩
    · exact (Graph.not_in₁₁ h).elim
    · obtain rfl := cross ha hb h
      exact ⟨a, ha, .inl ⟨rfl, rfl⟩⟩
    · obtain rfl := cross hb ha h.symm
      exact ⟨b, hb, .inr ⟨rfl, rfl⟩⟩
    · exact (Graph.not_in₂₂ h).elim
  · rintro ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact edge ha
    · exact (edge ha).symm

private lemma isMatching (hA : A ⊆ Icc 1 N) (hf : ThreeAPFree (A : Set ℕ)) (x : Part N) :
    (matching A x).IsMatching := by
  rintro v ⟨a, ha, rfl | rfl⟩
  · refine ⟨.inr (x + 2 * a), (matching_adj hA hf x).mpr ⟨a, ha, .inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro w hw
    obtain ⟨b, hb, ⟨he, rfl⟩ | ⟨he, _⟩⟩ := (matching_adj hA hf x).mp hw
    · rw [add_left_cancel (Sum.inl.inj he)]
    · contradiction
  · refine ⟨.inl (x + a), (matching_adj hA hf x).mpr ⟨a, ha, .inr ⟨rfl, rfl⟩⟩, ?_⟩
    intro w hw
    obtain ⟨b, hb, ⟨he, _⟩ | ⟨he, rfl⟩⟩ := (matching_adj hA hf x).mp hw
    · contradiction
    · rw [double_inj hA ha hb (add_left_cancel (Sum.inr.inj he))]

private def edge (x : Part N) (a : ℕ) : Sym2 (Part N ⊕ Part N) :=
  s(Sum.inl (x + a), Sum.inr (x + 2 * a))

private lemma matching_edges (hA : A ⊆ Icc 1 N) (hf : ThreeAPFree (A : Set ℕ)) (x : Part N) :
    (matching A x).edgeSet = edge x '' (A : Set ℕ) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [Subgraph.mem_edgeSet, matching_adj hA hf]
    simp only [Set.mem_image, edge, Sym2.eq_iff, Finset.mem_coe]
    grind

private lemma edge_inj (hA : A ⊆ Icc 1 N) {x y : Part N} {a b : ℕ} (ha : a ∈ A)
    (hb : b ∈ A) (e : edge x a = edge y b) : x = y ∧ a = b := by
  simp only [edge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
    or_false] at e
  have h : (a : Part N) = b := by linear_combination e.2 - e.1
  have he := lift_eq (N := N) (a := a) (b := b)
    (by have := (mem_Icc.mp (hA ha)).2; omega) (by have := (mem_Icc.mp (hA hb)).2; omega) h
  subst b
  exact ⟨add_right_cancel e.1, rfl⟩

private lemma partition (hA : A ⊆ Icc 1 N) (hf : ThreeAPFree (A : Set ℕ)) :
    (∀ x : Part N, (matching A x).IsMatching ∧ (matching A x).IsInduced ∧
      (matching A x).edgeSet.encard = A.card) ∧
    (Pairwise fun x y : Part N ↦ Disjoint (matching A x).edgeSet (matching A y).edgeSet) ∧
    (⋃ x : Part N, (matching A x).edgeSet) = (bipartite N A).edgeSet := by
  refine ⟨fun x ↦ ⟨isMatching hA hf x, (Subgraph.isInduced_iff_exists_eq_induce_top _).mpr
    ⟨_, rfl⟩, ?_⟩, ?_, Set.Subset.antisymm (Set.iUnion_subset fun x ↦
      (matching A x).edgeSet_subset) ?_⟩
  · have hinj : Set.InjOn (edge x) (A : Set ℕ) := fun _ ha _ hb e ↦ (edge_inj hA ha hb e).2
    rw [matching_edges hA hf, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
  · intro x y hxy
    rw [matching_edges hA hf, matching_edges hA hf, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact hxy (edge_inj hA ha hb he.symm).1
  · have cover (y z : Part N) (h : (bipartite N A).Adj (.inl y) (.inr z)) :
        s(Sum.inl y, Sum.inr z) ∈ ⋃ x : Part N, (matching A x).edgeSet := by
      obtain ⟨a, ha, rfl⟩ := yz.mp h
      refine Set.mem_iUnion.mpr ⟨y - a, ?_⟩
      rw [matching_edges hA hf]
      exact ⟨a, ha, by unfold edge; rw [sub_add_cancel, show y - a + 2 * a = y + a by ring]⟩
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [mem_edgeSet]
      intro h
      cases u <;> cases v
      · exact (Graph.not_in₁₁ h).elim
      · exact cover _ _ h
      · rw [Sym2.eq_swap]
        exact cover _ _ h.symm
      · exact (Graph.not_in₂₂ h).elim

private lemma rs (hA : A ⊆ Icc 1 N) (hf : ThreeAPFree (A : Set ℕ)) (hne : A.Nonempty) :
    (bipartite N A).IsRuzsaSzemeredi A.card (2 * N + 1) := by
  obtain ⟨hM, hd, hu⟩ := partition hA hf
  let e : Fin (2 * N + 1) ≃ Part N := Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card])
  exact ⟨card_pos.mpr hne, by omega, fun i ↦ matching A (e i), fun _ ↦ hM _,
    fun _ _ hij ↦ hd (e.injective.ne hij), (e.surjective.iUnion_comp
      (fun x ↦ (matching A x).edgeSet)).trans hu⟩

private lemma triangle_data (hA : A ⊆ Icc 1 N) (hf : ThreeAPFree (A : Set ℕ)) :
    (tripartite N A).LocallyLinear ∧
    (tripartite N A).edgeSet.ncard = 3 * (2 * N + 1) * A.card ∧
    ∀ s, (tripartite N A).IsNClique 3 s ↔ ∃ x : Part N, ∃ a ∈ A,
      s = {Sum.inl x, Sum.inr (.inl (x + a)), Sum.inr (.inr (x + 2 * a))} := by
  have hcast {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (e : (a : Part N) = b) : a = b :=
    lift_eq (N := N) (by have := (mem_Icc.mp (hA ha)).2; omega)
      (by have := (mem_Icc.mp (hA hb)).2; omega) e
  have hcard : #(triples N A) = (2 * N + 1) * A.card := by
    unfold triples
    rw [card_image_of_injOn, card_product, card_univ, ZMod.card]
    rintro ⟨x, a⟩ ha ⟨y, b⟩ hb h
    simp only [Finset.mem_coe, mem_product, mem_univ, true_and, Prod.mk.injEq] at ha hb h
    obtain rfl := h.1
    exact Prod.ext rfl (hcast ha hb (add_left_cancel h.2.1))
  have hd : ExplicitDisjoint (triples N A) := by
    constructor
    · intro x y z w h k
      obtain ⟨a, _, hy, hz⟩ := mem_triples.mp h
      obtain ⟨b, _, hy', hz'⟩ := mem_triples.mp k
      linear_combination 2 * (hy' - hy) + hz - hz'
    · intro x y z w h k
      obtain ⟨a, ha, rfl, hz⟩ := mem_triples.mp h
      obtain ⟨b, hb, rfl, hz'⟩ := mem_triples.mp k
      rw [double_inj hA ha hb (add_left_cancel (hz.symm.trans hz'))]
    · intro x y z w h k
      obtain ⟨a, _, hy, rfl⟩ := mem_triples.mp h
      obtain ⟨b, _, hy', rfl⟩ := mem_triples.mp k
      rw [add_left_cancel (hy.symm.trans hy')]
  have hn : NoAccidental (triples N A) := by
    constructor
    intro x x' y y' z z' h₁ h₂ h₃
    obtain ⟨c, hc, hy, hz⟩ := mem_triples.mp h₁
    obtain ⟨b, hb, hy', hz'⟩ := mem_triples.mp h₂
    obtain ⟨a, ha, hy'', _⟩ := mem_triples.mp h₃
    have hab := diagonal hA hf ha hb hc (by linear_combination hy - hz + hz' - hy'')
    exact .inr (.inl (by rw [hy'', hy', hab]))
  unfold tripartite
  have h := TripartiteFromTriangles.locallyLinear (triples N A)
  refine ⟨h, ?_, ?_⟩
  · rw [← coe_edgeFinset, Set.ncard_coe_finset, h.card_edgeFinset, card_triangles, hcard,
      mul_assoc]
  · intro s
    rw [TripartiteFromTriangles.is3Clique_iff]
    constructor
    · rintro ⟨⟨x, y, z⟩, hxyz, rfl⟩
      obtain ⟨a, ha, rfl, rfl⟩ := mem_triples.mp hxyz
      exact ⟨x, a, ha, rfl⟩
    · rintro ⟨x, a, ha, rfl⟩
      exact ⟨(x, x + a, x + 2 * a), mem_triples.mpr ⟨a, ha, rfl, rfl⟩, rfl⟩

private lemma bipartition (N : ℕ) (A : Finset ℕ) :
    (bipartite N A).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; contradiction)
  mem_of_adj := by
    rintro (y | y) (z | z) h
    · exact (Graph.not_in₁₁ h).elim
    · exact .inl ⟨⟨y, rfl⟩, z, rfl⟩
    · exact .inr ⟨⟨y, rfl⟩, z, rfl⟩
    · exact (Graph.not_in₂₂ h).elim

-- The extremal number in Mathlib counts triangles, not edges. For small n, where its
-- analytic lower bound may be zero, embed one triangle and leave all other vertices isolated.
private lemma dense_triangle_graph (n : ℕ) (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.LocallyLinear ∧
      (n : ℝ) ^ 2 * exp (-12 * √(log n)) ≤ G.edgeSet.ncard := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ √(log n) := by
    apply le_sqrt_of_sq_le
    rw [one_pow, le_log_iff_exp_le (by linarith)]
    exact exp_one_lt_three.le.trans hn'
  have h8 : 256 ≤ exp 8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) exp_one_gt_two.le 8
    rw [← exp_nat_mul] at h
    norm_num at h
    exact h
  by_cases h : 16 ≤ n
  · let k := (n - 3) / 6
    have hk : 0 < k := by unfold k; omega
    have hkn : k ≤ n := by unfold k; omega
    have hnk : n ≤ 12 * k := by unfold k; omega
    have hk' : (n : ℝ) / 12 ≤ k := by
      rw [div_le_iff₀' (by norm_num)]
      exact_mod_cast hnk
    have h₁ : (n : ℝ) / 6 ≤ n / 3 - (2 : ℝ) := by
      have : (16 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    have h₂ : exp (-12 * √(log n)) ≤ exp (-4 * √(log k)) / 24 := by
      have hlog : √(log k) ≤ √(log n) := sqrt_le_sqrt (log_le_log (by positivity)
        (by exact_mod_cast hkn))
      rw [le_div_iff₀ (by norm_num)]
      calc
        _ ≤ exp (-12 * √(log n)) * exp 8 := by gcongr; linarith
        _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
    obtain ⟨G, dec, hc, hG⟩ := ruzsaSzemerediNumber_spec (α := Fin n)
    refine ⟨G, hG, ?_⟩
    rw [← coe_edgeFinset, Set.ncard_coe_finset, hG.card_edgeFinset, hc, Nat.cast_mul,
      Nat.cast_ofNat]
    calc
      _ ≤ (n : ℝ) ^ 2 * (exp (-4 * √(log k)) / 24) := by gcongr
      _ = 3 * (n / 6 * ((n : ℝ) / 12) * exp (-4 * √(log k))) := by ring
      _ ≤ 3 * ((n / 3 - 2 : ℝ) * k * exp (-4 * √(log k))) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (ruzsaSzemerediNumberNat_lower_bound n) (by norm_num)
  · let t : Finset (Unit × Unit × Unit) := univ
    have hd : ExplicitDisjoint t := by constructor <;> intros <;> exact Subsingleton.elim _ _
    have ha : NoAccidental t := by constructor; intros; exact .inl (Subsingleton.elim _ _)
    have hG := TripartiteFromTriangles.locallyLinear t
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Unit ⊕ Unit ⊕ Unit)
      (β := Fin n) (by simpa [Fintype.card_sum] using hn)
    refine ⟨(graph t).map e, hG.map e, ?_⟩
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_map, hG.card_edgeFinset,
      card_triangles, neg_mul, exp_neg, ← div_eq_mul_inv]
    have hn₂ : (n : ℝ) ^ 2 ≤ 256 := by
      have hle : (n : ℝ) ≤ 16 := by exact_mod_cast (le_of_not_ge h)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg n) hle 2).trans_eq (by norm_num)
    apply le_trans (b := (1 : ℝ))
    · rw [div_le_iff₀ (exp_pos _), one_mul]
      exact hn₂.trans (h8.trans (exp_le_exp.mpr (by linarith)))
    · norm_num [t]

private lemma dense_matching_graph (N : ℕ) (hN : 1 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ ThreeAPFree (A : Set ℕ) ∧ A.Nonempty ∧
      (N : ℝ) * exp (-12 * √(log N)) ≤ A.card ∧
      (bipartite N A).IsRuzsaSzemeredi A.card (2 * N + 1) := by
  obtain ⟨A, hA, hc, hf⟩ := addRothNumber_spec (Icc 1 N)
  rw [addRothNumber_Icc_one] at hc
  have hsize : (N : ℝ) * exp (-12 * √(log N)) ≤ A.card := by
    rw [hc]
    refine le_trans ?_ Behrend.roth_lower_bound
    gcongr
    norm_num
  have hpos : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hsize
  have hne : A.Nonempty := card_pos.mp (by exact_mod_cast hpos)
  exact ⟨A, hA, hf, hne, hsize, rs hA hf hne⟩

/-- **Dense Ruzsa–Szemerédi graphs from Behrend sets.** For any three-term progression-free
`A ⊆ {1,…,N}`, put `M = 2N + 1`. On three copies of the residues modulo `M`, successive parts
are joined for steps in `A` and the outer parts for doubled steps in `A`. The graph has
`3M` vertices and `3M|A|` edges, each in exactly one triangle. Its triangles are precisely
the triples with entries `x, x+a, x+2a` for `a ∈ A`.

Derived here: on the last two parts, the edges of triangles starting at each `x` form an
induced matching of size `|A|`. They partition the edges even for empty `A`, and for nonempty
`A` give an `(|A|, M)`-Ruzsa–Szemerédi graph on two sides of size `M`.

One absolute `C > 0` gives both a locally linear graph on every `n ≥ 3` vertices with at
least `n² exp(−C √(log n))` edges and, for every `N ≥ 1`, a nonempty set as above giving
matchings of size at least `N exp(−C √(log N))`.

Source: Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press (2023),
§2.4, proof of Theorem 2.4.1, and §2.5, Theorem 2.5.1 and Corollary 2.5.2 (not read; unverified).
F. A. Behrend, *On sets of integers which contain no three terms in arithmetical progression*,
Proc. Nat. Acad. Sci. USA 32 (1946) (not read; unverified). I. Z. Ruzsa and E. Szemerédi,
*Triple systems with no six points carrying three triangles*, Colloq. Math. Soc. János Bolyai
18 (1978) (not read; unverified). -/
theorem dense_graphs :
    (∀ (N : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N → ThreeAPFree (A : Set ℕ) →
      Fintype.card (Part N ⊕ Part N ⊕ Part N) = 6 * N + 3 ∧
      (∀ x y, (tripartite N A).Adj (.inl x) (.inr (.inl y)) ↔ ∃ a ∈ A, y = x + a) ∧
      (∀ y z, (tripartite N A).Adj (.inr (.inl y)) (.inr (.inr z)) ↔ ∃ a ∈ A, z = y + a) ∧
      (∀ x z, (tripartite N A).Adj (.inl x) (.inr (.inr z)) ↔ ∃ a ∈ A, z = x + 2 * a) ∧
      (tripartite N A).LocallyLinear ∧
      (tripartite N A).edgeSet.ncard = 3 * (2 * N + 1) * A.card ∧
      (∀ s, (tripartite N A).IsNClique 3 s ↔ ∃ x : Part N, ∃ a ∈ A,
        s = {Sum.inl x, Sum.inr (.inl (x + a)), Sum.inr (.inr (x + 2 * a))}) ∧
      Fintype.card (Part N) = 2 * N + 1 ∧
      (bipartite N A).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      (∀ x : Part N, (matching A x).edgeSet =
        (fun a : ℕ ↦ s(Sum.inl (x + a), Sum.inr (x + 2 * a))) '' (A : Set ℕ) ∧
        (matching A x).IsMatching ∧ (matching A x).IsInduced ∧
          (matching A x).edgeSet.encard = A.card) ∧
      (Pairwise fun x y : Part N ↦ Disjoint (matching A x).edgeSet (matching A y).edgeSet) ∧
      (⋃ x : Part N, (matching A x).edgeSet) = (bipartite N A).edgeSet ∧
      (A.Nonempty → (bipartite N A).IsRuzsaSzemeredi A.card (2 * N + 1))) ∧
    ∃ C : ℝ, 0 < C ∧ (∀ n : ℕ, 3 ≤ n → ∃ G : SimpleGraph (Fin n), G.LocallyLinear ∧
      (n : ℝ) ^ 2 * exp (-C * √(log n)) ≤ G.edgeSet.ncard) ∧
      ∀ N : ℕ, 1 ≤ N → ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ ThreeAPFree (A : Set ℕ) ∧ A.Nonempty ∧
        (N : ℝ) * exp (-C * √(log N)) ≤ A.card ∧
        (bipartite N A).IsRuzsaSzemeredi A.card (2 * N + 1) := by
  refine ⟨?_, 12, by norm_num, dense_triangle_graph, dense_matching_graph⟩
  intro N A hA hf
  obtain ⟨hl, hc, ht⟩ := triangle_data hA hf
  obtain ⟨hm, hd, hu⟩ := partition hA hf
  refine ⟨?_, ?_, fun _ _ ↦ yz, ?_, hl, hc, ht, ZMod.card _, bipartition N A,
    fun x ↦ ⟨matching_edges hA hf x, hm x⟩, hd, hu, rs hA hf⟩
  · rw [Fintype.card_sum, Fintype.card_sum, ZMod.card]
    omega
  · intro x y
    rw [tripartite, Graph.in₀₁_iff]
    simp only [mem_triples]
    constructor
    · rintro ⟨_, a, ha, hy, _⟩
      exact ⟨a, ha, hy⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, a, ha, rfl, rfl⟩
  · intro x z
    rw [tripartite, Graph.in₀₂_iff]
    simp only [mem_triples]
    constructor
    · rintro ⟨_, a, ha, _, hz⟩
      exact ⟨a, ha, hz⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, a, ha, rfl, rfl⟩

end SimpleGraph.BehrendGraph
