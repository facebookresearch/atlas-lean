/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-cycle-free subgraphs in terms of the edge count

We specialize the sampling-and-deletion argument of D. Conlon, J. Fox and B. Sudakov,
*Large subgraphs without complete bipartite graphs*, Theorem 2.1 and Lemma 2.2
(https://arxiv.org/abs/1401.6711). Counting labelled copies by two opposite oriented edges
loses only an absolute factor. Finite averaging is expressed by rounding one edge at a time.

The proposition `squareFreeSubgraphTwoThirds` states Erdős Problem 1008. Source: T. F. Bloom,
Erdős Problems, Problem #1008, https://www.erdosproblems.com/1008. UnsolvedMath record
UM-30007122 (`EP-1008`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. Compared with the
formal-conjectures statement `ErdosProblems/1008.lean` (equivalent; no code imported).
-/

namespace MathlibExt.GraphTheory.LargeSquareFreeSubgraphErdosProblem1008Wanted

open Finset SimpleGraph

/-- Erdős Problem 1008: there is `c > 0` such that every finite graph with `m` edges has a
subgraph with at least `c m^{2/3}` edges and no `4`-cycle. -/
@[expose] public def squareFreeSubgraphTwoThirds : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ H ≤ G, (SimpleGraph.cycleGraph 4).Free H ∧
      c * (G.edgeSet.ncard : ℝ) ^ ((2 : ℝ) / 3) ≤ H.edgeSet.ncard

-- A monomial in distinct variables is affine in each individual variable.
private theorem prod_interpolate {E : Type*} [DecidableEq E] (s : Finset E) (z : E → ℝ)
    (a : E) : (∏ i ∈ s, z i) =
      (1 - z a) * (∏ i ∈ s, Function.update z a 0 i) +
      z a * (∏ i ∈ s, Function.update z a 1 i) := by
  classical
  by_cases ha : a ∈ s
  · have hh : a ∉ s.erase a := by simp
    rw [← insert_erase ha, prod_insert hh, prod_insert hh, prod_insert hh]
    have h (b : ℝ) : (∏ i ∈ s.erase a, Function.update z a b i) = ∏ i ∈ s.erase a, z i :=
      prod_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) ..
    simp [h]
  · have h (b : ℝ) : (∏ i ∈ s, Function.update z a b i) = ∏ i ∈ s, z i :=
      prod_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ha) ..
    rw [h, h]
    ring

-- Any separately affine function on a finite cube has a vertex with at least its current value.
private theorem round_cube {E : Type*} [DecidableEq E] (F : (E → ℝ) → ℝ)
    (hF : ∀ z a, F z = (1 - z a) * F (Function.update z a 0) + z a * F (Function.update z a 1))
    (s : Finset E) (z : E → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    ∃ y, F z ≤ F y ∧ (∀ i ∈ s, y i = 0 ∨ y i = 1) ∧ ∀ i ∉ s, y i = z i := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => exact ⟨z, le_rfl, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨q, hq, hbest⟩ : ∃ q : ℝ, (q = 0 ∨ q = 1) ∧ F z ≤ F (Function.update z a q) := by
      by_cases h : F (Function.update z a 0) ≤ F (Function.update z a 1)
      · refine ⟨1, Or.inr rfl, ?_⟩
        have hh := mul_nonneg (sub_nonneg.mpr (hz a).2) (sub_nonneg.mpr h)
        nlinarith only [hF z a, hh]
      · refine ⟨0, Or.inl rfl, ?_⟩
        have hh := mul_nonneg (hz a).1 (sub_nonneg.mpr (le_of_not_ge h))
        nlinarith only [hF z a, hh]
    have hz' (i) : 0 ≤ Function.update z a q i ∧ Function.update z a q i ≤ 1 := by
      by_cases h : i = a
      · subst i; rcases hq with rfl | rfl <;> simp
      · simpa [Function.update_of_ne h] using hz i
    obtain ⟨y, hy, hs, hout⟩ := ih _ hz'
    refine ⟨y, hbest.trans hy, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa [hout _ ha] using hq
      · exact hs i hi
    · intro i hi
      obtain ⟨hia, his⟩ : i ≠ a ∧ i ∉ s := by simpa using hi
      simpa [Function.update_of_ne hia] using hout i his

private abbrev C₄ := cycleGraph 4

private noncomputable def footprint {V : Type*} {G : SimpleGraph V} (f : C₄.Copy G) :
    Finset (Sym2 V) := by
  classical
  exact (univ : Finset C₄.edgeSet).map (f.mapEdgeSet.trans (Function.Embedding.subtype _))

private theorem footprint_card {V : Type*} {G : SimpleGraph V} (f : C₄.Copy G) :
    (footprint f).card = 4 := by
  classical
  rw [footprint, card_map, card_univ]
  have h : (cycleGraph 4).edgeFinset.card = 4 := by decide
  simpa only [card_edgeSet] using h

private def oppositeDarts {V : Type*} {G : SimpleGraph V} (f : C₄.Copy G) : G.Dart × G.Dart :=
  (⟨(f 0, f 1), f.toHom.map_rel' (by decide : C₄.Adj 0 1)⟩,
    ⟨(f 2, f 3), f.toHom.map_rel' (by decide : C₄.Adj 2 3)⟩)

private theorem oppositeDarts_inj {V : Type*} {G : SimpleGraph V} :
    Function.Injective (oppositeDarts (G := G)) := by
  intro f g he
  apply SimpleGraph.Copy.ext
  intro i
  fin_cases i
  · exact congrArg (fun z => z.1.fst) he
  · exact congrArg (fun z => z.1.snd) he
  · exact congrArg (fun z => z.2.fst) he
  · exact congrArg (fun z => z.2.snd) he

open Classical in
private theorem copy_bound {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card (C₄.Copy G) ≤ 4 * G.edgeFinset.card ^ 2 := by
  classical
  have h := Fintype.card_le_of_injective _ (oppositeDarts_inj (G := G))
  rw [Fintype.card_prod, G.dart_card_eq_twice_card_edges] at h
  nlinarith only [h]

private noncomputable def score {E I : Type*} [Fintype I] (s : Finset E)
    (patterns : I → Finset E) (z : E → ℝ) : ℝ :=
  (∑ a ∈ s, z a) - ∑ i, ∏ a ∈ patterns i, z a

private theorem score_interpolate {E I : Type*} [Fintype I] [DecidableEq E]
    (s : Finset E) (patterns : I → Finset E) (z : E → ℝ) (a : E) :
    score s patterns z = (1 - z a) * score s patterns (Function.update z a 0) +
      z a * score s patterns (Function.update z a 1) := by
  classical
  have hs (i : E) : z i = (1 - z a) * Function.update z a 0 i + z a * Function.update z a 1 i :=
    by simpa using prod_interpolate {i} z a
  have h₁ := sum_congr (s₁ := s) rfl (fun i _ => hs i)
  have h₂ := sum_congr (s₁ := (univ : Finset I)) rfl (fun j _ => prod_interpolate (patterns j) z a)
  simp only [sum_add_distrib, ← mul_sum] at h₁ h₂
  unfold score
  linarith only [h₁, h₂]

open Classical in
private theorem score_at_vertex {E I : Type*} [Fintype I] (s : Finset E) (patterns : I → Finset E)
    (hin : ∀ i, patterns i ⊆ s) (z : E → ℝ) (hz : ∀ a ∈ s, z a = 0 ∨ z a = 1) :
    let t := s.filter (fun a => z a = 1)
    score s patterns z = (t.card : ℝ) - (univ.filter (fun i => patterns i ⊆ t)).card := by
  classical
  intro t
  have h₁ (a) (ha : a ∈ s) : z a = if z a = 1 then (1 : ℝ) else 0 := by
    rcases hz a ha with h | h <;> simp [h]
  have h₂ (i : I) : (∏ a ∈ patterns i, z a) = if patterns i ⊆ t then (1 : ℝ) else 0 := by
    split_ifs with hi
    · exact prod_eq_one fun a ha => (mem_filter.mp (hi ha)).2
    · obtain ⟨a, ha, ht⟩ := not_subset.mp hi
      have hza : z a ≠ 1 := fun he => ht (mem_filter.mpr ⟨hin i ha, he⟩)
      exact prod_eq_zero ha ((hz a (hin i ha)).resolve_right hza)
  unfold score
  rw [sum_congr rfl h₁, sum_congr rfl (fun i _ => h₂ i)]
  simp only [sum_boole, t]

open Classical in
private theorem footprint_subset {V : Type*} [Fintype V] {G : SimpleGraph V} (f : C₄.Copy G) :
    footprint f ⊆ G.edgeFinset := by
  classical
  intro e he
  obtain ⟨i, _, rfl⟩ := mem_map.mp he
  exact G.mem_edgeFinset.mpr (f.mapEdgeSet i).property

open Classical in
private theorem delete_survivors {V : Type*} [Fintype V] (G : SimpleGraph V)
    (t : Finset (Sym2 V)) (ht : t ⊆ G.edgeFinset) :
    ∃ H ≤ G, C₄.Free H ∧ t.card ≤ H.edgeSet.ncard +
      (univ.filter (fun f : C₄.Copy G => footprint f ⊆ t)).card := by
  classical
  let bad := univ.filter (fun f : C₄.Copy G => footprint f ⊆ t)
  have hn (f : C₄.Copy G) : (footprint f).Nonempty := card_pos.mp (by rw [footprint_card]; decide)
  let pick (f : C₄.Copy G) := (hn f).choose
  let kept := t \ bad.image pick
  let H := fromEdgeSet (↑kept : Set (Sym2 V))
  have hkept : kept ⊆ G.edgeFinset := sdiff_subset.trans ht
  have edges : H.edgeSet = (↑kept : Set (Sym2 V)) := by
    change (fromEdgeSet (↑kept : Set (Sym2 V))).edgeSet = _
    rw [edgeSet_fromEdgeSet]
    ext e
    exact ⟨And.left, fun he => ⟨he, G.not_isDiag_of_mem_edgeFinset (hkept he)⟩⟩
  have hle : H ≤ G := by
    rw [← edgeSet_subset_edgeSet, edges, ← G.coe_edgeFinset]
    exact hkept
  refine ⟨H, hle, ?_, ?_⟩
  · rintro ⟨g⟩
    let f := (SimpleGraph.Copy.ofLE H G hle).comp g
    have h : footprint f ⊆ kept := by
      intro e he
      obtain ⟨i, _, rfl⟩ := mem_map.mp he
      have hs : H.edgeSet ⊆ (↑kept : Set (Sym2 V)) := edges.le
      exact hs (g.mapEdgeSet i).property
    have hf : f ∈ bad := mem_filter.mpr ⟨mem_univ _, h.trans sdiff_subset⟩
    have hp := h (hn f).choose_spec
    exact (mem_sdiff.mp hp).2 (mem_image_of_mem pick hf)
  · rw [edges, Set.ncard_coe_finset]
    have hh := card_le_card (inter_subset_right (s₁ := t) (s₂ := bad.image pick))
    have hi := card_sdiff_add_card_inter t (bad.image pick)
    have hj := card_image_le (s := bad) (f := pick)
    change t.card ≤ kept.card + bad.card
    change kept.card + _ = _ at hi
    omega

private theorem sampling_scale (m : ℕ) (hm : 0 < m) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ (1 / 4 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) ≤
      m * p - (4 * (m : ℝ) ^ 2) * p ^ 4 := by
  let x := (m : ℝ) ^ ((1 : ℝ) / 3)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hx : 1 ≤ x := Real.one_le_rpow hm' (by norm_num)
  have hpos : 0 < x := by linarith
  have hcube : x ^ 3 = (m : ℝ) := by
    rw [show x ^ 3 = (m : ℝ) ^ ((1 / 3 : ℝ) * (3 : ℕ)) from
      (Real.rpow_mul_natCast (by positivity) _ _).symm]
    norm_num
  have hsq : (m : ℝ) ^ ((2 : ℝ) / 3) = x ^ 2 := by
    rw [show (2 / 3 : ℝ) = (1 / 3 : ℝ) * (2 : ℕ) by norm_num]
    exact Real.rpow_mul_natCast (by positivity) _ _
  refine ⟨1 / (2 * x), by positivity, (div_le_one (by positivity)).mpr (by linarith), ?_⟩
  rw [hsq, ← hcube]
  apply le_of_eq
  field_simp
  ring

private theorem cycle_ne_bot : C₄ ≠ ⊥ := by
  intro h
  have ha : C₄.Adj 0 1 := by decide
  rw [h] at ha
  exact ha

open Classical in
private theorem select_edges {E I : Type*} [Fintype I] (s : Finset E) (pat : I → Finset E)
    (hin : ∀ i, pat i ⊆ s) (hfour : ∀ i, (pat i).card = 4)
    (hsize : Fintype.card I ≤ 4 * s.card ^ 2) (hm : s.card ≠ 0) :
    ∃ t ⊆ s, (1 / 4 : ℝ) * (s.card : ℝ) ^ ((2 : ℝ) / 3) ≤
      (t.card : ℝ) - ((univ.filter fun i => pat i ⊆ t).card : ℝ) := by
  classical
  obtain ⟨p, hp, hp', hnum⟩ := sampling_scale s.card (Nat.pos_of_ne_zero hm)
  have start : score s pat (fun _ => p) =
      s.card * p - (Fintype.card I : ℝ) * p ^ 4 := by simp [score, hfour]
  obtain ⟨z, hscore, hz, _⟩ := round_cube (score s pat) (score_interpolate s pat) s
    (fun _ => p) (fun _ => ⟨hp, hp'⟩)
  have hcopy : (Fintype.card I : ℝ) ≤ 4 * (s.card : ℝ) ^ 2 := by exact_mod_cast hsize
  rw [start, score_at_vertex s pat hin z hz] at hscore
  refine ⟨_, filter_subset _ _, hnum.trans ((sub_le_sub_left ?_ _).trans hscore)⟩
  exact mul_le_mul_of_nonneg_right hcopy (by positivity)

/-- **Large four-cycle-free subgraphs of graphs with $m$ edges.**

There is a real $c > 0$ such that every simple graph $G$ on a finite vertex set, with $m$ edges, has
a subgraph $H \le G$ that contains no cycle of length $4$ and has at least $c\,m^{2/3}$ edges.

The proposition [Erdős Problem 1008 (large four-cycle-free
subgraphs)](square-free-subgraph-two-thirds.md) holds.

Source: D. Conlon, J. Fox and B. Sudakov, Large subgraphs without complete bipartite graphs,
arXiv:1401.6711v1 (2014), Theorem 2.1 (the case $r = 2$), https://arxiv.org/abs/1401.6711; the
question is Erdős Problem 1008 (T. F. Bloom, Erdős Problems, https://www.erdosproblems.com/1008).

Source: D. Conlon, J. Fox and B. Sudakov, Short proofs of some extremal results II, J. Combin.
Theory Ser. B 121 (2016), 173–196, Section 3, Theorem 3.1 (the case $r = 2$). -/
public theorem squareFreeSubgraphTwoThirds_holds : squareFreeSubgraphTwoThirds := by
  classical
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro V _ G
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  by_cases hzero : G.edgeFinset.card = 0
  · refine ⟨⊥, bot_le, free_bot cycle_ne_bot, ?_⟩
    rw [hzero, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact Nat.cast_nonneg _
  obtain ⟨t, ht, hscore⟩ := select_edges G.edgeFinset (footprint (G := G)) footprint_subset
    footprint_card (copy_bound G) hzero
  obtain ⟨H, hle, hfree, hcount⟩ := delete_survivors G t ht
  have finish (a b c : ℕ) (h : a ≤ b + c) : (a : ℝ) - c ≤ b := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast h
  have hf := finish t.card H.edgeSet.ncard _ hcount
  refine ⟨H, hle, hfree, hscore.trans ?_⟩
  convert hf using 2
  congr 1
  exact congrArg Finset.card (by ext i; simp)

end MathlibExt.GraphTheory.LargeSquareFreeSubgraphErdosProblem1008Wanted
