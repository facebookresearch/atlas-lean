/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.CardEmbedding
import MathlibExt.Combinatorics.SimpleGraph.DegeneracyColoring
import MathlibExt.Combinatorics.SimpleGraph.ErdosGirthChromatic
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import MathlibExt.Combinatorics.SimpleGraph.TreeCliqueRamsey
import MathlibExt.Probability.Combinatorics.RandomSubset

/-!
# Minimal non-Ramsey-size-linear graphs (Erdős Problem 79)

Erdős Problem 79 (Erdős, Faudree, Rousseau and Schelp): a graph `G` is Ramsey size linear if
`R(G, H) ≪ m` for all graphs `H` with `m` edges and no isolated vertices. Are there infinitely many
graphs `G` that are not Ramsey size linear but all of whose subgraphs are?

The proposition `infinitelyManyMinimalNonRamseySizeLinear` says that there are, and
`infinitelyManyMinimalNonRamseySizeLinear_holds` proves it.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.MinimalNonRamseySizeLinearErdosProblem79Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #79 (status PROVED).
UnsolvedMath record UM-30006714 (`EP-79`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Ramsey size linearity is `MathlibExt`'s `SimpleGraph.IsRamseySizeLinear` (`R(G, H) ≤ c e(H)` for
every finite `H` without isolated vertices, with `graphPairRamsey`). 'All of its subgraphs' means
the proper subgraphs, as in Wigderson's paper; 'infinitely many' is 'with arbitrarily many
vertices', which for minimal graphs (no isolated vertices) is the same as infinitely many up to
isomorphism. Compared with the formal-conjectures statement `ErdosProblems/79.lean` (equivalent; no
code imported).
-/

open Classical in
/-- Erdős Problem 79: there are infinitely many finite graphs `G` that are not Ramsey size linear
while every proper subgraph of `G` is. -/
def infinitelyManyMinimalNonRamseySizeLinear : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (Fin n), ¬ G.IsRamseySizeLinear ∧
    ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.IsRamseySizeLinear

open MeasureTheory SimpleGraph unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset

variable {V W : Type*}

-- A subgraph whose image under a copy contains the image of the whole graph is the whole graph.
private theorem eq_top_of_map_top_le {G : SimpleGraph V} {G' : SimpleGraph W} (f : Copy G' G)
    {H : G'.Subgraph} (h : Subgraph.map f.toHom ⊤ ≤ H.map f.toHom) : H = ⊤ := by
  refine top_le_iff.1 (((Subgraph.map_le_iff_le_comap ..).1 h).trans ⟨?_, ?_⟩)
  · rintro v ⟨u, hu, huv⟩
    exact f.injective huv ▸ hu
  · rintro v w ⟨-, a, b, hab, ha, hb⟩
    exact f.injective ha ▸ f.injective hb ▸ hab

variable [Fintype V] [Fintype W]

-- Every graph on `R(G, H)` vertices contains `G` or has a complement containing `H`.
private theorem isContained_or_isContained_compl (G : SimpleGraph V) (H : SimpleGraph W)
    (C : SimpleGraph (Fin (graphPairRamsey G H))) : G ⊑ C ∨ H ⊑ Cᶜ := by
  obtain ⟨N, hN⟩ := Combinatorics.RamseyErdosLowerBound.exists_classicalRamsey
    (Fintype.card V) (Fintype.card W)
  exact Nat.sInf_mem (s := {N | ∀ C : SimpleGraph (Fin N), G ⊑ C ∨ H ⊑ Cᶜ}) ⟨N, fun C => (hN C).imp
    (.trans (.trans ⟨(G.overFinIso rfl).toCopy⟩ (.of_le le_top)))
    (.trans (.trans ⟨(H.overFinIso rfl).toCopy⟩ (.of_le le_top)))⟩ C

-- A graph contained in a Ramsey size linear graph is Ramsey size linear.
private theorem isRamseySizeLinear_of_isContained {G : SimpleGraph V} {G' : SimpleGraph W}
    (h : G ⊑ G') (hG' : G'.IsRamseySizeLinear) : G.IsRamseySizeLinear := by
  obtain ⟨c, hc, hb⟩ := hG'
  refine ⟨c, hc, fun n H _ hH => le_trans (Nat.cast_le.2 (Nat.sInf_le fun C => ?_)) (hb n H hH)⟩
  exact (isContained_or_isContained_compl G' H C).imp_left h.trans

private theorem isRamseySizeLinear_of_isTree {T : SimpleGraph V} (hT : T.IsTree) :
    T.IsRamseySizeLinear := by
  classical
  have := hT.connected.nonempty
  refine ⟨2 * Fintype.card V, by positivity, fun n H _ hH => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : graphPairRamsey T H = 0 := Nat.sInf_eq_zero.2 (.inl fun _ => .inr .of_isEmpty)
    rw [h, Nat.cast_zero]
    positivity
  have h1 : graphPairRamsey T H ≤ graphPairRamsey T (completeGraph (Fin n)) :=
    Nat.sInf_le fun C => (isContained_or_isContained_compl T _ C).imp_right (.trans (.of_le le_top))
  rw [hT.graphPairRamsey_completeGraph n hn] at h1
  have h2 : (n - 1) * (Fintype.card V - 1) < n * Fintype.card V :=
    Nat.mul_lt_mul_of_lt_of_le (Nat.sub_lt hn one_pos) (Nat.sub_le _ _) Fintype.card_pos
  have h3 : n ≤ 2 * H.edgeSet.ncard := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, ← sum_degrees_eq_twice_card_edges]
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun v => H.degree v) 1 (fun v _ => hH v)
  calc (graphPairRamsey T H : ℝ) ≤ (2 * H.edgeSet.ncard * Fintype.card V : ℕ) := by
        exact_mod_cast h1.trans (h2.trans_le (Nat.mul_le_mul_right _ h3))
    _ = _ := by push_cast; ring

private theorem isRamseySizeLinear_of_isAcyclic {F : SimpleGraph V} (hF : F.IsAcyclic) :
    F.IsRamseySizeLinear := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact isRamseySizeLinear_of_isContained .of_isEmpty
      (isRamseySizeLinear_of_isTree (T := (⊤ : SimpleGraph (Fin 1))) .of_subsingleton)
  · obtain ⟨T, hFT, -, hT⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hF
    exact isRamseySizeLinear_of_isContained (.of_le hFT) (isRamseySizeLinear_of_isTree hT)

private theorem card_embedding_fin_le (V : Type*) [Fintype V] (N : ℕ) :
    (Fintype.card (V ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ Fintype.card V := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  exact_mod_cast Nat.descFactorial_le_pow N _

-- First moment bound: `N ^ v(G) * p ^ e(G) + N ^ v(H) * (1 - p) ^ e(H) < 1` implies `N < R(G, H)`.
private theorem lt_graphPairRamsey (G : SimpleGraph V) (H : SimpleGraph W) (N : ℕ) (p : I)
    (h : (N : ℝ) ^ Fintype.card V * (p : ℝ) ^ G.edgeSet.ncard +
      (N : ℝ) ^ Fintype.card W * (1 - p : ℝ) ^ H.edgeSet.ncard < 1) :
    N < graphPairRamsey G H := by
  classical
  let μ := randomSubsetLaw fun _ : Sym2 (Fin N) => p
  let bad : Set (Sym2 (Fin N) → Bool) :=
    (⋃ f : V ↪ Fin N, containsEvent (G.edgeFinset.map f.sym2Map)) ∪
      ⋃ f : W ↪ Fin N, avoidEvent (H.edgeFinset.map f.sym2Map)
  have hbad : μ.real bad < 1 := by
    refine ((measureReal_union_le _ _).trans (add_le_add ?_ ?_)).trans_lt h
    · refine (measureReal_iUnion_fintype_le _).trans ?_
      simp only [μ, randomSubsetLaw_real_containsEvent, Finset.prod_const, Finset.card_map,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
      exact mul_le_mul_of_nonneg_right (card_embedding_fin_le V N) (pow_nonneg p.2.1 _)
    · refine (measureReal_iUnion_fintype_le _).trans ?_
      simp only [μ, randomSubsetLaw_real_avoidEvent, Finset.prod_const, Finset.card_map,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
      exact mul_le_mul_of_nonneg_right (card_embedding_fin_le W N)
        (pow_nonneg (sub_nonneg.2 p.2.2) _)
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ bad := by
    by_contra! hall
    rw [Set.eq_univ_of_forall hall, probReal_univ] at hbad
    exact hbad.false
  by_contra! hle
  obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := pairRamsey_mono hle (isContained_or_isContained_compl G H)
    (fromEdgeSet {e | ω e = true})
  · refine hω (.inl (Set.mem_iUnion.2 ⟨f.toEmbedding, fun e he => ?_⟩))
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_map.1 he
    exact ((fromEdgeSet_adj _).1 (f.toHom.map_adj ((mem_edgeSet _).1 (mem_edgeFinset.1 hxy)))).1
  · refine hω (.inr (Set.mem_iUnion.2 ⟨f.toEmbedding, fun e he => ?_⟩))
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_map.1 he
    have hadj := f.toHom.map_adj ((mem_edgeSet _).1 (mem_edgeFinset.1 hxy))
    rw [compl_adj, fromEdgeSet_adj] at hadj
    exact Bool.eq_false_iff.2 fun h => hadj.2 ⟨h, hadj.1⟩

private theorem ncard_edgeSet_top (m : ℕ) :
    (⊤ : SimpleGraph (Fin (2 * m + 1))).edgeSet.ncard = (2 * m + 1) * m := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_left_comm,
    Nat.mul_div_cancel_left _ two_pos]

-- The first moment bound for `N = 8 ^ k`, `p = 1 / 2 ^ k`, a graph with `v` vertices and `e > 3 v`
-- edges, and the complete graph on `2 m + 1` vertices.
private theorem first_moment_lt_one {v e k m : ℕ} (hk : 1 ≤ k) (h : 3 * v < e)
    (hm : m = 2 ^ k * (3 * k + 1)) :
    (((2 ^ k) ^ 3 : ℕ) : ℝ) ^ v * (1 / 2 ^ k : ℝ) ^ e +
      (((2 ^ k) ^ 3 : ℕ) : ℝ) ^ (2 * m + 1) * (1 - 1 / 2 ^ k : ℝ) ^ ((2 * m + 1) * m) < 1 := by
  have hn : 2 ≤ 2 * m + 1 := by
    have : 0 < m := hm ▸ Nat.mul_pos (by positivity) (Nat.succ_pos _)
    omega
  generalize 2 * m + 1 = n at hn ⊢
  have hq : (2 : ℝ) ≤ 2 ^ k := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hk
  have hq0 : (0 : ℝ) < 2 ^ k := by positivity
  have hq1 : (1 : ℝ) / 2 ^ k ≤ 1 := (div_le_one hq0).2 (by linarith)
  have h1 : (((2 ^ k) ^ 3 : ℕ) : ℝ) ^ v * (1 / 2 ^ k : ℝ) ^ e ≤ 1 / 2 := by
    calc _ ≤ ((2 ^ k : ℝ) ^ 3) ^ v * (1 / 2 ^ k : ℝ) ^ (3 * v + 1) := by
          push_cast
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one (by positivity) hq1 h
      _ = 1 / 2 ^ k := by
          rw [← pow_mul, pow_succ, ← mul_assoc, ← mul_pow, mul_one_div_cancel hq0.ne', one_pow,
            one_mul]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hq
  have h2 : (1 - 1 / 2 ^ k : ℝ) ^ 2 ^ k ≤ 1 / 2 := by
    have := Real.one_sub_div_pow_le_exp_neg (n := 2 ^ k) (t := 1) (by push_cast; linarith)
    push_cast at this
    exact this.trans Real.exp_neg_one_lt_half.le
  have h3 : (((2 ^ k) ^ 3 : ℕ) : ℝ) ^ n * (1 - 1 / 2 ^ k : ℝ) ^ (n * m) ≤ (1 / 2) ^ 2 := by
    calc _ = ((2 : ℝ) ^ (3 * k) * ((1 - 1 / 2 ^ k : ℝ) ^ 2 ^ k) ^ (3 * k + 1)) ^ n := by
          rw [hm]
          push_cast
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 2 <;> ring
      _ ≤ ((2 : ℝ) ^ (3 * k) * (1 / 2) ^ (3 * k + 1)) ^ n := by
          have := sub_nonneg.2 hq1
          gcongr
      _ = (1 / 2) ^ n := by
          rw [pow_succ, ← mul_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, one_mul]
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  linarith

-- A graph with more than three edges per vertex is not Ramsey size linear.
private theorem not_isRamseySizeLinear_of_lt {G : SimpleGraph V}
    (h : 3 * Nat.card V < G.edgeSet.ncard) : ¬ G.IsRamseySizeLinear := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  rintro ⟨c, hc, hG⟩
  obtain ⟨k, hk, hkc⟩ := ((Filter.eventually_ge_atTop 1).and
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).eventually
      (gt_mem_nhds (show 0 < 1 / (48 * c) by positivity)))).exists
  have hq : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_lt_div_iff₀ hq (by positivity), one_mul] at hkc
  obtain ⟨m, hmk⟩ : ∃ m, m = 2 ^ k * (3 * k + 1) := ⟨_, rfl⟩
  have hm : 1 ≤ m := hmk ▸ Nat.mul_pos (by positivity) (Nat.succ_pos _)
  have hlt := lt_graphPairRamsey G (⊤ : SimpleGraph (Fin (2 * m + 1))) ((2 ^ k) ^ 3)
    ⟨1 / 2 ^ k, by positivity, (div_le_one hq).2 (one_le_pow₀ one_le_two)⟩ (by
      rw [ncard_edgeSet_top, Fintype.card_fin]
      exact first_moment_lt_one hk h hmk)
  have hR := hG (2 * m + 1) ⊤ fun v => by
    rw [complete_graph_degree, Fintype.card_fin]; omega
  rw [ncard_edgeSet_top] at hR
  have h1 : ((2 : ℝ) ^ k) ^ 3 < c * ((2 * m + 1) * m) := by
    refine lt_of_lt_of_le ?_ (hR.trans_eq (by push_cast; ring))
    exact_mod_cast hlt
  have h2 : c * ((2 * m + 1) * m) ≤ ((2 : ℝ) ^ k) ^ 2 * (k ^ 2 * (48 * c)) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm2 : (m : ℝ) ≤ 2 ^ k * (4 * k) := by
      rw [hmk]; push_cast; gcongr; linarith
    calc c * ((2 * m + 1) * m) ≤ c * ((3 * m) * m) := by gcongr; linarith
      _ = 3 * c * m ^ 2 := by ring
      _ ≤ 3 * c * (2 ^ k * (4 * k)) ^ 2 := by gcongr
      _ = _ := by ring
  have h3 : ((2 : ℝ) ^ k) ^ 2 * (k ^ 2 * (48 * c)) < (2 ^ k) ^ 2 * 2 ^ k :=
    mul_lt_mul_of_pos_left hkc (by positivity)
  exact absurd (h1.trans_le h2) (not_lt.2 (h3.le.trans_eq (pow_succ _ 2).symm))

-- A graph of chromatic number at least `8` has a subgraph with more than three edges per vertex.
private theorem exists_dense_subgraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : 8 ≤ G.chromaticNumber) :
    ∃ K : G.Subgraph, 3 * Nat.card K.verts < K.coe.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have hdeg : ¬ G.IsDegenerate 6 := fun h => by
    have := hG.trans h.chromaticNumber_le
    norm_num at this
  simp only [IsDegenerate, IsDegenerateOn, not_forall, not_exists, not_and, not_le] at hdeg
  obtain ⟨S, ⟨v, hv⟩, -, hS⟩ := hdeg
  have hd (w : S) : 7 ≤ (G.induce S).degree w := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (hS w w.2).trans_le (Set.ncard_le_ncard ?_ (Set.toFinite _))
    rintro x ⟨hx, hxS⟩
    exact ⟨⟨x, hxS⟩, hx, rfl⟩
  have h : 3 * Nat.card S < (G.induce S).edgeSet.ncard := by
    have hsum := Finset.card_nsmul_le_sum Finset.univ _ 7 fun w _ => hd w
    have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨⟨v, hv⟩⟩
    rw [sum_degrees_eq_twice_card_edges, Finset.card_univ, smul_eq_mul] at hsum
    rw [Nat.card_eq_fintype_card, ← coe_edgeFinset, Set.ncard_coe_finset]
    omega
  rw [induce_eq_coe_induce_top] at h
  exact ⟨(⊤ : G.Subgraph).induce S, h⟩

/--
Resolved true: Wigderson proved that there are infinitely many graphs that are not Ramsey size
linear while each of their proper subgraphs is (the proof is not explicit; `K₄` remains the only
known example); Erdős Problems lists Problem #79 as proved. Source: T. F. Bloom, Erdős
Problems, Problem #79 (status PROVED); resolution: Y. Wigderson,
Infinitely many minimally non-Ramsey size-linear graphs, arXiv:2409.05931 (2024), Theorem 1: there
exist infinitely many graphs G which are not Ramsey size-linear but every proper subgraph of G is
Ramsey size-linear, answering the question of Erdős, Faudree, Rousseau and Schelp,
https://arxiv.org/abs/2409.05931.
-/
theorem infinitelyManyMinimalNonRamseySizeLinear_holds :
    infinitelyManyMinimalNonRamseySizeLinear := by
  classical
  intro N
  obtain ⟨V, _, _, G, hg, hχ⟩ :=
    Combinatorics.SimpleGraph.ErdosGirthChromaticWanted.erdos_high_girth_chromatic 8 (max N 3)
      (le_max_right N 3)
  obtain ⟨K, hK⟩ := exists_dense_subgraph (G := G) hχ
  obtain ⟨M, hM⟩ := exists_minimal_of_wellFoundedLT
    (fun H : G.Subgraph => ¬ H.coe.IsRamseySizeLinear) ⟨K, not_isRamseySizeLinear_of_lt hK⟩
  have hcyc : ¬ M.coe.IsAcyclic := fun h => hM.prop (isRamseySizeLinear_of_isAcyclic h)
  let e := M.coe.overFinIso rfl
  refine ⟨_, ?_, M.coe.overFin rfl,
    fun h => hM.prop (isRamseySizeLinear_of_isContained ⟨e.toCopy⟩ h), fun H hH => ?_⟩
  · obtain ⟨v, c, hc, hlen⟩ := exists_girth_eq_length.2 hcyc
    rw [← Nat.card_eq_fintype_card]
    calc N ≤ max N 3 := le_max_left N 3
      _ ≤ G.girth := hg
      _ ≤ M.coe.girth := M.coe_isContained.girth_le hcyc
      _ = c.length := hlen
      _ ≤ Nat.card M.verts := hc.length_le_natCard
  · by_contra hbad
    let f : Copy (M.coe.overFin rfl) G := M.coeCopy.comp e.symm.toCopy
    have hf : Subgraph.map f.toHom ⊤ = M := by
      rw [show f.toHom = M.hom.comp e.symm.toHom from rfl, Subgraph.map_comp,
        Subgraph.map_iso_top, Subgraph.map_hom_top]
    exact hH (eq_top_of_map_top_le f (hf.trans_le (hM.le_of_le
      (fun h => hbad (isRamseySizeLinear_of_isContained ⟨(f.isoSubgraphMap H).toCopy⟩ h))
      ((Subgraph.map_mono le_top).trans_eq hf))))

end MathlibExt.GraphTheory.MinimalNonRamseySizeLinearErdosProblem79Wanted
