/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import MathlibExt.Probability.HoeffdingBounded


/-!
# Hoeffding threshold for clustering markers into linkage groups

Recombinant indicators, threshold cuts, and minimum spanning trees for Hamming weights.
The threshold theorem identifies the binomial law, bounds the lower tails, and equates the
partitions obtained by cutting the complete graph and a minimum spanning tree.

Source: Y. Wu, P. R. Bhat, T. J. Close and S. Lonardi, "Efficient and accurate construction of
genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008),
e1000212, Materials and Methods (clustering markers into linkage groups) and Supplementary
Text S1, Theorem 1, https://doi.org/10.1371/journal.pgen.1000212.
-/

@[expose] public section

namespace WantedExt.Biology.LinkageGroupThresholdWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The recombinant indicator for an individual is one exactly when the two genotypes differ. -/
def recombinantIndicator {Ω M : Type*} {n : ℕ} (g : M → Ω → Fin n → Bool)
    (i j : M) : Fin n → Ω → ℕ :=
  fun k ω => if g i ω k = g j ω k then 0 else 1

/-- Retain exactly the edges whose Hamming weight is strictly below the threshold. -/
def cutGraph {M : Type*} {n : ℕ} (g : M → Fin n → Bool) (T : SimpleGraph M)
    (δ : ℝ) : SimpleGraph M where
  Adj i j := T.Adj i j ∧ (hammingDist (g i) (g j) : ℝ) < δ
  symm := by
    constructor
    intro i j h
    exact ⟨T.adj_symm h.1, by simpa only [hammingDist_comm] using h.2⟩
  loopless := by
    constructor
    intro i h
    exact T.irrefl h.1

/-- Total Hamming weight, dividing the sum over ordered adjacent pairs by two. -/
noncomputable def totalWeight {M : Type*} [Fintype M] {n : ℕ}
    (g : M → Fin n → Bool) (T : SimpleGraph M) : ℝ := by
  classical
  exact (∑ i, ∑ j, if T.Adj i j then (hammingDist (g i) (g j) : ℝ) else 0) / 2

/-- A spanning tree of the complete marker graph minimizing total Hamming weight. -/
def IsMinimumSpanningTree {M : Type*} [Fintype M] {n : ℕ}
    (g : M → Fin n → Bool) (T : SimpleGraph M) : Prop :=
  T.IsTree ∧ ∀ S : SimpleGraph M, S.IsTree → totalWeight g T ≤ totalWeight g S

private lemma recombinant_sum {Ω M : Type*} {n : ℕ} (g : M → Ω → Fin n → Bool)
    (i j : M) (ω : Ω) :
    ∑ k, recombinantIndicator g i j k ω = hammingDist (g i ω) (g j ω) := by
  simp only [hammingDist, Finset.card_filter,
    recombinantIndicator, ne_eq, ite_not]

private lemma recombinant_law {Ω M : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : M → Ω → Fin n → Bool) (i j : M)
    (hind : iIndepFun (recombinantIndicator g i j) μ)
    (hlaw : ∀ k : Fin n, HasLaw (recombinantIndicator g i j k)
      (bernoulliMeasure (1 : ℕ) 0 ⟨1 / 2, by norm_num⟩) μ) :
    HasLaw (fun ω => hammingDist (g i ω) (g j ω))
      (binomial n ⟨1 / 2, by norm_num⟩) μ := by
  classical
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let Y : Fin n → Ω → Prop := fun k ω => recombinantIndicator g i j k ω = 1
  have hY : ∀ k, HasLaw (Y k) (bernoulliMeasure True False p) μ := by
    intro k
    have hm : HasLaw (fun x : ℕ => x = 1) (bernoulliMeasure True False p)
        (bernoulliMeasure (1 : ℕ) 0 p) := by
      refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
      simp [map_bernoulliMeasure]
    exact hm.fun_comp (hlaw k)
  have hj := (hind.comp (fun (_ : Fin n) (x : ℕ) => x = 1)
    (fun _ => Measurable.of_discrete)).hasLaw_infinitePi
    hY (aemeasurable_pi_iff.mpr fun k => (hY k).aemeasurable)
  have hs : HasLaw (fun ω => {k | Y k ω}) (setBernoulli (Set.univ : Set (Fin n)) p) μ := by
    have hm : HasLaw (fun f : Fin n → Prop => {k | f k})
        (setBernoulli (Set.univ : Set (Fin n)) p)
        (Measure.infinitePi fun _ : Fin n => bernoulliMeasure True False p) := by
      refine ⟨by fun_prop, ?_⟩
      simp only [setBernoulli_eq_map, Set.mem_univ]
    exact hm.fun_comp hj
  have hc := (hasLaw_map (by fun_prop : AEMeasurable Set.ncard
    (setBernoulli (Set.univ : Set (Fin n)) p))).fun_comp hs
  have heq : (setBernoulli (Set.univ : Set (Fin n)) p).map Set.ncard = binomial n p := by
    apply Measure.ext_of_measureReal_singleton
    intro k
    rw [map_ncard_setBernoulli_real_singleton (Set.finite_univ) p k,
      binomial_real_singleton]
    simp
  rw [heq] at hc
  refine hc.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Y, recombinantIndicator, ite_eq_right_iff, Nat.zero_ne_one, imp_false,
    hammingDist]
  simpa only [Finset.coe_filter, Finset.mem_univ, true_and] using
    (Set.ncard_coe_finset (Finset.univ.filter (fun k => g i ω k ≠ g j ω k))).symm

private lemma recombinant_tail {Ω M : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : M → Ω → Fin n → Bool) (i j : M)
    (hind : iIndepFun (recombinantIndicator g i j) μ)
    (hlaw : ∀ k : Fin n, HasLaw (recombinantIndicator g i j k)
      (bernoulliMeasure (1 : ℕ) 0 ⟨1 / 2, by norm_num⟩) μ)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδn : δ < (n : ℝ) / 2) :
    μ.real {ω | (hammingDist (g i ω) (g j ω) : ℝ) ≤ δ} ≤
      Real.exp (-2 * ((n : ℝ) / 2 - δ) ^ 2 / n) := by
  let Z : Fin n → Ω → ℝ := fun k ω => recombinantIndicator g i j k ω
  have hn : (0 : ℝ) < n := by linarith
  have hm : ∀ k, AEMeasurable (Z k) μ := fun k =>
    (Measurable.of_discrete : Measurable (fun x : ℕ => (x : ℝ))).comp_aemeasurable
      (hlaw k).aemeasurable
  have hz : ∀ k, ∀ᵐ ω ∂μ, Z k ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    exact Filter.Eventually.of_forall fun ω => by
      simp only [Z, recombinantIndicator]
      split_ifs <;> norm_num
  have he : ∀ k, μ[Z k] = (1 / 2 : ℝ) := by
    intro k
    have h := (hlaw k).integral_comp (by fun_prop : AEStronglyMeasurable
      (fun x : ℕ => (x : ℝ)) (bernoulliMeasure (1 : ℕ) 0 ⟨1 / 2, by norm_num⟩))
    simpa [Z, Function.comp_def, integral_bernoulliMeasure] using h
  have ht : 0 ≤ 1 / 2 - δ / (n : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hn]
    linarith
  have hindZ : iIndepFun Z μ :=
    hind.comp (fun (_ : Fin n) (x : ℕ) => (x : ℝ)) (fun _ => Measurable.of_discrete)
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le
    hindZ hm hz ht
  have hs : ∀ ω, (∑ k, Z k ω) = (hammingDist (g i ω) (g j ω) : ℝ) := by
    intro ω
    simpa only [Z, Nat.cast_sum] using congrArg (fun x : ℕ => (x : ℝ))
      (recombinant_sum g i j ω)
  have havg : (1 / n : ℝ) * (n * (1 / 2)) = 1 / 2 := by
    field_simp
  have hset : {ω | (1 / n : ℝ) * ∑ k, Z k ω - (1 / n : ℝ) * ∑ k, μ[Z k] ≤
      -(1 / 2 - δ / n)} = {ω | (hammingDist (g i ω) (g j ω) : ℝ) ≤ δ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hs, he, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, havg]
    rw [one_div, ← div_eq_inv_mul]
    constructor
    · intro hx
      exact (div_le_div_iff_of_pos_right hn).mp (by linarith)
    · intro hx
      have hx' := (div_le_div_iff_of_pos_right hn).mpr hx
      linarith
  rw [hset] at h
  refine h.trans_eq ?_
  congr 1
  field_simp
  ring

private lemma totalWeight_edge {M : Type*} [Fintype M] {n : ℕ}
    (g : M → Fin n → Bool) {x y : M} (hxy : x ≠ y) :
    totalWeight g (SimpleGraph.edge x y) = (hammingDist (g x) (g y) : ℝ) := by
  classical
  let : DecidableRel (SimpleGraph.edge x y).Adj := fun _ _ => Classical.propDecidable _
  have hfx : ∀ s, (SimpleGraph.edge x y).Adj x s ↔ s = y := by
    intro s
    rw [SimpleGraph.edge_adj]
    grind
  have hfy : ∀ s, (SimpleGraph.edge x y).Adj y s ↔ s = x := by
    intro s
    rw [SimpleGraph.edge_adj]
    grind
  have hrow : ∀ r, (∑ s, if (SimpleGraph.edge x y).Adj r s then
      (hammingDist (g r) (g s) : ℝ) else 0) =
      (if r = x then (hammingDist (g x) (g y) : ℝ) else 0) +
      (if r = y then (hammingDist (g y) (g x) : ℝ) else 0) := by
    intro r
    by_cases hrx : r = x
    · subst r
      simp [hfx, hxy]
    · by_cases hry : r = y
      · subst r
        simp [hfy, Ne.symm hxy]
      · simp [SimpleGraph.edge_adj, hrx, hry]
  change (∑ r, ∑ s, if (SimpleGraph.edge x y).Adj r s then
    (hammingDist (g r) (g s) : ℝ) else 0) / 2 = _
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun r _ => hrow r)
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hammingDist_comm (g y) (g x)]
  ring

private lemma totalWeight_exchange {M : Type*} [Fintype M] {n : ℕ}
    (g : M → Fin n → Bool) (T : SimpleGraph M) {x y a b : M}
    (hxy : T.Adj x y) (hab : a ≠ b) (hnew : ¬T.Adj a b) :
    totalWeight g (T.deleteEdges {s(x, y)} ⊔ SimpleGraph.edge a b) =
      totalWeight g T - (hammingDist (g x) (g y) : ℝ) + hammingDist (g a) (g b) := by
  classical
  let : DecidableRel (SimpleGraph.edge x y).Adj := fun _ _ => Classical.propDecidable _
  let : DecidableRel (SimpleGraph.edge a b).Adj := fun _ _ => Classical.propDecidable _
  let : DecidableRel (T.deleteEdges {s(x, y)} ⊔ SimpleGraph.edge a b).Adj :=
    fun _ _ => Classical.propDecidable _
  have hdel : ∀ r s, (T.deleteEdges {s(x, y)}).Adj r s ↔
      T.Adj r s ∧ ¬(SimpleGraph.edge x y).Adj r s := by
    intro r s
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.edge_adj,
      Sym2.eq_iff]
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨h, fun he => hn he.1⟩
    · rintro ⟨h, hn⟩
      exact ⟨h, fun he => hn ⟨he, h.ne⟩⟩
  have hdis : ∀ r s, (SimpleGraph.edge a b).Adj r s → ¬T.Adj r s := by
    intro r s h hT
    rcases (SimpleGraph.edge_adj a b r s).mp h with ⟨h | h, _⟩
    · rcases h with ⟨rfl, rfl⟩
      exact hnew hT
    · rcases h with ⟨rfl, rfl⟩
      exact hnew hT.symm
  have hle : SimpleGraph.edge x y ≤ T :=
    (SimpleGraph.edge_le_iff T).mpr (Or.inr hxy)
  have hp : ∀ r s,
      (if (T.deleteEdges {s(x, y)} ⊔ SimpleGraph.edge a b).Adj r s then
        (hammingDist (g r) (g s) : ℝ) else 0) =
      (if T.Adj r s then (hammingDist (g r) (g s) : ℝ) else 0) -
      (if (SimpleGraph.edge x y).Adj r s then (hammingDist (g r) (g s) : ℝ) else 0) +
      (if (SimpleGraph.edge a b).Adj r s then (hammingDist (g r) (g s) : ℝ) else 0) := by
    intro r s
    have h₁ := hdis r s
    have h₂ := hle (v := r) (w := s)
    by_cases hT : T.Adj r s <;>
      by_cases hE : (SimpleGraph.edge x y).Adj r s <;>
      by_cases hN : (SimpleGraph.edge a b).Adj r s <;>
      simp_all only [SimpleGraph.sup_adj, and_self, not_true_eq_false,
        and_false, false_and, not_false_eq_true, or_self, false_or,
        or_false, ite_true, ite_false, sub_self, zero_add, sub_zero, add_zero]
  rw [← totalWeight_edge g hxy.ne, ← totalWeight_edge g hab]
  unfold totalWeight
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun r _ => Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun s _ => hp r s))
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma mst_cut_reachable {M : Type*} [Fintype M] {n : ℕ}
    (g : M → Fin n → Bool) (T : SimpleGraph M) (hT : IsMinimumSpanningTree g T)
    (δ : ℝ) {a b : M} (hab : a ≠ b) (hw : (hammingDist (g a) (g b) : ℝ) < δ) :
    (cutGraph g T δ).Reachable a b := by
  classical
  by_contra hn
  have hnew : ¬T.Adj a b := fun h => hn (SimpleGraph.Adj.reachable ⟨h, hw⟩)
  obtain ⟨p, hp⟩ := hT.1.connected.exists_isPath a b
  let C : Set M := {v | (cutGraph g T δ).Reachable a v}
  obtain ⟨⟨⟨x, y⟩, hxy⟩, hd, hx, hy⟩ :=
    p.exists_boundary_dart C (SimpleGraph.Reachable.refl a) hn
  have hheavy : δ ≤ (hammingDist (g x) (g y) : ℝ) := by
    by_contra hh
    exact hy (hx.trans (SimpleGraph.Adj.reachable ⟨hxy, lt_of_not_ge hh⟩))
  have he : s(x, y) ∈ p.edges := by
    simpa only [SimpleGraph.Walk.edges_eq_map_darts, SimpleGraph.Dart.edge_mk] using
      List.mem_map_of_mem (f := SimpleGraph.Dart.edge) hd
  let F := T.deleteEdges {s(x, y)}
  have hnF : ¬F.Reachable a b := by
    intro hr
    obtain ⟨q, hq⟩ := hr.exists_isPath
    have hpath : (⟨q.mapLe (T.deleteEdges_le {s(x, y)}),
        hq.mapLe (T.deleteEdges_le {s(x, y)})⟩ : T.Path a b) = ⟨p, hp⟩ :=
      (hT.1.isAcyclic.subsingleton_path a b).elim _ _
    have hqe : s(x, y) ∈ q.edges := by
      have heq := congrArg (fun r : T.Path a b => r.val.edges) hpath
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at heq
      rwa [heq]
    have hmem := q.edges_subset_edgeSet hqe
    simp only [F, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
      Set.mem_singleton_iff, not_true_eq_false, and_false] at hmem
  let S := F ⊔ SimpleGraph.edge a b
  have hacyc : S.IsAcyclic :=
    (SimpleGraph.IsAcyclic.anti (T.deleteEdges_le {s(x, y)})
      hT.1.isAcyclic).sup_edge_of_not_reachable hnF
  have hdis : Disjoint F.edgeSet {s(a, b)} := by
    apply Set.disjoint_singleton_right.mpr
    intro h
    have he : s(a, b) ∈ T.edgeSet :=
      SimpleGraph.edgeSet_mono (T.deleteEdges_le {s(x, y)}) h
    exact hnew (by simpa using he)
  have hcard : S.edgeSet.ncard = T.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hab,
      Set.ncard_union_eq hdis, Set.ncard_singleton]
    change (T.deleteEdges {s(x, y)}).edgeSet.ncard + 1 = T.edgeSet.ncard
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_add_one (by simpa using hxy : s(x, y) ∈ T.edgeSet)
  have htree : S.IsTree :=
    SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr
      ⟨hacyc, by rw [hcard]; exact hT.1.ncard_edgeSet_add_one⟩
  have hmin := hT.2 S htree
  rw [totalWeight_exchange g T hxy hab hnew] at hmin
  linarith

private lemma mst_cut_partition {M : Type*} [Fintype M] {n : ℕ}
    (g : M → Fin n → Bool) (T : SimpleGraph M) (hT : IsMinimumSpanningTree g T)
    (δ : ℝ) (a b : M) :
    (cutGraph g (⊤ : SimpleGraph M) δ).connectedComponentMk a =
      (cutGraph g (⊤ : SimpleGraph M) δ).connectedComponentMk b ↔
    (cutGraph g T δ).connectedComponentMk a = (cutGraph g T δ).connectedComponentMk b := by
  rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a c b h p ih =>
      exact (mst_cut_reachable g T hT δ (by simpa only [SimpleGraph.top_adj] using h.1)
        h.2).trans ih
  · intro h
    have hle : cutGraph g T δ ≤ cutGraph g (⊤ : SimpleGraph M) δ :=
      fun _ _ h => ⟨by simpa only [SimpleGraph.top_adj] using h.1.ne, h.2⟩
    exact h.mono hle

/-- In a doubled-haploid population, the different-linkage-group model consists of independent
Bernoulli-half recombinant indicators. `HasLaw` includes almost-everywhere measurability.
The recombinant count is the Hamming distance of the two Boolean genotype rows and has the
binomial law with parameters `n` and `1/2`. For `0 ≤ δ < n/2`, its non-strict lower tail is at
most `exp (-2 * (n/2 - δ)^2 / n)`. If `0 < ε` and `-2 * (n/2 - δ)^2 / n = log ε`, then the
probability that the Hamming distance is strictly below `δ` is at most `ε`.
The admissible threshold implies a positive population size; no threshold existence is asserted.

For a finite set of markers, clustering takes connected components after deleting edges of
weight at least `δ`. Cutting any minimum spanning tree at the same threshold gives the same
partition. This is a pairwise error guarantee, with no assertion of perfect linkage recovery.

Source: Y. Wu, P. R. Bhat, T. J. Close and S. Lonardi, "Efficient and accurate construction of
genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008),
e1000212, Materials and Methods (clustering markers into linkage groups) and Supplementary
Text S1, Theorem 1, https://doi.org/10.1371/journal.pgen.1000212. -/
public theorem hoeffding_linkage_threshold {Ω M : Type*} [MeasurableSpace Ω]
    [Fintype M] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (g : M → Ω → Fin n → Bool) (i j : M)
    (h_indep : iIndepFun (recombinantIndicator g i j) μ)
    (h_bernoulli : ∀ k : Fin n, HasLaw (recombinantIndicator g i j k)
      (bernoulliMeasure (1 : ℕ) 0 ⟨1 / 2, by norm_num⟩) μ)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδn : δ < (n : ℝ) / 2) :
    HasLaw (fun ω => hammingDist (g i ω) (g j ω))
      (binomial n ⟨1 / 2, by norm_num⟩) μ ∧
    μ.real {ω | (hammingDist (g i ω) (g j ω) : ℝ) ≤ δ} ≤
      Real.exp (-2 * ((n : ℝ) / 2 - δ) ^ 2 / n) ∧
    (∀ ε : ℝ, 0 < ε → -2 * ((n : ℝ) / 2 - δ) ^ 2 / n = Real.log ε →
      μ.real {ω | (hammingDist (g i ω) (g j ω) : ℝ) < δ} ≤ ε) ∧
    (∀ (ω : Ω) (T : SimpleGraph M), IsMinimumSpanningTree (fun a => g a ω) T →
      ∀ a b : M,
        ((cutGraph (fun c => g c ω) (⊤ : SimpleGraph M) δ).connectedComponentMk a =
          (cutGraph (fun c => g c ω) (⊤ : SimpleGraph M) δ).connectedComponentMk b) ↔
        ((cutGraph (fun c => g c ω) T δ).connectedComponentMk a =
          (cutGraph (fun c => g c ω) T δ).connectedComponentMk b))
    := by
  have hlaw := recombinant_law μ g i j h_indep h_bernoulli
  have htail := recombinant_tail μ g i j h_indep h_bernoulli δ hδ₀ hδn
  refine ⟨hlaw, htail, ?_, ?_⟩
  · intro ε hε he
    calc
      _ ≤ μ.real {ω | (hammingDist (g i ω) (g j ω) : ℝ) ≤ δ} :=
        measureReal_mono (s₁ := {ω | (hammingDist (g i ω) (g j ω) : ℝ) < δ})
          (s₂ := {ω | (hammingDist (g i ω) (g j ω) : ℝ) ≤ δ})
          (fun ω (h : (hammingDist (g i ω) (g j ω) : ℝ) < δ) => h.le)
      _ ≤ _ := htail
      _ = ε := by rw [he, Real.exp_log hε]
  · intro ω T hT a b
    exact mst_cut_partition (fun c => g c ω) T hT δ a b

end WantedExt.Biology.LinkageGroupThresholdWanted
