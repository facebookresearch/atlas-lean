/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlantedClique
import MathlibExt.Combinatorics.SimpleGraph.PlantedCliqueOutsideDegrees
import all MathlibExt.Combinatorics.SimpleGraph.PlantedCliqueSeedNeighborhood
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Uniqueness of the planted clique

A competing clique either has too many neighbors in the planted set at some outside vertex,
or contains a large clique entirely outside the set. For the first event we use the outside
degree estimate; for the second we count cliques in an induced fair random graph. The bounds
depend only on the graph order and the size of the planted set, not its location.
-/

open MeasureTheory ProbabilityTheory Filter unitInterval
open scoped Topology ENNReal

namespace SimpleGraph

attribute [local instance] SimpleGraph.graphSingleton

namespace PlantedUniqueness

private noncomputable abbrev law {n : ℕ} (S : Finset (Fin n)) :=
  ((plantedCliqueModel n).conditionalLaw S).toMeasure

-- Restriction to a set disjoint from the plant leaves the fair graph law unchanged.
private lemma outside_clique_prob {n : ℕ} (S T : Finset (Fin n)) (hd : Disjoint T S) :
    (law S).real {G | G.IsClique (T : Set (Fin n))} = (1 / 2 : ℝ) ^ T.card.choose 2 := by
  classical
  let U := (T : Set (Fin n))
  let f (G : SimpleGraph (Fin n)) := G.induce U
  have hev : {G : SimpleGraph (Fin n) | G.IsClique U} = f ⁻¹' {⊤} := by
    ext G
    exact G.induce_eq_top.symm
  have hforce : forceClique {u : U | (u : Fin n) ∈ S} = id := by
    funext G
    ext u v
    simp [forceClique_adj, Finset.disjoint_left.mp hd u.property]
  have hmap : (law S).map f = binomialRandom U fair := by
    rw [show (law S).map f = _ from plantedMeasure_induce S T, hforce, Measure.map_id]
  change (law S).real {G | G.IsClique U} = _
  rw [hev, ← map_measureReal_apply (measurable_of_finite f) (measurableSet_singleton _), hmap,
    measureReal_def, binomialRandom_singleton]
  have hE : (⊤ : SimpleGraph U).edgeSet.ncard = T.card.choose 2 := by
    rw [← Set.fintypeCard_eq_ncard, card_edgeSet, card_edgeFinset_top_eq_card_choose_two]
    simp [U]
  rw [hE]
  simp [U, Nat.card_eq_fintype_card, fair]

-- Split any different clique of size at least |S| according to how many of its vertices
-- are in S. In the second case keep r of its outside vertices.
private lemma competitor_split {n r : ℕ} (S Q : Finset (Fin n)) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hQ : G.IsClique (Q : Set (Fin n))) (hne : Q ≠ S)
    (hsize : S.card ≤ Q.card) (hr : 8 * r ≤ 3 * S.card) :
    (∃ v ∉ S, (5 / 8 : ℝ) * S.card < ((S.filter (G.Adj v)).card : ℝ)) ∨
    ∃ T ∈ Sᶜ.powersetCard r, G.IsClique (T : Set (Fin n)) := by
  classical
  obtain ⟨v, hvQ, hvS⟩ : ∃ v ∈ Q, v ∉ S := by
    by_contra! hh
    exact hne (Finset.eq_of_subset_of_card_le hh hsize)
  have hsub : Q ∩ S ⊆ S.filter (G.Adj v) := by
    intro w hw
    obtain ⟨hwQ, hwS⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_filter.mpr ⟨hwS, hQ hvQ hwQ (fun he => hvS (he ▸ hwS))⟩
  by_cases h : 5 * S.card < 8 * (Q ∩ S).card
  · left
    refine ⟨v, hvS, ?_⟩
    have ht := h.trans_le (Nat.mul_le_mul_left 8 (Finset.card_le_card hsub))
    have ht' : (5 : ℝ) * S.card < 8 * (S.filter (G.Adj v)).card := by exact_mod_cast ht
    linarith
  · right
    have := Finset.card_sdiff_add_card_inter Q S
    obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (s := Q \ S) (show r ≤ _ by omega)
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_compl.mpr
      (Finset.mem_sdiff.mp (hT hx)).2, hc⟩, ?_⟩
    exact IsClique.subset (fun x hx => (Finset.mem_sdiff.mp (hT hx)).1) hQ

private def success {n : ℕ} (S : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | G.IsClique (S : Set (Fin n)) ∧
    ∀ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) → Q ≠ S → Q.card < S.card}

private lemma failure_le {n r : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (hr : 8 * r ≤ 3 * S.card) :
    (law S).real (success S)ᶜ ≤ (n : ℝ) * Real.exp (-(S.card : ℝ) / 32) +
      n.choose r * (1 / 2 : ℝ) ^ r.choose 2 := by
  classical
  let A : Set (SimpleGraph (Fin n)) :=
    {G | ∃ v ∉ S, (5 / 8 : ℝ) * S.card < ((S.filter (G.Adj v)).card : ℝ)}
  let B (T : Finset (Fin n)) : Set (SimpleGraph (Fin n)) := {G | G.IsClique (T : Set (Fin n))}
  let F := Sᶜ.powersetCard r
  have hsplit : (success S)ᶜ ∩ ((plantedCliqueModel n).conditionalLaw S).support ⊆
      A ∪ ⋃ T ∈ F, B T := by
    rintro G ⟨hf, hs⟩
    have hc := (isNClique_of_mem_plantedCliqueModel_support hs).isClique
    have hnot : ¬ ∀ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) → Q ≠ S →
        Q.card < S.card := fun h => hf ⟨hc, h⟩
    push Not at hnot
    obtain ⟨Q, hQ, hne, hsize⟩ := hnot
    rcases competitor_split S Q G hQ hne hsize hr with h | ⟨T, ht, h⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨T, ht, h⟩)
  have hB : (law S).real (⋃ T ∈ F, B T) ≤ n.choose r * (1 / 2 : ℝ) ^ r.choose 2 := by
    calc
      _ ≤ ∑ T ∈ F, (law S).real (B T) := measureReal_biUnion_finset_le F B
      _ = ∑ _ ∈ F, (1 / 2 : ℝ) ^ r.choose 2 := by
        refine Finset.sum_congr rfl fun T ht => ?_
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
        rw [← hcard]
        apply outside_clique_prob
        exact Finset.disjoint_left.mpr fun _ hx => Finset.mem_compl.mp (hsub hx)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show F.card ≤ n.choose r by
          change (Sᶜ.powersetCard r).card ≤ _
          rw [Finset.card_powersetCard]
          exact Nat.choose_le_choose _ (by simpa using Sᶜ.card_le_univ))
  calc
    _ ≤ (law S).real (A ∪ ⋃ T ∈ F, B T) :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (PMF.toMeasure_mono _ MeasurableSet.of_discrete hsplit)
    _ ≤ _ := (measureReal_union_le _ _).trans
      (add_le_add (plantedCliqueModel_outsideDegree_tail S hS) hB)

-- When k ≥ ε√n, the exponential in k dominates the factor n.
private lemma exp_tail_limit {k : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hk : ∀ᶠ (n : ℕ) in atTop, ε * Real.sqrt n ≤ k n) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-b * k n)) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (b * ε) (mul_pos hb hε)).comp hs
  apply squeeze_zero' (.of_forall fun n => by positivity) _ hlim
  filter_upwards [hk] with n hn
  simp only [Function.comp_apply, Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hn hb.le]

-- Bound the union over r-subsets by a geometric term, splitting off l powers of 1/2
-- per chosen vertex. Eventually n * (1/2)^l is itself at most 1/2.
private lemma clique_union_le {n r l : ℕ} (hl : 2 * l ≤ r - 1)
    (hn : n * (1 / 2 : ℝ) ^ l ≤ 1 / 2) :
    n.choose r * (1 / 2 : ℝ) ^ r.choose 2 ≤ (1 / 2 : ℝ) ^ r := by
  have hchoose : l * r ≤ r.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.mul_le_mul_right r hl
  calc
    _ ≤ ((n : ℝ) ^ r) * (1 / 2 : ℝ) ^ (l * r) := by
      apply mul_le_mul _ (pow_le_pow_of_le_one (by norm_num) (by norm_num) hchoose)
        (by positivity) (by positivity)
      exact_mod_cast Nat.choose_le_pow n r
    _ = (n * (1 / 2 : ℝ) ^ l) ^ r := by rw [mul_pow, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hn _

end PlantedUniqueness

open PlantedUniqueness in
/-- **Uniqueness of the planted clique.** Fix $\varepsilon>0$. For each $n$, let $G(n,1/2)$ be
the random graph on the vertex set $\{0,\dots,n-1\}$ in which each pair of distinct vertices is
an edge independently with probability $1/2$. Plant a fixed set $S_n$ of $k_n$ vertices in
$G(n,1/2)$ by adding all missing edges within $S_n$. If $k_n\ge\varepsilon\sqrt n$ for all
sufficiently large $n$, then the probability tends to $1$ that $S_n$ is a clique and every
different clique has fewer than $k_n$ vertices.

Source: N. Alon, M. Krivelevich and B. Sudakov, *Finding a large hidden clique in a random graph*,
Random Structures & Algorithms 13 (1998), [§1, p. 2 and §3, p. 8 of the authors' version](https://www.math.tau.ac.il/~nogaa/PDFS/clique3.pdf#page=2).
The paper samples the location of the planted set uniformly; the probability here is conditional
on a prescribed location. -/
public theorem plantedCliqueModel_unique_largest_clique {ε : ℝ} (hε : 0 < ε)
    (S : (n : ℕ) → Finset (Fin n)) (hS : ∀ᶠ (n : ℕ) in atTop, ε * Real.sqrt n ≤ (S n).card) :
    Tendsto (fun n => ((plantedCliqueModel n).conditionalLaw (S n)).toMeasure.real
      {G | G.IsClique (S n : Set (Fin n)) ∧ ∀ Q : Finset (Fin n),
        G.IsClique (Q : Set (Fin n)) → Q ≠ S n → Q.card < (S n).card}) atTop (𝓝 1) := by
  classical
  let k (n : ℕ) := (S n).card
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hk : Tendsto k atTop atTop :=
    tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _ hS (hs.const_mul_atTop hε))
  have hr : Tendsto (fun n => k n / 4) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by decide)).comp hk
  have hexp := exp_tail_limit hε hS (b := (1 / 32 : ℝ)) (by norm_num)
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num)).comp hr
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (exp_tail_limit hε hS (b := Real.log 2 / 32) (by positivity)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hfail : Tendsto (fun n => (law (S n)).real (success (S n))ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
      (by simpa only [add_zero, Function.comp_apply] using hexp.add hp)
    filter_upwards [hk.eventually_ge_atTop 32, hsmall] with n h32 hn
    change (n : ℝ) * Real.exp (-(Real.log 2 / 32) * k n) < 1 / 2 at hn
    have hkl : (k n : ℝ) ≤ 32 * (k n / 16 : ℕ) := by
      exact_mod_cast (show k n ≤ 32 * (k n / 16) by omega)
    have hhalf : (1 / 2 : ℝ) ^ (k n / 16) ≤ Real.exp (-(Real.log 2 / 32) * k n) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div],
        ← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_right hkl hlog.le]
    have hcut := clique_union_le (n := n) (r := k n / 4) (l := k n / 16) (by omega)
      ((mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg n)).trans hn.le)
    have hpos : (S n).Nonempty := Finset.card_pos.mp (show 0 < k n by omega)
    have hf := failure_le (r := k n / 4) (S n) hpos (show 8 * (k n / 4) ≤ 3 * k n by omega)
    exact hf.trans (add_le_add (by simp [div_eq_inv_mul, mul_comm, neg_mul]) hcut)
  have hsuccess := (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
  change Tendsto (fun n => (law (S n)).real (success (S n))) atTop (𝓝 1)
  refine (show Tendsto _ _ (𝓝 (1 : ℝ)) by simpa only [sub_zero] using hsuccess).congr ?_
  intro n
  rw [probReal_compl_eq_one_sub (μ := law (S n)) (s := success (S n)) MeasurableSet.of_discrete,
    sub_sub_cancel]

end SimpleGraph
