/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.WeightedSplitRestriction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.MeasureTheory.Measure.PiWithDensity
import MathlibExt.InformationTheory.MeasurePinsker
public import MathlibExt.Probability.Concentration.FiniteLikelihood
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# What quartet coverage can and cannot identify

We use the pendant-inclusive BHV convention of Dinh and Ho, so the unrooted tripod is one
Euclidean orthant, not the single point obtained by forgetting all pendant lengths. Its
restriction to a pair has one edge, whose length is the sum of the two incident lengths.
The observation model below uses actual continuous branch lengths. Every subset has a law,
including subsets never sampled. The two parameter points have the same topology, not two
different unrooted binary topologies on three leaves.

Sources: V. Dinh and L. S. T. Ho, *Convergence of maximum likelihood supertree reconstruction*,
AIMS Mathematics 6 (2021), 8854–8867, doi:10.3934/math.2021513, §§2–3. The three-taxon
example and its two-bin densities are derived here, not asserted in the paper.
-/

@[expose] public section

namespace Phylogenetics.Supertree

open MeasureTheory Filter
open Finset (univ range sum_nonneg sum_le_sum)
open Set (Icc Ioc Iic)
open scoped ENNReal Topology

/-- The number of the first `k` loci whose leaf set contains `q`.
Hypotheses: the taxon type has decidable equality; `L` is a sequence of finite leaf sets.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, Assumption 2.1. -/
def coverCount {X : Type*} [DecidableEq X] (L : ℕ → Finset X) (k : ℕ) (q : Finset X) : ℕ :=
  ((range k).filter fun i => q ⊆ L i).card

/-- Every quartet occurs in at least `c k^γ` of the first `k` loci for `k ≥ K`.
Hypotheses: finite leaf sets with decidable equality, real coefficients `c, γ`, and threshold `K`.
Positivity and the lower bound on the exponent are imposed by callers.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, Assumption 2.1. -/
def QuartetCoverage {X : Type*} [DecidableEq X] (L : ℕ → Finset X) (c γ : ℝ) (K : ℕ) : Prop :=
  ∀ k ≥ K, ∀ q : Finset X, q.card = 4 → c * (k : ℝ) ^ γ ≤ coverCount L k q

/-- A bounded unrooted three-leaf tree is its three pendant lengths in the Euclidean cube `[0,2]³`.
Hypotheses: leaves are labeled `0,1,2`; a zero length is allowed in the closed orthant.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2 (BHV orthants with pendant edges). -/
abbrev Tripod := {x : EuclideanSpace ℝ (Fin 3) // ∀ i, x i ∈ Icc 0 2}

/-- The two resolved tripods with pendant vectors `(1,2,1)` and `(2,1,2)`.
Hypotheses: `false` selects the first vector and `true` the second.
Sources: three-leaf orthant, Dinh and Ho (2021), doi:10.3934/math.2021513, §2. -/
noncomputable def tripod (b : Bool) : Tripod :=
  ⟨WithLp.toLp 2 (fun i : Fin 3 => if decide (i = 1) == b then 1 else 2), by
    intro i; change (if decide (i = 1) == b then (1 : ℝ) else 2) ∈ Icc 0 2
    split <;> constructor <;> norm_num⟩

/-- The two tripods are separated by BHV distance `√3`, which is positive.
Hypotheses: the three pendant coordinates are retained in the metric.
Sources: calculation in the single orthant of Dinh and Ho (2021), doi:10.3934/math.2021513, §2. -/
theorem tripod_dist : dist (tripod false) (tripod true) = Real.sqrt 3 ∧ 0 < Real.sqrt 3 := by
  refine ⟨?_, by positivity⟩
  change dist (tripod false).1 (tripod true).1 = _
  rw [EuclideanSpace.dist_eq]
  norm_num [tripod, Fin.sum_univ_succ, Real.dist_eq]

/-- The experiment alternates the leaf pairs `{0,1}` and `{1,2}`.
Hypotheses: locus numbers start at zero.
Sources: counterexample to extending Dinh and Ho (2021), doi:10.3934/math.2021513, Lemma 3.1. -/
def alternatingPairs (i : ℕ) : Finset (Fin 3) := if i % 2 = 0 then {0, 1} else {1, 2}

/-- On three taxa any sampling schedule satisfies the quartet counting inequality.
Hypotheses: the leaves are `Fin 3`; the schedule, coefficients and threshold are arbitrary.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, Assumption 2.1 (empty quartet family). -/
theorem quartetCoverage_three (L : ℕ → Finset (Fin 3)) (c γ : ℝ) (K : ℕ) :
    QuartetCoverage L c γ K := by
  intro k hk q hq
  have h := q.card_le_univ
  simp only [Fintype.card_fin] at h
  omega

/-- Coordinates in a restricted tripod: all three for the full leaf set, one for a pair, none
otherwise. The sole pair coordinate is indexed by `0` independently of its labels.
Hypotheses: `L` is any subset of the three labeled leaves.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2, induced subtree. -/
def edgeSet (L : Finset (Fin 3)) : Finset (Fin 3) :=
  if L = univ then univ else if L.card = 2 then {0} else ∅

/-- Length of a restricted edge: the pendant length on the full tree, or the sum of the two
pendant lengths after suppressing the central vertex on a pair.
Hypotheses: `T` is a bounded tripod and `j` is an edge of its restriction to `L`.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2, induced subtree. -/
noncomputable def lengthOn (T : Tripod) (L : Finset (Fin 3)) (j : edgeSet L) : ℝ :=
  if L = univ then T.1 j else ∑ i ∈ L, T.1 i

/-- Every edge on either observed pair has length three under both true trees.
Hypotheses: any locus of the alternating schedule, either parameter, and any restricted edge.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2; explicit path sum. -/
theorem lengthOn_alternating (b : Bool) (i : ℕ) (j : edgeSet (alternatingPairs i)) :
    lengthOn (tripod b) (alternatingPairs i) j = 3 := by
  have ha : ({0, 1} : Finset (Fin 3)) ≠ univ := by decide
  have hb : ({1, 2} : Finset (Fin 3)) ≠ univ := by decide
  by_cases h : i % 2 = 0 <;> cases b <;>
    norm_num [lengthOn, alternatingPairs, h, ha, hb, tripod, Finset.sum_insert]

private theorem length_mem (T : Tripod) (L : Finset (Fin 3)) (j : edgeSet L) :
    lengthOn T L j ∈ Icc 0 4 := by
  by_cases h : L = univ
  · simpa [lengthOn, h] using (show T.1 j ∈ Icc (0 : ℝ) 4 from
      ⟨(T.2 j).1, (T.2 j).2.trans (by norm_num)⟩)
  have hc : L.card = 2 := by
    by_contra hn
    have := j.property
    simp [edgeSet, h, hn] at this
  rw [lengthOn, ite_eq_right h]
  constructor
  · exact sum_nonneg fun i _ => (T.2 i).1
  · calc ∑ i ∈ L, T.1 i ≤ ∑ _i ∈ L, (2 : ℝ) := sum_le_sum fun i _ => (T.2 i).2
         _ = 4 := by norm_num [hc]

/-- The lower-bin mass `1/4+s/8`.
Hypotheses: the generating edge length lies in `[0,4]` for a probability interpretation.
Sources: two-bin construction for Dinh and Ho (2021), doi:10.3934/math.2021513, §2. -/
noncomputable def weight (s : ℝ) : ℝ := 1 / 4 + s / 8

private theorem weight_mem {s : ℝ} (hs : s ∈ Icc 0 4) : weight s ∈ Icc (1 / 4) (3 / 4) := by
  obtain ⟨h₀, h₁⟩ := hs
  constructor <;> dsimp [weight] <;> linarith

/-- Two-bin density at observed edge length `y`: `1/4+s/8` below one, its complement above one.
Hypotheses: the parameter length is in `[0,4]` for a probability density; the reference is
Lebesgue measure on `(0,2]`. Values off the reference support do not affect the law.
Sources: construction for Assumptions 2.2–2.3 of Dinh and Ho (2021), doi:10.3934/math.2021513. -/
noncomputable def edgeDensity (s y : ℝ) : ℝ := if y ≤ 1 then weight s else 1 - weight s

/-- Probability law of the two-bin edge observation, with the stated density on two unit intervals.
Hypotheses: `s ∈ [0,4]` for the ensuing probability and divergence claims.
Sources: construction for Dinh and Ho (2021), doi:10.3934/math.2021513, Assumptions 2.2–2.3. -/
noncomputable def edgeLaw (s : ℝ) : Measure ℝ :=
  ENNReal.ofReal (weight s) • volume.restrict (Ioc 0 1) +
  ENNReal.ofReal (1 - weight s) • volume.restrict (Ioc 1 2)

private theorem law_prob {s : ℝ} (hs : s ∈ Icc 0 4) : IsProbabilityMeasure (edgeLaw s) := by
  obtain ⟨h₀, h₁⟩ := weight_mem hs
  constructor
  have hp : 0 ≤ weight s := by linarith
  have hq : 0 ≤ 1 - weight s := by linarith
  norm_num [edgeLaw, Real.volume_Ioc, ← ENNReal.ofReal_add hp hq]

private theorem density_bound {s : ℝ} (hs : s ∈ Icc 0 4) (y : ℝ) : 1 / 4 ≤ edgeDensity s y := by
  obtain ⟨h₀, h₁⟩ := weight_mem hs
  unfold edgeDensity
  split <;> linarith

private theorem log_le {a b : ℝ} (ha : 1 / 4 ≤ a) (hb : 1 / 4 ≤ b) :
    Real.log a - Real.log b ≤ 4 * |a - b| := by
  by_cases h : a ≤ b
  · have := Real.log_le_log (by linarith : 0 < a) h
    linarith [abs_nonneg (a-b)]
  have bpos : 0 < b := by linarith
  rw [← Real.log_div (by linarith) bpos.ne', abs_of_nonneg (by linarith : 0 ≤ a-b)]
  apply (Real.log_le_sub_one_of_pos (div_pos (by linarith) bpos)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ bpos]
  nlinarith [mul_nonneg (show 0 ≤ a-b by linarith) (show 0 ≤ b-1/4 by linarith)]

/-- The edge density is positive and its log changes by at most half the parameter displacement.
Hypotheses: `s,t ∈ [0,4]`; the bound is uniform in the observed length `y`.
Sources: two-bin model for Dinh and Ho (2021), doi:10.3934/math.2021513, Assumption 2.3(a). -/
theorem edgeDensity_regular {s t : ℝ} (hs : s ∈ Icc 0 4) (ht : t ∈ Icc 0 4) (y : ℝ) :
    0 < edgeDensity s y ∧
      |Real.log (edgeDensity s y) - Real.log (edgeDensity t y)| ≤ |s-t| / 2 := by
  have hab (u v : ℝ) : |edgeDensity u y - edgeDensity v y| = |u-v| / 8 := by
    by_cases h : y ≤ 1 <;> simp only [edgeDensity, h, ite_true, ite_false, weight]
    · rw [show 1/4 + u/8 - (1/4 + v/8) = (u-v)/8 by ring, abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<8)]
    · rw [show 1-(1/4+u/8)-(1-(1/4+v/8)) = -((u-v)/8) by ring, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<8)]
  have hst := log_le (density_bound hs y) (density_bound ht y)
  have hts := log_le (density_bound ht y) (density_bound hs y)
  rw [hab] at hst
  rw [hab, abs_sub_comm t s] at hts
  exact ⟨by linarith [density_bound hs y], abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The two-bin law has exactly `edgeDensity` relative to the sum of Lebesgue measures on the two
unit intervals. This includes the cut point in the first interval only.
Hypotheses: any real parameter; on `[0,4]` both coefficients are strictly positive.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2; explicit density calculation. -/
theorem edgeLaw_eq_withDensity (s : ℝ) : edgeLaw s =
    (volume.restrict (Ioc (0:ℝ) 1) + volume.restrict (Ioc 1 2)).withDensity
      (fun y => ENNReal.ofReal (edgeDensity s y)) := by
  rw [withDensity_add_measure]
  unfold edgeLaw
  congr 1
  · rw [← withDensity_const]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with y hy
    simp [edgeDensity, hy.2]
  · rw [← withDensity_const]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with y hy
    simp [edgeDensity, not_le.mpr hy.1]

private theorem mass_left {s : ℝ} (hs : s ∈ Icc 0 4) : (edgeLaw s).real (Iic 1) = weight s := by
  have h₁ : Iic (1:ℝ) ∩ Ioc 0 1 = Ioc 0 1 := Set.inter_eq_right.mpr fun _ hx => hx.2
  have h₂ : Iic (1:ℝ) ∩ Ioc 1 2 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
    hx.2.1.not_ge hx.1
  have hw := (weight_mem hs).1
  simp [measureReal_def, edgeLaw,
    Measure.restrict_apply measurableSet_Iic, h₁, h₂, Real.volume_Ioc,
    ENNReal.toReal_ofReal (show 0 ≤ weight s by linarith)]

/-- The edge-law KL in nats is at least `(s-t)²/32` (hence also `(s-t)²/128`), by the mass
of the lower unit interval and Pinsker's inequality.
Hypotheses: both true lengths lie in `[0,4]`.
Sources: Pinsker’s inequality; Dinh and Ho (2021), doi:10.3934/math.2021513, Assumption 2.3(b). -/
theorem edgeLaw_kl {s t : ℝ} (hs : s ∈ Icc 0 4) (ht : t ∈ Icc 0 4) :
    ENNReal.ofReal ((s-t)^2 / 32) ≤ InformationTheory.klDiv (edgeLaw s) (edgeLaw t) := by
  let _ := law_prob hs
  let _ := law_prob ht
  have h := MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
    (μ := edgeLaw s) (ν := edgeLaw t) (B := Iic (1:ℝ)) measurableSet_Iic
  rw [mass_left hs, mass_left ht] at h
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (MathlibExt.InformationTheory.MeasurePinsker.ofReal_two_mul_totalVariationDist_sq_le_klDiv _ _)
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  dsimp [weight] at hh
  nlinarith

/-- The law on the restricted tree is the independent product of the edge observations.
Hypotheses: any bounded tripod and any subset of the three taxa; the empty product is a point mass.
Sources: construction using Dinh and Ho (2021), doi:10.3934/math.2021513, §2. -/
noncomputable def restrictionLaw (T : Tripod) (L : Finset (Fin 3)) : Measure (edgeSet L → ℝ) :=
  Measure.pi fun j => edgeLaw (lengthOn T L j)

/-- The law of the first `k` independent observations of the alternating pair experiment.
Hypotheses: a bounded tripod and any finite observation count, including zero.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2 (product likelihood). -/
noncomputable def sampleLaw (T : Tripod) (k : ℕ) :
    Measure ((i : Fin k) → edgeSet (alternatingPairs i) → ℝ) :=
  Measure.pi fun i : Fin k => restrictionLaw T (alternatingPairs i)

/-- Independent samples at the two separated tripods have exactly the same joint law.
Hypotheses: any finite number of loci from the alternating schedule, including zero.
Sources: construction for Dinh and Ho (2021), doi:10.3934/math.2021513, Lemma 3.1. -/
theorem sampleLaw_eq (k : ℕ) : sampleLaw (tripod false) k = sampleLaw (tripod true) k := by
  simp only [sampleLaw, restrictionLaw, lengthOn_alternating]

private instance restriction_prob (T : Tripod) (L : Finset (Fin 3)) :
    IsProbabilityMeasure (restrictionLaw T L) := by
  let _ (j : edgeSet L) : IsProbabilityMeasure (edgeLaw (lengthOn T L j)) :=
    law_prob (length_mem T L j)
  unfold restrictionLaw
  infer_instance

/-- No estimator sequence is consistent in probability at both tripods, even at error radius `1/2`.
Hypotheses: each estimate is a function of the first `k` observed pair trees, with values in the
bounded tripod space. No measurability assumption is needed for the outer-probability bound.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2 and Corollary 1; two-point argument. -/
theorem not_consistent (E : (k : ℕ) → ((i : Fin k) → edgeSet (alternatingPairs i) → ℝ) → Tripod) :
    ¬ ∀ b : Bool, Tendsto (fun k => (sampleLaw (tripod b) k).real
      {x | 1/2 ≤ dist (E k x) (tripod b)}) atTop (𝓝 0) := by
  intro hc
  have h₀ := (hc false).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)
  have h₁ := (hc true).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨k, hk₀, hk₁⟩ := (h₀.and h₁).exists
  rw [← sampleLaw_eq] at hk₁
  let P := sampleLaw (tripod false) k
  let _ : IsProbabilityMeasure P := by dsimp [P, sampleLaw]; infer_instance
  have hsep := tripod_dist.1
  have hsqrt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hlarge : 1 < dist (tripod false) (tripod true) := by
    rw [hsep]; nlinarith [tripod_dist.2]
  have hU : (Set.univ : Set _) ⊆ {x | 1/2 ≤ dist (E k x) (tripod false)} ∪
      {x | 1/2 ≤ dist (E k x) (tripod true)} := by
    intro x _
    change 1/2 ≤ dist (E k x) (tripod false) ∨ 1/2 ≤ dist (E k x) (tripod true)
    have ht := dist_triangle (tripod false) (E k x) (tripod true)
    rw [dist_comm (tripod false) (E k x)] at ht
    by_cases h : 1/2 ≤ dist (E k x) (tripod false)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have h := (measureReal_mono (μ := P) hU).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h
  change P.real _ < 1/2 at hk₀ hk₁
  linarith

private lemma lengthOn_sub_le (T U : Tripod) (L : Finset (Fin 3)) (j : edgeSet L) :
    |lengthOn T L j - lengthOn U L j| ≤ 3 * dist T U := by
  have hc (i : Fin 3) : |T.val i - U.val i| ≤ dist T U := by
    change _ ≤ dist T.val U.val
    simpa only [Real.dist_eq] using PiLp.dist_apply_le T.val U.val i
  by_cases h : L = univ
  · simp only [lengthOn, h, ite_true]
    linarith [hc j, dist_nonneg (x := T) (y := U)]
  · simp only [lengthOn, ite_eq_right h, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ L, dist T U := Finset.sum_le_sum fun i _ => hc i
      _ = (L.card : ℝ) * dist T U := by simp
      _ ≤ _ := by
        gcongr
        exact_mod_cast (L.card_le_univ.trans_eq (Fintype.card_fin 3))

/-- The restricted observation law has product density with respect to product Lebesgue measure
on the two unit intervals of each observed edge. It is a probability law even for no edges.
Hypotheses: any bounded tripod `T` and any subset `L` of the three leaves.
Sources: explicit model for Dinh and Ho (2021), doi:10.3934/math.2021513, Assumptions 2.2–2.3. -/
theorem restrictionLaw_density (T : Tripod) (L : Finset (Fin 3)) :
    IsProbabilityMeasure (restrictionLaw T L) ∧ restrictionLaw T L =
      (Measure.pi fun _ : edgeSet L => volume.restrict (Ioc (0:ℝ) 1) +
        volume.restrict (Ioc 1 2)).withDensity (fun y =>
          ∏ j, ENNReal.ofReal (edgeDensity (lengthOn T L j) (y j))) := by
  refine ⟨inferInstance, ?_⟩
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1) + volume.restrict (Ioc 1 2)
  let d (j : edgeSet L) (y : ℝ) := ENNReal.ofReal (edgeDensity (lengthOn T L j) y)
  have hd (j : edgeSet L) : Measurable (d j) := by
    apply ENNReal.measurable_ofReal.comp
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  have he (j : edgeSet L) : edgeLaw (lengthOn T L j) = μ.withDensity (d j) :=
    edgeLaw_eq_withDensity _
  let _ (j : edgeSet L) : IsProbabilityMeasure (μ.withDensity (d j)) :=
    he j ▸ law_prob (length_mem T L j)
  change Measure.pi (fun j : edgeSet L => edgeLaw (lengthOn T L j)) = _
  simp_rw [he]
  exact Measure.pi_withDensity hd

/-- The restricted joint density is strictly positive and its log is globally Lipschitz in the
tripod, uniformly in the observed gene tree.
Hypotheses: any leaf set `L`, bounded tripods `T,U`, and observed lengths on the retained edges.
Sources: explicit model for Dinh and Ho (2021), doi:10.3934/math.2021513, Assumption 2.3(a). -/
theorem restrictionDensity_regular (T U : Tripod) (L : Finset (Fin 3)) (y : edgeSet L → ℝ) :
    0 < (∏ j, edgeDensity (lengthOn T L j) (y j)) ∧
      |Real.log (∏ j, edgeDensity (lengthOn T L j) (y j)) -
        Real.log (∏ j, edgeDensity (lengthOn U L j) (y j))| ≤ 9 * dist T U := by
  have hp (S : Tripod) (j : edgeSet L) :=
    (edgeDensity_regular (length_mem S L j) (length_mem S L j) (y j)).1
  refine ⟨Finset.prod_pos (fun j _ => hp T j), ?_⟩
  rw [Real.log_prod (fun j _ => (hp T j).ne'), Real.log_prod (fun j _ => (hp U j).ne'),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : edgeSet L, 3 * dist T U := by
      apply Finset.sum_le_sum
      intro j _
      have he := (edgeDensity_regular (length_mem T L j) (length_mem U L j) (y j)).2
      linarith [lengthOn_sub_le T U L j, dist_nonneg (x := T) (y := U)]
    _ = ((edgeSet L).card : ℝ) * (3 * dist T U) := by simp
    _ ≤ 3 * (3 * dist T U) := by
      gcongr
      exact_mod_cast ((edgeSet L).card_le_univ.trans_eq (Fintype.card_fin 3))
    _ = _ := by ring

/-- The KL divergence of the restricted observation laws is at least `1/128` times the sum, over
retained edges `j`, of `(lengthOn T L j - lengthOn U L j)²`. This is a coordinate bound: a change
in any retained edge length gives strictly positive divergence.
Hypotheses: any two bounded tripods and any subset of the three taxa; a pair has one retained edge,
the full tree three, and smaller subsets none.
Sources: explicit model for Dinh and Ho (2021), doi:10.3934/math.2021513, Assumptions 2.2–2.3(b). -/
theorem restrictionLaw_kl (T U : Tripod) (L : Finset (Fin 3)) :
    ENNReal.ofReal ((∑ j : edgeSet L, (lengthOn T L j - lengthOn U L j)^2) / 128) ≤
      InformationTheory.klDiv (restrictionLaw T L) (restrictionLaw U L) := by
  let D := InformationTheory.klDiv (restrictionLaw T L) (restrictionLaw U L)
  change _ ≤ D
  by_cases hd : D = ⊤
  · simp [hd]
  have hm (S : Tripod) (j : edgeSet L) :
      (restrictionLaw S L).map (Function.eval j) = edgeLaw (lengthOn S L j) := by
    let _ (i : edgeSet L) : IsProbabilityMeasure (edgeLaw (lengthOn S L i)) :=
      law_prob (length_mem S L i)
    exact (measurePreserving_eval (fun i => edgeLaw (lengthOn S L i)) j).map_eq
  have bound (j : edgeSet L) : (lengthOn T L j - lengthOn U L j)^2 ≤ 32 * D.toReal := by
    have h := InformationTheory.klDiv_map_le (restrictionLaw T L) (restrictionLaw U L)
      (measurable_pi_apply j)
    rw [hm, hm] at h
    have h' := (edgeLaw_kl (length_mem T L j) (length_mem U L j)).trans h
    change _ ≤ D at h'
    rw [← ENNReal.ofReal_toReal hd, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h'
    linarith
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (edgeSet L))) (fun i _ => bound i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hs
  have hc : ((edgeSet L).card : ℝ) ≤ 3 := by
    exact_mod_cast ((edgeSet L).card_le_univ.trans_eq (Fintype.card_fin 3))
  rw [← ENNReal.ofReal_toReal hd]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ D.toReal from ENNReal.toReal_nonneg),
    show 0 ≤ D.toReal from ENNReal.toReal_nonneg]

/-- The restricted observations identify precisely the retained edge lengths: two laws are equal
if and only if all the retained lengths agree. For smaller leaf sets the empty condition is true.
Hypotheses: any two bounded tripods and any subset of their three labels.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, Assumption 2.2; two-bin calculation. -/
theorem restrictionLaw_eq_iff (T U : Tripod) (L : Finset (Fin 3)) :
    restrictionLaw T L = restrictionLaw U L ↔ ∀ j, lengthOn T L j = lengthOn U L j := by
  constructor
  · intro h j
    by_contra hne
    have hsum : 0 < ∑ i : edgeSet L, (lengthOn T L i - lengthOn U L i)^2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero
        (sub_ne_zero.mpr hne)⟩
    have hKL := restrictionLaw_kl T U L
    rw [h, InformationTheory.klDiv_self] at hKL
    exact (not_lt_of_ge hKL) (ENNReal.ofReal_pos.mpr (div_pos hsum (by norm_num)))
  · intro h
    simp only [restrictionLaw, h]

private lemma exists_quartet_pair {X : Type} [Fintype X]
    (hn : 4 ≤ Fintype.card X) (a b : X) : ∃ q : Finset X, q.card = 4 ∧ a ∈ q ∧ b ∈ q := by
  classical
  obtain ⟨q, hq, hc⟩ := Finset.exists_superset_card_eq (s := {a,b}) (n := 4)
    (Finset.card_le_two.trans (by decide)) hn
  exact ⟨q, hc, hq (by simp), hq (by simp)⟩

private lemma restrict_ne_of_path_ne {X : Type} [Fintype X] [DecidableEq X]
    {T U : SplitTree X} {a b : X} (h : T.pathLength a b ≠ U.pathLength a b)
    {S : Finset X} (ha : a ∈ S) (hb : b ∈ S) : T.restrict S ≠ U.restrict S := by
  intro he
  apply h
  have := congrArg (fun V : SplitTree S => V.pathLength ⟨a,ha⟩ ⟨b,hb⟩) he
  simpa only [SplitTree.pathLength_restrict] using this

/-- Positive quartet coverage identifies every weighted leaf-to-leaf path length from the joint
observation law: if any path length differs, the KL of the two independent samples is positive.
Hypotheses: the finite decidable taxon set has at least four elements.
Hypotheses: two weighted trees have different path lengths for the designated pair of taxa.
Hypotheses: `k > 0` and `k ≥ K`.
Hypotheses: the quartet schedule has coefficient `c > 0`, arbitrary exponent `γ`, and threshold `K`.
Hypotheses: both models assign probability measures on the same measurable space at each leaf set.
Hypotheses: unequal restricted trees have unequal laws on that leaf set.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, Assumptions 2.1–2.2 and §3.1. -/
theorem joint_kl_pos_of_path_ne {X : Type} [Fintype X] [DecidableEq X]
    (hn : 4 ≤ Fintype.card X) {T U : SplitTree X} {a b : X}
    (hab : T.pathLength a b ≠ U.pathLength a b) {L : ℕ → Finset X} {c γ : ℝ} {K k : ℕ}
    (hc : 0 < c) (hk : 0 < k) (hK : K ≤ k) (hcover : QuartetCoverage L c γ K)
    {Y : Finset X → Type*} [∀ S, MeasurableSpace (Y S)] (P Q : (S : Finset X) → Measure (Y S))
    [∀ S, IsProbabilityMeasure (P S)] [∀ S, IsProbabilityMeasure (Q S)]
    (hid : ∀ S, T.restrict S ≠ U.restrict S → P S ≠ Q S) :
    0 < InformationTheory.klDiv (Measure.pi fun i : Fin k => P (L i))
      (Measure.pi fun i : Fin k => Q (L i)) := by
  obtain ⟨q, hq, ha, hb⟩ := exists_quartet_pair hn a b
  have hpos := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ))
    (hcover k hK q hq)
  have hn' : 0 < coverCount L k q := by exact_mod_cast hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hn'
  obtain ⟨hi, hsub⟩ := Finset.mem_filter.mp hi
  let j : Fin k := ⟨i, Finset.mem_range.mp hi⟩
  have hne := hid (L i) (restrict_ne_of_path_ne hab (hsub ha) (hsub hb))
  apply pos_iff_ne_zero.mpr
  intro he
  apply hne
  have h := congrArg (fun M : Measure ((z : Fin k) → Y (L z)) => M.map (Function.eval j))
    (InformationTheory.klDiv_eq_zero_iff.mp he)
  simpa only [(measurePreserving_eval (fun z : Fin k => P (L z)) j).map_eq,
    (measurePreserving_eval (fun z : Fin k => Q (L z)) j).map_eq] using h

/-- A fixed alternative differing in a path length incurs at least `d c k^γ` total locus KL,
for one `d > 0` independent of `k`. No nesting of the probability models is required.
Hypotheses: the finite decidable taxon set has at least four elements.
Hypotheses: the two weighted trees differ in path length for the designated pair.
Hypotheses: the schedule satisfies quartet coverage with parameters `c, γ, K`.
Hypotheses: the two laws on each leaf set are probabilities on a common measurable space.
Hypotheses: unequal restricted trees have unequal locus laws. Divergences may be infinite.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §3.1, fixed-alternative part of Lemma 3.3. -/
theorem sum_kl_lower_of_path_ne {X : Type} [Fintype X] [DecidableEq X]
    (hn : 4 ≤ Fintype.card X) {T U : SplitTree X} {a b : X}
    (hab : T.pathLength a b ≠ U.pathLength a b) {L : ℕ → Finset X} {c γ : ℝ} {K : ℕ}
    (hcover : QuartetCoverage L c γ K)
    {Y : Finset X → Type*} [∀ S, MeasurableSpace (Y S)] (P Q : (S : Finset X) → Measure (Y S))
    [∀ S, IsProbabilityMeasure (P S)] [∀ S, IsProbabilityMeasure (Q S)]
    (hid : ∀ S, T.restrict S ≠ U.restrict S → P S ≠ Q S) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≤ 1 ∧ ∀ k ≥ K, d * ENNReal.ofReal (c * (k : ℝ)^γ) ≤
      ∑ i ∈ Finset.range k, InformationTheory.klDiv (P (L i)) (Q (L i)) := by
  classical
  obtain ⟨q, hq, ha, hb⟩ := exists_quartet_pair hn a b
  let F := Finset.univ.filter fun S : Finset X => q ⊆ S
  let D (S : Finset X) := InformationTheory.klDiv (P S) (Q S)
  have hqF : q ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image F D ⟨q, hqF⟩
  have hs := (Finset.mem_filter.mp hS).2
  have hd : 0 < D S := pos_iff_ne_zero.mpr fun h =>
    hid S (restrict_ne_of_path_ne hab (hs ha) (hs hb)) (InformationTheory.klDiv_eq_zero_iff.mp h)
  let d := min (D S) 1
  refine ⟨d, lt_min hd zero_lt_one, min_le_right _ _, ?_⟩
  intro k hk
  let I := (Finset.range k).filter fun i => q ⊆ L i
  have hc : ENNReal.ofReal (c * (k : ℝ)^γ) ≤ (I.card : ℝ≥0∞) := by
    simpa [I, coverCount] using ENNReal.ofReal_le_ofReal (hcover k hk q hq)
  calc
    _ ≤ d * (I.card : ℝ≥0∞) := by gcongr
    _ = ∑ _i ∈ I, d := by simp [mul_comm]
    _ ≤ ∑ i ∈ I, D (L i) := Finset.sum_le_sum (fun i hi => (min_le_left _ _).trans
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => zero_le)


/-- The two tripods in symmetric split coordinates: a singleton side and its complement both
carry the pendant length of the corresponding leaf. These are coordinates in the full BHV space.
Hypotheses: `b` selects `(1,2,1)` or `(2,1,2)` on the three labeled leaves.
Sources: three-leaf instance of Dinh and Ho (2021), doi:10.3934/math.2021513, §2. -/
noncomputable def splitTripod (b : Bool) : SplitTree (Fin 3) := by
  let atom (A : Finset (Fin 3)) := ∑ i : Fin 3, if A = {i} then (tripod b).val i else 0
  refine ⟨fun A => atom A + atom Aᶜ, ?_, ?_, ?_, ?_⟩
  · have hp (A) : 0 ≤ atom A := Finset.sum_nonneg fun i _ => by
      split_ifs <;> first | exact ((tripod b).2 i).1 | exact le_rfl
    exact fun A => add_nonneg (hp _) (hp _)
  · have h : ∀ i : Fin 3, (Finset.univ : Finset (Fin 3)) ≠ {i} := by decide
    have he (i : Fin 3) : (∅ : Finset (Fin 3)) ≠ {i} :=
      fun h => (Finset.singleton_nonempty i).ne_empty h.symm
    simp [atom, h, he]
  · intro A; simp [add_comm]
  · have h : ∀ A B : Finset (Fin 3), Cslib.Bioinformatics.Phylogenetics.Splits.Compatible A B := by
      unfold Cslib.Bioinformatics.Phylogenetics.Splits.Compatible
      decide
    exact fun A B _ _ => h A B

/-- The intrinsic path-metric BHV distance of the two weighted split trees is `√3 > 0`.
Hypotheses: the two labeled tripods retain their singleton (pendant) splits.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2; explicit three-leaf calculation. -/
theorem splitTripod_bhv : (splitTripod false).bhv (splitTripod true) = Real.sqrt 3 ∧
    0 < Real.sqrt 3 := by
  refine ⟨?_, by positivity⟩
  have hc : ∀ A B : Finset (Fin 3), Cslib.Bioinformatics.Phylogenetics.Splits.Compatible A B := by
    unfold Cslib.Bioinformatics.Phylogenetics.Splits.Compatible
    decide
  rw [SplitTree.bhv_eq_of_compatible _ _ (fun A B _ _ => hc A B)]
  have hall : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0,1}, {1,2}, {0,2}, {0,1,2}} := by decide
  have hsum : (∑ A : Finset (Fin 3), ((splitTripod false).val A -
      (splitTripod true).val A)^2) = 6 := by
    rw [hall]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
    simp (disch := decide) only [splitTripod, tripod, Fin.sum_univ_succ, WithLp.ofLp_toLp,
      ite_eq_left, ite_eq_right]
    norm_num
  rw [hsum]
  norm_num

/-- Quantitative quartet signal: a change `Δ` in *any* pairwise path length forces the sum of
locus divergences to be at least `c k^γ · a (|Δ|/(2ⁿ√2))ᵐ` at the covered sample sizes.
Hypotheses: a finite decidable set of `n ≥ 4` taxa, two weighted trees and any two leaf labels.
Hypotheses: the schedule has quartet coverage `(c,γ,K)` and `k ≥ K`.
Hypotheses: on each subset the divergence of its two laws is at least `a` times the `m`-th
power of the restricted BHV distance, with `a,m ≥ 0`. The bound applies in particular to each
parameter in the neighborhood on which the local KL hypothesis holds.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §3.1, Lemma 3.1; pair-displacement form
with a nonsharp constant derived from the split coordinates. -/
theorem sum_kl_path_lower {X : Type} [Fintype X] [DecidableEq X] (hn : 4 ≤ Fintype.card X)
    (T U : SplitTree X) (x y : X) {L : ℕ → Finset X} {c γ : ℝ} {K k : ℕ}
    (hcover : QuartetCoverage L c γ K) (hk : K ≤ k) {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    {Y : Finset X → Type*} [∀ S, MeasurableSpace (Y S)] (P Q : (S : Finset X) → Measure (Y S))
    (hKL : ∀ S, ENNReal.ofReal (a * (SplitTree.bhv (T.restrict S) (U.restrict S)) ^ m) ≤
      InformationTheory.klDiv (P S) (Q S)) :
    ENNReal.ofReal (a * (|T.pathLength x y - U.pathLength x y| /
      ((2:ℝ) ^ Fintype.card X * Real.sqrt 2)) ^ m) * ENNReal.ofReal (c * (k:ℝ)^γ) ≤
        ∑ i ∈ Finset.range k, InformationTheory.klDiv (P (L i)) (Q (L i)) := by
  classical
  obtain ⟨q, hq, hx, hy⟩ := exists_quartet_pair hn x y
  let I := (Finset.range k).filter fun i => q ⊆ L i
  let Δ := |T.pathLength x y - U.pathLength x y|
  let C := (2:ℝ) ^ Fintype.card X * Real.sqrt 2
  let d := ENNReal.ofReal (a * (Δ / C)^m)
  change d * _ ≤ _
  have hcp : 0 < C := by dsimp [C]; positivity
  have hc : ENNReal.ofReal (c * (k:ℝ)^γ) ≤ (I.card : ℝ≥0∞) := by
    simpa [I, coverCount] using ENNReal.ofReal_le_ofReal (hcover k hk q hq)
  have hloc (i : ℕ) (hi : i ∈ I) : d ≤ InformationTheory.klDiv (P (L i)) (Q (L i)) := by
    have hs := (Finset.mem_filter.mp hi).2
    let x' : L i := ⟨x, hs hx⟩
    let y' : L i := ⟨y, hs hy⟩
    have hpath := SplitTree.pathLength_lipschitz (T.restrict (L i)) (U.restrict (L i)) x' y'
    simp only [SplitTree.pathLength_restrict, Fintype.card_coe] at hpath
    let D := SplitTree.bhv (T.restrict (L i)) (U.restrict (L i))
    change Δ ≤ (2:ℝ) ^ (L i).card * Real.sqrt 2 * D at hpath
    have hD : 0 ≤ D := nonneg_of_mul_nonneg_right
      ((abs_nonneg _).trans hpath) (by positivity : 0 < (2:ℝ) ^ (L i).card * Real.sqrt 2)
    have hratio : Δ / C ≤ D := by
      apply (div_le_iff₀ hcp).mpr
      rw [mul_comm D C]
      apply hpath.trans
      dsimp [C]
      gcongr <;> first | exact (L i).card_le_univ | norm_num
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ ha)).trans (hKL _)
    exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hcp.le) hratio hm
  calc
    _ ≤ d * (I.card : ℝ≥0∞) := by gcongr
    _ = ∑ _i ∈ I, d := by simp [mul_comm]
    _ ≤ ∑ i ∈ I, InformationTheory.klDiv (P (L i)) (Q (L i)) := Finset.sum_le_sum hloc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => zero_le)

/-- Finite-candidate ML supertrees: the outer probability of estimating a tree at BHV distance
at least `r` is at most `2 |F| exp(−2 k t²/(2B)²)` if the expected normalized log contrasts at
that distance are at least `t`. The estimator need not be measurable.
Hypotheses: `T₀` is a weighted tree on finite decidable taxa; `F` is a finite set of candidates.
Hypotheses: the `k` loci have independent observations under their respective probability laws.
Hypotheses: within `F` the per-locus log contrasts are measurable and bounded in absolute value
by `B`; for positive likelihoods they are log ratios (the formula uses the total logarithm).
Hypotheses: `t ≥ 0`; each candidate at distance at least `r` has expected contrast at least `t`.
Hypotheses: at every outcome the estimator takes a value in `F` whose observed log likelihood is
at least that of `T₀`; this includes any maximum likelihood choice over a class containing `T₀`.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, Lemma 3.4 and §3.3; finite-candidate form. -/
theorem finite_mle_tail {X : Type} [Fintype X] [DecidableEq X] (T₀ : SplitTree X)
    (F : Finset (SplitTree X)) {k : ℕ} {Y : Fin k → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : (i : Fin k) → Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : SplitTree X → (i : Fin k) → Y i → ℝ) (E : ((i : Fin k) → Y i) → SplitTree X)
    {r B t : ℝ} (ht : 0 ≤ t)
    (hmeas : ∀ T ∈ F, ∀ i, Measurable fun y => Real.log (p T₀ i y) - Real.log (p T i y))
    (hb : ∀ T ∈ F, ∀ i y, |Real.log (p T₀ i y) - Real.log (p T i y)| ≤ B)
    (hsep : ∀ T ∈ F, r ≤ SplitTree.bhv T T₀ → t ≤ (1 / k : ℝ) *
      ∑ i, ∫ x : (j : Fin k) → Y j, Real.log (p T₀ i (x i)) - Real.log (p T i (x i)) ∂Measure.pi μ)
    (hF : ∀ x, E x ∈ F) (hML : ∀ x, (∑ i, Real.log (p T₀ i (x i))) ≤
      ∑ i, Real.log (p (E x) i (x i))) :
    (Measure.pi μ).real {x | r ≤ SplitTree.bhv (E x) T₀} ≤
      F.card * (2 * Real.exp (-2 * k * t^2 / (B - -B)^2)) := by
  apply le_trans _ (ProbabilityTheory.finite_likelihood_concentration F μ (p T₀) p ht hmeas hb)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  refine ⟨E x, hF x, ?_⟩
  have h := hsep (E x) (hF x) hx
  have hn : 0 ≤ (1 / k : ℝ) := by positivity
  have he := mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (hML x))
  rw [Finset.sum_sub_distrib]
  apply le_trans _ (neg_le_abs _)
  linarith

end Phylogenetics.Supertree
