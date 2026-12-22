/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.MultipleTesting.PosteriorExpectedFDR
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# The sorted-prefix rejection set and its false discovery rate

Given real numbers $\mathrm{LIS}_1, \dots, \mathrm{LIS}_L$ attached to $L$ hypotheses, typically
local indices of significance (the posterior probabilities that the hypotheses are null), the
sorted-prefix rule ranks the values increasingly and rejects the longest nonempty initial run of the
ranking whose mean value is at most the level $\alpha$, and nothing when there is none
(`sortedPrefixRejections`). When each value is the conditional probability, given the data, that
its hypothesis is null, the rule controls the false discovery rate at every level $\alpha \ge 0$,
under any joint law of the hypotheses and the data
(`integral_falseDiscoveryProportion_sortedPrefixRejections_le`). This is the cutoff step of the
pooled local-index-of-significance procedures of genome-wide association studies, which pool the
indices of the hypotheses of all regions and chromosomes before ranking them.

## Main definitions

* `sortedPrefixRejections lis α`: the hypotheses that the sorted-prefix rule rejects at level
  $\alpha$ from the values `lis`.

## Main results

* `integral_falseDiscoveryProportion_sortedPrefixRejections_le`: if each value is a version of the
  conditional probability, given the data, that its hypothesis is null, then the expected false
  discovery proportion of the sorted-prefix rule is at most $\alpha$, for every $\alpha \ge 0$.

## Implementation notes

* Tied values are ranked in increasing order of index (`Tuple.sort`).
* The length of the rejected run is `bayesFDRCount` applied to the values $1 - \mathrm{LIS}$ of the
  ranked hypotheses: the largest $i \ge 1$ such that the first $i$ hypotheses of the ranking have
  mean value at most $\alpha$, or $0$ when there is none.
* The data take values in any measurable space, and the law of the hypotheses and the data is any
  law; models of the data, such as the hidden Markov models of the regions in the source, enter
  only through the conditional probabilities.
* Not stated here: the source's claim, in its Theorem 1, on the global false non-discovery rate of
  the procedure.

## References

* J. Xiao, W. Zhu and J. Guo, "Large-scale multiple testing in genome-wide association studies via
  region-specific hidden Markov models", *BMC Bioinformatics* 14 (2013), 282, Methods (the pooled
  FDR control procedure, Steps 1–3, and Theorem 1), and its Additional file 1 (the proof of
  Theorem 1).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory Finset

variable {L : ℕ}

/-- **Sorted-prefix rejection set.** Let $\mathrm{LIS}_1, \dots, \mathrm{LIS}_L$ be real numbers
attached to $L$ hypotheses $H_1, \dots, H_L$ (in applications, their local indices of significance,
the posterior probabilities that they are null), and let $\alpha$ be a level. Rank the values
increasingly, $\mathrm{LIS}_{(1)} \le \dots \le \mathrm{LIS}_{(L)}$, tied values in increasing order
of their index, with hypotheses $H_{(1)}, \dots, H_{(L)}$. The rejection set is
$\{H_{(1)}, \dots, H_{(l)}\}$, where $l$ is the largest $i$ with $1 \le i \le L$ and
$\frac1i \sum_{j=1}^{i} \mathrm{LIS}_{(j)} \le \alpha$, and it is empty when there is no such $i$.

Source: J. Xiao, W. Zhu and J. Guo, *BMC Bioinformatics* 14 (2013), 282, Methods, the pooled FDR
control procedure, Steps 2 and 3, where the procedure is stated for the plug-in local indices of
significance of all regions of all chromosomes; here the values are any real numbers, and the order
of tied values is fixed here. -/
noncomputable def sortedPrefixRejections (lis : Fin L → ℝ) (α : ℝ) : Finset (Fin L) :=
  (firstCalls L (bayesFDRCount (fun i => 1 - lis (Tuple.sort lis i)) α)).map
    (Tuple.sort lis).toEmbedding

-- The rejected hypotheses have total index of significance at most `α` times their number.
private theorem sum_sortedPrefixRejections_le_mul_card (lis : Fin L → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∑ j ∈ sortedPrefixRejections lis α, lis j ≤ α * (sortedPrefixRejections lis α).card := by
  set σ := Tuple.sort lis
  set p : Fin L → ℝ := fun i => 1 - lis (σ i) with hpdef
  have hp : Antitone p := fun i j hij => by
    have := Tuple.monotone_sort lis hij
    simp only [Function.comp_apply] at this
    simp only [p]
    linarith
  have h := (bayesFDRCount_spec hp hα).1
  set k := bayesFDRCount p α with hkdef
  have hk : k ≤ L := Nat.findGreatest_le L
  have hsum : ∑ j ∈ sortedPrefixRejections lis α, lis j = ∑ i ∈ firstCalls L k, lis (σ i) := by
    simp only [sortedPrefixRejections, sum_map, Equiv.toEmbedding_apply]
    rfl
  have hcard : (sortedPrefixRejections lis α).card = k := by
    simp only [sortedPrefixRejections, card_map]
    exact card_firstCalls hk
  rw [hsum, hcard]
  unfold posteriorExpectedFDR at h
  rw [card_firstCalls hk] at h
  simp only [p, sub_sub_cancel] at h
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0]
    simp [firstCalls]
  · rwa [div_le_iff₀ (by exact_mod_cast hpos)] at h

-- The rankings with a given order are a measurable set.
private theorem measurableSet_tupleSort_eq (σ : Equiv.Perm (Fin L)) :
    MeasurableSet {v : Fin L → ℝ | Tuple.sort v = σ} := by
  have hset : {v : Fin L → ℝ | Tuple.sort v = σ} =
      {v | (∀ i j, i ≤ j → v (σ i) ≤ v (σ j)) ∧
        ∀ i j, i ≤ j → v (σ i) = v (σ j) → σ i ≤ σ j} := by
    ext v
    change Tuple.sort v = σ ↔ _
    rw [eq_comm, Tuple.eq_sort_iff]
    rfl
  rw [hset, measurableSet_setOfPred]
  refine (Measurable.forall fun i => Measurable.forall fun j => measurable_const.imp ?_).and
    (Measurable.forall fun i => Measurable.forall fun j =>
      measurable_const.imp (Measurable.imp ?_ measurable_const))
  · exact measurableSet_setOfPred.1
      (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_pi_apply _)
      (measurable_pi_apply _))

-- The length of the rejected run, for a given order, is a measurable function of the values.
private theorem measurableSet_bayesFDRCount_eq (σ : Equiv.Perm (Fin L)) (α : ℝ) (k : ℕ) :
    MeasurableSet {v : Fin L → ℝ | bayesFDRCount (fun i => 1 - v (σ i)) α = k} := by
  have hP : ∀ n, Measurable fun v : Fin L → ℝ =>
      posteriorExpectedFDR (fun i => 1 - v (σ i)) (firstCalls L n) ≤ α := fun n => by
    refine measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const)
    unfold posteriorExpectedFDR
    refine Measurable.div_const ?_ _
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.sub (measurable_const.sub (measurable_pi_apply _))
  simp only [bayesFDRCount, Nat.findGreatest_eq_iff]
  rw [measurableSet_setOfPred]
  exact measurable_const.and ((measurable_const.imp (hP k)).and
    (Measurable.forall fun n => measurable_const.imp (measurable_const.imp (hP n).not)))

-- Each possible rejection set is taken on a measurable set of values.
private theorem measurableSet_sortedPrefixRejections_eq (α : ℝ) (S : Finset (Fin L)) :
    MeasurableSet {v : Fin L → ℝ | sortedPrefixRejections v α = S} := by
  have hset : {v : Fin L → ℝ | sortedPrefixRejections v α = S} =
      ⋃ σ : Equiv.Perm (Fin L), ⋃ k : ℕ, ({v : Fin L → ℝ | Tuple.sort v = σ} ∩
        {v | bayesFDRCount (fun i => 1 - v (σ i)) α = k} ∩
          {_v | (firstCalls L k).map σ.toEmbedding = S}) := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨Tuple.sort v, _, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨σ, k, ⟨hσ, hk⟩, hS⟩
      change Tuple.sort v = σ at hσ
      change bayesFDRCount (fun i => 1 - v (σ i)) α = k at hk
      change (firstCalls L k).map σ.toEmbedding = S at hS
      change sortedPrefixRejections v α = S
      subst hσ
      rw [← hS, ← hk]
      rfl
  rw [hset]
  exact MeasurableSet.iUnion fun σ => MeasurableSet.iUnion fun k =>
    ((measurableSet_tupleSort_eq σ).inter (measurableSet_bayesFDRCount_eq σ α k)).inter
      (MeasurableSet.const _)

-- A real function of the rejection set is a measurable function of the values.
private theorem measurable_comp_sortedPrefixRejections (α : ℝ) (h : Finset (Fin L) → ℝ) :
    Measurable fun v : Fin L → ℝ => h (sortedPrefixRejections v α) := by
  classical
  have hfun : (fun v : Fin L → ℝ => h (sortedPrefixRejections v α)) = fun v =>
      ∑ S : Finset (Fin L), {w : Fin L → ℝ | sortedPrefixRejections w α = S}.indicator
        (fun _ => h S) v := by
    funext v
    rw [Finset.sum_eq_single (sortedPrefixRejections v α)]
    · exact (Set.indicator_of_mem (f := fun _ : Fin L → ℝ => h (sortedPrefixRejections v α))
        (show v ∈ {w : Fin L → ℝ | sortedPrefixRejections w α = sortedPrefixRejections v α} from
          rfl)).symm
    · intro S _ hS
      exact Set.indicator_of_notMem (f := fun _ : Fin L → ℝ => h S)
        (show v ∉ {w : Fin L → ℝ | sortedPrefixRejections w α = S} from
          fun (hv : sortedPrefixRejections v α = S) => hS hv.symm)
    · simp
  rw [hfun]
  exact Finset.measurable_sum _ fun S _ =>
    measurable_const.indicator (measurableSet_sortedPrefixRejections_eq α S)

/-- **The sorted-prefix rejection set controls the false discovery rate.** Let $\mu$ be a
probability measure on a space of outcomes $\omega$, let the data $Z$ be a measurable map from the
outcomes to a measurable space, whose points we write $z$, and let
$H_0(\omega) \subseteq \{1, \dots, L\}$ be the set of true null hypotheses among $L$ hypotheses
$H_1, \dots, H_L$, with every event $\{j \in H_0\}$ measurable. Let the local indices of
significance $\mathrm{LIS}(z) = (\mathrm{LIS}_1(z), \dots, \mathrm{LIS}_L(z)) \in \mathbb R^L$
depend measurably on $z$, with $\mathrm{LIS}_j(Z)$ a version of the conditional probability
$\mu(j \in H_0 \mid Z)$ for every $j$. For a level $\alpha \ge 0$, let $R(\omega)$ be the
sorted-prefix rejection set of $\mathrm{LIS}(Z(\omega))$: rank the indices increasingly,
$\mathrm{LIS}_{(1)} \le \dots \le \mathrm{LIS}_{(L)}$, tied values in increasing order of their
index, with hypotheses $H_{(1)}, \dots, H_{(L)}$, and reject $H_{(1)}, \dots, H_{(l)}$, where $l$ is
the largest $i$ with $1 \le i \le L$ and $\frac1i \sum_{k=1}^{i} \mathrm{LIS}_{(k)} \le \alpha$, or
nothing when there is no such $i$. Then the false discovery rate is at most $\alpha$:
$\mathbb E_\mu\big[|R \cap H_0| / \max(|R|, 1)\big] \le \alpha$, where $\mathbb E_\mu$ is the
expectation under $\mu$ and $|\cdot|$ counts elements.

Source: J. Xiao, W. Zhu and J. Guo, *BMC Bioinformatics* 14 (2013), 282, Methods, Theorem 1,
which states that the pooled procedure controls the global FDR at level $\alpha$ for its
multi-region hidden Markov model with known change points and numbers of components, and
Additional file 1, the proof of the validity part of Theorem 1, which conditions on all z-values.
Here the law of the hypotheses and the data is any law. Not stated here: the procedure applied to
the indices of significance of each region given only the z-values of that region, as in the
source's Step 1. -/
theorem integral_falseDiscoveryProportion_sortedPrefixRejections_le {Ω 𝒵 : Type*}
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace 𝒵] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Ω → 𝒵) (hZ : Measurable Z) (H0 : Ω → Finset (Fin L))
    (hH0 : ∀ j, MeasurableSet {ω | j ∈ H0 ω}) (lis : 𝒵 → Fin L → ℝ) (hlis : Measurable lis)
    (hcond : ∀ j, μ[{ω | j ∈ H0 ω}.indicator (fun _ => (1 : ℝ)) | mZ.comap Z] =ᵐ[μ]
      fun ω => lis (Z ω) j)
    {α : ℝ} (hα : 0 ≤ α) :
    ∫ ω, falseDiscoveryProportion (H0 ω) (sortedPrefixRejections (lis (Z ω)) α) ∂μ ≤ α := by
  classical
  set R : Ω → Finset (Fin L) := fun ω => sortedPrefixRejections (lis (Z ω)) α with hRdef
  set w : Finset (Fin L) → Fin L → ℝ :=
    fun S j => (if j ∈ S then (1 : ℝ) else 0) / max (S.card : ℝ) 1 with hwdef
  set g : Fin L → Ω → ℝ := fun j => {ω | j ∈ H0 ω}.indicator (fun _ => (1 : ℝ)) with hgdef
  have hm : mZ.comap Z ≤ mΩ := hZ.comap_le
  -- The false discovery proportion as a sum over the hypotheses.
  have hfdp : ∀ ω, falseDiscoveryProportion (H0 ω) (R ω) = ∑ j, g j ω * w (R ω) j := by
    intro ω
    have hcard : ((R ω ∩ H0 ω).card : ℝ) = ∑ j, (if j ∈ R ω ∩ H0 ω then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
      congr 2
      ext j
      simp
    rw [falseDiscoveryProportion, hcard, sum_div]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ H0 ω <;> by_cases hjR : j ∈ R ω <;> simp [g, w, hj, hjR]
  have hw_meas : ∀ j, StronglyMeasurable[mZ.comap Z] fun ω => w (R ω) j := fun j =>
    (((measurable_comp_sortedPrefixRejections α fun S => w S j).comp hlis).comp
      (comap_measurable Z)).stronglyMeasurable
  have hw_bound : ∀ j ω, ‖w (R ω) j‖ ≤ 1 := fun j ω => by
    have hle : (1 : ℝ) ≤ max ((R ω).card : ℝ) 1 := le_max_right _ _
    have hpos : (0 : ℝ) < max ((R ω).card : ℝ) 1 := lt_of_lt_of_le one_pos hle
    simp only [w, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    rw [div_le_one hpos]
    split_ifs <;> simp [hle]
  have hg_int : ∀ j, Integrable (g j) μ := fun j => (integrable_const (1 : ℝ)).indicator (hH0 j)
  have hlis_int : ∀ j, Integrable (fun ω => lis (Z ω) j) μ := fun j =>
    integrable_condExp.congr (hcond j)
  have hterm : ∀ j, ∫ ω, g j ω * w (R ω) j ∂μ = ∫ ω, lis (Z ω) j * w (R ω) j ∂μ := by
    intro j
    have h1 := condExp_stronglyMeasurable_mul_of_bound hm (hw_meas j) (hg_int j) 1
      (ae_of_all _ (hw_bound j))
    calc ∫ ω, g j ω * w (R ω) j ∂μ = ∫ ω, ((fun ω => w (R ω) j) * g j) ω ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp [mul_comm]
      _ = ∫ ω, (μ[(fun ω => w (R ω) j) * g j | mZ.comap Z]) ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, ((fun ω => w (R ω) j) * μ[g j | mZ.comap Z]) ω ∂μ := integral_congr_ae h1
      _ = ∫ ω, lis (Z ω) j * w (R ω) j ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hcond j] with ω hω
          simp only [Pi.mul_apply]
          rw [show (μ[g j | mZ.comap Z]) ω = lis (Z ω) j from hω, mul_comm]
  have hint1 : ∀ j, Integrable (fun ω => g j ω * w (R ω) j) μ := fun j =>
    (hg_int j).mul_bdd ((hw_meas j).mono hm).aestronglyMeasurable (ae_of_all _ (hw_bound j))
  have hint2 : ∀ j, Integrable (fun ω => lis (Z ω) j * w (R ω) j) μ := fun j =>
    (hlis_int j).mul_bdd ((hw_meas j).mono hm).aestronglyMeasurable (ae_of_all _ (hw_bound j))
  -- The posterior expected false discovery proportion is at most `α` at every outcome.
  have hpt : ∀ ω, ∑ j, lis (Z ω) j * w (R ω) j ≤ α := by
    intro ω
    have hsum : ∑ j, lis (Z ω) j * w (R ω) j =
        (∑ j ∈ R ω, lis (Z ω) j) / max ((R ω).card : ℝ) 1 := by
      rw [sum_div, ← sum_filter_add_sum_filter_not univ (· ∈ R ω)]
      rw [show (univ.filter (· ∈ R ω)) = R ω by ext; simp]
      have h0 : ∑ j ∈ univ.filter (· ∉ R ω), lis (Z ω) j * w (R ω) j = 0 :=
        sum_eq_zero fun j hj => by simp [w, (mem_filter.1 hj).2]
      rw [h0, add_zero]
      exact sum_congr rfl fun j hj => by simp [w, hj, div_eq_mul_inv]
    rw [hsum]
    rcases (R ω).eq_empty_or_nonempty with hR | hR
    · simp [hR, hα]
    · rw [max_eq_left (by exact_mod_cast hR.card_pos), div_le_iff₀ (by exact_mod_cast hR.card_pos)]
      exact sum_sortedPrefixRejections_le_mul_card (lis (Z ω)) hα
  calc ∫ ω, falseDiscoveryProportion (H0 ω) (R ω) ∂μ
      = ∫ ω, ∑ j, g j ω * w (R ω) j ∂μ := integral_congr_ae (ae_of_all _ hfdp)
    _ = ∑ j, ∫ ω, g j ω * w (R ω) j ∂μ := integral_finsetSum _ fun j _ => hint1 j
    _ = ∑ j, ∫ ω, lis (Z ω) j * w (R ω) j ∂μ := sum_congr rfl fun j _ => hterm j
    _ = ∫ ω, ∑ j, lis (Z ω) j * w (R ω) j ∂μ := (integral_finsetSum _ fun j _ => hint2 j).symm
    _ ≤ ∫ _ω, α ∂μ := integral_mono (integrable_finsetSum _ fun j _ => hint2 j)
        (integrable_const α) hpt
    _ = α := by simp

end MathlibExt.Probability.Statistics.MultipleTesting
