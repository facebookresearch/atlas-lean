/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.PosteriorDecoding
public import CSLibExt.MachineLearning.Sequence.HiddenMarkovLaw
public import MathlibExt.Probability.Statistics.MultipleTesting.SortedPrefixRejection
public import MathlibExt.Probability.Statistics.InformationCriteria
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Region-specific pooled local indices of significance

A regional forward–backward calculation gives the posterior null probability even given
all the observations. This is the step needed before applying the sorted-prefix FDR bound.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.Sequence
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped NNReal

namespace Domains.Biology.StatisticalGenetics.RegionSpecificPooledLIS

variable {R : Type*} [Fintype R] [DecidableEq R]

-- A test of just one region factors out of the sum over the remaining hidden paths.
private lemma sum_paths {X : R → Type*} [∀ r, Fintype (X r)]
    (W : ∀ r, X r → ℝ) (r : R) (g : X r → ℝ) :
    ∑ p : ∀ s, X s, (∏ s, W s (p s)) * g (p r) =
      (∏ s ∈ univ.erase r, ∑ x, W s x) * ∑ x, W r x * g x := by
  let V : ∀ s, X s → ℝ := fun s x ↦ if h : r = s then g (h.symm ▸ x) else 1
  have at_r (p : ∀ s, X s) : ∏ s, V s (p s) = g (p r) := by
    exact Fintype.prod_dite_eq r (fun s h ↦ g (h.symm ▸ p s))
  simp_rw [← at_r, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s x ↦ W s x * V s x), ← prod_erase_mul _ _ (mem_univ r)]
  congr 1
  · refine prod_congr rfl fun s hs ↦ ?_
    simp [V, (mem_erase.mp hs).1.symm]
  · simp [V]

-- The full-data posterior identity uses no cancellation of the other regions' likelihoods.
private lemma local_ratio {X : R → Type*} [∀ r, Fintype (X r)]
    (W : ∀ r, X r → ℝ) (r : R) (g : X r → ℝ) (hW : ∀ x, 0 ≤ W r x)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    let q := (∑ x, W r x * g x) / ∑ x, W r x
    q ∈ Set.Icc (0 : ℝ) 1 ∧
    ∑ p : ∀ s, X s, (∏ s, W s (p s)) * q = ∑ p : ∀ s, X s, (∏ s, W s (p s)) * g (p r) := by
  intro q
  have lo : 0 ≤ ∑ x, W r x * g x := sum_nonneg fun x _ ↦ mul_nonneg (hW x) (hg x).1
  have hi : ∑ x, W r x * g x ≤ ∑ x, W r x :=
    sum_le_sum fun x _ ↦ mul_le_of_le_one_right (hW x) (hg x).2
  have den := lo.trans hi
  have hq : q ≤ 1 ∧ (∑ x, W r x) * q = ∑ x, W r x * g x := by
    rcases den.eq_or_lt with e | h
    · have hz := le_antisymm (hi.trans e.ge) lo
      simp [q, ← e, hz]
    · exact ⟨(div_le_one₀ h).mpr hi, mul_div_cancel₀ _ h.ne'⟩
  refine ⟨⟨div_nonneg lo den, hq.1⟩, ?_⟩
  rw [sum_paths W r (fun _ ↦ q), sum_paths W r g, ← sum_mul, hq.2]

/-- Regional parameters for a binary chain. The switch probabilities `a` (null to associated)
and `b` (associated to null) cannot both vanish. The alternative is a probability mixture
of `m` normal densities with strictly positive variances.

Source: J. Xiao, W. Zhu, J. Guo, *Large-scale multiple testing in genome-wide association
studies via region-specific hidden Markov models*, BMC Bioinformatics 14 (2013), Methods,
region-specific multi-HMM, <https://doi.org/10.1186/1471-2105-14-282>, PMCID PMC3850654
(not read; unverified). -/
structure Parameters (m : ℕ) where
  /-- Transition probability from 0 to 1. -/
  a : ℝ
  /-- Transition probability from 1 to 0. -/
  b : ℝ
  /-- Both transition rows have nonnegative entries. -/
  bounds : a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1
  /-- The stationary probability formula has positive denominator. -/
  switches : 0 < b + a
  /-- Alternative mixture weights. -/
  weight : Fin m → ℝ
  /-- No negative mixture weights. -/
  nonneg : ∀ i, 0 ≤ weight i
  /-- The weights sum to one. -/
  total : ∑ i, weight i = 1
  /-- Alternative component means. -/
  mean : Fin m → ℝ
  /-- Alternative component variances. -/
  variance : Fin m → ℝ≥0
  /-- The components are nondegenerate. -/
  regular : ∀ i, variance i ≠ 0

namespace Parameters

variable {m : ℕ} (p : Parameters m)

/-- Stationary two-state HMM with null probability `b / (b + a)` and a standard normal
null emission. Here `emit` is a density with respect to Lebesgue measure, not a point mass. -/
def hmm : HMM (Fin 2) ℝ ℝ where
  init i := (if i = 0 then p.b else p.a) / (p.b + p.a)
  trans i j := if i = 0 then (if j = 0 then 1 - p.a else p.a)
    else (if j = 0 then p.b else 1 - p.b)
  emit i z := if i = 0 then gaussianPDFReal 0 1 z else
    ∑ k, p.weight k * gaussianPDFReal (p.mean k) (p.variance k) z

/-- The initial probabilities and each transition row sum to one, the initial law is
stationary, and both emission densities integrate to one. All weights are nonnegative. -/
theorem normalized :
    p.hmm.Nonneg ∧ (∑ i, p.hmm.init i) = 1 ∧ (∀ i, ∑ j, p.hmm.trans i j = 1) ∧
    (∀ j, ∑ i, p.hmm.init i * p.hmm.trans i j = p.hmm.init j) ∧
    ∀ i, (∫ z, p.hmm.emit i z) = 1 := by
  obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := p.bounds
  have hd := p.switches
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    exact div_nonneg (by split <;> assumption) hd.le
  · intro i j
    simp only [hmm]
    split_ifs <;> first | assumption | exact sub_nonneg.mpr ha' | exact sub_nonneg.mpr hb'
  · intro i z
    simp only [hmm]
    split
    · exact gaussianPDFReal_nonneg _ _ _
    · exact sum_nonneg fun k _ ↦ mul_nonneg (p.nonneg k) (gaussianPDFReal_nonneg _ _ _)
  · simp only [Fin.sum_univ_two, hmm, ↓reduceIte, one_ne_zero, ← add_div, div_self hd.ne']
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two, hmm]
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_two, hmm] <;> ring
  · intro i
    simp only [hmm]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, integral_gaussianPDFReal_eq_one _ one_ne_zero]
    simp only [hi, ↓reduceIte]
    rw [integral_finsetSum _ (fun k _ ↦
      (integrable_gaussianPDFReal (p.mean k) (p.variance k)).const_mul (p.weight k))]
    simp_rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (p.regular _), mul_one]
    exact p.total

private lemma measurable_emit (i : Fin 2) : Measurable (p.hmm.emit i) := by
  unfold hmm
  by_cases h : i = 0
  · simpa [h] using measurable_gaussianPDFReal 0 1
  simp only [h, ↓reduceIte]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_gaussianPDFReal _ _)

/-- The local index of significance at SNP `i` of a region of length `T + 1` is the
forward–backward weight of state zero given this region's z-values. On zero likelihood the
ratio is defined as zero. One may supply fitted parameters for the plug-in procedure. -/
def lis {T : ℕ} (z : Fin (T + 1) → ℝ) (i : Fin (T + 1)) : ℝ :=
  smoothed (HiddenMarkovLaw.extend T z) p.hmm i (T - i.val) 0

private lemma measurable_lis {T : ℕ} (i : Fin (T + 1)) :
    Measurable (fun z ↦ p.lis z i) := by
  have path (w : Fin (T + 1) → Fin 2) :
      Measurable (fun z ↦ pathProb p.hmm (HiddenMarkovLaw.extend T z) T w) := by
    simp_rw [pathProb_eq_prod]
    refine measurable_const.mul (Finset.measurable_prod _ fun j _ ↦ ?_)
    have he (z : Fin (T + 1) → ℝ) : HiddenMarkovLaw.extend T z j = z j := by
      simp [HiddenMarkovLaw.extend, Nat.le_of_lt_succ j.isLt]
    simp_rw [he]
    exact (p.measurable_emit _).comp (measurable_pi_apply _)
  simp_rw [lis, smoothed_eq_sum_pathProb, likelihood]
  refine Measurable.div (Finset.measurable_sum _ fun w _ ↦ ?_)
    (Finset.measurable_sum _ fun w _ ↦ path w)
  by_cases h : w i = 0
  · simpa only [h, ↓reduceIte] using path w
  · simp only [h, ↓reduceIte]; exact measurable_const

end Parameters

/-- Penalized criterion for a single chromosome. `ℓ m w` is the fitted log-likelihood at
component count `m` and change points `w`, and `d m` is the dimension of one region's
model. Each new boundary adds one region. The penalty coefficient `c` may depend on data.

Source: J. Xiao, W. Zhu, J. Guo, *Large-scale multiple testing in genome-wide association
studies via region-specific hidden Markov models*, BMC Bioinformatics 14 (2013), Methods,
Equation (1) and Algorithms 1–2 (adaptive criterion-based partitioning),
<https://doi.org/10.1186/1471-2105-14-282>, PMCID PMC3850654 (not read; unverified). -/
def criterion (ℓ : ℕ → Finset ℕ → ℝ) (d : ℕ → ℕ) (c : ℝ) (m : ℕ) (w : Finset ℕ) : ℝ :=
  -ℓ m w + c * ((w.card + 1) * d m : ℕ)

/-- Minimizing the criterion with penalty coefficient $\tfrac12\log L$ for chromosome
length `L` maximizes the log-likelihood-scale Bayesian information criterion. -/
theorem criterion_bic (ℓ : ℕ → Finset ℕ → ℝ) (d : ℕ → ℕ) (L m : ℕ) (w : Finset ℕ) :
    criterion ℓ d (Real.log L / 2) m w = -bic (ℓ m w) ((w.card + 1) * d m) L := by
  unfold criterion bic
  ring

/-- The optimization target for dynamic programming on a chromosome: choose a component
count in `counts` and any subset of the candidate haplotype-block boundaries. The fitted
log-likelihoods (from EM) and penalty coefficient (from sliding-window dimension-jump
calibration rather than BIC) are inputs. This specifies the minimizing choices, not the
fitting, calibration or search algorithms. -/
def IsSelected (ℓ : ℕ → Finset ℕ → ℝ) (d : ℕ → ℕ) (c : ℝ) (counts boundaries : Finset ℕ)
    (m : ℕ) (w : Finset ℕ) : Prop :=
  m ∈ counts ∧ w ⊆ boundaries ∧
    ∀ k ∈ counts, ∀ v ⊆ boundaries, criterion ℓ d c m w ≤ criterion ℓ d c k v

/-- With a nonempty finite grid of component counts and a finite set of eligible boundaries,
an optimal count and partition exist. The search includes the option of no change points. -/
theorem exists_selected (ℓ : ℕ → Finset ℕ → ℝ) (d : ℕ → ℕ) (c : ℝ)
    (counts boundaries : Finset ℕ) (h : counts.Nonempty) :
    ∃ m w, IsSelected ℓ d c counts boundaries m w := by
  obtain ⟨⟨m, w⟩, hw, opt⟩ := exists_min_image (counts ×ˢ boundaries.powerset)
    (fun x ↦ criterion ℓ d c x.1 x.2) (h.product (powerset_nonempty _))
  simp only [mem_product, mem_powerset] at hw
  exact ⟨m, w, hw.1, hw.2, fun k hk v hv ↦ opt (k, v) (mem_product.mpr ⟨hk, mem_powerset.mpr hv⟩)⟩

/-- **Last-boundary dynamic program at a fixed mixture size.** For a chromosome of length
`L`, let `ℓ j m w` be the fitted log-likelihood through position `j`. Assume appending a
region from boundary `i` to `j` adds `segment i j`, independent of earlier cuts. Suppose
`best j` is feasible and its criterion is no larger than either the uncut cost or any cost
of appending a single region to `best i` at an eligible boundary `i < j`. Then `best j`
minimizes the criterion over all eligible partitions of that prefix. This verification of
the recurrence is derived here. -/
theorem last_boundary (L m : ℕ) (B : Finset ℕ) (ℓ : ℕ → ℕ → Finset ℕ → ℝ) (d : ℕ → ℕ)
    (c : ℝ) (segment : ℕ → ℕ → ℝ) (best : ℕ → Finset ℕ)
    (additive : ∀ j ≤ L, ∀ i ∈ B.filter (· < j), ∀ w ⊆ B.filter (· < i),
      ℓ j m (insert i w) = ℓ i m w + segment i j)
    (valid : ∀ j ≤ L, best j ⊆ B.filter (· < j))
    (step : ∀ j ≤ L, criterion (ℓ j) d c m (best j) ≤ criterion (ℓ j) d c m ∅ ∧
      ∀ i ∈ B.filter (· < j), criterion (ℓ j) d c m (best j) ≤
        criterion (ℓ j) d c m (insert i (best i)))
    (j : ℕ) (hj : j ≤ L) (w : Finset ℕ) (hw : w ⊆ B.filter (· < j)) :
    criterion (ℓ j) d c m (best j) ≤ criterion (ℓ j) d c m w := by
  induction w using Finset.induction_on_max generalizing j with
  | empty => exact (step j hj).1
  | insert i w hi ih =>
    have hcut := hw (mem_insert_self i w)
    have hiL := (mem_filter.mp hcut).2.le.trans hj
    have hprev : w ⊆ B.filter (· < i) := fun k hk ↦
      mem_filter.mpr ⟨(mem_filter.mp (hw (mem_insert_of_mem hk))).1, hi k hk⟩
    have extra (v : Finset ℕ) (hv : v ⊆ B.filter (· < i)) :
        criterion (ℓ j) d c m (insert i v) =
          criterion (ℓ i) d c m v + (c * d m - segment i j) := by
      have hn : i ∉ v := fun h ↦ (lt_irrefl i) (mem_filter.mp (hv h)).2
      rw [criterion, criterion, additive j hj i hcut v hv, card_insert_of_notMem hn]
      push_cast
      ring
    refine ((step j hj).2 i hcut).trans ?_
    rw [extra _ (valid i hiL), extra w hprev]
    exact add_le_add_left (ih i hiL hprev) _

/-- A fixed segmentation, encoded by the successive nonempty region lengths `last r + 1`.
Regions can be indexed by chromosome-region pairs. The mixture size is shared within a
chromosome. `site` numbers the disjoint union of regional positions, with no repetitions or
omissions, for a single pooled ranking of all `L` SNPs. -/
structure Design (R : Type*) (L : ℕ) where
  /-- Chromosome containing each region. -/
  chromosome : R → ℕ
  /-- Number of alternative components on each chromosome. -/
  components : ℕ → ℕ
  /-- Last zero-based position in each region. -/
  last : R → ℕ
  /-- Global SNP numbering, also used to break ties. -/
  site : Fin L ≃ Σ r, Fin (last r + 1)

namespace Design

variable {L : ℕ} (D : Design R L)

omit [DecidableEq R] in
/-- The number of pooled hypotheses is the sum of all region lengths. -/
theorem pooled_size : L = ∑ r, (D.last r + 1) := by
  simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr D.site

/-- One set of HMM parameters per region, with the prescribed component counts. -/
abbrev Fit := ∀ r, Parameters (D.components (D.chromosome r))

/-- One binary hidden path per region, state zero meaning no association. -/
abbrev Paths := ∀ r, Fin (D.last r + 1) → Fin 2

/-- The z-values for all SNPs, grouped by region. -/
abbrev Panel := ∀ r, Fin (D.last r + 1) → ℝ

variable (ψ : D.Fit)

/-- Local null probabilities in global SNP order, each using only its own region. -/
def pooled (z : D.Panel) (j : Fin L) : ℝ :=
  (ψ (D.site j).1).lis (z (D.site j).1) (D.site j).2

/-- The set of true nulls in the given realization of all hidden states. -/
def nulls (p : D.Paths) : Finset (Fin L) :=
  univ.filter fun j ↦ p (D.site j).1 (D.site j).2 = 0

/-- Joint density of all the hidden paths and z-values, relative to counting measure on
paths and product Lebesgue measure on observations. Regions are independent. Each regional
`pathProb` multiplies the Markov path probability by the conditional emission densities. -/
def density (p : D.Paths) (z : D.Panel) : ℝ :=
  ∏ r, pathProb (ψ r).hmm (HiddenMarkovLaw.extend (D.last r) (z r)) (D.last r) (p r)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {θ : Ω → D.Paths} {Z : Ω → D.Panel}

/-- The multi-region HMM law: the measurable hidden states `θ` and observations `Z` have
joint density `density`, expressed by integration against all measurable tests taking values
in $[0,1]$. The state space is finite, so measurability in the data at each path suffices.
This specifies the law before conditioning on any data. -/
structure IsModel (P : Measure Ω) (θ : Ω → D.Paths) (Z : Ω → D.Panel) : Prop where
  /-- The hidden states are random variables. -/
  states : Measurable θ
  /-- The z-values are random variables. -/
  data : Measurable Z
  /-- Expectations under the joint law use the product of the regional path densities. -/
  joint : ∀ f : D.Paths → D.Panel → ℝ, (∀ p, Measurable (f p)) →
    (∀ p z, f p z ∈ Set.Icc (0 : ℝ) 1) →
    (∫ ω, f (θ ω) (Z ω) ∂P) = ∫ z, ∑ p, D.density ψ p z * f p z

/-- **Region-specific pooled LIS procedure.** For each SNP, use forward–backward with
its region's z-values and parameters `ψ` to compute the posterior probability of state zero.
Pool these local indices of significance over all regions and chromosomes. Reject the
longest prefix of the increasing ranking whose mean is at most `α`, rejecting nothing if no
nonempty prefix qualifies. The global index in `site` breaks ties. The procedure accepts
fitted parameters, but `Design.global_fdr` concerns only the true parameters.

Source: J. Xiao, W. Zhu, J. Guo, *Large-scale multiple testing in genome-wide association
studies via region-specific hidden Markov models*, BMC Bioinformatics 14 (2013), Methods,
region-specific multi-HMM, Equation (1) and Algorithms 1–2 (adaptive criterion-based
partitioning), pooled FDR control procedure (Steps 1–3) and Theorem 1,
<https://doi.org/10.1186/1471-2105-14-282>, PMCID PMC3850654 (not read; unverified). -/
def rejections (z : D.Panel) (α : ℝ) : Finset (Fin L) := sortedPrefixRejections (D.pooled ψ z) α

omit [Fintype R] [DecidableEq R] in
private lemma measurable_pooled (j : Fin L) : Measurable fun z ↦ D.pooled ψ z j :=
  ((ψ (D.site j).1).measurable_lis (D.site j).2).comp (measurable_pi_apply _)

omit [Fintype R] [DecidableEq R] in
private lemma null_event (hθ : Measurable θ) (j : Fin L) :
    MeasurableSet {ω | j ∈ D.nulls (θ ω)} := by
  simp only [nulls, mem_filter, mem_univ, true_and]
  exact measurableSet_eq_fun ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hθ))
    measurable_const

private lemma pooled_density (z : D.Panel) (j : Fin L) :
    D.pooled ψ z j ∈ Set.Icc (0 : ℝ) 1 ∧
    ∑ p, D.density ψ p z * D.pooled ψ z j =
      ∑ p, D.density ψ p z * (if j ∈ D.nulls p then 1 else 0) := by
  let W := fun r ↦ pathProb (ψ r).hmm (HiddenMarkovLaw.extend (D.last r) (z r)) (D.last r)
  let r := (D.site j).1
  let i : Fin (D.last r + 1) := (D.site j).2
  let g := fun x : Fin (D.last r + 1) → Fin 2 ↦ if x i = 0 then (1 : ℝ) else 0
  have hW (x) : 0 ≤ W r x := pathProb_nonneg _ (ψ r).normalized.1 _ x
  have hg (x) : g x ∈ Set.Icc (0 : ℝ) 1 := by unfold g; split <;> simp
  have hq : D.pooled ψ z j = (∑ x, W r x * g x) / ∑ x, W r x := by
    simp only [pooled, Parameters.lis, smoothed_eq_sum_pathProb, likelihood, W, g, i, r,
      mul_ite, mul_one, mul_zero]
  rw [hq]
  simpa only [density, nulls, mem_filter, mem_univ, true_and, W, g, i, r] using
    local_ratio W r g hW hg

/-- For any panel of positive likelihood, the mean regional LIS in any call set is the
posterior mean false discovery proportion. In particular, taking successive prefixes of
the pooled ranking gives the running means used for rejection. Both means are zero for
an empty call set. -/
theorem posterior_fdp (z : D.Panel) (hz : 0 < ∑ p, D.density ψ p z) (S : Finset (Fin L)) :
    (∑ p, D.density ψ p z * falseDiscoveryProportion (D.nulls p) S) / (∑ p, D.density ψ p z) =
      (∑ j ∈ S, D.pooled ψ z j) / S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [falseDiscoveryProportion]
  have hcard : 1 ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  rw [div_eq_iff hz.ne', mul_comm, ← mul_div_assoc]
  simp_rw [falseDiscoveryProportion, max_eq_left hcard, ← filter_mem_eq_inter, ← sum_boole,
    ← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  refine congrArg (· / (S.card : ℝ)) (sum_congr rfl fun j _ ↦ ?_)
  rw [sum_mul]
  exact (D.pooled_density ψ z j).2.symm

-- This works for the full observation σ-algebra or any smaller one that still reveals
-- the regional LIS. Lift each of its events to a measurable set of panels.
private lemma posterior_of_le (h : D.IsModel ψ P θ Z) (j : Fin L) {m : MeasurableSpace Ω}
    (hm : m ≤ MeasurableSpace.comap Z inferInstance)
    (hq : Measurable[m] fun ω ↦ D.pooled ψ (Z ω) j) :
    P[{ω | j ∈ D.nulls (θ ω)}.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P]
      fun ω ↦ D.pooled ψ (Z ω) j := by
  classical
  let _ : MeasurableSpace Ω := mΩ
  have hm' : m ≤ mΩ := hm.trans h.data.comap_le
  have hqint : Integrable (fun ω ↦ D.pooled ψ (Z ω) j) P := by
    apply Integrable.of_bound ((D.measurable_pooled ψ j).comp h.data).aestronglyMeasurable 1
    refine ae_of_all _ fun ω ↦ ?_
    have e := (D.pooled_density ψ (Z ω) j).1
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg e.1]
    exact e.2
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm'
    ((integrable_const (1 : ℝ)).indicator (D.null_event h.states j))
    (fun _ _ _ ↦ hqint.integrableOn) ?_ hq.stronglyMeasurable.aestronglyMeasurable).symm
  intro s hs _
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hm s hs)
  let f := fun (_ : D.Paths) z ↦ if z ∈ A then D.pooled ψ z j else 0
  let g := fun p z ↦ if z ∈ A then (if j ∈ D.nulls p then (1 : ℝ) else 0) else 0
  have hf (p) : Measurable (f p) := Measurable.ite hA (D.measurable_pooled ψ j) measurable_const
  have hg (p) : Measurable (g p) := Measurable.ite hA measurable_const measurable_const
  have bf (p z) : f p z ∈ Set.Icc (0 : ℝ) 1 := by
    unfold f; split
    · exact (D.pooled_density ψ z j).1
    · simp
  have bg (p z) : g p z ∈ Set.Icc (0 : ℝ) 1 := by unfold g; split_ifs <;> simp
  rw [← integral_indicator (hA.preimage h.data), ← integral_indicator (hA.preimage h.data)]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq]
  change (∫ ω, f (θ ω) (Z ω) ∂P) = ∫ ω, g (θ ω) (Z ω) ∂P
  rw [h.joint f hf bf, h.joint g hg bg]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ A
  · simpa only [f, g, hz, ↓reduceIte] using (D.pooled_density ψ z j).2
  · simp [f, g, hz]

/-- **Regional and global posterior null probabilities agree.** Under the multi-region
HMM law with the true parameters, the regional forward–backward score of each SNP is a
version of its probability of being null both given just its own region's observations
and given the entire panel. -/
theorem posterior (h : D.IsModel ψ P θ Z) (j : Fin L) :
    let Y := fun ω ↦ Z ω (D.site j).1
    let g := {ω | j ∈ D.nulls (θ ω)}.indicator (fun _ ↦ (1 : ℝ))
    (P[g | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ D.pooled ψ (Z ω) j) ∧
    (P[g | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun ω ↦ D.pooled ψ (Z ω) j) := by
  intro Y g
  constructor
  · apply D.posterior_of_le ψ h j
    · exact ((measurable_pi_apply _).comp (comap_measurable Z)).comap_le
    · exact ((ψ (D.site j).1).measurable_lis (D.site j).2).comp (comap_measurable Y)
  · exact D.posterior_of_le ψ h j le_rfl ((D.measurable_pooled ψ j).comp (comap_measurable Z))

/-- **Global FDR control for region-specific pooled LIS.** For the multi-region HMM with
known change points and mixture sizes, use the true regional parameters to compute the local
indices and pool them at any level `α ≥ 0`. The expected proportion of false discoveries
among all rejections is at most `α`, with proportion zero for an empty set of rejections.
This does not assert control under data-driven segmentation, component selection or EM fits.

Source: J. Xiao, W. Zhu, J. Guo, *Large-scale multiple testing in genome-wide association
studies via region-specific hidden Markov models*, BMC Bioinformatics 14 (2013), Methods,
pooled FDR control procedure (Steps 1–3) and Theorem 1, <https://doi.org/10.1186/1471-2105-14-282>,
PMCID PMC3850654 (not read; unverified). -/
theorem global_fdr (h : D.IsModel ψ P θ Z) {α : ℝ} (hα : 0 ≤ α) :
    ∫ ω, falseDiscoveryProportion (D.nulls (θ ω)) (D.rejections ψ (Z ω) α) ∂P ≤ α :=
  integral_falseDiscoveryProportion_sortedPrefixRejections_le Z h.data (fun ω ↦ D.nulls (θ ω))
    (D.null_event h.states) (D.pooled ψ) (Measurable.of_eval (D.measurable_pooled ψ))
    (fun j ↦ (D.posterior ψ h j).2) hα

end Design

end Domains.Biology.StatisticalGenetics.RegionSpecificPooledLIS
