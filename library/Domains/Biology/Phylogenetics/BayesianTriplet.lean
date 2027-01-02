/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescentSitePatterns
public import Domains.Biology.Phylogenetics.GTRInference
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.Linarith

/-!
# Consistency of Bayesian triplet inference

Averaging each site probability before multiplying and integrating the whole likelihood
for a shared divergence-time draw need not give the same score. Both favor the same topology
when the count of its cherry pattern is strictly largest among the three cherry patterns.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Phylogenetics.BayesianTriplet

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Function
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent.SitePatterns
open MathlibExt.Biology.Phylogenetics.GTRInference

variable {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (p : Θ → Params)

/-- The root and cherry times and both population sizes are measurable.
`Params` enforces a positive cherry time below the root time and two
positive population sizes. The same parameter law is used for all three topologies. -/
def MeasurableParams (p : Θ → Params) : Prop :=
  Measurable fun t => ((p t).τ₀, (p t).τ₁, (p t).θ₀, (p t).θ₁)

/-- Uniform-topology prior scores, omitting common factors. `shared = false` multiplies
prior-averaged site probabilities. `shared = true` integrates the product for a single
parameter shared by all sites. `d` counts the five Jukes–Cantor pattern classes.

Source: Andrew Richards and Laura Kubatko, "Bayesian Weighted Triplet and Quartet Methods
for Species Tree Inference", arXiv (2020), Section 2 (Definitions 1–2), Section 3
(site-pattern likelihood, priors and posterior over topologies, Theorem 3.1), Appendix
(three-taxon site-pattern probabilities), <https://doi.org/10.48550/arXiv.2010.06063>
(not read; unverified). The shared-parameter comparison is derived here. -/
def score (shared : Bool) (d : SitePattern → ℕ) (S : RootedTriple) : ℝ :=
  if shared then ∫ t, ismlLikelihood d S (p t) ∂ν
  else ∏ j, (∫ t, marginalPatternProb S (p t) j ∂ν) ^ d j

/-- Posterior probability of one rooted triplet, normalizing the three scores for a
uniform topology prior. -/
def posterior (shared : Bool) (d : SitePattern → ℕ) (S : RootedTriple) : ℝ :=
  score ν p shared d S / ∑ T, score ν p shared d T

private lemma measurable_site (hp : MeasurableParams p) (S : RootedTriple) (j : SitePattern) :
    Measurable fun t => marginalPatternProb S (p t) j := by
  have h₀ : Measurable (fun t => (p t).τ₀) := hp.fst
  have h₁ : Measurable (fun t => (p t).τ₁) := hp.snd.fst
  have h₂ : Measurable (fun t => (p t).θ₀) := hp.snd.snd.fst
  have h₃ : Measurable (fun t => (p t).θ₁) := hp.snd.snd.snd
  have m₀ : Measurable (fun x : Θ × (ℝ × ℝ) => (p x.1).τ₀) := h₀.comp measurable_fst
  have m₁ : Measurable (fun x : Θ × (ℝ × ℝ) => (p x.1).τ₁) := h₁.comp measurable_fst
  have m₂ : Measurable (fun x : Θ × (ℝ × ℝ) => (p x.1).θ₀) := h₂.comp measurable_fst
  have m₃ : Measurable (fun x : Θ × (ℝ × ℝ) => (p x.1).θ₁) := h₃.comp measurable_fst
  let f := fun x : Θ × (ℝ × ℝ) => ∑ G, mscDensity S (p x.1) G x.2 *
    patternProb G x.2.1 x.2.2 j
  have hm : Measurable f := by
    apply Finset.measurable_fun_sum
    intro G _
    apply Measurable.mul
    · have hch : MeasurableSet {x : Θ × (ℝ × ℝ) | x.2 ∈ cherryRegion (p x.1)} :=
        (measurableSet_lt (h₀.comp measurable_fst) measurable_snd.fst).inter
          ((measurableSet_lt (h₁.comp measurable_fst) measurable_snd.snd).inter
            (measurableSet_lt measurable_snd.snd (h₀.comp measurable_fst)))
      have hrt : MeasurableSet {x : Θ × (ℝ × ℝ) | x.2 ∈ rootRegion (p x.1)} :=
        (measurableSet_lt (h₀.comp measurable_fst) measurable_snd.snd).inter
          (measurableSet_lt measurable_snd.snd measurable_snd.fst)
      have hroot : Measurable fun x : Θ × (ℝ × ℝ) =>
          (rootRegion (p x.1)).indicator (rootDensity (p x.1)) x.2 :=
        Measurable.indicator (f := fun x : Θ × (ℝ × ℝ) => rootDensity (p x.1) x.2)
          (by unfold rootDensity; fun_prop) hrt
      unfold mscDensity
      by_cases he : G = S
      · simp only [he, ite_true]
        exact (Measurable.indicator (f := fun x => cherryDensity (p x.1) x.2)
          (by unfold cherryDensity; fun_prop) hch).add hroot
      · simp only [he, ite_false, zero_add]
        exact hroot
    · simp only [patternProb_eq]
      split_ifs <;> fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

-- Reindex the gene-tree sum by the same exchange as the species topology.
private lemma relabel_site (S T : RootedTriple) (j : SitePattern) :
    (∫ t, marginalPatternProb T (p t) j ∂ν) =
      ∫ t, marginalPatternProb S (p t) (Equiv.swap S.cherryPattern T.cherryPattern j) ∂ν := by
  refine integral_congr_ae (.of_forall fun t => ?_)
  unfold marginalPatternProb
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← Equiv.sum_comp (Equiv.swap S T) (fun G => mscDensity S (p t) G x *
    patternProb G x.1 x.2 (Equiv.swap S.cherryPattern T.cherryPattern j))]
  refine sum_congr rfl fun G _ => ?_
  have h : (Equiv.swap S T G).cherryPattern = Equiv.swap S.cherryPattern T.cherryPattern
      G.cherryPattern := by
    simp only [Equiv.swap_apply_def, RootedTriple.cherryPattern_inj]
    split_ifs <;> rfl
  have he : Equiv.swap S T G = S ↔ G = T := by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have h₀ : Equiv.swap S.cherryPattern T.cherryPattern j = .xxx ↔ j = .xxx := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne S.cherryPattern_ne_xxx.symm
      T.cherryPattern_ne_xxx.symm]
  have h₁ : Equiv.swap S.cherryPattern T.cherryPattern j = .xyz ↔ j = .xyz := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne S.cherryPattern_ne_xyz.symm
      T.cherryPattern_ne_xyz.symm]
  simp only [mscDensity, he, patternProb_eq, h₀, h₁, h, EmbeddingLike.apply_eq_iff_eq]

variable [IsProbabilityMeasure ν]

private lemma integral_positive {f : Θ → ℝ} (hi : Integrable f ν) (hf : ∀ t, 0 < f t) :
    0 < ∫ t, f t ∂ν := by
  have hs : Function.support f = Set.univ := Set.eq_univ_of_forall fun t => (hf t).ne'
  rw [integral_pos_iff_support_of_nonneg (fun t => (hf t).le) hi, hs, measure_univ]
  exact zero_lt_one

omit [MeasurableSpace Θ] in
private lemma site_le_one (t : Θ) (S : RootedTriple) (j : SitePattern) :
    marginalPatternProb S (p t) j ≤ 1 := by
  rw [← sum_marginalPatternProb S (p t)]
  exact single_le_sum (f := marginalPatternProb S (p t))
    (fun i _ => (marginalPatternProb_pos _ _ i).le) (mem_univ j)

private lemma site_int (hp : MeasurableParams p) (S : RootedTriple) (j : SitePattern) :
    Integrable (fun t => marginalPatternProb S (p t) j) ν := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_site p hp S j).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_pos (marginalPatternProb_pos _ _ _)]
  exact site_le_one p t S j

private lemma joint_int (hp : MeasurableParams p) (d : SitePattern → ℕ) (S : RootedTriple) :
    Integrable (fun t => ismlLikelihood d S (p t)) ν := by
  have hm : Measurable fun t => ismlLikelihood d S (p t) := by
    unfold ismlLikelihood
    exact Finset.measurable_fun_prod _ fun j _ => (measurable_site p hp S j).pow_const _
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with t
  have h (j) := (marginalPatternProb_pos S (p t) j).le
  rw [Real.norm_eq_abs, ismlLikelihood,
    abs_of_nonneg (prod_nonneg fun j _ => pow_nonneg (h j) _)]
  exact prod_le_one₀ (fun j _ => pow_nonneg (h j) _)
    (fun j _ => pow_le_one₀ (h j) (site_le_one p t S j))

private lemma score_pos (hp : MeasurableParams p) (shared : Bool) (d : SitePattern → ℕ)
    (S : RootedTriple) : 0 < score ν p shared d S := by
  unfold score
  split
  · exact integral_positive ν (joint_int ν p hp d S) fun t =>
      prod_pos fun j _ => pow_pos (marginalPatternProb_pos _ _ j) _
  · exact prod_pos fun j _ => pow_pos (integral_positive ν (site_int ν p hp S j)
      fun t => marginalPatternProb_pos _ _ _) _

private lemma score_lt (hp : MeasurableParams p) (shared : Bool) {d : SitePattern → ℕ}
    {S T : RootedTriple} (h : T ≠ S)
    (hd : ∀ R : RootedTriple, R ≠ S → d R.cherryPattern < d S.cherryPattern) :
    score ν p shared d T < score ν p shared d S := by
  cases shared
  case true =>
    change (∫ t, ismlLikelihood d T (p t) ∂ν) < ∫ t, ismlLikelihood d S (p t) ∂ν
    rw [← sub_pos, ← integral_sub (joint_int ν p hp d S) (joint_int ν p hp d T)]
    exact integral_positive ν ((joint_int ν p hp d S).sub (joint_int ν p hp d T))
      fun t => sub_pos.mpr (ismlLikelihood_lt hd (p t) h)
  case false =>
    let q := fun j => ∫ t, marginalPatternProb S (p t) j ∂ν
    let a := S.cherryPattern
    let b := T.cherryPattern
    have hab : b ≠ a := fun he => h (RootedTriple.cherryPattern_inj.mp he)
    have hq (j) : 0 < q j := integral_positive ν (site_int ν p hp S j)
      fun t => marginalPatternProb_pos _ _ _
    have gap : q b < q a := by
      unfold q
      rw [← sub_pos, ← integral_sub (site_int ν p hp S a) (site_int ν p hp S b)]
      exact integral_positive ν ((site_int ν p hp S a).sub (site_int ν p hp S b))
        fun t => sub_pos.mpr (marginalPatternProb_lt S (p t) h)
    rw [← Real.log_lt_log_iff (score_pos ν p hp false d T) (score_pos ν p hp false d S)]
    simp only [score, Bool.false_eq_true, ite_false, relabel_site ν p S T]
    rw [Real.log_prod fun j _ => (pow_pos (hq _) _).ne',
      Real.log_prod fun j _ => (pow_pos (hq _) _).ne', ← sub_pos, ← sum_sub_distrib]
    let L := Real.log (q a) - Real.log (q b)
    have diff (j) : Real.log (q j ^ d j) - Real.log (q (Equiv.swap a b j) ^ d j) =
        (if j = a then d a * L else 0) - (if j = b then d b * L else 0) := by
      by_cases hj : j = a
      · subst j
        simp [L, hab.symm, Real.log_pow, mul_sub]
      by_cases hk : j = b
      · subst j
        simp [L, hab, Real.log_pow, mul_sub]
      simp [Equiv.swap_apply_of_ne_of_ne hj hk, hj, hk]
    change 0 < ∑ j, (Real.log (q j ^ d j) - Real.log (q (Equiv.swap a b j) ^ d j))
    simp only [diff, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← sub_mul]
    exact mul_pos (sub_pos.mpr (by exact_mod_cast hd T h))
      (sub_pos.mpr (Real.log_lt_log (hq b) gap))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pattern counts for the first `n` sites of the three-taxon alignment. -/
def counts (X : ℕ → Ω → SitePattern) (n : ℕ) (ω : Ω) (j : SitePattern) : ℕ :=
  #{i ∈ range n | X i ω = j}

/-- Both scoring rules select `S` as the unique posterior mode. -/
def Selects (d : SitePattern → ℕ) (S : RootedTriple) : Prop :=
  ∀ shared T, T ≠ S → posterior ν p shared d T < posterior ν p shared d S

private lemma selects_of_counts (hp : MeasurableParams p) {d : SitePattern → ℕ} {S : RootedTriple}
    (hd : ∀ R : RootedTriple, R ≠ S → d R.cherryPattern < d S.cherryPattern) :
    Selects ν p d S := by
  intro shared T h
  exact div_lt_div_of_pos_right (score_lt ν p hp shared h hd)
    (sum_pos (fun R _ => score_pos ν p hp shared d R) ⟨S, mem_univ _⟩)

/-- The five site classes carry the discrete σ-algebra. -/
local instance : MeasurableSpace SitePattern := ⊤

local instance : MeasurableSingletonClass SitePattern :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A sequence of identically distributed site-pattern classes under the clock multispecies
coalescent with Jukes–Cantor substitutions, topology `S` and true parameters `q`.
The columns need only be pairwise independent. -/
def Sample (P : Measure Ω) (X : ℕ → Ω → SitePattern) (S : RootedTriple) (q : Params) : Prop :=
  (∀ i, Measurable (X i)) ∧ Pairwise ((· ⟂ᵢ[P] ·) on X) ∧
    (∀ i, IdentDistrib (X i) (X 0) P P) ∧
    ∀ j, P.real (X 0 ⁻¹' {j}) = marginalPatternProb S q j

private lemma measurable_counts {X : ℕ → Ω → SitePattern} (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (counts X n) := by
  apply Measurable.of_eval
  intro j
  simp only [counts, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurableSet_eq_fun (hX i) measurable_const) measurable_const measurable_const

omit [IsProbabilityMeasure ν] in
private lemma measurable_selects {X : ℕ → Ω → SitePattern} (hX : ∀ i, Measurable (X i))
    (n : ℕ) (S : RootedTriple) : MeasurableSet {ω | Selects ν p (counts X n ω) S} :=
  measurable_counts hX n (Set.Countable.measurableSet (Set.to_countable _) :
    MeasurableSet {d | Selects ν p d S})

/-- For independent sites on a rooted triplet under the clock coalescent and JC69,
both posterior scores with uniform topology prior select the true topology uniquely
with probability tending to one. The parameter prior is any common probability law
on measurable positive ordered times and positive population sizes. It need not
concentrate near the true parameters. `score` distinguishes the product of prior means
from a single prior mean of the product. The result uses the cherry-pattern gap
`marginalPatternProb_lt` and the strong law `ae_tendsto_empiricalFreq`.

Source: Andrew Richards and Laura Kubatko, "Bayesian Weighted Triplet and Quartet Methods
for Species Tree Inference", arXiv (2020), Section 2 (Definitions 1–2), Section 3
(site-pattern likelihood, priors and posterior over topologies, Theorem 3.1), Appendix
(three-taxon site-pattern probabilities), <https://doi.org/10.48550/arXiv.2010.06063>
(not read; unverified).

Source: J. Chifman and L. Kubatko, "Identifiability of the unrooted species tree topology
under the coalescent model with time-reversible substitution processes, site-specific rate
variation, and invariable sites", Journal of Theoretical Biology 374 (2015), 35–47,
<https://doi.org/10.1016/j.jtbi.2015.03.006> (not read; unverified). -/
theorem consistent (hp : MeasurableParams p) {X : ℕ → Ω → SitePattern} {S : RootedTriple}
    {q : Params} (hX : Sample P X S q) :
    Tendsto (fun n => P.real {ω | Selects ν p (counts X n ω) S}) atTop (𝓝 1) := by
  have hl := ae_tendsto_empiricalFreq hX.1 hX.2.1 hX.2.2.1 hX.2.2.2
  have he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Selects ν p (counts X n ω) S := by
    filter_upwards [hl] with ω hω
    apply Eventually.mono _ fun n hn => selects_of_counts ν p hp hn
    apply eventually_all.mpr
    intro T
    by_cases h : T = S
    · exact .of_forall fun _ ht => (ht h).elim
    have hw := tendsto_pi_nhds.mp hω
    filter_upwards [(hw T.cherryPattern).eventually_lt (hw S.cherryPattern)
      (marginalPatternProb_lt S q h)] with n hn
    intro _
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left hn (by positivity : 0 ≤ (n : ℝ)⁻¹))
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    MeasurableSet.univ (fun n => measurable_selects ν p hX.1 n S) (by
      filter_upwards [he] with ω hω
      filter_upwards [hω] with n hn using iff_of_true hn (Set.mem_univ ω))
  rw [measure_univ] at h
  simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h

open Cslib.Bioinformatics.Phylogenetics.Splits (Triplet DisplaysTriplet eq_of_displaysTriplet_iff)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)

/-- The unordered three-taxon subsets of the `n` labels. -/
abbrev Three (n : ℕ) := ↥((univ : Finset (Fin n)).powersetCard 3)

variable {n : ℕ}

/-- A triplet profile `S` records the restrictions of the hierarchy `H`. For each three-taxon
set `u`, the labeling `out u` identifies the three rooted topologies with their outgroups. -/
def Resolves (out : ∀ u : Three n, RootedTriple ≃ ↥u.val)
    (H : Finset (Finset (Fin n))) (S : Three n → RootedTriple) : Prop :=
  ∀ (t : Triplet (Fin n)) (ht : ({t.x, t.y, t.z} : Finset (Fin n)) ∈ univ.powersetCard 3),
    let u : Three n := ⟨{t.x, t.y, t.z}, ht⟩
    DisplaysTriplet H t ↔ (out u (S u)).val = t.z

private lemma determined {out : ∀ u : Three n, RootedTriple ≃ ↥u.val}
    {H H' : Finset (Finset (Fin n))} {S : Three n → RootedTriple}
    (hH : IsBinaryHierarchy univ H) (hH' : IsBinaryHierarchy univ H')
    (hs : Resolves out H S) (hs' : Resolves out H' S) : H = H' := by
  apply eq_of_displaysTriplet_iff hH hH'
  rintro ⟨x, y, z⟩
  by_cases hx : x = z
  · subst x
    constructor <;> rintro ⟨C, _, hz, _, hn⟩ <;> exact (hn hz).elim
  by_cases hy : y = z
  · simp [DisplaysTriplet, hy]
  by_cases hxy : x = y
  · subst y
    exact iff_of_true ⟨{x}, hH.2.2.1 _ (mem_univ _), by simp, by simp, by simp [Ne.symm hx]⟩
      ⟨{x}, hH'.2.2.1 _ (mem_univ _), by simp, by simp, by simp [Ne.symm hx]⟩
  have ht : ({x, y, z} : Finset (Fin n)) ∈ univ.powersetCard 3 := by
    rw [mem_powersetCard, card_insert_of_notMem (by simp [hx, hxy]), card_pair hy]
    exact ⟨subset_univ _, rfl⟩
  exact (hs ⟨x, y, z⟩ ht).trans (hs' ⟨x, y, z⟩ ht).symm

/-- For a binary hierarchy on `n` labels, take one three-taxon alignment per unordered
triple, each satisfying the sampling assumptions of `consistent` for its true restriction.
Use a common measurable parameter prior with positive ordered times and positive population
sizes, and uniform topology priors. No independence between alignments is required.
For every positive `ε`, all `n.choose 3` triplets have the correct unique MAP topology
under both rules simultaneously with probability at least `1 - ε` for all sufficiently
large numbers of sites. On that event every binary hierarchy realizing MAP resolutions
is the true one, by `eq_of_displaysTriplet_iff`.

Source: Andrew Richards and Laura Kubatko, "Bayesian Weighted Triplet and Quartet Methods
for Species Tree Inference", arXiv (2020), Section 2 (Definitions 1–2), Section 3
(site-pattern likelihood, priors and posterior over topologies, Theorem 3.1), Appendix
(three-taxon site-pattern probabilities), <https://doi.org/10.48550/arXiv.2010.06063>
(not read; unverified). -/
theorem wholeTree (hp : MeasurableParams p) {H : Finset (Finset (Fin n))}
    (hH : IsBinaryHierarchy univ H) (out : ∀ u : Three n, RootedTriple ≃ ↥u.val)
    (S : Three n → RootedTriple) (hs : Resolves out H S)
    (X : Three n → ℕ → Ω → SitePattern) (q : Three n → Params)
    (hX : ∀ i, Sample P (X i) (S i) (q i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      let A := {ω | ∀ i, Selects ν p (counts (X i) m ω) (S i)}
      1 - ε ≤ P.real A ∧
      ∀ ω ∈ A, ∀ (shared : Bool) (S' : Three n → RootedTriple),
        (∀ i, IsMaxOn (posterior ν p shared (counts (X i) m ω)) Set.univ (S' i)) →
        ∀ H', IsBinaryHierarchy univ H' → Resolves out H' S' → H' = H := by
  let good := fun i m => {ω | Selects ν p (counts (X i) m ω) (S i)}
  have hm (i m) : MeasurableSet (good i m) := measurable_selects ν p (hX i).1 m (S i)
  have he (i) : Tendsto (fun m => P.real (good i m)ᶜ) atTop (𝓝 0) := by
    simp_rw [probReal_compl_eq_one_sub (hm i _)]
    simpa [good] using (consistent ν p hp (hX i)).const_sub 1
  have ht : Tendsto (fun m => ∑ i, P.real (good i m)ᶜ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun i _ => he i)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with m hsum
  constructor
  · rw [Set.ofPred_forall]
    change 1 - ε ≤ P.real (⋂ i, good i m)
    have hb := measureReal_iUnion_fintype_le (μ := P) (fun i => (good i m)ᶜ)
    rw [← Set.compl_iInter, probReal_compl_eq_one_sub (MeasurableSet.iInter fun i => hm i m)] at hb
    linarith [hb.trans hsum.le]
  · intro ω hω shared S' hmax H' hH' hs'
    have eq : S' = S := by
      funext i
      by_contra h
      exact (hω i shared (S' i) h).not_ge (hmax i (Set.mem_univ (S i)))
    subst S'
    exact determined hH' hH hs' hs

end Domains.Biology.Phylogenetics.BayesianTriplet
