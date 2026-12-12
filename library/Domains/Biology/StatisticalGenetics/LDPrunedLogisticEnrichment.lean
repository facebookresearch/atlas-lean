/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Nat.Dist
public import MathlibExt.Data.List.PairwiseFilterBlocker
public import MathlibExt.Probability.Distributions.ChiSquare
import MathlibExt.Analysis.SpecialFunctions.SigmoidRatio

/-!
# LD-pruned logistic enrichment of GWAS signals

Significance, proxy overlap and both categorical adjustment variables are constructed from the
same study. Pruning uses a *radius* in base pairs: the published reference-panel calculation
used a 1 Mb window centered on the variant (500 kb on either side). A 1 Mb *pairwise distance*
is a different radius, `1000000`. The strong-proxy radius stays fixed in either case.
The response is thresholded association, not heritability; neither statistical independence nor
a finite or unique maximum-likelihood estimate is asserted.

Sources: V. Iotchkova et al., *GARFIELD classifies disease-relevant genomic features through
integration of functional annotations with association signals*, Nature Genetics 51 (2019),
343–353, Methods and Supplementary Note §2, https://doi.org/10.1038/s41588-018-0322-6.
-/

@[expose] public section

noncomputable section

namespace StatisticalGenetics.Garfield

open Cslib.MachineLearning.LogisticRegression (risk likelihood)

/-- A study on variant identifiers `V`: the reference-panel variants, chromosome and base-pair
position, distance to the nearest TSS in base pairs, GWAS p-values and symmetric squared LD.
Both p-values and squared LD are in `[0,1]`, and self-LD is one.

Sources: Iotchkova et al. (2019), Methods, “LD data” and “Data processing”,
https://doi.org/10.1038/s41588-018-0322-6. -/
structure Study (V : Type*) where
  /-- Variants observed in the LD reference panel; not limited to GWAS leads.
Sources: Iotchkova et al. (2019), Methods, “LD data”, doi:10.1038/s41588-018-0322-6. -/
  panel : Finset V
  /-- Chromosome identifier of each variant.
Sources: Iotchkova et al. (2019), Methods, “LD data”, doi:10.1038/s41588-018-0322-6. -/
  chr : V → ℕ
  /-- Genomic base-pair coordinate of each variant on its chromosome.
Sources: Iotchkova et al. (2019), Methods, “LD data”, doi:10.1038/s41588-018-0322-6. -/
  pos : V → ℕ
  /-- Distance in base pairs to the nearest transcription start site.
Sources: Iotchkova et al. (2019), Methods, “Quantifying enrichment and statistical significance”,
doi:10.1038/s41588-018-0322-6. -/
  tssDistance : V → ℕ
  /-- Marginal GWAS association p-value in `[0,1]` for each variant.
Sources: Iotchkova et al. (2019), Methods, “Data processing”, doi:10.1038/s41588-018-0322-6. -/
  p : V → unitInterval
  /-- Reference-panel squared correlation in `[0,1]` for each pair of variants.
Sources: Iotchkova et al. (2019), Methods, “LD data”, doi:10.1038/s41588-018-0322-6. -/
  r2 : V → V → unitInterval
  /-- The squared correlation does not depend on the order of its arguments.
Sources: Squared-correlation convention in Iotchkova et al. (2019), Methods, “LD data”,
doi:10.1038/s41588-018-0322-6. -/
  r2_comm : ∀ v w, r2 v w = r2 w v
  /-- A variant has squared correlation one with itself (polymorphic reference variants).
Sources: Squared-correlation convention in Iotchkova et al. (2019), Methods, “LD data”,
doi:10.1038/s41588-018-0322-6. -/
  r2_self : ∀ v, r2 v v = 1

/-- At radius `r` bp and LD cutoff `c`, `v,w` are linked when on the same chromosome, at
absolute separation at most `r`, and with squared correlation at least `c` (both inclusive).

Sources: Iotchkova et al. (2019), Methods, “LD data”, doi:10.1038/s41588-018-0322-6. -/
def Study.Linked {V : Type*} (d : Study V) (r : ℕ) (c : ℝ) (v w : V) : Prop :=
  d.chr v = d.chr w ∧ Nat.dist (d.pos v) (d.pos w) ≤ r ∧ c ≤ (d.r2 v w : ℝ)

open Classical in
/-- Starting with GWAS candidates observed in the panel, visit lowest p-values first, keeping a
variant iff no previously retained variant on the same chromosome lies within radius `r` bp
(inclusive) at squared LD `≥ 0.01`. The output is in decreasing p-value order: `pwFilter` visits the
sorted list from its right end. Among ties the rightmost input wins first. The paper's centered 1 Mb
window uses `r = 500000`.

Sources: Iotchkova et al. (2019), Methods, “LD data” and “Data processing”,
doi:10.1038/s41588-018-0322-6; tie order is an implementation convention. -/
def Study.leads {V : Type*} (d : Study V) (r : ℕ) (gwas : List V) : List V :=
  ((gwas.filter fun v => decide (v ∈ d.panel)).mergeSort
    (fun a b => decide (d.p b ≤ d.p a))).pwFilter (fun a b => ¬ d.Linked r 0.01 a b)

/-- For any input and radius, distinct positions of the retained list are pairwise unlinked: no two
of the variants there are on the same chromosome within radius `r` bp at squared LD `≥ 0.01`. This
is a geometric and LD condition, not stochastic independence.

Sources: Derived from Iotchkova et al. (2019), Methods, “Data processing”,
doi:10.1038/s41588-018-0322-6. -/
theorem Study.pairwise_leads {V : Type*} (d : Study V) (r : ℕ) (gwas : List V) :
    (d.leads r gwas).Pairwise (fun a b => ¬ d.Linked r 0.01 a b) := by
  classical
  exact List.pairwise_pwFilter _

/-- For every GWAS list and nonnegative base-pair radius, no variant occurs twice among the
leads: self-LD is one, so a variant always blocks a second copy of itself.

Sources: Derived from Iotchkova et al. (2019), Methods, “Data processing”,
doi:10.1038/s41588-018-0322-6. -/
theorem Study.nodup_leads {V : Type*} (d : Study V) (r : ℕ) (gwas : List V) :
    (d.leads r gwas).Nodup := by
  refine (d.pairwise_leads r gwas).imp fun {a b} hab heq => ?_
  subst b
  apply hab
  norm_num [Study.Linked, d.r2_self]

/-- Every panel GWAS candidate omitted from the greedy list has a retained neighbor on the same
chromosome, within radius `r` bp and at squared LD `≥ 0.01`, whose p-value is no greater than its
own.

Sources: Derived from Iotchkova et al. (2019), Methods, “Data processing”,
doi:10.1038/s41588-018-0322-6. -/
theorem Study.exists_lead_of_rejected {V : Type*} (d : Study V) (r : ℕ) (gwas : List V)
    {v : V} (hv : v ∈ gwas) (href : v ∈ d.panel) (h : v ∉ d.leads r gwas) :
    ∃ w ∈ d.leads r gwas, d.p w ≤ d.p v ∧ d.Linked r 0.01 v w := by
  classical
  let l := gwas.filter fun a => decide (a ∈ d.panel)
  let cmp := fun a b => decide (d.p b ≤ d.p a)
  have hs : (l.mergeSort cmp).Pairwise (fun a b => d.p b ≤ d.p a) := by
    have ht : ∀ a b c, cmp a b → cmp b c → cmp a c := by
      simp only [cmp, decide_eq_true_eq]
      exact fun _ _ _ hab hbc => hbc.trans hab
    have hall : ∀ a b, cmp a b || cmp b a := by
      simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
      exact fun a b => le_total _ _
    simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort ht hall l
  have hin : v ∈ l.mergeSort cmp := by simp [l, hv, href]
  obtain ⟨w, hw, hp, hb⟩ := List.exists_blocker_of_not_mem_pwFilter hs hin h
  exact ⟨w, hw, hp, not_not.mp hb⟩

open Classical in
/-- Distinct reference variants on the same chromosome within 500 kb of `v` with `r² ≥ 0.8`.
Pruning does not remove a variant from the pool of possible proxies.

Sources: Iotchkova et al. (2019), Methods, “Data processing” and “Quantifying enrichment and
statistical significance”, doi:10.1038/s41588-018-0322-6. -/
def Study.proxies {V : Type*} (d : Study V) (v : V) : Finset V :=
  d.panel.filter fun w => w ≠ v ∧ d.Linked 500000 0.8 v w

/-- A lead `v` overlaps annotation `A` iff it belongs to `A` itself or some strong reference
proxy belongs to `A`. Membership in `A` represents membership in its genomic intervals.

Sources: Iotchkova et al. (2019), Methods, “Data processing”, doi:10.1038/s41588-018-0322-6. -/
def Study.overlaps {V : Type*} (d : Study V) (A : Set V) (v : V) : Prop :=
  v ∈ A ∨ ∃ w ∈ d.proxies v, w ∈ A

/-- Bin a proxy count `x` from `xs` into `k+1` ordered categories. For each remaining `q`, peel
at the first `1/q` quantile and recurse on counts strictly above it. On observed counts the
right-closed split at the R type-7 interpolated quantile is exactly the split at order statistic
`⌈n/q⌉`: interpolation cannot cross another observation. Ties stay together. An empty residual
sample receives category zero at that stage rather than an undefined break.

Sources: Iotchkova et al. (2019), Methods, “Quantifying enrichment and statistical significance”,
doi:10.1038/s41588-018-0322-6; GARFIELD v2, `garfield-test.R`, lines 136–154. -/
def quantileBin : (k : ℕ) → List ℕ → ℕ → Fin (k + 1)
  | 0, _, _ => 0
  | k + 1, xs, x =>
    match (xs.mergeSort)[(xs.length - 1) / (k + 2)]? with
    | none => 0
    | some c => if x ≤ c then 0 else (quantileBin k (xs.filter (c < ·)) x).succ

/-- For a TSS distance `x` occurring in the retained sample `xs`, assign one of five
right-closed bins using the four type-7 quintile breaks of the *whole* sample. If `L` values
are strictly below `x` and `n` is the sample size, break `k/5` is strictly below `x` exactly
when `k(n−1) < 5L`: the interpolated order statistic has zero-based rank `k(n−1)/5`, and the
first occurrence of `x` has rank `L`. Equality remains in the lower bin. This matches `cut` for
observed values with distinct breaks; repeated breaks, which R rejects, are counted here too.

Sources: GARFIELD v2, `garfield-test.R`, lines 107–108; R `stats::quantile`, type 7;
Iotchkova et al. (2019), Methods, doi:10.1038/s41588-018-0322-6. -/
def tssQuintile (xs : List ℕ) (x : ℕ) : Fin 5 :=
  let rank := 5 * xs.countP (· < x)
  let span := xs.length - 1
  if rank ≤ span then 0 else if rank ≤ 2 * span then 1 else if rank ≤ 3 * span then 2
    else if rank ≤ 4 * span then 3 else 4

/-- Regression coefficient indices: intercept, five TSS-distance categories, fifteen proxy-count
categories, and annotations indexed by `J`. The full categorical coding need not be identifiable;
only fitted predictors, suprema of log-likelihoods, and within-stratum contrasts are used.

Sources: Iotchkova et al. (2019), Methods, “Quantifying enrichment and statistical significance”,
doi:10.1038/s41588-018-0322-6. -/
abbrev Column (J : Type*) := Unit ⊕ Fin 5 ⊕ Fin 15 ⊕ J

/-- For TSS category `t`, proxy-count category `c` and the finite set `hits` of included
annotations overlapped by the lead, the intercept column is always `1`. The selected TSS and
proxy-count columns and the columns indexed by `hits` are `1`; all remaining entries are `0`.

Sources: Iotchkova et al. (2019), Methods, “Quantifying enrichment and statistical significance”,
doi:10.1038/s41588-018-0322-6. -/
def row {J : Type*} [DecidableEq J] (t : Fin 5) (c : Fin 15) (hits : Finset J) : Column J → ℝ :=
  Pi.single (.inl ()) 1 + Pi.single (.inr (.inl t)) 1 + Pi.single (.inr (.inr (.inl c))) 1 +
    ∑ j ∈ hits, Pi.single (.inr (.inr (.inr j))) 1

open Classical in
/-- Given a retained list `leads`, build its `i`th regression row for the included annotations
`S`. Both binning samples consist of the retained variants; proxy counts and overlap use the
original reference panel, not just the retained variants.

Sources: Iotchkova et al. (2019), Methods, “Data processing” and “Quantifying enrichment and
statistical significance”, doi:10.1038/s41588-018-0322-6. -/
def Study.design {V J : Type*} [DecidableEq J] (d : Study V) (leads : List V) (A : J → Set V)
    (S : Finset J) (i : Fin leads.length) : Column J → ℝ :=
  let v := leads.get i
  let counts := fun w => (d.proxies w).card
  row (tssQuintile (leads.map d.tssDistance) (d.tssDistance v))
    (quantileBin 14 (leads.map counts) (counts v)) (S.filter fun j => d.overlaps (A j) v)

/-- For a finite annotation family `A`, included set `S`, GWAS candidate list and pruning radius
`r`, the summed Bernoulli log-likelihood on retained variants has label `pᵢ < T` (strict),
score `ηᵢ = β · xᵢ` from the matched design, and summand `yᵢηᵢ − log(1 + exp ηᵢ)`.
Empty `S` is the nuisance-only model; a singleton gives single-annotation enrichment. The
strict response follows the published equation; `garfield-test.R` lines 170–172 include equality.

Sources: Iotchkova et al. (2019), Methods, “Quantifying enrichment and statistical significance”,
doi:10.1038/s41588-018-0322-6; Bernoulli log-likelihood derived from the specified logit. -/
def Study.logLikelihood {V J : Type*} [Fintype J] [DecidableEq J] (d : Study V) (r : ℕ)
    (gwas : List V) (T : unitInterval) (A : J → Set V) (S : Finset J) (β : Column J → ℝ) : ℝ :=
  let l := d.leads r gwas
  Neg.neg (risk (d.design l A S) (fun i => decide (d.p (l.get i) < T)) β)

/-- For any finite annotation family, study, threshold, included annotations, pruning radius and
coefficients, the adjusted objective is the logarithm of the product of the fitted Bernoulli
probabilities of the observed threshold labels on the retained list (including the empty list).

Sources: Derived from the logit model of Iotchkova et al. (2019), Methods, “Quantifying
enrichment and statistical significance”, doi:10.1038/s41588-018-0322-6. -/
theorem Study.logLikelihood_eq_log_likelihood {V J : Type*} [Fintype J] [DecidableEq J]
    (d : Study V) (r : ℕ) (gwas : List V) (T : unitInterval) (A : J → Set V)
    (S : Finset J) (β : Column J → ℝ) :
    let l := d.leads r gwas
    d.logLikelihood r gwas T A S β =
      Real.log (likelihood (d.design l A S) (fun i => decide (d.p (l.get i) < T)) β) := by
  simp only [Study.logLikelihood,
    Cslib.MachineLearning.LogisticRegression.risk_eq_neg_log_likelihood, neg_neg]

/-- For any study, GWAS list, pruning radius, threshold and subset of a finite annotation family,
the adjusted log-likelihood is concave jointly in all coefficients on the whole parameter space.
No rank condition, existence of an MLE, or independence of genotypes is required.

Sources: Derived for the model of Iotchkova et al. (2019), Methods, “Quantifying enrichment and
statistical significance”, doi:10.1038/s41588-018-0322-6, using convexity of logistic risk. -/
theorem Study.concaveOn_logLikelihood {V J : Type*} [Fintype J] [DecidableEq J] (d : Study V)
    (r : ℕ) (gwas : List V) (T : unitInterval) (A : J → Set V) (S : Finset J) :
    ConcaveOn ℝ Set.univ (d.logLikelihood r gwas T A S) :=
  (Cslib.MachineLearning.LogisticRegression.convexOn_risk _ _).neg

/-- For TSS and proxy-count categories `t,c`, finite annotation indices and a set `hits` of
positive included annotations, the log odds of the fitted mean `μ = sigmoid (β · row)` equal
the intercept plus the two category effects and the sum of the effects of `hits`.

Sources: Iotchkova et al. (2019), Methods, “Quantifying enrichment and statistical significance”,
the single- and multiple-annotation model equations, doi:10.1038/s41588-018-0322-6. -/
theorem logit_fitted_mean {J : Type*} [Fintype J] [DecidableEq J] (t : Fin 5) (c : Fin 15)
    (hits : Finset J) (β : Column J → ℝ) :
    let μ := Real.sigmoid (β ⬝ᵥ row t c hits)
    Real.log (μ / (1 - μ)) = β (.inl ()) + β (.inr (.inl t)) + β (.inr (.inr (.inl c))) +
      ∑ j ∈ hits, β (.inr (.inr (.inr j))) := by
  dsimp only
  rw [← Real.sigmoid_neg, Real.sigmoid_div_sigmoid_neg, Real.log_exp]
  simp [row, dotProduct_add, dotProduct_sum, dotProduct_single]

/-- At fixed TSS and proxy-count bins, compare the predicted odds for overlap with the sole
included annotation `j` to those for non-overlap. Their ratio is `exp βⱼ`, regardless of the
intercept and categorical effects. A coefficient of zero is neutral, not depletion.

Sources: Iotchkova et al. (2019), Methods, “Quantifying enrichment and statistical significance”,
doi:10.1038/s41588-018-0322-6; odds identity derived from the two fitted probabilities. -/
theorem conditional_odds_ratio {J : Type*} [Fintype J] [DecidableEq J] (t : Fin 5) (c : Fin 15)
    (j : J) (β : Column J → ℝ) :
    let μ := fun s : Finset J => Real.sigmoid (β ⬝ᵥ row t c s)
    (μ {j} / (1 - μ {j})) / (μ ∅ / (1 - μ ∅)) = Real.exp (β (.inr (.inr (.inr j)))) := by
  dsimp only
  simp only [← Real.sigmoid_neg, Real.sigmoid_div_sigmoid_neg, ← Real.exp_sub]
  congr 1
  simp [row, dotProduct_add, dotProduct_single]

/-- At fixed TSS and proxy-count categories and with a sole included annotation `j`, the
conditional odds ratio of overlap versus non-overlap is above, equal to, or below one exactly
when `βⱼ` is positive, zero, or negative, respectively.

Sources: Iotchkova et al. (2019), Methods, “Quantifying enrichment and statistical significance”,
doi:10.1038/s41588-018-0322-6; sign equivalences derived from strict monotonicity. -/
theorem enrichment_sign {J : Type*} [Fintype J] [DecidableEq J] (t : Fin 5) (c : Fin 15)
    (j : J) (β : Column J → ℝ) :
    let μ := fun s : Finset J => Real.sigmoid (β ⬝ᵥ row t c s)
    let ratio := (μ {j} / (1 - μ {j})) / (μ ∅ / (1 - μ ∅))
    let b := β (.inr (.inr (.inr j)))
    (1 < ratio ↔ 0 < b) ∧ (ratio = 1 ↔ b = 0) ∧ (ratio < 1 ↔ b < 0) := by
  dsimp only
  rw [conditional_odds_ratio t c j β]
  simp

/-- In the nested models `S` and `insert j S`, the one-coefficient analysis-of-deviance p-value
is the upper tail of `χ²₁` at twice the difference of their supremal log-likelihoods. Use for a
new, estimable column (one degree of freedom); this does not assert an exact finite-sample law.
Empty `S` tests the single annotation against the nuisance-only fit. Suprema do not presume
finite maximizers, which need not exist for separated data.

Sources: Iotchkova et al. (2019), Methods, “Quantifying enrichment and statistical significance”
and “Software”, doi:10.1038/s41588-018-0322-6; one-column deviance calibration spelled out here. -/
def Study.additionPValue {V J : Type*} [Fintype J] [DecidableEq J] (d : Study V) (r : ℕ)
    (gwas : List V) (T : unitInterval) (A : J → Set V) (S : Finset J) (j : J) : ℝ :=
  let best := fun s => sSup (Set.range (d.logLikelihood r gwas T A s))
  (ProbabilityTheory.chiSquareSurvival 1 (2 * (best (insert j S) - best S))).toReal

/-- Screen annotations using their *marginal* p-values: discard those at or above `adjusted`,
then rank the survivors by increasing marginal p-value, resolving ties in input order. Seed the
model with the first survivor without another test. For each remaining new annotation `j`, keep
it iff `conditional S j ≤ cutoff` given the currently retained set `S`. An empty screen returns
no annotations. The two cutoffs and the two p-values serve different purposes.

Sources: GARFIELD v2, `garfield-test.R`, lines 214–251 and 257–259;
Iotchkova et al. (2019), Methods, doi:10.1038/s41588-018-0322-6. -/
def selectAnnotations {J : Type*} [DecidableEq J] (candidates : List J) (marginal : J → ℝ)
    (conditional : Finset J → J → ℝ) (adjusted cutoff : ℝ) : Finset J :=
  let eligible := candidates.filter fun j => decide (marginal j < adjusted)
  match eligible.mergeSort (fun a b => decide (marginal a ≤ marginal b)) with
  | [] => ∅
  | first :: rest => rest.foldl (fun s j =>
      if j ∉ s ∧ conditional s j ≤ cutoff then insert j s else s) {first}

/-- At one fixed GWAS threshold `T`, `estimate j` and `se j > 0` are the fitted annotation
coefficient and reported standard error from the matched, single-annotation logistic fit for `j`.
These summaries are inputs, as in GARFIELD's conditional pass. Screen and rank by the two-sided
Wald p-value `Pr(χ²₁ > (estimate j / se j)²)`, equivalently the two-sided standard-normal tail.
The screen uses strict `p < adjusted` (the supplied multiple-testing cutoff). Seed with the
best survivor, then retain an estimable additional annotation when its conditional one-degree-
of-freedom deviance p-value is at most `cutoff` (default `0.05`). This describes finite fitted
summaries for nonaliased columns; it does not claim every fit exists.

Sources: GARFIELD v2, `garfield-test.R`, lines 195–200, 214–230 and 241–259;
Iotchkova et al. (2019), Methods, doi:10.1038/s41588-018-0322-6. -/
def Study.forwardSelection {V J : Type*} [Fintype J] [DecidableEq J] (d : Study V) (r : ℕ)
    (gwas : List V) (T : unitInterval) (A : J → Set V) (candidates : List J)
    (estimate : J → ℝ) (se : J → {s : ℝ // 0 < s}) (adjusted : ℝ) (cutoff : ℝ := 0.05) :
    Finset J :=
  let wald := fun j => (ProbabilityTheory.chiSquareSurvival 1 ((estimate j / se j) ^ 2)).toReal
  selectAnnotations candidates wald (d.additionPValue r gwas T A) adjusted cutoff

open Classical in
/-- Form binary annotation-overlap columns on `sample`, center them by their empirical means,
and normalize by their Euclidean norms. The off-diagonals are the normalized inner products,
zero for a constant column. Set *every* diagonal to one, including for constant annotations.
For at least two variants this is R `cor` with undefined off-diagonals replaced by zero. Empty
and singleton samples also give a Hermitian matrix under Lean's totalized division convention.

Sources: GARFIELD v2, `garfield-Meff-Padj.R`, lines 42–47; Iotchkova et al. (2019),
Supplementary Note §2, doi:10.1038/s41588-018-0322-6. -/
def Study.annotationCorrelation {V J : Type*} [DecidableEq J] (d : Study V) (sample : Finset V)
    (A : J → Set V) : {C : Matrix J J ℝ // C.IsHermitian} :=
  let x := fun (v : sample) (j : J) => if d.overlaps (A j) v then (1 : ℝ) else 0
  let centered := fun (v : sample) (j : J) => x v j - (∑ w : sample, x w j) / sample.card
  let Z : Matrix sample J ℝ := fun v j =>
    centered v j / Real.sqrt (∑ w : sample, (centered w j) ^ 2)
  let gram := Z.conjTranspose * Z
  let correction := fun j => 1 - gram j j
  ⟨gram + Matrix.diagonal correction,
    (Matrix.isHermitian_conjTranspose_mul_self Z).add (Matrix.isHermitian_diagonal correction)⟩

/-- For any subsample and any annotation `j`, its diagonal entry in the completed correlation
matrix is one, whether or not its binary overlap column has positive variance.

Sources: GARFIELD v2, `garfield-Meff-Padj.R`, lines 42–47 (R `cor` diagonal convention). -/
theorem Study.annotationCorrelation_diag {V J : Type*} [DecidableEq J] (d : Study V)
    (sample : Finset V) (A : J → Set V) (j : J) :
    (d.annotationCorrelation sample A).1 j j = 1 := by
  simp [Study.annotationCorrelation, Matrix.add_apply]

/-- For a finite annotation family on an independent subsample, use the eigenvalues `λᵢ` of
the completed annotation correlation matrix (unit diagonal, undefined off-diagonals set to zero).
With `eᵢ = max(0, λᵢ)` the effective-test Bonferroni cutoff at nominal level `α ∈ [0,1]` is
`α / ((∑ √eᵢ)² / ∑ eᵢ)` without rounding. Use `α = 0.05` for the published implementation;
Lean division returns zero at zero, including an empty annotation family.

Sources: Iotchkova et al. (2019), Supplementary Note §2, doi:10.1038/s41588-018-0322-6;
GARFIELD v2, `garfield-Meff-Padj.R`, lines 42–51; Galwey (2009), Eq. 16, doi:10.1002/gepi.20408. -/
def Study.effectiveBonferroniCutoff {V J : Type*} [Fintype J] [DecidableEq J] (d : Study V)
    (sample : Finset V) (A : J → Set V) (α : unitInterval) : ℝ :=
  let eig := (d.annotationCorrelation sample A).2.eigenvalues
  let e := fun j => max 0 (eig j)
  (α : ℝ) / ((∑ j, Real.sqrt (e j)) ^ 2 / ∑ j, e j)

end StatisticalGenetics.Garfield
