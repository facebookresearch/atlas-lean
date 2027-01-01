/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CorrelationInequalities.ContinuousFKG
public import MathlibExt.Probability.Distributions.BinomialEventCount
public import MathlibExt.Probability.Distributions.BinomialTail
public import MathlibExt.Probability.Distributions.BetaBinomialSampleRank
import MathlibExt.Probability.Statistics.SplitConformalExactCoverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Keeping the answers that finish first

To save time one starts $N$ answers of a model and keeps the $n$ that finish first; the others are
stopped or thrown away. Are the kept answers a fair sample of the answers? If right answers tend to
be longer, what does this do to the measured success rate?

Let the answers $\omega_0, \dots, \omega_{N-1}$ be independent with a probability law $\nu$ on a
measurable space $X$, with a measurable length $\mathrm{len}$ (the time to finish) and a reward
$\varphi$. Answer $i$ is kept when fewer than $n$ answers are shorter than it; when the lengths are
distinct and $n \le N$, these are the $n$ answers that finish first. Let
$F(t) = \nu(\mathrm{len} < t)$ and

$$k(t) = \sum_{j < n} \binom{N - 1}{j} F(t)^j (1 - F(t))^{N - 1 - j},$$

the probability $P(\mathrm{Bin}(N - 1, F(t)) < n)$. For $N \ge 1$, a fixed answer of length $t$ is
kept against $N - 1$ independent competitors with probability $k(t)$.

* `shorterCount`, `keptSum`, `keptMean`, `shorterProb`, `keepProb`: the number of shorter answers,
  the kept sum, that sum divided by $n$, $F$ and $k$.
* `keepProb_eq_measureReal`, `antitone_keepProb`: $k(t)$ is the probability that fewer than $n$ of
  $N - 1$ independent answers are shorter than $t$, and it does not increase with $t$.
* `integral_keptSum`, `integral_keepProb`: for every almost everywhere strongly measurable $\varphi$
  with $k(L) \varphi$ integrable, where $L$ is the length of one answer, the sum of $\varphi$ over
  the kept answers is integrable and has mean $N \, \mathbb{E}[k(L) \varphi]$; if every length has
  probability $0$ and $n \le N$, then $\mathbb{E}[k(L)] = n/N$.
* `keepProb_pos`, `keepProb_self`: $k(t) > 0$ when $n \ge 1$ and $F(t) < 1$, and $k = 1$ when
  $n = N \ge 1$.
* `integral_keptMean_le`, `integral_le_integral_keptMean`, `integral_keptMean_le_of_monotone`,
  `integral_keptMean_self`: if every length has probability $0$, $1 \le n \le N$, and $\varphi$ is
  integrable with a conditional mean given the length that is a bounded measurable nondecreasing
  function of the length, the mean over the kept answers, averaged over the samples, is at most the
  mean reward; at least, if that function is nonincreasing; equal, for every integrable $\varphi$,
  if all $N \ge 1$ answers are kept.
* `integral_keptMean_uniform`: for lengths uniform on $[0, 1]$, $1 \le n \le N$ and an integrable
  reward with conditional mean equal to the length, the mean over the kept answers, averaged over
  the samples, is $(n + 1)/(2(N + 1))$, compared with the mean reward $1/2$ (equal when $n = N$).
* `integral_keptSum_div_keepProb`: for an integrable $\varphi$, when $k(L) > 0$ almost surely,
  weighting each kept answer by $1/k(L)$ gives an integrable sum with mean
  $N \, \mathbb{E}[\varphi]$.

**Reading.** Assume $1 \le n < N$ and that every length has probability zero. Then exactly $n$
answers are kept almost surely, and the rule weakly favours shorter lengths, because $k$ is
nonincreasing. If the reward $\varphi$ is integrable and its conditional mean given the length is a
bounded measurable nondecreasing function of the length, the mean over the kept answers, averaged
over the samples, is at most the mean reward. For lengths uniform on $[0, 1]$ and conditional
success probability equal to the length, it is $1/3$ for one answer of two and $65/258$, about
$0.25$ (the decimal not formalized), for $64$ answers of $128$, compared with $1/2$. Keeping all
answers ($n = N \ge 1$) gives the mean reward on average, without an assumption on ties or
monotonicity. If $\varphi$ is integrable and $k(L) > 0$ almost surely, the weighted sum over the
kept answers is integrable and has mean $N \, \mathbb{E}[\varphi]$; for $N \ge 1$, dividing it by
$N$ gives an unbiased estimator of the mean reward. The weights depend on the law of the lengths,
which is usually not known in practice. Not claimed: dependent lengths, a policy that changes during
the collection, the time that is gained, real sizes of the effect.

## References

* M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar and T. Müller, *Identifying functional
  modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24
  (2008), i223–i231, doi:10.1093/bioinformatics/btn161, Section 3.1.1 (not read; unverified).
* A. Adhikari and J. Pitman, *Probability for Data Science*, Chapter 17, Section 4 (not read;
  unverified).
* N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2, 2nd
  ed., Wiley (1995), ch. 25, §2 (moments of the beta distribution) (not read; unverified).
* B. Phipson and G. K. Smyth, *Permutation p-values should never be zero: calculating exact p-values
  when permutations are randomly drawn*, Stat. Appl. Genet. Mol. Biol. 9 (2010), Article 39;
  arXiv:1603.05766, Section 2 (for a continuous statistic, the number of $m$ null statistics at
  least the observed one is uniform on $\{0, \dots, m\}$) and Section 4 (not read; unverified).
* R. J. Tibshirani, R. F. Barber, E. J. Candès and A. Ramdas, *Conformal prediction under covariate
  shift*, NeurIPS 2019, arXiv:1904.06019 (not read; unverified), for a counting step.
* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, Proc.
  Cambridge Philos. Soc. 56 (1960), 13–20 (not read; unverified).
* C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, *Correlation inequalities on some partially ordered
  sets*, Comm. Math. Phys. 22 (1971), 89–103 (not read; unverified).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley,
  1968 (binomial tails) (not read; unverified).
* D. G. Horvitz and D. J. Thompson, *A generalization of sampling without replacement from a finite
  universe*, Journal of the American Statistical Association 47(260) (1952), 663–685 (not read;
  unverified), for the weights.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.VerifiableRewards.FirstFinishedAnswers

open MeasureTheory ProbabilityTheory Finset

variable {X : Type*} [MeasurableSpace X]

/-- **Number of shorter answers.** For answers $\omega_0, \dots, \omega_{N-1}$ in $X$, a length
$\mathrm{len} : X \to \mathbb{R}$ and a real $t$, the number of $j$ with
$\mathrm{len}(\omega_j) < t$.

Source: introduced here. -/
noncomputable def shorterCount {N : ℕ} (len : X → ℝ) (ω : Fin N → X) (t : ℝ) : ℕ :=
  (univ.filter fun j ↦ len (ω j) < t).card

/-- **Sum over the kept answers.** For answers $\omega_0, \dots, \omega_{N-1}$ in $X$, a length
$\mathrm{len}$, a natural number $n$ and $\varphi : X \to \mathbb{R}$, the sum of
$\varphi(\omega_i)$ over the kept answers $i$: those for which fewer than $n$ answers are shorter,
$\#\{j : \mathrm{len}(\omega_j) < \mathrm{len}(\omega_i)\} < n$. When the $N$ lengths are distinct
and $n \le N$, these are the $n$ answers that finish first.

Source: introduced here. -/
noncomputable def keptSum {N : ℕ} (len : X → ℝ) (n : ℕ) (φ : X → ℝ) (ω : Fin N → X) : ℝ :=
  ∑ i, if shorterCount len ω (len (ω i)) < n then φ (ω i) else 0

/-- **Sum over the kept answers divided by $n$.** For answers $\omega_0, \dots, \omega_{N-1}$ in
$X$, a length $\mathrm{len}$, a natural number $n$ and $\varphi : X \to \mathbb{R}$, the sum of
$\varphi$ over the kept answers divided by $n$. When $1 \le n \le N$ and exactly $n$ answers are
kept, this is their arithmetic mean. With ties at the cutoff, more than $n$ answers may be kept and
the denominator is still $n$. For $n = 0$ the value is zero by convention.

Source: introduced here. -/
noncomputable def keptMean {N : ℕ} (len : X → ℝ) (n : ℕ) (φ : X → ℝ) (ω : Fin N → X) : ℝ :=
  keptSum len n φ ω / n

/-- **Probability of being shorter.** For a law $\nu$ of an answer and a length $\mathrm{len}$,
$F(t) = \nu(\mathrm{len} < t)$.

Source: introduced here. -/
noncomputable def shorterProb (ν : Measure X) (len : X → ℝ) (t : ℝ) : ℝ :=
  ν.real {x | len x < t}

/-- **Probability of being kept.** For a law $\nu$ of an answer, a length $\mathrm{len}$, natural
numbers $N$ and $n$ and a real $t$,

$$k(t) = \sum_{j < n} \binom{N - 1}{j} F(t)^j (1 - F(t))^{N - 1 - j},$$

the probability that a binomial variable with $N - 1$ trials and success probability $F(t)$ is less
than $n$. For a probability law $\nu$ it is the probability that fewer than $n$ of $N - 1$
independent answers with law $\nu$ are shorter than $t$; so, for $N \ge 1$, a fixed answer of length
$t$ is kept against $N - 1$ independent competitors with probability $k(t)$.

Source: introduced here. -/
noncomputable def keepProb (ν : Measure X) (len : X → ℝ) (N n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range n, ((N - 1).choose j : ℝ) * shorterProb ν len t ^ j *
    (1 - shorterProb ν len t) ^ (N - 1 - j)

variable {ν : Measure X} [IsProbabilityMeasure ν] {len : X → ℝ} {N n : ℕ}

/-- The number of shorter answers is measurable in the sample. -/
private theorem measurable_shorterCount {N : ℕ} (hlen : Measurable len) (t : ℝ) :
    Measurable fun ω : Fin N → X ↦ shorterCount len ω t := by
  have : (fun ω : Fin N → X ↦ shorterCount len ω t) =
      fun ω ↦ ∑ j, if len (ω j) < t then 1 else 0 := by
    funext ω
    rw [shorterCount, card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
    (measurableSet_lt (hlen.comp (measurable_pi_apply j)) measurable_const) measurable_const
    measurable_const

/-- **For a probability law of an answer with a measurable length, the probability that fewer than
$n$ of $N - 1$ independent answers are shorter than $t$ is $k(t)$.** Let $\nu$ be a probability law
of an answer on a measurable space $X$ and $\mathrm{len} : X \to \mathbb{R}$ a measurable length.
For all natural numbers $N$ and $n$ and every real $t$, if $N - 1$ answers are independent with law
$\nu$, the probability that $\#\{j : \mathrm{len}(y_j) < t\} < n$ is

$$k(t) = \sum_{j < n} \binom{N - 1}{j} F(t)^j (1 - F(t))^{N - 1 - j}.$$

Source: derived here, except that for $1 \le n < N$ the event is that the $(N - n)$-th smallest of
the $N - 1$ negated lengths is at most $-t$: Dittrich et al. (2008), *Identifying functional modules
in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24,
i223–i231, Section 3.1.1 (law of the ith smallest of n i.i.d. observations with distribution
function F, Eq. (1)) (not read; unverified). -/
theorem keepProb_eq_measureReal (hlen : Measurable len) (N n : ℕ) (t : ℝ) :
    keepProb ν len N n t =
      (Measure.pi fun _ : Fin (N - 1) ↦ ν).real {y | shorterCount len y t < n} := by
  set P := Measure.pi fun _ : Fin (N - 1) ↦ ν
  have hE : ∀ j, MeasurableSet {y : Fin (N - 1) → X | len (y j) < t} := fun j ↦
    measurableSet_lt (hlen.comp (measurable_pi_apply j)) measurable_const
  have hind : iIndepFun (fun j (y : Fin (N - 1) → X) ↦ len (y j)) P :=
    iIndepFun_pi fun _ ↦ hlen.aemeasurable
  have hS : iIndepSet (fun j ↦ {y : Fin (N - 1) → X | len (y j) < t}) P := by
    rw [iIndepSet_iff_meas_biInter hE]
    intro s
    exact hind.measure_inter_preimage_eq_mul s (sets := fun _ ↦ Set.Iio t)
      (fun _ _ ↦ measurableSet_Iio)
  have hp : ∀ j, P.real {y : Fin (N - 1) → X | len (y j) < t} = shorterProb ν len t := by
    intro j
    rw [measureReal_def, shorterProb, measureReal_def]
    exact congrArg ENNReal.toReal
      ((measurePreserving_eval (fun _ : Fin (N - 1) ↦ ν) j).measure_preimage
        (s := {x | len x < t}) (measurableSet_lt hlen measurable_const).nullMeasurableSet)
  have hcount : ∀ y : Fin (N - 1) → X,
      shorterCount len y t = {j | y ∈ {y : Fin (N - 1) → X | len (y j) < t}}.ncard := by
    intro y
    rw [shorterCount, ← Set.ncard_coe_finset]
    congr 1
    ext j
    simp
  have hset : {y : Fin (N - 1) → X | shorterCount len y t < n} =
      ⋃ c ∈ range n, {y | shorterCount len y t = c} := by
    ext y
    simp
  have hd : Set.PairwiseDisjoint (↑(range n))
      (fun c ↦ {y : Fin (N - 1) → X | shorterCount len y t = c}) := by
    intro i _ j _ hij
    exact Set.disjoint_left.2 fun y hi hj ↦ hij (hi.symm.trans hj)
  rw [hset, measureReal_biUnion_finset hd fun c _ ↦
    measurable_shorterCount hlen t (measurableSet_singleton c), keepProb]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h := hS.measureReal_ncard_eq hE hp c
  simp_rw [hcount]
  rw [h]

/-- **For a probability law of an answer with a measurable length, the probability $k(t)$ of being
kept does not increase with the length $t$.** Let $\nu$ be a probability law of an answer on a
measurable space and $\mathrm{len}$ a measurable length. For all natural numbers $N$ and $n$ and
reals $s \le t$, $k(t) \le k(s)$.

Source: derived here. -/
theorem antitone_keepProb (hlen : Measurable len) (N n : ℕ) : Antitone (keepProb ν len N n) := by
  intro s t hst
  rw [keepProb_eq_measureReal hlen, keepProb_eq_measureReal hlen]
  refine measureReal_mono (fun y hy ↦ ?_)
  refine lt_of_le_of_lt (card_le_card (monotone_filter_right _ ?_)) hy
  intro j _ hj
  exact lt_of_lt_of_le hj hst

/-- The probability of being kept lies in `[0, 1]`. -/
private theorem keepProb_mem_Icc (hlen : Measurable len) (N n : ℕ) (t : ℝ) :
    0 ≤ keepProb ν len N n t ∧ keepProb ν len N n t ≤ 1 := by
  rw [keepProb_eq_measureReal hlen]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The probability of being kept is measurable in the length. -/
private theorem measurable_keepProb (hlen : Measurable len) (N n : ℕ) :
    Measurable (keepProb ν len N n) :=
  (antitone_keepProb hlen N n).measurable

omit [MeasurableSpace X] in
/-- An answer is not shorter than itself, so the count over all answers is the count over the
others. -/
private theorem shorterCount_succAbove {M : ℕ} (len : X → ℝ) (ω : Fin (M + 1) → X)
    (i : Fin (M + 1)) :
    shorterCount len ω (len (ω i)) = shorterCount len (fun j ↦ ω (i.succAbove j)) (len (ω i)) := by
  rw [shorterCount, shorterCount, card_filter, card_filter, Fin.sum_univ_succAbove _ i]
  simp

/-- **For $N$ independent answers with a probability law and a measurable length, and a function
$\varphi$ with $k(L) \varphi$ integrable, the sum of $\varphi$ over the kept answers has mean
$N \, \mathbb{E}[k(L) \varphi]$.** Let $\nu$ be a probability law of an answer on a measurable space
$X$, let $\mathrm{len} : X \to \mathbb{R}$ be a measurable length, and let $N$ answers be
independent with law $\nu$. Let $n$ be a natural number and $\varphi : X \to \mathbb{R}$ almost
everywhere strongly measurable with $x \mapsto k(\mathrm{len}(x)) \varphi(x)$ integrable for $\nu$.
Then the sum of $\varphi$ over the kept answers is integrable, and its mean is

$$N \int k(\mathrm{len}(x)) \, \varphi(x) \, d\nu(x).$$

$\varphi$ itself need not be integrable.

Source: derived here. -/
theorem integral_keptSum (hlen : Measurable len) {φ : X → ℝ} (hφ : AEStronglyMeasurable φ ν)
    (hkφ : Integrable (fun x ↦ keepProb ν len N n (len x) * φ x) ν) :
    Integrable (keptSum len n φ) (Measure.pi fun _ : Fin N ↦ ν) ∧
      ∫ ω, keptSum len n φ ω ∂(Measure.pi fun _ : Fin N ↦ ν) =
        N * ∫ x, keepProb ν len N n (len x) * φ x ∂ν := by
  rcases N with _ | M
  · simp [keptSum]
  set P' := Measure.pi fun _ : Fin M ↦ ν
  have hk : ∀ t, keepProb ν len (M + 1) n t = P'.real {y | shorterCount len y t < n} :=
    fun t ↦ by simpa using keepProb_eq_measureReal (ν := ν) hlen (M + 1) n t
  set S : Set (X × (Fin M → X)) := {p | shorterCount len p.2 (len p.1) < n}
  have hSm : MeasurableSet S := by
    have : Measurable fun p : X × (Fin M → X) ↦ shorterCount len p.2 (len p.1) := by
      have h : (fun p : X × (Fin M → X) ↦ shorterCount len p.2 (len p.1)) =
          fun p ↦ ∑ j, if len (p.2 j) < len p.1 then 1 else 0 := by
        funext p
        rw [shorterCount, card_filter]
      rw [h]
      exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
        (measurableSet_lt (hlen.comp ((measurable_pi_apply j).comp measurable_snd))
          (hlen.comp measurable_fst)) measurable_const measurable_const
    exact this measurableSet_Iio
  set g : X × (Fin M → X) → ℝ := S.indicator fun p ↦ φ p.1
  have hgm : AEStronglyMeasurable g (ν.prod P') :=
    (hφ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator hSm
  have hsec : ∀ x, (fun y ↦ g (x, y)) =
      {y : Fin M → X | shorterCount len y (len x) < n}.indicator fun _ ↦ φ x := by
    intro x
    funext y
    simp only [g, S, Set.indicator, Set.mem_ofPred_eq]
  have hsecm : ∀ x, MeasurableSet {y : Fin M → X | shorterCount len y (len x) < n} :=
    fun x ↦ measurable_shorterCount hlen (len x) measurableSet_Iio
  have hint : ∀ x, ∫ y, g (x, y) ∂P' = keepProb ν len (M + 1) n (len x) * φ x := by
    intro x
    rw [hsec, integral_indicator_const _ (hsecm x), hk, smul_eq_mul]
  have hg : Integrable g (ν.prod P') := by
    rw [integrable_prod_iff hgm]
    refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · rw [hsec]
      exact (integrable_const (φ x)).indicator (hsecm x)
    · refine hkφ.norm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      have hn : (fun y ↦ ‖g (x, y)‖) =
          {y : Fin M → X | shorterCount len y (len x) < n}.indicator fun _ ↦ ‖φ x‖ := by
        funext y
        have h := congrFun (hsec x) y
        rw [h]
        simp only [Set.indicator]
        split_ifs <;> simp
      simp only
      rw [hn, integral_indicator_const _ (hsecm x), ← hk, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (keepProb_mem_Icc hlen _ _ _).1]
  have hgi : ∫ p, g p ∂(ν.prod P') = ∫ x, keepProb ν len (M + 1) n (len x) * φ x ∂ν := by
    rw [integral_prod g hg]
    exact integral_congr_ae (Filter.Eventually.of_forall hint)
  have hpres := fun i : Fin (M + 1) ↦
    measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ν) i
  have hfi : ∀ i : Fin (M + 1), (fun ω : Fin (M + 1) → X ↦
      if shorterCount len ω (len (ω i)) < n then φ (ω i) else 0) =
        fun ω ↦ g (MeasurableEquiv.piFinSuccAbove (fun _ ↦ X) i ω) := by
    intro i
    funext ω
    rw [shorterCount_succAbove]
    simp only [g, S, Set.indicator, Set.mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply]
    rfl
  have hint_i : ∀ i : Fin (M + 1), Integrable (fun ω : Fin (M + 1) → X ↦
      if shorterCount len ω (len (ω i)) < n then φ (ω i) else 0)
        (Measure.pi fun _ : Fin (M + 1) ↦ ν) := by
    intro i
    rw [hfi i]
    exact ((hpres i).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hg
  have hval_i : ∀ i : Fin (M + 1), ∫ ω, (if shorterCount len ω (len (ω i)) < n then φ (ω i)
      else 0) ∂(Measure.pi fun _ : Fin (M + 1) ↦ ν) =
        ∫ x, keepProb ν len (M + 1) n (len x) * φ x ∂ν := by
    intro i
    rw [hfi i, (hpres i).integral_comp', hgi]
  have hsum : keptSum len n φ = fun ω : Fin (M + 1) → X ↦ ∑ i,
      if shorterCount len ω (len (ω i)) < n then φ (ω i) else 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact integrable_finsetSum _ fun i _ ↦ hint_i i
  · rw [hsum, integral_finsetSum _ fun i _ ↦ hint_i i]
    simp only [hval_i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **For a probability law of an answer with a measurable length in which every length has
probability $0$, and $n \le N$, the mean of $k(L)$ is $n/N$.** Let $\nu$ be a probability law of an
answer on a measurable space, $\mathrm{len}$ a measurable length such that every length has
probability $0$ under $\nu$, and $n \le N$ natural numbers. Then
$\int k(\mathrm{len}(x)) \, d\nu(x) = n/N$: each of $N$ independent answers with law $\nu$ is kept
with probability $n/N$.

Source: derived here, except that for $N \ge 1$ it is, since $\int k(\mathrm{len}(x)) \, d\nu(x)$ is
the probability that a given one of $N$ independent answers is kept, a case of the uniform law of
the strict rank count of an i.i.d. sample without atoms: B. Phipson and G. K. Smyth, *Permutation
p-values should never be zero: calculating exact p-values when permutations are randomly drawn*,
Stat. Appl. Genet. Mol. Biol. 9 (2010), Article 39; arXiv:1603.05766, Section 2 (for a continuous
statistic, the number of $m$ null statistics at least the observed one is uniform on
$\{0, \dots, m\}$) and Section 4 (not read; unverified). Its deterministic counting step is the one
in the proof of Lemma 1 of R. J. Tibshirani, R. F. Barber, E. J. Candès and A. Ramdas, *Conformal
prediction under covariate shift*, NeurIPS 2019, arXiv:1904.06019 (not read; unverified). -/
theorem integral_keepProb (hlen : Measurable len) (hties : ∀ t, ν {x | len x = t} = 0)
    (hnN : n ≤ N) : ∫ x, keepProb ν len N n (len x) ∂ν = n / N := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    obtain rfl : n = 0 := by omega
    simp [keepProb]
  have hkm := measurable_keepProb (ν := ν) hlen N n
  have hkint : Integrable (fun x ↦ keepProb ν len N n (len x) * (fun _ ↦ (1 : ℝ)) x) ν := by
    simp only [mul_one]
    refine Integrable.of_bound (hkm.comp hlen).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    obtain ⟨h0, h1⟩ := keepProb_mem_Icc (ν := ν) hlen N n (len x)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have h := (integral_keptSum hlen aestronglyMeasurable_const hkint).2
  simp only [mul_one] at h
  have hinj : ∀ᵐ ω ∂(Measure.pi fun _ : Fin N ↦ ν), Function.Injective fun i ↦ len (ω i) := by
    have : IsProbabilityMeasure (ν.map len) :=
      (Measure.isProbabilityMeasure_map_iff hlen.aemeasurable).2 inferInstance
    have : NullSingletonClass (ν.map len) :=
      ⟨fun t ↦ by rw [Measure.map_apply hlen (measurableSet_singleton t)]; exact hties t⟩
    have hmap : (Measure.pi fun _ : Fin N ↦ ν).map (fun ω i ↦ len (ω i)) =
        Measure.pi fun _ : Fin N ↦ ν.map len := Measure.pi_map_pi fun _ ↦ hlen.aemeasurable
    have := MathlibExt.Probability.Distributions.BetaBinomialSampleRank.ae_injective_pi
      (ι := Fin N) (ν.map len)
    rw [← hmap] at this
    exact ae_of_ae_map (measurable_pi_iff.mpr fun i ↦ hlen.comp
      (measurable_pi_apply i)).aemeasurable this
  have hn : ∫ ω, keptSum len n (fun _ ↦ (1 : ℝ)) ω ∂(Measure.pi fun _ : Fin N ↦ ν) = n := by
    rw [integral_congr_ae (g := fun _ ↦ (n : ℝ)) ?_]
    · simp
    filter_upwards [hinj] with ω hω
    simp only [keptSum, Finset.sum_boole]
    have hcard : (univ.filter fun j ↦ shorterCount len ω (len (ω j)) < n).card = n := by
      open MathlibExt.Probability.Statistics.SplitConformalExactCoverage in
      exact card_filter_rankCount_lt_of_injective (ω := fun j ↦ len (ω j)) hω (by simpa using hnN)
    rw [hcard]
  rw [hn] at h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [h]
  field_simp

omit [IsProbabilityMeasure ν] in
/-- **For $n \ge 1$ and a length $t$ with $F(t) < 1$, the probability $k(t)$ of being kept is
positive.** Let $\nu$ be a measure on a measurable space, $\mathrm{len}$ a length, $N$ a natural
number, $n \ge 1$ and $t$ a real with $F(t) < 1$. Then $k(t) > 0$.

Source: derived here. -/
theorem keepProb_pos (hn : 1 ≤ n) {t : ℝ} (ht : shorterProb ν len t < 1) :
    0 < keepProb ν len N n t := by
  have hF0 : 0 ≤ shorterProb ν len t := measureReal_nonneg
  have h1 : 0 < 1 - shorterProb ν len t := by linarith
  rw [keepProb]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j ↦ ((N - 1).choose j : ℝ) *
    shorterProb ν len t ^ j * (1 - shorterProb ν len t) ^ (N - 1 - j))
    (fun j _ ↦ by positivity) (mem_range.2 (by omega : 0 < n)))
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  positivity

omit [IsProbabilityMeasure ν] in
/-- **For $N \ge 1$ and $n = N$, the probability $k(t)$ of being kept is $1$.** Let $\nu$ be a
measure on a measurable space, $\mathrm{len}$ a length and $N \ge 1$. Then $k(t) = 1$ for every real
$t$ when all $N$ answers are kept.

Source: derived here. -/
theorem keepProb_self (hN : 1 ≤ N) (t : ℝ) : keepProb ν len N N t = 1 := by
  have hI : range N = Icc 0 (N - 1) := by
    ext j
    simp only [mem_range, mem_Icc, Nat.zero_le, true_and]
    omega
  rw [keepProb, hI]
  exact binomTail_zero (N - 1) (shorterProb ν len t)

/-- The probability of being kept is at most `1` in absolute value. -/
private theorem abs_keepProb_le (hlen : Measurable len) (N n : ℕ) (t : ℝ) :
    |keepProb ν len N n t| ≤ 1 := by
  obtain ⟨h0, h1⟩ := keepProb_mem_Icc (ν := ν) hlen N n t
  rw [abs_of_nonneg h0]
  exact h1

/-- For an integrable function, the mean over the kept answers, averaged over the samples, is
`N / n` times the weighted mean. -/
private theorem integral_keptMean_eq (hlen : Measurable len) {φ : X → ℝ} (hφ : Integrable φ ν) :
    ∫ ω, keptMean len n φ ω ∂(Measure.pi fun _ : Fin N ↦ ν) =
      N / n * ∫ x, keepProb ν len N n (len x) * φ x ∂ν := by
  have hkφ : Integrable (fun x ↦ keepProb ν len N n (len x) * φ x) ν :=
    hφ.bdd_mul ((measurable_keepProb hlen N n).comp hlen).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_keepProb_le hlen N n (len x))
  simp only [keptMean]
  rw [integral_div, (integral_keptSum hlen hφ.aestronglyMeasurable hkφ).2]
  ring

/-- **For $N$ independent answers whose lengths have a probability law in which every length has
probability $0$, $1 \le n \le N$, and an integrable reward whose conditional mean given the length
is $m(L)$, with $m$ bounded, measurable and nondecreasing, the mean over the kept answers, averaged
over the samples, is at most the mean reward.** Let $\nu$ be a probability law of an answer on a
measurable space $X$, let $\mathrm{len} : X \to \mathbb{R}$ be a measurable length, and let $N$
answers be independent with law $\nu$. Assume that every length has probability $0$ under $\nu$ and
$1 \le n \le N$. Let $\varphi : X \to \mathbb{R}$ be an integrable reward and
$m : \mathbb{R} \to \mathbb{R}$ measurable, bounded and nondecreasing, such that the conditional
mean of $\varphi$ given the length $L$ is $m(L)$:
$\mathbb{E}_\nu[h(L) \varphi] = \mathbb{E}_\nu[h(L) m(L)]$, where $L = \mathrm{len}$, for every
bounded measurable $h : \mathbb{R} \to \mathbb{R}$. Then the mean of $\varphi$ over the kept
answers, averaged over the samples, is at most $\int \varphi \, d\nu$.

Source: derived here. The inequality
$\mathbb{E}[k(L) m(L)] \le \mathbb{E}[k(L)] \, \mathbb{E}[m(L)]$ for a nonincreasing $k$ and a
nondecreasing $m$ is Chebyshev's integral inequality, for bounded measurable functions under a
probability law on the real line. Background for related association inequalities: T. E. Harris, *A
lower bound for the critical probability in a certain percolation process*, Proc. Cambridge Philos.
Soc. 56 (1960), 13–20 (not read; unverified); C. M. Fortuin, P. W. Kasteleyn, J. Ginibre,
*Correlation inequalities on some partially ordered sets*, Comm. Math. Phys. 22 (1971), 89–103 (not
read; unverified). -/
theorem integral_keptMean_le (hlen : Measurable len) (hties : ∀ t, ν {x | len x = t} = 0)
    (hn : 1 ≤ n) (hnN : n ≤ N) {φ : X → ℝ} (hφ : Integrable φ ν) {m : ℝ → ℝ}
    (hm : Measurable m) {C : ℝ} (hmC : ∀ t, |m t| ≤ C) (hmono : Monotone m)
    (hcond : ∀ h : ℝ → ℝ, Measurable h → (∃ D, ∀ t, |h t| ≤ D) →
      ∫ x, h (len x) * φ x ∂ν = ∫ x, h (len x) * m (len x) ∂ν) :
    ∫ ω, keptMean len n φ ω ∂(Measure.pi fun _ : Fin N ↦ ν) ≤ ∫ x, φ x ∂ν := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkm := measurable_keepProb (ν := ν) hlen N n
  have hkb := abs_keepProb_le (ν := ν) hlen N n
  rw [integral_keptMean_eq hlen hφ, hcond _ hkm ⟨1, hkb⟩]
  have hcheb := StatMech.Probability.chebyshev_correlation_prob (ν.map len)
    (f := fun t ↦ -keepProb ν len N n t) (g := m) hkm.neg hm (Cf := 1) (Cg := C)
    (fun t ↦ by rw [abs_neg]; exact hkb t) hmC (antitone_keepProb hlen N n).neg hmono
  rw [integral_map (f := fun t ↦ -keepProb ν len N n t) hlen.aemeasurable
      hkm.neg.aestronglyMeasurable,
    integral_map (f := m) hlen.aemeasurable hm.aestronglyMeasurable,
    integral_map (f := fun t ↦ -keepProb ν len N n t * m t) hlen.aemeasurable
      (hkm.neg.mul hm).aestronglyMeasurable] at hcheb
  simp only [neg_mul, integral_neg] at hcheb
  rw [integral_keepProb hlen hties hnN] at hcheb
  have hm1 : ∫ x, m (len x) ∂ν = ∫ x, φ x ∂ν := by
    have := hcond (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩
    simpa using this.symm
  rw [← hm1]
  have key : ∫ x, keepProb ν len N n (len x) * m (len x) ∂ν ≤ n / N * ∫ x, m (len x) ∂ν := by
    linarith
  calc N / n * ∫ x, keepProb ν len N n (len x) * m (len x) ∂ν
      ≤ N / n * (n / N * ∫ x, m (len x) ∂ν) := by gcongr
    _ = ∫ x, m (len x) ∂ν := by field_simp

/-- **For $N$ independent answers whose lengths have a probability law in which every length has
probability $0$, $1 \le n \le N$, and an integrable reward whose conditional mean given the length
is $m(L)$, with $m$ bounded, measurable and nonincreasing, the mean over the kept answers, averaged
over the samples, is at least the mean reward.** Let $\nu$ be a probability law of an answer on a
measurable space $X$, let $\mathrm{len} : X \to \mathbb{R}$ be a measurable length, and let $N$
answers be independent with law $\nu$. Assume that every length has probability $0$ under $\nu$ and
$1 \le n \le N$. Let $\varphi : X \to \mathbb{R}$ be an integrable reward and
$m : \mathbb{R} \to \mathbb{R}$ measurable, bounded and nonincreasing, such that the conditional
mean of $\varphi$ given the length $L$ is $m(L)$:
$\mathbb{E}_\nu[h(L) \varphi] = \mathbb{E}_\nu[h(L) m(L)]$, where $L = \mathrm{len}$, for every
bounded measurable $h : \mathbb{R} \to \mathbb{R}$. Then $\int \varphi \, d\nu$ is at most the mean
of $\varphi$ over the kept answers, averaged over the samples.

Source: derived here. The inequality
$\mathbb{E}[k(L) m(L)] \ge \mathbb{E}[k(L)] \, \mathbb{E}[m(L)]$ for a nonincreasing $k$ and a
nonincreasing $m$ is Chebyshev's integral inequality, for bounded measurable functions under a
probability law on the real line. Background for related association inequalities: T. E. Harris, *A
lower bound for the critical probability in a certain percolation process*, Proc. Cambridge Philos.
Soc. 56 (1960), 13–20 (not read; unverified); C. M. Fortuin, P. W. Kasteleyn, J. Ginibre,
*Correlation inequalities on some partially ordered sets*, Comm. Math. Phys. 22 (1971), 89–103 (not
read; unverified). -/
theorem integral_le_integral_keptMean (hlen : Measurable len)
    (hties : ∀ t, ν {x | len x = t} = 0) (hn : 1 ≤ n) (hnN : n ≤ N) {φ : X → ℝ}
    (hφ : Integrable φ ν) {m : ℝ → ℝ} (hm : Measurable m) {C : ℝ} (hmC : ∀ t, |m t| ≤ C)
    (hanti : Antitone m)
    (hcond : ∀ h : ℝ → ℝ, Measurable h → (∃ D, ∀ t, |h t| ≤ D) →
      ∫ x, h (len x) * φ x ∂ν = ∫ x, h (len x) * m (len x) ∂ν) :
    ∫ x, φ x ∂ν ≤ ∫ ω, keptMean len n φ ω ∂(Measure.pi fun _ : Fin N ↦ ν) := by
  have h := integral_keptMean_le hlen hties hn hnN hφ.neg hm.neg (C := C)
    (fun t ↦ by rw [Pi.neg_apply, abs_neg]; exact hmC t) hanti.neg
    (fun h hh hb ↦ by
      simp only [Pi.neg_apply, mul_neg, integral_neg]
      rw [hcond h hh hb])
  have hneg : ∀ ω : Fin N → X, keptMean len n (-φ) ω = -keptMean len n φ ω := by
    intro ω
    rw [keptMean, keptMean, keptSum, keptSum, ← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  simp only [hneg, integral_neg, Pi.neg_apply] at h
  linarith

/-- **For $N$ independent answers whose lengths have a probability law in which every length has
probability $0$, $1 \le n \le N$, and a bounded measurable nondecreasing function $g$ of the length,
the mean of $g(L)$ over the kept answers, averaged over the samples, is at most
$\mathbb{E}[g(L)]$.** Let $\nu$ be a probability law of an answer on a measurable space $X$, let
$\mathrm{len} : X \to \mathbb{R}$ be a measurable length, and let $N$ answers be independent with
law $\nu$. Assume that every length has probability $0$ under $\nu$ and $1 \le n \le N$, and let
$g : \mathbb{R} \to \mathbb{R}$ be measurable, bounded and nondecreasing. Then the mean of
$g(\mathrm{len}(\omega_i))$ over the kept answers, averaged over the samples, is at most
$\int g(\mathrm{len}(x)) \, d\nu(x)$.

Source: derived here. The inequality
$\mathbb{E}[k(L) g(L)] \le \mathbb{E}[k(L)] \, \mathbb{E}[g(L)]$ for a nonincreasing $k$ and a
nondecreasing $g$ is Chebyshev's integral inequality, for bounded measurable functions under a
probability law on the real line. Background for related association inequalities: T. E. Harris, *A
lower bound for the critical probability in a certain percolation process*, Proc. Cambridge Philos.
Soc. 56 (1960), 13–20 (not read; unverified); C. M. Fortuin, P. W. Kasteleyn, J. Ginibre,
*Correlation inequalities on some partially ordered sets*, Comm. Math. Phys. 22 (1971), 89–103 (not
read; unverified). -/
theorem integral_keptMean_le_of_monotone (hlen : Measurable len)
    (hties : ∀ t, ν {x | len x = t} = 0) (hn : 1 ≤ n) (hnN : n ≤ N) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hgC : ∀ t, |g t| ≤ C) (hmono : Monotone g) :
    ∫ ω, keptMean len n (fun x ↦ g (len x)) ω ∂(Measure.pi fun _ : Fin N ↦ ν) ≤
      ∫ x, g (len x) ∂ν := by
  refine integral_keptMean_le hlen hties hn hnN ?_ hg hgC hmono fun h _ _ ↦ rfl
  exact Integrable.of_bound (hg.comp hlen).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hgC (len x))

/-- **For $N \ge 1$ independent answers with a probability law and a measurable length, keeping all
$N$ answers gives, averaged over the samples, the mean of every integrable reward.** Let $\nu$ be a
probability law of an answer on a measurable space $X$, let $\mathrm{len} : X \to \mathbb{R}$ be a
measurable length, and let $N$ answers be independent with law $\nu$. Assume $N \ge 1$ and let
$\varphi : X \to \mathbb{R}$ be integrable. Then the mean of $\varphi$ over the kept answers with
$n = N$, averaged over the samples, is $\int \varphi \, d\nu$.

Source: derived here. -/
theorem integral_keptMean_self (hlen : Measurable len) (hN : 1 ≤ N) {φ : X → ℝ}
    (hφ : Integrable φ ν) :
    ∫ ω, keptMean len N φ ω ∂(Measure.pi fun _ : Fin N ↦ ν) = ∫ x, φ x ∂ν := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [integral_keptMean_eq hlen hφ]
  simp only [keepProb_self hN, one_mul]
  field_simp

/-- The `j`-th weight of the probability of being kept, times the length, integrates over the
unit interval to `(j + 1) / (N (N + 1))`. -/
private theorem integral_Icc_choose_mul {M j : ℕ} (hj : j ≤ M) :
    ∫ t in Set.Icc (0 : ℝ) 1, (M.choose j : ℝ) * t ^ j * (1 - t) ^ (M - j) * t =
      (j + 1) / ((M + 1) * (M + 2)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hc : ((M + 1 : ℕ) : ℝ) * M.choose j = (M + 1).choose (j + 1) * (j + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq M j
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun p ↦ (j + 1) / ((M + 1) * (M + 2)) * binomTail (M + 2) (j + 2) p)
      ((M.choose j : ℝ) * t ^ j * (1 - t) ^ (M - j) * t) t := by
    intro t _
    have h := (hasDerivAt_binomTail (n := M + 2) (k := j + 2) (by omega) (by omega) t).const_mul
      (((j : ℝ) + 1) / ((M + 1) * (M + 2)))
    convert h using 1
    rw [show M + 2 - 1 = M + 1 by omega, show j + 2 - 1 = j + 1 by omega,
      show M + 2 - (j + 2) = M - j by omega]
    have hc' : ((M + 1).choose (j + 1) : ℝ) = (M + 1) * M.choose j / (j + 1) := by
      rw [eq_div_iff (by positivity)]
      push_cast at hc
      linarith
    rw [hc']
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [binomTail_one_right (by omega), binomTail_zero_right (by omega)]
  ring

/-- **For $N$ independent answers whose lengths are uniform on $[0, 1]$, $1 \le n \le N$, and an
integrable reward whose conditional mean given the length is the length, the mean over the kept
answers, averaged over the samples, is $(n + 1)/(2(N + 1))$, while the mean reward is $1/2$.** Let
$\nu$ be a probability law of an answer on a measurable space $X$, let
$\mathrm{len} : X \to \mathbb{R}$ be a measurable length, and let $N$ answers be independent with
law $\nu$. Assume that the law of the length is the uniform law on $[0, 1]$ and $1 \le n \le N$. Let
$\varphi : X \to \mathbb{R}$ be an integrable reward whose conditional mean given the length $L$ is
$L$:
$\int h(\mathrm{len}(x)) \varphi(x) \, d\nu(x) = \int h(\mathrm{len}(x)) \mathrm{len}(x) \, d\nu(x)$
for every bounded measurable $h$; for example an answer that is right with probability equal to its
length, with the reward $1$ if it is right and $0$ otherwise. Then the mean of $\varphi$ over the
kept answers, averaged over the samples, is $(n + 1)/(2(N + 1))$, and $\int \varphi \, d\nu = 1/2$.
This is $1/3$ for one answer of two and $65/258$ for $64$ of $128$.

Source: derived here, except that when the reward is the length, the formula is the average of the
means $j/(N + 1)$ of the $n$ smallest of $N$ uniform lengths. The beta law of uniform order
statistics: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1, Eq. (2) (not
read; unverified); A. Adhikari and J. Pitman, *Probability for Data Science*, Chapter 17, Section 4
(not read; unverified). The mean of the beta law: N. L. Johnson, S. Kotz and N. Balakrishnan,
*Continuous Univariate Distributions*, vol. 2, 2nd ed., Wiley (1995), ch. 25, §2 (moments of the
beta distribution) (not read; unverified). -/
theorem integral_keptMean_uniform (hlen : Measurable len)
    (hlaw : ν.map len = volume.restrict (Set.Icc 0 1)) (hn : 1 ≤ n) (hnN : n ≤ N)
    {φ : X → ℝ} (hφ : Integrable φ ν)
    (hcond : ∀ h : ℝ → ℝ, Measurable h → (∃ D, ∀ t, |h t| ≤ D) →
      ∫ x, h (len x) * φ x ∂ν = ∫ x, h (len x) * len x ∂ν) :
    ∫ ω, keptMean len n φ ω ∂(Measure.pi fun _ : Fin N ↦ ν) = (n + 1) / (2 * (N + 1)) ∧
      ∫ x, φ x ∂ν = 1 / 2 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkm := measurable_keepProb (ν := ν) hlen (M + 1) n
  have hkb := abs_keepProb_le (ν := ν) hlen (M + 1) n
  have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, shorterProb ν len t = t := by
    intro t ht
    have h1 : ν {x | len x < t} = (ν.map len) (Set.Iio t) := by
      rw [Measure.map_apply hlen measurableSet_Iio]
      rfl
    have h2 : Set.Iio t ∩ Set.Icc 0 1 = Set.Ico 0 t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨hxt, hx0, _⟩
        exact ⟨hx0, hxt⟩
      · rintro ⟨hx0, hxt⟩
        exact ⟨hxt, hx0, by linarith [ht.2]⟩
    rw [shorterProb, measureReal_def, h1, hlaw, Measure.restrict_apply measurableSet_Iio, h2,
      Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [ht.1])]
    ring
  have hmap : ∀ g : ℝ → ℝ, Measurable g → ∫ x, g (len x) ∂ν = ∫ t in Set.Icc (0 : ℝ) 1, g t := by
    intro g hg
    rw [← integral_map hlen.aemeasurable hg.aestronglyMeasurable, hlaw]
  have hsumj : ∀ k : ℕ, ∑ j ∈ range k, ((j : ℝ) + 1) = k * (k + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [sum_range_succ, ih]
        push_cast
        ring
  have hk : ∫ x, keepProb ν len (M + 1) n (len x) * len x ∂ν =
      n * (n + 1) / (2 * ((M + 1) * (M + 2))) := by
    rw [hmap (fun t ↦ keepProb ν len (M + 1) n t * t) (hkm.mul measurable_id)]
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun t ↦ ∑ j ∈ range n,
      (M.choose j : ℝ) * t ^ j * (1 - t) ^ (M - j) * t) fun t ht ↦ by
        simp only [keepProb, hF t ht, Nat.add_sub_cancel, Finset.sum_mul]]
    rw [integral_finsetSum _ fun j _ ↦ (Continuous.integrableOn_Icc (by fun_prop))]
    rw [Finset.sum_congr rfl fun j hj ↦ integral_Icc_choose_mul
      (by have := mem_range.1 hj; omega)]
    rw [← Finset.sum_div, hsumj]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [integral_keptMean_eq hlen hφ, hcond _ hkm ⟨1, hkb⟩, hk]
    push_cast
    field_simp
    ring
  · have h1 := hcond (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩
    simp only [one_mul] at h1
    have h2 := hmap (fun t ↦ t) measurable_id
    rw [h1, h2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num

/-- **For $N$ independent answers with a probability law and a measurable length, an integrable
reward $\varphi$ and $k(L) > 0$ almost surely, weighting each kept answer by $1/k(L)$ gives a sum
with mean $N \, \mathbb{E}[\varphi]$.** Let $\nu$ be a probability law of an answer on a measurable
space $X$, let $\mathrm{len} : X \to \mathbb{R}$ be a measurable length, and let $N$ answers be
independent with law $\nu$. Let $n$ be a natural number, $\varphi : X \to \mathbb{R}$ integrable,
and assume $k(\mathrm{len}(x)) > 0$ for $\nu$-almost every $x$ (this holds for every $n \ge 1$:
$F(\mathrm{len}(x)) < 1$ for $\nu$-almost every $x$, and $k \ge (1 - F)^{N - 1}$; not formalized).
Then the sum of $\varphi(\omega_i)/k(\mathrm{len}(\omega_i))$ over the kept answers is integrable
and its mean is $N \int \varphi \, d\nu$. In practice $k$ is not known: it depends on the law of the
lengths.

Source: derived here. Background: the weighting by the inverse of the probability of being selected
of D. G. Horvitz and D. J. Thompson, *A generalization of sampling without replacement from a finite
universe*, Journal of the American Statistical Association 47(260) (1952), 663–685 (not read;
unverified). -/
theorem integral_keptSum_div_keepProb (hlen : Measurable len) {φ : X → ℝ} (hφ : Integrable φ ν)
    (hpos : ∀ᵐ x ∂ν, 0 < keepProb ν len N n (len x)) :
    Integrable (keptSum len n fun x ↦ φ x / keepProb ν len N n (len x))
        (Measure.pi fun _ : Fin N ↦ ν) ∧
      ∫ ω, keptSum len n (fun x ↦ φ x / keepProb ν len N n (len x)) ω
          ∂(Measure.pi fun _ : Fin N ↦ ν) = N * ∫ x, φ x ∂ν := by
  have hkm := measurable_keepProb (ν := ν) hlen N n
  have hae : (fun x ↦ keepProb ν len N n (len x) * (φ x / keepProb ν len N n (len x))) =ᵐ[ν] φ := by
    filter_upwards [hpos] with x hx
    field_simp
  have hψ : AEStronglyMeasurable (fun x ↦ φ x / keepProb ν len N n (len x)) ν := by
    simp only [div_eq_mul_inv]
    exact hφ.aestronglyMeasurable.mul (hkm.comp hlen).inv.aestronglyMeasurable
  obtain ⟨h1, h2⟩ := integral_keptSum hlen hψ (hφ.congr hae.symm)
  exact ⟨h1, by rw [h2, integral_congr_ae hae]⟩

end Cslib.MachineLearning.VerifiableRewards.FirstFinishedAnswers
