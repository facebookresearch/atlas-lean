/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import MathlibExt.InformationTheory.RandomFlatOutputError
import MathlibExt.Probability.MonteCarloRate
import MathlibExt.Probability.Concentration.SubgaussianMaximum

/-!
# Means of more copies

The value of a state is often estimated by the largest of the estimated values of its actions, and
with noisy estimates this can be too large on average. One remedy is to average $N$ independent
copies of the estimates before taking the largest one. How much does this help?

Let $X_1, X_2, \dots$ be independent copies of a random vector $X = (X(a))_a$ indexed by a finite
set of $n$ actions; the coordinates of $X$ may depend on each other. Let
$\bar X_N = \frac1N (X_1 + \dots + X_N)$, $\mu(a) = \mathbb E X(a)$ and
$m_N = \mathbb E \max_a \bar X_N(a)$.

* `integral_convex_copyAverage_succ_le`: for every convex function $f$ and $N \ge 1$,
  $\mathbb E f(\bar X_{N+1}) \le \mathbb E f(\bar X_N)$ when both means are finite.
* `integral_sup_copyAverage`: with at least one action and $N \ge 1$, $\max_a \mu(a) \le m_N$ and
  $m_{N+1} \le m_N$ if $X$ is integrable, and $m_N \le \max_a \mu(a) + \sqrt{2\sigma^2 \log n / N}$
  if every $X(a) - \mu(a)$ is sub-Gaussian with parameter $\sigma^2$.
* `average_max_signs`: for $N \ge 1$ and two actions whose $2N$ estimates are independent fair
  signs, so that $\mu = 0$ and $\sigma = 1$, the mean of the larger average is $\binom{2N}{N}/4^N
  \ge 1/(2\sqrt N)$.

**Reading.** Averaging more copies never increases the overestimation $m_N - \max_a \mu(a)$. It is
at most $\sigma\sqrt{2\log n/N}$ for sub-Gaussian estimates, and in the example it is at least
$1/(2\sqrt N)$ with $\sigma = 1$, so the factor $1/\sqrt N$ cannot be improved in general.

## References

* O. Anschel, N. Baram and N. Shimkin, *Averaged-DQN: Variance Reduction and Stabilization for Deep
  Reinforcement Learning*, ICML 2017 (not read; unverified).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013 (not read; unverified).
* P. Massart, "About the constants in Talagrand's concentration inequalities for empirical
  processes", Annals of Probability 28 (2000), 863--884, Lemma 2.2 (not read; unverified).
* P. Massart, *Some applications of concentration inequalities to statistics*, Ann. Fac. Sci.
  Toulouse Math. 9, 2000, Lemma 5.2 (not read; unverified).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University Press,
  2014, Lemma 26.8 (not read; unverified).
* D. Berend and A. Kontorovich, *A sharp estimate of the binomial mean absolute deviation with
  applications*, Statistics and Probability Letters 83 (2013), 1254–1259, §1, eq. (1) (not read;
  unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open MathlibExt.InformationTheory MathlibExt.Probability
open scoped NNReal

namespace MathlibExt.Probability.MeansOfMoreCopies

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- **The average of the first copies of a random vector.** For a set $\iota$, random vectors $X_0,
X_1, \dots$ of $\mathbb{R}^\iota$ on a common space and a natural number $N$, $\bar X_N(\omega) =
\frac1N \sum_{k < N} X_k(\omega)$, read as $0$ for $N = 0$.

Source: introduced here as notation. -/
noncomputable def copyAverage (X : ℕ → Ω → ι → ℝ) (N : ℕ) (ω : Ω) : ι → ℝ :=
  (N : ℝ)⁻¹ • ∑ k ∈ range N, X k ω

-- The joint law of `N` distinct copies is the product of `N` copies of the common law.
private theorem map_copies_eq_pi {P : Measure Ω} {X : ℕ → Ω → ι → ℝ}
    (hind : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P) {N : ℕ}
    {σ : Fin N → ℕ} (hσ : Function.Injective σ) :
    P.map (fun ω i ↦ X (σ i) ω) = Measure.pi (fun _ : Fin N ↦ P.map (X 0)) := by
  have := hind.isProbabilityMeasure
  have hmeas : ∀ i, AEMeasurable (X (σ i)) P := fun i ↦ (hid (σ i)).aemeasurable_fst
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp (hind.precomp hσ)]
  congr 1
  funext i
  exact (hid (σ i)).map_eq

-- Means of a measurable function of `N` distinct copies do not depend on which copies.
private theorem integral_comp_copies {P : Measure Ω}
    {X : ℕ → Ω → ι → ℝ} (hind : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    {N : ℕ} {σ : Fin N → ℕ} (hσ : Function.Injective σ) {g : (Fin N → ι → ℝ) → ℝ}
    (hg : Measurable g) :
    ∫ ω, g (fun i ↦ X (σ i) ω) ∂P = ∫ x, g x ∂(Measure.pi (fun _ : Fin N ↦ P.map (X 0))) ∧
    (Integrable (fun ω ↦ g (fun i ↦ X (σ i) ω)) P ↔
      Integrable g (Measure.pi (fun _ : Fin N ↦ P.map (X 0)))) := by
  have hmeas : AEMeasurable (fun ω i ↦ X (σ i) ω) P :=
    AEMeasurable.of_eval fun i ↦ (hid (σ i)).aemeasurable_fst
  rw [← map_copies_eq_pi hind hid hσ, integral_map hmeas hg.aestronglyMeasurable,
    integrable_map_measure hg.aestronglyMeasurable hmeas]
  exact ⟨rfl, Iff.rfl⟩

/-- **For independent copies $X_1, X_2, \dots$ of a random vector of $\mathbb R^\iota$ ($\iota$
finite), a convex $f$ and $N \ge 1$,
$\mathbb E f(\frac1{N+1}\sum_{k \le N+1} X_k) \le \mathbb E f(\frac1N \sum_{k \le N} X_k)$ when both
means are finite.** Let $\iota$ be a finite set, let $X_1, X_2, \dots$ be independent random
vectors of $\mathbb R^\iota$ with the same law, let $\bar X_N = \frac1N \sum_{k=1}^N X_k$, let
$f : \mathbb R^\iota \to \mathbb R$ be convex and let $N \ge 1$. If $f(\bar X_N)$ and
$f(\bar X_{N+1})$ are integrable, then $\mathbb E f(\bar X_{N+1}) \le \mathbb E f(\bar X_N)$.

Source: derived here. Averaging several estimates of the action values to reduce their variance is
the method of O. Anschel, N. Baram and N. Shimkin, *Averaged-DQN: Variance Reduction and
Stabilization for Deep Reinforcement Learning*, ICML 2017 (not read; unverified). -/
theorem integral_convex_copyAverage_succ_le {P : Measure Ω} [Finite ι] {X : ℕ → Ω → ι → ℝ}
    (hind : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P) {f : (ι → ℝ) → ℝ}
    (hf : ConvexOn ℝ univ f) {N : ℕ} (hN : 0 < N)
    (hN1 : Integrable (fun ω ↦ f (copyAverage X N ω)) P)
    (hN2 : Integrable (fun ω ↦ f (copyAverage X (N + 1) ω)) P) :
    ∫ ω, f (copyAverage X (N + 1) ω) ∂P ≤ ∫ ω, f (copyAverage X N ω) ∂P := by
  have := Fintype.ofFinite ι
  have hfc : Continuous f := by
    have h := hf.continuousOn_interior
    rw [interior_univ] at h
    exact continuousOn_univ.mp h
  set g : (Fin N → ι → ℝ) → ℝ := fun x ↦ f ((N : ℝ)⁻¹ • ∑ i, x i) with hg
  have havg : Continuous (fun x : Fin N → ι → ℝ ↦ (N : ℝ)⁻¹ • ∑ i, x i) := by fun_prop
  have hgm : Measurable g := (hfc.comp havg).measurable
  -- The average of the first `N` copies.
  have hA : (fun ω ↦ f (copyAverage X N ω)) = fun ω ↦ g (fun i : Fin N ↦ X (i : ℕ) ω) := by
    funext ω
    simp only [copyAverage, hg]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) N]
  -- The averages that leave out one of the first `N + 1` copies.
  set B : Fin (N + 1) → Ω → ι → ℝ := fun j ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, X (j.succAbove i : ℕ) ω
    with hBdef
  have hinj : ∀ j : Fin (N + 1), Function.Injective (fun i : Fin N ↦ (j.succAbove i : ℕ)) :=
    fun j ↦ Fin.val_injective.comp Fin.succAbove_right_injective
  have hEB : ∀ j, ∫ ω, f (B j ω) ∂P = ∫ ω, f (copyAverage X N ω) ∂P := by
    intro j
    rw [hA, (integral_comp_copies hind hid (hinj j) hgm).1,
      (integral_comp_copies hind hid Fin.val_injective hgm).1]
  have hintB : ∀ j, Integrable (fun ω ↦ f (B j ω)) P := by
    intro j
    rw [hA] at hN1
    exact (integral_comp_copies hind hid (hinj j) hgm).2.mpr
      ((integral_comp_copies hind hid Fin.val_injective hgm).2.mp hN1)
  -- The average of `N + 1` copies is the average of the leave-one-out averages.
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsplit : ∀ ω, copyAverage X (N + 1) ω =
      ∑ j : Fin (N + 1), ((N + 1 : ℕ) : ℝ)⁻¹ • B j ω := by
    intro ω
    have hS : ∑ j : Fin (N + 1), ∑ i : Fin N, X (j.succAbove i : ℕ) ω =
        (N : ℝ) • ∑ k : Fin (N + 1), X (k : ℕ) ω := by
      have h1 : ∀ j : Fin (N + 1), ∑ i : Fin N, X (j.succAbove i : ℕ) ω =
          ∑ k : Fin (N + 1), X (k : ℕ) ω - X (j : ℕ) ω := by
        intro j
        rw [Fin.sum_univ_succAbove (fun k : Fin (N + 1) ↦ X (k : ℕ) ω) j]
        abel
      rw [sum_congr rfl fun j _ ↦ h1 j, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
      rw [succ_nsmul, add_sub_cancel_right, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [copyAverage, hBdef, ← smul_sum, smul_smul]
    rw [hS, smul_smul, ← Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) (N + 1)]
    congr 1
    field_simp
  -- Jensen's inequality at every outcome, then means.
  have hjensen : ∀ ω, f (copyAverage X (N + 1) ω) ≤
      ∑ j : Fin (N + 1), ((N + 1 : ℕ) : ℝ)⁻¹ * f (B j ω) := by
    intro ω
    rw [hsplit]
    have h := hf.map_sum_le (t := univ) (w := fun _ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) (p := fun j ↦ B j ω)
      (fun _ _ ↦ by positivity) (by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp) fun _ _ ↦ mem_univ _
    simpa only [smul_eq_mul] using h
  calc ∫ ω, f (copyAverage X (N + 1) ω) ∂P
      ≤ ∫ ω, ∑ j : Fin (N + 1), ((N + 1 : ℕ) : ℝ)⁻¹ * f (B j ω) ∂P :=
        integral_mono hN2 (integrable_finsetSum _ fun j _ ↦ (hintB j).const_mul _) hjensen
    _ = ∫ ω, f (copyAverage X N ω) ∂P := by
        rw [integral_finsetSum _ fun j _ ↦ (hintB j).const_mul _]
        simp only [integral_const_mul, hEB, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp

-- The largest coordinate is a convex function.
private theorem convexOn_sup' [Fintype ι] [Nonempty ι] :
    ConvexOn ℝ univ (fun v : ι → ℝ ↦ univ.sup' univ_nonempty v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hx := Finset.le_sup' x (mem_univ i)
  have hy := Finset.le_sup' y (mem_univ i)
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

-- The largest coordinate is a continuous function.
private theorem continuous_sup' [Fintype ι] [Nonempty ι] :
    Continuous (fun v : ι → ℝ ↦ univ.sup' univ_nonempty v) :=
  Continuous.finset_sup'_apply univ_nonempty fun i _ ↦ continuous_apply i

-- The largest coordinate of an integrable random vector is integrable.
private theorem integrable_sup' {P : Measure Ω} [Fintype ι] [Nonempty ι] {Y : Ω → ι → ℝ}
    (hY : Integrable Y P) : Integrable (fun ω ↦ univ.sup' univ_nonempty (Y ω)) P := by
  refine Integrable.mono' hY.norm (continuous_sup'.comp_aestronglyMeasurable
    hY.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (Y ω)
  rw [hi]
  exact norm_le_pi_norm (Y ω) i

/-- **For independent copies of an integrable random vector of $\mathbb R^\iota$ ($\iota$ finite
and nonempty) with mean $\mu$ and $m_N = \mathbb E \max_a \frac1N \sum_{k \le N} X_k(a)$:
$\max_a \mu(a) \le m_N$ and $m_{N+1} \le m_N$ for $N \ge 1$; if every $X(a) - \mu(a)$ is
sub-Gaussian with parameter $\sigma^2$, then
$m_N \le \max_a \mu(a) + \sqrt{2\sigma^2 \log|\iota|/N}$ for $N \ge 1$.** Let $\iota$ be a
nonempty finite set, let $X_1, X_2, \dots$ be independent random vectors of $\mathbb R^\iota$ with
the same law, let $\mu(a) = \mathbb E X_1(a)$ and
$m_N = \mathbb E \max_{a} \frac1N \sum_{k=1}^N X_k(a)$. Then:

1. if $X_1$ is integrable, then $\max_a \mu(a) \le m_N$ and $m_{N+1} \le m_N$ for every $N \ge 1$;
2. if $\sigma^2 \ge 0$ and every $X_1(a) - \mu(a)$ is sub-Gaussian with parameter $\sigma^2$, that
   is, $\mathbb E e^{t(X_1(a) - \mu(a))} \le e^{\sigma^2 t^2/2}$ for every real $t$, then
   $m_N \le \max_a \mu(a) + \sqrt{2\sigma^2 \log|\iota|/N}$ for every $N \ge 1$.

Source: the bound $\sigma\sqrt{2 \log |\iota|}$ on the mean of the largest of finitely many centred
sub-Gaussian variables, which is item 2 for $N = 1$, is classical, for instance in S. Boucheron, G.
Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press, 2013 (not read;
unverified); for the coordinates $\sum_i \varepsilon_i v_i$, $v \in S$, with independent fair signs
$\varepsilon_i$ and a finite set $S$ of vectors, it is Massart's finite-class lemma: P. Massart,
"About the constants in Talagrand's concentration inequalities for empirical processes", Annals of
Probability 28 (2000), 863--884, Lemma 2.2 (not read; unverified); P. Massart, *Some applications of
concentration inequalities to statistics*, Ann. Fac. Sci. Toulouse Math. 9, 2000, Lemma 5.2 (not
read; unverified); S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge
University Press, 2014, Lemma 26.8 (not read; unverified). Derived here: item 1 and item 2 for
averages of $N$ copies, with their proofs. Averaging several estimates of the action values to
reduce their variance is the method of O. Anschel, N. Baram and N. Shimkin, *Averaged-DQN: Variance
Reduction and Stabilization for Deep Reinforcement Learning*, ICML 2017 (not read; unverified). -/
theorem integral_sup_copyAverage {P : Measure Ω} [Fintype ι] [Nonempty ι]
    {X : ℕ → Ω → ι → ℝ} (hind : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P) :
    (Integrable (X 0) P → ∀ N, 0 < N →
      univ.sup' univ_nonempty (fun a ↦ ∫ ω, X 0 ω a ∂P) ≤
        ∫ ω, univ.sup' univ_nonempty (copyAverage X N ω) ∂P ∧
      ∫ ω, univ.sup' univ_nonempty (copyAverage X (N + 1) ω) ∂P ≤
        ∫ ω, univ.sup' univ_nonempty (copyAverage X N ω) ∂P) ∧
    (∀ σ2 : ℝ≥0, (∀ a, HasSubgaussianMGF (fun ω ↦ X 0 ω a - ∫ ω', X 0 ω' a ∂P) σ2 P) →
      ∀ N, 0 < N → ∫ ω, univ.sup' univ_nonempty (copyAverage X N ω) ∂P ≤
        univ.sup' univ_nonempty (fun a ↦ ∫ ω, X 0 ω a ∂P) +
          √(2 * σ2 * Real.log (Fintype.card ι) / N)) := by
  have := hind.isProbabilityMeasure
  set μ : ι → ℝ := fun a ↦ ∫ ω, X 0 ω a ∂P with hμ
  -- Integrability and means of the averages, for an integrable copy.
  have hsetup : Integrable (X 0) P → ∀ N, 0 < N →
      Integrable (fun ω ↦ copyAverage X N ω) P ∧
      Integrable (fun ω ↦ univ.sup' univ_nonempty (copyAverage X N ω)) P ∧
      ∀ a, ∫ ω, copyAverage X N ω a ∂P = μ a := by
    intro hX0 N hN
    have hXk : ∀ k, Integrable (X k) P := fun k ↦ (hid k).integrable_iff.mpr hX0
    have hA : Integrable (fun ω ↦ copyAverage X N ω) P := by
      simp only [copyAverage]
      exact (integrable_finsetSum _ fun k _ ↦ hXk k).smul ((N : ℝ)⁻¹)
    refine ⟨hA, integrable_sup' hA, fun a ↦ ?_⟩
    have hcoord : ∀ k, Integrable (fun ω ↦ X k ω a) P := fun k ↦ integrable_pi_iff.mp (hXk k) a
    have hk : ∀ k, ∫ ω, X k ω a ∂P = μ a := fun k ↦
      ((hid k).comp (measurable_pi_apply a)).integral_eq
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h := integral_sample_mean (X := fun (i : Fin (M + 1)) ω ↦ X i ω a) (fun i ↦ hcoord i)
      fun i ↦ hk i
    have hfun : (fun ω ↦ copyAverage X (M + 1) ω a) =
        fun ω ↦ (∑ i : Fin (M + 1), X i ω a) / (Fintype.card (Fin (M + 1)) : ℝ) := by
      funext ω
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ X k ω a), Fintype.card_fin]
      simp [copyAverage, div_eq_inv_mul]
    rw [hfun]
    exact h
  refine ⟨fun hX0 N hN ↦ ?_, fun σ2 hsub N hN ↦ ?_⟩
  · obtain ⟨hA, hint, hmean⟩ := hsetup hX0 N hN
    refine ⟨Finset.sup'_le _ _ fun a _ ↦ ?_, integral_convex_copyAverage_succ_le hind hid
      convexOn_sup' hN hint (hsetup hX0 (N + 1) (by omega)).2.1⟩
    rw [← hmean a]
    exact integral_mono (integrable_pi_iff.mp hA a) hint fun ω ↦
      Finset.le_sup' (copyAverage X N ω) (mem_univ a)
  · have hX0 : Integrable (X 0) P := integrable_pi_iff.mpr fun a ↦ by
      refine ((hsub a).integrable.add (integrable_const (μ a))).congr (ae_of_all _ fun ω ↦ ?_)
      change X 0 ω a - μ a + μ a = X 0 ω a
      ring
    obtain ⟨hA, hint, -⟩ := hsetup hX0 N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    -- The centered averages are sub-Gaussian with parameter `σ² / N`.
    set c : ℝ≥0 := ⟨(N : ℝ)⁻¹ ^ 2, sq_nonneg _⟩ * ∑ _k ∈ range N, σ2 with hc
    have hZform : ∀ ω a,
        copyAverage X N ω a - μ a = (N : ℝ)⁻¹ * ∑ k ∈ range N, (X k ω a - μ a) := by
      intro ω a
      simp only [copyAverage, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sum_sub_distrib,
        sum_const, card_range, nsmul_eq_mul]
      field_simp
    have hZ : ∀ a, HasSubgaussianMGF (fun ω ↦ copyAverage X N ω a - μ a) c P := by
      intro a
      have hmeas : Measurable (fun v : ι → ℝ ↦ v a - μ a) := (measurable_pi_apply a).sub_const _
      have hind_a : iIndepFun (fun k ω ↦ X k ω a - μ a) P :=
        hind.comp (fun _ v ↦ v a - μ a) fun _ ↦ hmeas
      have hk : ∀ k, HasSubgaussianMGF (fun ω ↦ X k ω a - μ a) σ2 P := fun k ↦
        (hsub a).congr_identDistrib ((hid k).symm.comp hmeas)
      have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind_a (s := range N) fun k _ ↦ hk k
      exact (hsum.const_mul (N : ℝ)⁻¹).congr (ae_of_all _ fun ω ↦ (hZform ω a).symm)
    have hmax : ∫ ω, univ.sup' univ_nonempty (fun a ↦ copyAverage X N ω a - μ a) ∂P ≤
        √(2 * c * Real.log (Fintype.card ι)) := by
      simpa only [Finset.sup'_univ_eq_ciSup] using
        MathlibExt.Probability.SubgaussianMaximum.integral_iSup_le hZ
    have hZint : Integrable (fun ω ↦ univ.sup' univ_nonempty
        (fun a ↦ copyAverage X N ω a - μ a)) P :=
      integrable_sup' (Y := fun ω a ↦ copyAverage X N ω a - μ a)
        (integrable_pi_iff.mpr fun a ↦ (hZ a).integrable)
    have hle : ∀ ω, univ.sup' univ_nonempty (copyAverage X N ω) ≤
        univ.sup' univ_nonempty (fun a ↦ copyAverage X N ω a - μ a) +
          univ.sup' univ_nonempty μ := by
      intro ω
      refine Finset.sup'_le _ _ fun a _ ↦ ?_
      have h1 := Finset.le_sup' (fun a ↦ copyAverage X N ω a - μ a) (mem_univ a)
      have h2 := Finset.le_sup' μ (mem_univ a)
      linarith
    have hcoe : (c : ℝ) = σ2 / N := by
      change (N : ℝ)⁻¹ ^ 2 * ((∑ _k ∈ range N, σ2 : ℝ≥0) : ℝ) = σ2 / N
      rw [NNReal.coe_sum]
      simp only [sum_const, card_range, nsmul_eq_mul]
      field_simp
    calc ∫ ω, univ.sup' univ_nonempty (copyAverage X N ω) ∂P
        ≤ ∫ ω, (univ.sup' univ_nonempty (fun a ↦ copyAverage X N ω a - μ a) +
            univ.sup' univ_nonempty μ) ∂P :=
          integral_mono hint (hZint.add (integrable_const _)) hle
      _ = ∫ ω, univ.sup' univ_nonempty (fun a ↦ copyAverage X N ω a - μ a) ∂P +
            univ.sup' univ_nonempty μ := by
          rw [integral_add hZint (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ univ.sup' univ_nonempty μ + √(2 * σ2 * Real.log (Fintype.card ι) / N) := by
          rw [hcoe] at hmax
          rw [show 2 * (σ2 : ℝ) * Real.log (Fintype.card ι) / N =
            2 * (σ2 / N) * Real.log (Fintype.card ι) by ring]
          linarith

-- The sum of the signs of a Boolean vector is twice its number of `true` entries minus its
-- length.
private theorem sum_sign_eq {M : ℕ} (u : Fin M → Bool) :
    ∑ i, (if u i then (1 : ℝ) else -1) = 2 * (#{i | u i = true} : ℝ) - M := by
  have h : ∀ i, (if u i then (1 : ℝ) else -1) = 2 * (if u i = true then 1 else 0) - 1 := by
    intro i
    cases u i <;> norm_num
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

-- Negating a Boolean vector negates the sum of its signs.
private theorem sum_sign_not {M : ℕ} (u : Fin M → Bool) :
    ∑ i, (if !u i then (1 : ℝ) else -1) = -∑ i, (if u i then (1 : ℝ) else -1) := by
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ by cases u i <;> norm_num

-- Over the Boolean vectors of length `2(m + 1)`, the absolute sums of the signs add up to
-- `2(m + 1) C(2(m + 1), m + 1)`: the mean absolute deviation of a binomial count.
private theorem sum_abs_sum_sign (m : ℕ) :
    ∑ u : Fin ((m + 1) + (m + 1)) → Bool, |∑ i, (if u i then (1 : ℝ) else -1)| =
      2 * (m + 1 : ℕ) * ((2 * (m + 1)).choose (m + 1) : ℕ) := by
  have hb := RandomFlatOutputError.bucket_mean (Y := Bool) ((m + 1) + (m + 1)) true
    (fun j : ℕ ↦ |(j : ℝ) - (m + 1 : ℕ)|)
  have hd := RandomFlatOutputError.binomial_deviation (1 / 2) (2 * m + 1) (m + 1)
    (by push_cast; linarith) (by push_cast; linarith)
  have hg : (fun j : ℕ ↦ |(j : ℝ) - ((2 * m + 1 + 1 : ℕ) : ℝ) * (1 / 2)|) =
      fun j : ℕ ↦ |(j : ℝ) - (m + 1 : ℕ)| := by
    funext j
    push_cast
    ring_nf
  rw [hg, show 2 * m + 1 + 1 = (m + 1) + (m + 1) by ring] at hd
  rw [Fintype.card_bool, Nat.cast_two, ← one_div, hd, Finset.expect_eq_sum_div_card] at hb
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hb
  have habs : ∀ u : Fin ((m + 1) + (m + 1)) → Bool, |∑ i, (if u i then (1 : ℝ) else -1)| =
      2 * |(#{i | u i = true} : ℝ) - (m + 1 : ℕ)| := by
    intro u
    rw [sum_sign_eq, ← abs_two, ← abs_mul, abs_two]
    congr 1
    push_cast
    ring
  have hchoose : ((2 * (m + 1)).choose (m + 1) : ℝ) = 2 * ((2 * m + 1).choose (m + 1) : ℕ) := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ', Nat.choose_symm_half]
    push_cast
    ring
  rw [div_eq_iff (by positivity)] at hb
  rw [sum_congr rfl fun u _ ↦ habs u, ← mul_sum, hb, hchoose]
  simp only [RandomFlatOutputError.atom, show 2 * m + 1 - (m + 1) = m by omega]
  push_cast
  rw [show (2 : ℝ) ^ (m + 1 + (m + 1)) = 2 ^ (m + 1) * 2 ^ m * 2 by ring,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  simp only [one_div, inv_pow]
  field_simp
  ring

-- The sum over pairs of Boolean vectors of length `N ≥ 1` of the larger sum of signs is
-- `N C(2N, N)`.
private theorem sum_max_sum_sign {N : ℕ} (hN : 0 < N) :
    ∑ s : Fin N → Bool, ∑ t : Fin N → Bool,
        max (∑ i, (if s i then (1 : ℝ) else -1)) (∑ i, (if t i then (1 : ℝ) else -1)) =
      N * ((2 * N).choose N : ℕ) := by
  set S : (Fin N → Bool) → ℝ := fun u ↦ ∑ i, (if u i then (1 : ℝ) else -1) with hSdef
  -- Pairs of vectors of length `N` are vectors of length `N + N`.
  let e : (Fin N → Bool) × (Fin N → Bool) ≃ (Fin (N + N) → Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))
  have he : ∀ p : (Fin N → Bool) × (Fin N → Bool),
      ∑ i, (if e p i then (1 : ℝ) else -1) = S p.1 + S p.2 := by
    rintro ⟨s, t⟩
    simp only [hSdef, e, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Function.comp_def]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
      Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  -- Negating the first vector is a bijection.
  have hinv : Function.Involutive (fun (u : Fin N → Bool) (i : Fin N) ↦ !u i) :=
    fun u ↦ by funext i; simp
  have hneg : ∀ g : ℝ → ℝ, ∑ s : Fin N → Bool, g (S s) = ∑ s : Fin N → Bool, g (-S s) := by
    intro g
    refine (Fintype.sum_equiv hinv.toPerm _ _ fun s ↦ ?_).symm
    simp only [Function.Involutive.coe_toPerm, hSdef, sum_sign_not]
  have hS0 : ∑ s : Fin N → Bool, S s = 0 := by
    have h := hneg id
    simp only [id, sum_neg_distrib] at h
    linarith
  have habs : ∑ s : Fin N → Bool, ∑ t : Fin N → Bool, |S t - S s| =
      2 * N * ((2 * N).choose N : ℕ) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [← sum_abs_sum_sign, ← Fintype.sum_equiv e (fun p ↦ |S p.1 + S p.2|) _ fun p ↦ by
      rw [he], Fintype.sum_prod_type, hneg (fun x ↦ ∑ t : Fin (m + 1) → Bool, |S t - x|)]
    exact sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ by rw [sub_neg_eq_add, add_comm]
  have h2 : ∀ s t, max (S s) (S t) = (S s + S t + |S t - S s|) / 2 := by
    intro s t
    have h := two_nsmul_sup_eq_add_add_abs_sub (S s) (S t)
    rw [two_nsmul] at h
    change max (S s) (S t) + max (S s) (S t) = _ at h
    linarith
  change ∑ s : Fin N → Bool, ∑ t : Fin N → Bool, max (S s) (S t) = _
  simp only [h2, ← sum_div, sum_add_distrib, sum_const, card_univ, hS0, ← smul_sum, smul_zero,
    zero_add, habs]
  ring

-- The central binomial probability is at least `1 / (2 √N)`.
private theorem one_div_two_sqrt_le {N : ℕ} (hN : 0 < N) :
    1 / (2 * √(N : ℝ)) ≤ (N.centralBinom : ℝ) / 4 ^ N := by
  -- `4N a_N² ≥ 1` with `a_N = C(2N, N) / 4^N`, by induction.
  have hsq : ∀ M : ℕ,
      1 ≤ 4 * ((M + 1 : ℕ) : ℝ) * (((M + 1).centralBinom : ℝ) / 4 ^ (M + 1)) ^ 2 := by
    intro M
    induction M with
    | zero => norm_num [Nat.centralBinom, Nat.choose]
    | succ M ih =>
      have h := Nat.succ_mul_centralBinom_succ (M + 1)
      have h' : ((M + 2 : ℕ) : ℝ) * ((M + 2).centralBinom : ℝ) =
          2 * (2 * (M + 1 : ℕ) + 1) * ((M + 1).centralBinom : ℝ) := by exact_mod_cast h
      set a := ((M + 1).centralBinom : ℝ) / 4 ^ (M + 1) with ha
      have ha' : ((M + 1 + 1).centralBinom : ℝ) / 4 ^ (M + 1 + 1) =
          a * (2 * M + 3) / (2 * (M + 2)) := by
        rw [ha]
        field_simp
        push_cast at h' ⊢
        linear_combination (4 : ℝ) ^ (M + 1) * 2 * h'
      rw [ha']
      push_cast at ih ⊢
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [ih, sq_nonneg a]
  have h : 1 ≤ 4 * (N : ℝ) * ((N.centralBinom : ℝ) / 4 ^ N) ^ 2 := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact hsq M
  have hpos : 0 < (N.centralBinom : ℝ) / 4 ^ N := by
    have := Nat.centralBinom_pos N
    positivity
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  rw [div_le_iff₀ (by positivity)]
  have : (2 * √(N : ℝ) * ((N.centralBinom : ℝ) / 4 ^ N)) ^ 2 ≥ 1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hx : 0 ≤ 2 * √(N : ℝ) * ((N.centralBinom : ℝ) / 4 ^ N) := by positivity
  have h1 : 1 ≤ 2 * √(N : ℝ) * ((N.centralBinom : ℝ) / 4 ^ N) :=
    le_of_pow_le_pow_left₀ two_ne_zero hx (by rw [one_pow]; exact this)
  linarith

/-- **For two actions whose $2N$ estimates are independent fair signs and $N \ge 1$, the mean of the
larger of the two averages is $\binom{2N}{N}/4^N$, which is at least $1/(2\sqrt N)$.** Let
$N \ge 1$. Average, over the $4^N$ pairs of sign vectors $s, t \in \{-1, 1\}^N$ (all equally likely,
that is, the $2N$ signs are independent and fair), the larger of $\frac1N \sum_i s_i$ and
$\frac1N \sum_i t_i$. The result is $\binom{2N}{N}/4^N$, and $1/(2\sqrt N) \le \binom{2N}{N}/4^N$.

Source: the exact value rests on De Moivre's formula for the binomial mean absolute deviation, as
given in D. Berend and A. Kontorovich, *A sharp estimate of the binomial mean absolute deviation
with applications*, Statistics and Probability Letters 83 (2013), 1254–1259, §1, eq. (1) (not read;
unverified). Derived here: the reduction to that formula and the lower bound $1/(2\sqrt N)$, with
their proofs. -/
theorem average_max_signs {N : ℕ} (hN : 0 < N) :
    ((4 : ℝ) ^ N)⁻¹ * ∑ s : Fin N → Bool, ∑ t : Fin N → Bool,
        max ((N : ℝ)⁻¹ * ∑ i, (if s i then (1 : ℝ) else -1))
          ((N : ℝ)⁻¹ * ∑ i, (if t i then (1 : ℝ) else -1)) =
      (N.centralBinom : ℝ) / 4 ^ N ∧
    1 / (2 * √(N : ℝ)) ≤ (N.centralBinom : ℝ) / 4 ^ N := by
  refine ⟨?_, one_div_two_sqrt_le hN⟩
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmax : ∀ a b : ℝ, max ((N : ℝ)⁻¹ * a) ((N : ℝ)⁻¹ * b) = (N : ℝ)⁻¹ * max a b :=
    fun a b ↦ (mul_max_of_nonneg _ _ (by positivity)).symm
  simp only [hmax, ← mul_sum, sum_max_sum_sign hN, Nat.centralBinom_eq_two_mul_choose]
  field_simp

end MathlibExt.Probability.MeansOfMoreCopies
