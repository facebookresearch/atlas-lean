/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AdjustedCochranQ
public import Domains.Biology.StatisticalGenetics.MultivariableMendelianRandomization

/-!
# Conditional instrument strength in multivariable Mendelian randomization

In two-sample summary-data multivariable Mendelian randomization with two exposures, the modified
Cochran statistic $Q_{x1}$ of Sanderson, Davey Smith, Windmeijer and Bowden measures how far the
SNP–exposure estimates $\hat\pi_{1j}$ depart from a common multiple $\delta\hat\pi_{2j}$ of the
estimates $\hat\pi_{2j}$. This file defines its variance term $\sigma_{x1j}^2$ and the statistic;
$Q_{x2}$ is the same definition with the two exposures interchanged. It proves:

* for square-integrable estimates and a fixed $\delta$, the variance term is the variance of
  $\hat\pi_{1j} - \delta\hat\pi_{2j}$, and its covariance term vanishes for independent estimates;
* exact proportionality $\pi_{1j} = \delta\pi_{2j}$ of the true associations makes the design
  matrix collinear and leaves the direct effects of the two exposures unidentified;
* with two exposures, fits with given pleiotropic effects determine the direct effects exactly
  when some $2 \times 2$ minor $\pi_{1j}\pi_{2k} - \pi_{1k}\pi_{2j}$ is nonzero;
* for $\eta \ge 0$ and positive variance terms, replacing every covariance $\sigma_{12j}$ by zero
  changes $Q_{x1}$ by at most $\eta Q_{x1}$ when
  $|2\delta\sigma_{12j}| \le \eta(\sigma_{1j}^2 + \delta^2\sigma_{2j}^2)$ for every variant.

The statistic equals the adjusted Cochran statistic of the same paper (Eq. (13)) evaluated at the
zero outcome with zero outcome variance and slopes $-1$ and $\delta$.

## References

* [E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, *An examination of multivariable
  Mendelian randomization in the single-sample and two-sample summary data
  settings*][sanderson2019mvmr]
-/

public section

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.MultivariableMendelianRandomizationWanted

namespace Domains.Biology.StatisticalGenetics.ConditionalInstrumentStrength

/-- **Variance term of the modified Cochran statistic.** For real numbers $\delta$, $v_1$, $v_2$
and $c$, the variance term is $\sigma_{x1}^2 = v_1 + \delta^2 v_2 - 2\delta c$. For variant $j$ of a
two-exposure summary-data analysis, $v_1 = \sigma_{1j}^2$ and $v_2 = \sigma_{2j}^2$ are the
variances of the SNP–exposure estimates $\hat\pi_{1j}$ and $\hat\pi_{2j}$, $c = \sigma_{12j}$ is
their covariance, and $\delta$ is the coefficient of $\hat\pi_{2j}$ in the model
$\hat\pi_{1j} = \delta\hat\pi_{2j} + \varepsilon_j$ with error terms $\varepsilon_j$, for which the
source takes an efficient estimate $\hat\delta$. The expression is defined for all real inputs.

Source: [E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, *An examination of
multivariable Mendelian randomization in the single-sample and two-sample summary data settings*
(section "Assessing instrument strength: heterogeneity is 'good'", the variance term after
Eq. (12))][sanderson2019mvmr]. -/
noncomputable def modifiedCochranVariance (δ v₁ v₂ c : ℝ) : ℝ :=
  v₁ + δ ^ 2 * v₂ - 2 * δ * c

-- Unfolds `modifiedCochranVariance`.
theorem modifiedCochranVariance_def (δ v₁ v₂ c : ℝ) :
    modifiedCochranVariance δ v₁ v₂ c = v₁ + δ ^ 2 * v₂ - 2 * δ * c := by
  rw [modifiedCochranVariance]

/-- **Modified Cochran statistic for conditional instrument strength.** For a finite set of
variants, a real number $\delta$ and real families $\hat\pi_1$, $\hat\pi_2$ (SNP–exposure
estimates for two exposures), $\sigma_1^2$, $\sigma_2^2$ (their variances) and $\sigma_{12}$ (their
covariances), the statistic is
$Q_{x1} = \sum_j (\hat\pi_{1j} - \delta\hat\pi_{2j})^2 / \sigma_{x1j}^2$, where
$\sigma_{x1j}^2 = \sigma_{1j}^2 + \delta^2\sigma_{2j}^2 - 2\delta\sigma_{12j}$. Interchanging the
two exposures gives $Q_{x2} = \sum_j (\hat\pi_{2j} - \delta'\hat\pi_{1j})^2 /
(\sigma_{2j}^2 + \delta'^2\sigma_{1j}^2 - 2\delta'\sigma_{12j})$ for a real $\delta'$. A variant
whose variance term is zero contributes zero (division by zero is read as zero), and an empty set
of variants gives zero. The source assumes mutually uncorrelated variants and takes for $\delta$ an
efficient estimate $\hat\delta$ of the coefficient of $\hat\pi_{2j}$ in the model
$\hat\pi_{1j} = \delta\hat\pi_{2j} + \varepsilon_j$ with error terms $\varepsilon_j$.

Source: [E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, *An examination of
multivariable Mendelian randomization in the single-sample and two-sample summary data settings*
(section "Assessing instrument strength: heterogeneity is 'good'", Eq. (12) and the statistic
for the second exposure after it; section "MR", uncorrelated variants)][sanderson2019mvmr]. -/
noncomputable def modifiedCochranQ {ι : Type*} [Fintype ι] (δ : ℝ) (x₁ x₂ v₁ v₂ c : ι → ℝ) : ℝ :=
  ∑ j, (x₁ j - δ * x₂ j) ^ 2 / modifiedCochranVariance δ (v₁ j) (v₂ j) (c j)

-- Unfolds `modifiedCochranQ`.
theorem modifiedCochranQ_def {ι : Type*} [Fintype ι] (δ : ℝ) (x₁ x₂ v₁ v₂ c : ι → ℝ) :
    modifiedCochranQ δ x₁ x₂ v₁ v₂ c =
      ∑ j, (x₁ j - δ * x₂ j) ^ 2 / modifiedCochranVariance δ (v₁ j) (v₂ j) (c j) := by
  rw [modifiedCochranQ]

-- The modified statistic is the adjusted Cochran statistic
-- `MendelianRandomization.adjustedCochranQ` for the zero outcome (with zero outcome variance) and
-- the slopes `-1` and `δ`, so the lemmas of that statistic apply to it.
theorem modifiedCochranQ_eq_adjustedCochranQ {ι : Type*} [Fintype ι] (δ : ℝ)
    (x₁ x₂ v₁ v₂ c : ι → ℝ) :
    modifiedCochranQ δ x₁ x₂ v₁ v₂ c =
      MendelianRandomization.adjustedCochranQ (-1) δ 0 x₁ x₂ 0 v₁ v₂ c := by
  unfold modifiedCochranQ MendelianRandomization.adjustedCochranQ
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold modifiedCochranVariance MendelianRandomization.adjustedVariance
  congr 1 <;> simp only [Pi.zero_apply] <;> ring

/-- **The variance term is the variance of the contrast.** Let $\mu$ be a finite measure and let
$X_1$, $X_2$ be real functions that are square-integrable for $\mu$, with variances and covariance
taken with respect to $\mu$ (for a probability measure, those of the random variables $X_1$ and
$X_2$). For every real $\delta$, the variance of $X_1 - \delta X_2$ is
$\operatorname{Var} X_1 + \delta^2 \operatorname{Var} X_2 - 2\delta\operatorname{Cov}(X_1, X_2)$,
the variance term of the modified Cochran statistic. If moreover $X_1$ and $X_2$ are independent,
as for exposure associations estimated in separate samples, then the variance of
$X_1 - \delta X_2$ equals that variance term with the covariance replaced by zero,
$\operatorname{Var} X_1 + \delta^2 \operatorname{Var} X_2$.

Source: derived here, for the variance term after Eq. (12) and the separate-sample design of
section "Approximating $Q_{x1}$, $Q_{x2}$ and $Q_A$ with incomplete information" in
[E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, *An examination of multivariable
Mendelian randomization in the single-sample and two-sample summary data
settings*][sanderson2019mvmr]. -/
theorem variance_sub_mul_eq_modifiedCochranVariance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X₁ X₂ : Ω → ℝ} (h₁ : MemLp X₁ 2 μ) (h₂ : MemLp X₂ 2 μ)
    (δ : ℝ) :
    Var[fun ω ↦ X₁ ω - δ * X₂ ω; μ] =
        modifiedCochranVariance δ Var[X₁; μ] Var[X₂; μ] cov[X₁, X₂; μ] ∧
      (X₁ ⟂ᵢ[μ] X₂ →
        Var[fun ω ↦ X₁ ω - δ * X₂ ω; μ] = modifiedCochranVariance δ Var[X₁; μ] Var[X₂; μ] 0) := by
  have hvar : Var[fun ω ↦ X₁ ω - δ * X₂ ω; μ] =
      modifiedCochranVariance δ Var[X₁; μ] Var[X₂; μ] cov[X₁, X₂; μ] := by
    rw [variance_fun_sub h₁ (h₂.const_mul δ), variance_const_mul, covariance_const_mul_right,
      modifiedCochranVariance]
    ring
  exact ⟨hvar, fun hind ↦ by rw [hvar, hind.covariance_eq_zero h₁ h₂]⟩

/-- **Exact proportionality leaves the direct effects unidentified.** Consider $m$ variants and
two exposures, and let $B$ be the real $m \times 2$ matrix whose $j$-th row
$(\pi_{1j}, \pi_{2j})$ holds the true associations of variant $j$ with the two exposures. Suppose
$\pi_{1j} = \delta\pi_{2j}$ for every $j$, for a real $\delta$. Then $B$ has rank at most $1$.
Whenever outcome associations $b_Y$, direct effects $\theta = (\theta_1, \theta_2)$ and pleiotropic
effects $r$ satisfy $b_{Yj} = r_j + \pi_{1j}\theta_1 + \pi_{2j}\theta_2$ for every $j$, so do $b_Y$,
$(\theta_1 + t, \theta_2 - t\delta)$ and $r$, for every real $t$. No pair $(\theta, r)$ is
identifiable from $b_Y$ and $B$, where identifiable means that $(\theta, r)$ is admissible (it
satisfies these equations and no pair satisfying them has more variants with zero pleiotropic
effect) and every admissible pair equals it. The multivariable plurality condition fails for every
$r$; that condition asks that the rows of $B$ at the variants with $r_j = 0$ have rank $2$ and
that, for every nonzero $c \in \mathbb{R}^2$, fewer variants satisfy
$r_j = \pi_{1j}c_1 + \pi_{2j}c_2$ than satisfy $r_j = 0$.

Source: derived here, for the two-sample summary-data model of Eq. (7) and the null hypothesis of
under-identification stated after Eq. (12) in [E. Sanderson, G. Davey Smith, F. Windmeijer and
J. Bowden, *An examination of multivariable Mendelian randomization in the single-sample and
two-sample summary data settings*
(section "Assessing instrument strength: heterogeneity is 'good'")][sanderson2019mvmr]. -/
theorem underidentified_of_proportional {m : ℕ} (B : Matrix (Fin m) (Fin 2) ℝ) (δ : ℝ)
    (hprop : ∀ j, B j 0 = δ * B j 1) :
    B.rank ≤ 1 ∧
      (∀ (bY : Fin m → ℝ) (θ : Fin 2 → ℝ) (r : Fin m → ℝ) (t : ℝ),
        Fits B bY θ r → Fits B bY (θ + t • ![1, -δ]) r) ∧
      (∀ (bY : Fin m → ℝ) (θ : Fin 2 → ℝ) (r : Fin m → ℝ), ¬ Identifiable B bY θ r) ∧
      ∀ r : Fin m → ℝ, ¬ Plurality B r := by
  have hrank : ∀ {n : Type} (f : n → Fin m), (B.submatrix f id).rank ≤ 1 := by
    intro n f
    have hB : B.submatrix f id = Matrix.vecMulVec (fun i ↦ B (f i) 1) ![δ, 1] := by
      ext i k
      fin_cases k <;> simp [Matrix.vecMulVec_apply, hprop, mul_comm]
    rw [hB]
    exact Matrix.rank_vecMulVec_le _ _
  have hker : ∀ j, dotProduct (B j) ![1, -δ] = 0 := by
    intro j
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hprop]
    ring
  have hline : ∀ (bY : Fin m → ℝ) (θ : Fin 2 → ℝ) (r : Fin m → ℝ) (t : ℝ),
      Fits B bY θ r → Fits B bY (θ + t • ![1, -δ]) r := by
    intro bY θ r t hfit j
    rw [hfit j, dotProduct_add, dotProduct_smul, hker j, smul_zero, add_zero]
  refine ⟨hrank (n := Fin m) id, hline, ?_, ?_⟩
  · rintro bY θ r ⟨hadm, huniq⟩
    have hshift := (huniq (θ + (1 : ℝ) • ![1, -δ]) r ⟨hline bY θ r 1 hadm.1, hadm.2⟩).1
    have h0 := congrFun hshift 0
    simp at h0
  · intro r hplur
    have h2 := hplur.1
    have hle := hrank (n := {i : Fin m // r i = 0}) (fun i ↦ i.val)
    omega

/-- **The direct effects are identified exactly when a two-by-two minor is nonzero.** Consider
$m$ variants and two exposures, and let $B$ be the real $m \times 2$ matrix whose $j$-th row
$(\pi_{1j}, \pi_{2j})$ holds the true associations of variant $j$ with the two exposures. The
following are equivalent: for all outcome associations $b_Y$ and pleiotropic effects $r$, at most
one pair of direct effects $\theta = (\theta_1, \theta_2)$ satisfies
$b_{Yj} = r_j + \pi_{1j}\theta_1 + \pi_{2j}\theta_2$ for every $j$; and some variants $j$, $k$
satisfy $\pi_{1j}\pi_{2k} \ne \pi_{1k}\pi_{2j}$.

Source: derived here, for the two-sample summary-data model of Eq. (7) (section "MVMR") in
[E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, *An examination of multivariable
Mendelian randomization in the single-sample and two-sample summary data
settings*][sanderson2019mvmr]. -/
theorem fits_unique_iff_exists_minor_ne_zero {m : ℕ} (B : Matrix (Fin m) (Fin 2) ℝ) :
    (∀ (bY r : Fin m → ℝ) (θ θ' : Fin 2 → ℝ), Fits B bY θ r → Fits B bY θ' r → θ = θ') ↔
      ∃ j k, B j 0 * B k 1 ≠ B k 0 * B j 1 := by
  constructor
  · intro huniq
    by_contra hall
    push Not at hall
    obtain ⟨c, hc, hBc⟩ : ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∀ i, dotProduct (B i) c = 0 := by
      by_cases hz : ∀ k, B k 1 = 0
      · refine ⟨![0, 1], fun h ↦ by simpa using congrFun h 1, fun i ↦ ?_⟩
        simp [dotProduct, Fin.sum_univ_two, hz i]
      · push Not at hz
        obtain ⟨k, hk⟩ := hz
        refine ⟨![B k 1, -B k 0], fun h ↦ hk (by simpa using congrFun h 0), fun i ↦ ?_⟩
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination hall i k
    have hfit₀ : Fits B 0 0 0 := fun i ↦ by simp
    have hfit₁ : Fits B 0 c 0 := fun i ↦ by simp [hBc i]
    exact hc (huniq 0 0 0 c hfit₀ hfit₁).symm
  · rintro ⟨j, k, hjk⟩ bY r θ θ' hfit hfit'
    have hrow : ∀ i, B i 0 * (θ 0 - θ' 0) + B i 1 * (θ 1 - θ' 1) = 0 := by
      intro i
      have h := (hfit i).symm.trans (hfit' i)
      simp only [dotProduct, Fin.sum_univ_two] at h
      linear_combination h
    have hminor : B j 0 * B k 1 - B k 0 * B j 1 ≠ 0 := sub_ne_zero.mpr hjk
    have h0 : θ 0 - θ' 0 = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hminor
      linear_combination B k 1 * hrow j - B j 1 * hrow k
    have h1 : θ 1 - θ' 1 = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hminor
      linear_combination B j 0 * hrow k - B k 0 * hrow j
    funext i
    fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1

/-- **Error from dropping the covariances in the modified Cochran statistic.** For a finite set
of variants, real numbers $\delta$ and $\eta \ge 0$, and real families
$\hat\pi_1$, $\hat\pi_2$ (SNP–exposure estimates for two exposures), $\sigma_1^2$, $\sigma_2^2$
(their variances) and $\sigma_{12}$ (their covariances), let
$Q_{x1} = \sum_j (\hat\pi_{1j} - \delta\hat\pi_{2j})^2 /
(\sigma_{1j}^2 + \delta^2\sigma_{2j}^2 - 2\delta\sigma_{12j})$ be the modified Cochran statistic.
Suppose that every variance term $\sigma_{1j}^2 + \delta^2\sigma_{2j}^2 - 2\delta\sigma_{12j}$ is
positive and that $|2\delta\sigma_{12j}| \le \eta(\sigma_{1j}^2 + \delta^2\sigma_{2j}^2)$ for every
variant $j$. Then the statistic computed with every $\sigma_{12j}$ replaced by zero differs from
$Q_{x1}$ by at most $\eta Q_{x1}$ in absolute value.

Source: derived here; [E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, *An examination
of multivariable Mendelian randomization in the single-sample and two-sample summary data
settings* (section "Approximating $Q_{x1}$, $Q_{x2}$ and $Q_A$ with incomplete
information")][sanderson2019mvmr] suggests setting each $\sigma_{12j}$ to zero when it is not
available. -/
theorem abs_modifiedCochranQ_zero_cov_sub_le {ι : Type*} [Fintype ι] (δ η : ℝ)
    (x₁ x₂ v₁ v₂ c : ι → ℝ) (hη : 0 ≤ η)
    (hpos : ∀ j, 0 < modifiedCochranVariance δ (v₁ j) (v₂ j) (c j))
    (hsmall : ∀ j, |2 * δ * c j| ≤ η * (v₁ j + δ ^ 2 * v₂ j)) :
    |modifiedCochranQ δ x₁ x₂ v₁ v₂ 0 - modifiedCochranQ δ x₁ x₂ v₁ v₂ c| ≤
      η * modifiedCochranQ δ x₁ x₂ v₁ v₂ c := by
  unfold modifiedCochranQ
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hs := hpos j
  have hzero : modifiedCochranVariance δ (v₁ j) (v₂ j) ((0 : ι → ℝ) j) = v₁ j + δ ^ 2 * v₂ j := by
    simp [modifiedCochranVariance]
  have hsplit :
      v₁ j + δ ^ 2 * v₂ j = modifiedCochranVariance δ (v₁ j) (v₂ j) (c j) + 2 * δ * c j := by
    unfold modifiedCochranVariance
    ring
  have hrel := hsmall j
  have htilde : 0 < v₁ j + δ ^ 2 * v₂ j := by
    have habs := neg_abs_le (2 * δ * c j)
    nlinarith
  have hterm : 0 ≤ (x₁ j - δ * x₂ j) ^ 2 / modifiedCochranVariance δ (v₁ j) (v₂ j) (c j) :=
    div_nonneg (sq_nonneg _) hs.le
  rw [hzero]
  have hkey : (x₁ j - δ * x₂ j) ^ 2 / (v₁ j + δ ^ 2 * v₂ j) -
      (x₁ j - δ * x₂ j) ^ 2 / modifiedCochranVariance δ (v₁ j) (v₂ j) (c j) =
      -(2 * δ * c j / (v₁ j + δ ^ 2 * v₂ j)) *
        ((x₁ j - δ * x₂ j) ^ 2 / modifiedCochranVariance δ (v₁ j) (v₂ j) (c j)) := by
    rw [div_sub_div _ _ htilde.ne' hs.ne', neg_mul, div_mul_div_comm, ← neg_div, hsplit]
    ring
  rw [hkey, abs_mul, abs_neg, abs_div, abs_of_pos htilde, abs_of_nonneg hterm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ htilde).mpr hrel) hterm

end Domains.Biology.StatisticalGenetics.ConditionalInstrumentStrength
