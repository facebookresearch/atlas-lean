/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.Statistics.EstimationRisk

/-!
# Two states that lead to the same place

Two situations lead to the same next situation: two partial solutions of a problem that reach the
same line, two openings that reach the same position. Which one is better? One can average the final
results seen after each of them, or learn one value for the common continuation and use it for both.
How much does the second way gain, and when is it wrong?

Runs $r$ of a finite set each start from a start $s(r)$, pay a first payment $X_r$, and then reach
the meeting point $c(s(r))$ of their start, from which they get the return $G_r$; $\gamma$ is a real
number, the discount when $0 \le \gamma \le 1$. Let $n_i$ be the number of runs from the start $i$
and $n_{c(i)}$ the number of runs that reach the meeting point of $i$. The own average $M_i$ of $i$
is the mean of $X_r + \gamma G_r$ over the runs from $i$, a Monte Carlo estimate; the pooled
estimate $T_i$ of $i$ is the mean of $X_r$ over the runs from $i$ plus $\gamma$ times the mean of
the returns of all the runs that reach the meeting point of $i$, the estimate of temporal
differences on the stored runs. On the observed starts and meeting points, with each return as one
terminal payment, the Bellman equations of the observed process are $U_c$ = the mean of $G_r$ over
the runs that reach $c$ and $V_i$ = the mean of $X_r$ over the runs from $i$ plus $\gamma U_{c(i)}$;
they determine $U$, then $V_i = T_i$, uniquely for every real $\gamma$ (not formalized).

For the moment formulas the first payments and the returns have finite second moments; the first
payments are pairwise uncorrelated, the returns are pairwise uncorrelated, and every first payment
is uncorrelated with every return, that of its own run included. Independent runs satisfy this if
the first payment and the return of each run are uncorrelated. The first payment of a run from $i$
has mean $a_i$ and variance $s_i^2$, every return has variance $v$. The variances of differences
need no assumption on the means, and the two pointwise identities no probability at all.

* `runCount`, `meetCount`, `ownAverage`, `pooledEstimate`: the numbers of runs and the two
  estimates.
* `integral_variance_estimates` (same mean return: the same mean and no greater variance): if every
  return has the same mean $g$ and $n_i \ge 1$, both estimates have the mean $a_i + \gamma g$; the
  own average has the variance $(s_i^2 + \gamma^2 v)/n_i$, and the pooled estimate the variance
  $s_i^2/n_i + \gamma^2 v/n_{c(i)}$, which is no greater.
* `pooledEstimate_sub_pooledEstimate`, `variance_sub_estimates`: for two starts with the same
  meeting point the difference of the pooled estimates is the difference of the mean first payments
  at every outcome, whatever the returns; for distinct starts with the same meeting point and at
  least one run each, its variance is $s_i^2/n_i + s_j^2/n_j$, and the variance of the difference of
  the own averages is the pooled variance plus $\gamma^2 v (1/n_i + 1/n_j)$.
* `integral_sq_sub_estimates`: for distinct starts $i$ and $j$ with the same meeting point and at
  least one run each, if the mean return of a run from the start $k$ is $g_k$, the pooled estimate
  has the bias $\gamma(\bar g - g_i)$, with $\bar g$ the mean of $g_{s(r)}$ over the runs $r$ that
  reach the meeting point; for $\gamma \ne 0$ the pooled comparison has no greater mean squared
  error than the own one exactly when $(g_i - g_j)^2 \le v (1/n_i + 1/n_j)$.
* `pooledEstimate_eq_ownAverage`: if every start has its own meeting point, as with one start, the
  two estimates are equal.

Empty averages are $0$: for $n_i = 0$, $M_i = 0$ and the first term of $T_i$ is $0$, but $T_i$ can
contain returns of other starts; if no run reaches the meeting point, $T_i = 0$. For $i = j$ both
differences are $0$; the formulas for the differences need $i \ne j$, because the two groups of runs
must be disjoint. For distinct starts with the same meeting point and at least one run each, if
$v = 0$, the two variances of the differences agree, and for $\gamma \ne 0$ pooling has no greater
mean squared error exactly when $g_i = g_j$. With one start the estimates agree, also without runs.

**Reading.** For two starts with the same meeting point, pooling cancels the returns from the
estimated difference of their values at every outcome. Let the two starts be distinct, with at least
one run each. When they have the same mean return, what comes after the meeting contributes nothing
to the difference of their values: both comparisons are then unbiased, but the own comparison keeps
the noise of the returns. If each return is the sum of $h$ pairwise uncorrelated payments of
variance $1$, then $v = h$: the own comparison has the additional variance
$\gamma^2 h (1/n_i + 1/n_j)$, which grows with $h$ for $\gamma \ne 0$, and the variance of the
pooled comparison does not depend on $h$. When the mean returns differ and $\gamma \ne 0$, the
pooled comparison has the smaller mean squared error when $|g_i - g_j| < \sqrt{v (1/n_i + 1/n_j)}$,
the standard deviation of the difference of the two mean returns observed, the same at equality and
a larger one beyond. For $\gamma = 0$ the two estimates agree.

Not claimed: convergence of a temporal-difference algorithm, long chains of meetings, learned
function approximators, which of the two methods is used in practice.

## References

* R. S. Sutton, *Learning to predict by the methods of temporal differences*, Machine Learning 3
  (1988), 9–44 (not read; unverified), for the name temporal differences.
* C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer, 2004, §3.2 and
  §3.3 (not read; unverified).
* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §11.1.4 (not read;
  unverified).
* Casella–Berger, equation (7.3.1) (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.SharedNextState

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.Statistics

variable {ι R K Ω : Type*} [Fintype R] [DecidableEq ι] [DecidableEq K]

/-- **Number of runs from a start.** For runs of a finite set with starts $s(r)$ and a start $i$,
the number $n_i$ of runs $r$ with $s(r) = i$.

Source: introduced here. -/
def runCount (start : R → ι) (i : ι) : ℕ :=
  (univ.filter fun r ↦ start r = i).card

/-- **Number of runs that reach the meeting point of a start.** For runs of a finite set with starts
$s(r)$, meeting points $c$ of the starts and a start $i$, the number $n_{c(i)}$ of runs $r$ with
$c(s(r)) = c(i)$.

Source: introduced here. -/
def meetCount (start : R → ι) (next : ι → K) (i : ι) : ℕ :=
  (univ.filter fun r ↦ next (start r) = next i).card

/-- **Own average.** For runs of a finite set with starts $s(r)$, a real number $\gamma$, first
payments $X_r$ and returns $G_r$, the own average of the start $i$ is the mean of $X_r + \gamma G_r$
over the runs from $i$ ($0$ when there is no run from $i$):

$$M_i = \frac{1}{n_i} \sum_{r : s(r) = i} (X_r + \gamma G_r).$$

Source: introduced here. -/
noncomputable def ownAverage (start : R → ι) (γ : ℝ) (X G : R → Ω → ℝ) (i : ι) (ω : Ω) : ℝ :=
  (∑ r ∈ univ.filter (fun r ↦ start r = i), (X r ω + γ * G r ω)) / runCount start i

/-- **Pooled estimate.** For runs of a finite set with starts $s(r)$, meeting points $c$ of the
starts, a real number $\gamma$, first payments $X_r$ and returns $G_r$, the pooled estimate of the
start $i$ is the mean first payment of $i$ plus $\gamma$ times the mean of the returns of all runs
that reach the meeting point of $i$, empty means being $0$:

$$T_i = \frac{1}{n_i} \sum_{r : s(r) = i} X_r
  + \gamma \, \frac{1}{n_{c(i)}} \sum_{r : c(s(r)) = c(i)} G_r.$$

On the observed starts and meeting points, with each return as one terminal payment, the Bellman
equations of the observed process are $U_c$ = the mean of $G_r$ over the runs that reach $c$ and
$V_i$ = the mean of $X_r$ over the runs from $i$ plus $\gamma U_{c(i)}$; they determine $U$, then
$V_i = T_i$, uniquely for every real $\gamma$ (not formalized).

Source: introduced here. Background for the name temporal differences: R. S. Sutton, *Learning to
predict by the methods of temporal differences*, Machine Learning 3 (1988), 9–44 (not read;
unverified). -/
noncomputable def pooledEstimate (start : R → ι) (next : ι → K) (γ : ℝ) (X G : R → Ω → ℝ)
    (i : ι) (ω : Ω) : ℝ :=
  (∑ r ∈ univ.filter (fun r ↦ start r = i), X r ω) / runCount start i +
    γ * ((∑ r ∈ univ.filter (fun r ↦ next (start r) = next i), G r ω) / meetCount start next i)

/-- The weight of run `r` in the mean of start `i`. -/
private noncomputable def wt (start : R → ι) (i : ι) (r : R) : ℝ :=
  if start r = i then ((runCount start i : ℕ) : ℝ)⁻¹ else 0

/-- The weight of the return of run `r` in the pooled estimate of start `i`. -/
private noncomputable def wtC (start : R → ι) (next : ι → K) (γ : ℝ) (i : ι) (r : R) : ℝ :=
  if next (start r) = next i then γ * ((meetCount start next i : ℕ) : ℝ)⁻¹ else 0

omit [DecidableEq K] in
/-- The own average as a weighted sum over all runs. -/
private theorem ownAverage_eq (start : R → ι) (γ : ℝ) (X G : R → Ω → ℝ) (i : ι) :
    ownAverage start γ X G i =
      fun ω ↦ ∑ r, (wt start i r * X r ω + γ * wt start i r * G r ω) := by
  funext ω
  rw [ownAverage, Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [wt]
  split_ifs <;> ring

/-- The pooled estimate as a weighted sum over all runs. -/
private theorem pooledEstimate_eq (start : R → ι) (next : ι → K) (γ : ℝ) (X G : R → Ω → ℝ)
    (i : ι) :
    pooledEstimate start next γ X G i =
      fun ω ↦ ∑ r, (wt start i r * X r ω + wtC start next γ i r * G r ω) := by
  funext ω
  rw [pooledEstimate, Finset.sum_filter, Finset.sum_filter, Finset.sum_div, Finset.sum_div,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [wt, wtC]
  split_ifs <;> ring

omit [DecidableEq K] in
/-- The weights of a start, against a function of the start. -/
private theorem sum_wt_mul (start : R → ι) (f : ι → ℝ) {i : ι} (hi : 0 < runCount start i) :
    ∑ r, wt start i r * f (start r) = f i := by
  have : ∀ r, wt start i r * f (start r) =
      if start r = i then ((runCount start i : ℕ) : ℝ)⁻¹ * f i else 0 := fun r ↦ by
    simp only [wt]
    split_ifs with h
    · rw [h]
    · ring
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hn : ((runCount start i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  change ((runCount start i : ℕ) : ℝ) * _ = _
  field_simp

omit [DecidableEq K] in
/-- The squared weights of a start, against a function of the start. -/
private theorem sum_wt_sq_mul (start : R → ι) (f : ι → ℝ) {i : ι} (hi : 0 < runCount start i) :
    ∑ r, wt start i r ^ 2 * f (start r) = f i / runCount start i := by
  have : ∀ r, wt start i r ^ 2 * f (start r) =
      wt start i r * (((runCount start i : ℕ) : ℝ)⁻¹ * f (start r)) := fun r ↦ by
    simp only [wt]
    split_ifs <;> ring
  simp only [this]
  rw [sum_wt_mul start (fun k ↦ ((runCount start i : ℕ) : ℝ)⁻¹ * f k) hi]
  ring

/-- A run of a start reaches its meeting point, so the meeting point is reached by a run. -/
private theorem meetCount_pos {start : R → ι} (next : ι → K) {i : ι}
    (hi : 0 < runCount start i) : 0 < meetCount start next i :=
  lt_of_lt_of_le hi (card_le_card (monotone_filter_right _ fun r _ h ↦ by rw [h]))

omit [DecidableEq ι] in
/-- The return weights of a start, against a function of the start. -/
private theorem sum_wtC_mul (start : R → ι) (next : ι → K) (γ : ℝ) (f : ι → ℝ) (i : ι) :
    ∑ r, wtC start next γ i r * f (start r) =
      γ * ((∑ r ∈ univ.filter (fun r ↦ next (start r) = next i), f (start r)) /
        meetCount start next i) := by
  rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [wtC]
  split_ifs <;> ring

/-- The squared return weights of a start. -/
private theorem sum_wtC_sq (start : R → ι) (next : ι → K) (γ v : ℝ) {i : ι}
    (hi : 0 < runCount start i) :
    ∑ r, wtC start next γ i r ^ 2 * v = γ ^ 2 * v / meetCount start next i := by
  have hn : ((meetCount start next i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (meetCount_pos next hi).ne'
  have : ∀ r, wtC start next γ i r ^ 2 * v =
      if next (start r) = next i then γ ^ 2 * v * ((meetCount start next i : ℕ) : ℝ)⁻¹ ^ 2
      else 0 := fun r ↦ by
    simp only [wtC]
    split_ifs <;> ring
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change ((meetCount start next i : ℕ) : ℝ) * _ = _
  field_simp

omit [DecidableEq K] in
/-- The weights of two different starts never meet on one run. -/
private theorem wt_mul_wt (start : R → ι) {i j : ι} (hij : i ≠ j) (r : R) :
    wt start i r * wt start j r = 0 := by
  simp only [wt]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hij
  all_goals ring

omit [DecidableEq ι] in
/-- Two starts with one meeting point give every return the same weight. -/
private theorem wtC_eq (start : R → ι) (next : ι → K) (γ : ℝ) {i j : ι} (hnext : next i = next j)
    (r : R) : wtC start next γ i r = wtC start next γ j r := by
  simp only [wtC, meetCount, hnext]

/-- **For two starts with the same meeting point, whatever the returns, the difference of the pooled
estimates is the difference of the mean first payments.** For runs of a finite set with starts
$s(r)$, meeting points $c$, a real number $\gamma$, first payments $X_r$, returns $G_r$, and two
starts $i$ and $j$ with $c(i) = c(j)$, at every outcome

$$T_i - T_j = \frac{1}{n_i} \sum_{r : s(r) = i} X_r - \frac{1}{n_j} \sum_{r : s(r) = j} X_r.$$

Source: derived here. -/
theorem pooledEstimate_sub_pooledEstimate (start : R → ι) (next : ι → K) (γ : ℝ)
    (X G : R → Ω → ℝ) {i j : ι} (hij : next i = next j) (ω : Ω) :
    pooledEstimate start next γ X G i ω - pooledEstimate start next γ X G j ω =
      (∑ r ∈ univ.filter (fun r ↦ start r = i), X r ω) / runCount start i -
        (∑ r ∈ univ.filter (fun r ↦ start r = j), X r ω) / runCount start j := by
  simp only [pooledEstimate, meetCount, hij]
  ring

/-- **If every start has its own meeting point, the pooled estimate of every start is its own
average.** For runs of a finite set with starts $s(r)$, meeting points $c$ with $c(i) \ne c(j)$ for
distinct starts $i \ne j$, a real number $\gamma$, first payments $X_r$ and returns $G_r$,
$T_i = M_i$ for every start $i$ at every outcome. This holds in particular when there is only one
start, also without runs.

Source: derived here. -/
theorem pooledEstimate_eq_ownAverage (start : R → ι) {next : ι → K}
    (hnext : Function.Injective next) (γ : ℝ) (X G : R → Ω → ℝ) (i : ι) :
    pooledEstimate start next γ X G i = ownAverage start γ X G i := by
  have hfilter : (univ.filter fun r ↦ next (start r) = next i) = univ.filter fun r ↦ start r = i :=
    Finset.filter_congr fun r _ ↦ hnext.eq_iff
  funext ω
  simp only [pooledEstimate, ownAverage, meetCount, runCount, hfilter, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {start : R → ι} {next : ι → K} {γ : ℝ} {X G : R → Ω → ℝ} {a s2 : ι → ℝ} {v : ℝ}

omit [DecidableEq ι] [DecidableEq K] [IsProbabilityMeasure P] in
/-- A weighted sum of the payments and returns of the runs is square integrable. -/
private theorem memLp_lin (hX : ∀ r, MemLp (X r) 2 P) (hG : ∀ r, MemLp (G r) 2 P)
    (b c : R → ℝ) : MemLp (fun ω ↦ ∑ r, (b r * X r ω + c r * G r ω)) 2 P :=
  memLp_finsetSum _ fun r _ ↦ ((hX r).const_mul (b r)).add ((hG r).const_mul (c r))

omit [DecidableEq ι] [DecidableEq K] in
/-- The mean of a weighted sum of the payments and returns of the runs. -/
private theorem integral_lin (hX : ∀ r, MemLp (X r) 2 P) (hG : ∀ r, MemLp (G r) 2 P)
    (b c : R → ℝ) :
    ∫ ω, ∑ r, (b r * X r ω + c r * G r ω) ∂P =
      ∑ r, (b r * ∫ ω, X r ω ∂P + c r * ∫ ω, G r ω ∂P) := by
  have hi : ∀ r, Integrable (fun ω ↦ b r * X r ω + c r * G r ω) P := fun r ↦
    (((hX r).integrable one_le_two).const_mul _).add (((hG r).integrable one_le_two).const_mul _)
  rw [integral_finsetSum _ fun r _ ↦ hi r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_add (((hX r).integrable one_le_two).const_mul _)
    (((hG r).integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul]

omit [DecidableEq ι] [DecidableEq K] in
/-- The variance of a weighted sum of uncorrelated payments and returns. -/
private theorem variance_lin (hX : ∀ r, MemLp (X r) 2 P) (hG : ∀ r, MemLp (G r) 2 P)
    (hXX : ∀ r r', r ≠ r' → cov[X r, X r'; P] = 0) (hGG : ∀ r r', r ≠ r' → cov[G r, G r'; P] = 0)
    (hXG : ∀ r r', cov[X r, G r'; P] = 0) (b c : R → ℝ) :
    Var[fun ω ↦ ∑ r, (b r * X r ω + c r * G r ω); P] =
      ∑ r, (b r ^ 2 * Var[X r; P] + c r ^ 2 * Var[G r; P]) := by
  set Z : R ⊕ R → Ω → ℝ := Sum.elim (fun r ω ↦ b r * X r ω) (fun r ω ↦ c r * G r ω)
  have hZ : ∀ k, MemLp (Z k) 2 P := by
    rintro (r | r)
    · exact (hX r).const_mul _
    · exact (hG r).const_mul _
  have hfun : (fun ω ↦ ∑ r, (b r * X r ω + c r * G r ω)) = fun ω ↦ ∑ k, Z k ω := by
    funext ω
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl
  have hcov : ∀ k l, k ≠ l → cov[Z k, Z l; P] = 0 := by
    rintro (r | r) (r' | r') hne
    · change cov[fun ω ↦ b r * X r ω, fun ω ↦ b r' * X r' ω; P] = 0
      rw [covariance_const_mul_left, covariance_const_mul_right,
        hXX r r' fun h ↦ hne (by rw [h]), mul_zero, mul_zero]
    · change cov[fun ω ↦ b r * X r ω, fun ω ↦ c r' * G r' ω; P] = 0
      rw [covariance_const_mul_left, covariance_const_mul_right, hXG r r', mul_zero, mul_zero]
    · change cov[fun ω ↦ c r * G r ω, fun ω ↦ b r' * X r' ω; P] = 0
      rw [covariance_const_mul_left, covariance_const_mul_right, covariance_comm, hXG r' r,
        mul_zero, mul_zero]
    · change cov[fun ω ↦ c r * G r ω, fun ω ↦ c r' * G r' ω; P] = 0
      rw [covariance_const_mul_left, covariance_const_mul_right,
        hGG r r' fun h ↦ hne (by rw [h]), mul_zero, mul_zero]
  rw [hfun, variance_fun_sum hZ]
  have hdiag : ∀ k, ∑ l, cov[Z k, Z l; P] = Var[Z k; P] := fun k ↦ by
    rw [Finset.sum_eq_single k (fun l _ hl ↦ hcov k l (Ne.symm hl)) (by simp),
      covariance_self (hZ k).aemeasurable]
  simp only [hdiag]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change Var[fun ω ↦ b r * X r ω; P] + Var[fun ω ↦ c r * G r ω; P] = _
  rw [variance_const_mul, variance_const_mul]

omit [DecidableEq ι] [DecidableEq K] in
/-- The mean squared error is the variance plus the squared bias, for the probability measure
`P` (an adapter to the decomposition of the mean squared error for probability measures). -/
private theorem integral_sq_sub_eq {Y : Ω → ℝ} (hY : MemLp Y 2 P) (t : ℝ) :
    ∫ ω, (Y ω - t) ^ 2 ∂P = Var[Y; P] + (∫ ω, Y ω ∂P - t) ^ 2 := by
  have h := EstimationRisk.meanSquaredError_eq_variance_add_sq_expectation_sub
    (μ := ⟨P, inferInstance⟩) (θ := t) hY
  rw [EstimationRisk.meanSquaredError_eq_integral Y ⟨P, inferInstance⟩ t
    (EstimationRisk.integrable_sq_sub_of_memLp_two hY)] at h
  exact h

omit [DecidableEq K] in
/-- The difference of two own averages as a weighted sum over all runs. -/
private theorem ownAverage_sub_eq (start : R → ι) (γ : ℝ) (X G : R → Ω → ℝ) (i j : ι) :
    (fun ω ↦ ownAverage start γ X G i ω - ownAverage start γ X G j ω) =
      fun ω ↦ ∑ r, ((wt start i r - wt start j r) * X r ω +
        (γ * wt start i r - γ * wt start j r) * G r ω) := by
  rw [ownAverage_eq, ownAverage_eq]
  funext ω
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- The difference of two pooled estimates as a weighted sum over all runs. -/
private theorem pooledEstimate_sub_eq (start : R → ι) (next : ι → K) (γ : ℝ) (X G : R → Ω → ℝ)
    {i j : ι} (hnext : next i = next j) :
    (fun ω ↦ pooledEstimate start next γ X G i ω - pooledEstimate start next γ X G j ω) =
      fun ω ↦ ∑ r, ((wt start i r - wt start j r) * X r ω + 0 * G r ω) := by
  rw [pooledEstimate_eq, pooledEstimate_eq]
  funext ω
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [wtC_eq start next γ hnext r]; ring

omit [DecidableEq K] in
/-- The squared difference of the weights of two different starts. -/
private theorem sum_wt_sub_sq_mul (start : R → ι) (f : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hi : 0 < runCount start i) (hj : 0 < runCount start j) :
    ∑ r, (wt start i r - wt start j r) ^ 2 * f (start r) =
      f i / runCount start i + f j / runCount start j := by
  have : ∀ r, (wt start i r - wt start j r) ^ 2 * f (start r) =
      wt start i r ^ 2 * f (start r) + wt start j r ^ 2 * f (start r) := fun r ↦ by
    have h := wt_mul_wt start hij r
    linear_combination (-2 * f (start r)) * h
  simp only [this]
  rw [Finset.sum_add_distrib, sum_wt_sq_mul start f hi, sum_wt_sq_mul start f hj]

/-- **For pairwise uncorrelated first payments and returns with finite second moments, a return with
the same mean $g$ and the same variance $v$ after every start, and at least one run from the start
$i$, both estimates have the mean $a_i + \gamma g$, the own average has the variance
$(s_i^2 + \gamma^2 v)/n_i$ and the pooled estimate has the variance
$s_i^2/n_i + \gamma^2 v/n_{c(i)}$, which is no greater.** Let $(\Omega, P)$ be a probability space
and $\gamma$ a real number. Runs $r$ of a finite set each have a start $s(r)$ and pay $X_r$ and then
the return $G_r$ from the meeting point of their start; the random variables $X_r$ and $G_r$ have
finite second moments, the $X_r$ are pairwise uncorrelated, the $G_r$ are pairwise uncorrelated, and
every $X_r$ is uncorrelated with every $G_{r'}$, that of its own run included. Independent runs
satisfy this if the first payment and the return of each run are uncorrelated. The first payment
$X_r$ has the mean $a_{s(r)}$ and the variance $s^2_{s(r)}$, and every return has the mean $g$ and
the variance $v$. Assume $n_i \ge 1$. Then

1. $\mathbb E M_i = \mathbb E T_i = a_i + \gamma g$;
2. $\operatorname{Var} M_i = (s_i^2 + \gamma^2 v)/n_i$;
3. $\operatorname{Var} T_i = s_i^2/n_i + \gamma^2 v/n_{c(i)}$, where $n_{c(i)} \ge n_i$ is the
   number of runs that reach the meeting point of $i$;
4. $\operatorname{Var} T_i \le \operatorname{Var} M_i$.

Source: derived here, except that for independent runs from $i$ whose pairs $(X_r, G_r)$ have a
common law, the mean and the variance of the own average are cases of the Monte Carlo mean and
variance, with the integrand $x + \gamma y$: for the mean, C. P. Robert and G. Casella, *Monte Carlo
Statistical Methods*, 2nd ed., Springer, 2004, §3.2 and §3.3 (not read; unverified), and C. M.
Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §11.1.4 (not read; unverified);
for the variance, C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., §3.2 (not
read; unverified). -/
theorem integral_variance_estimates (hX : ∀ r, MemLp (X r) 2 P) (hG : ∀ r, MemLp (G r) 2 P)
    (hXX : ∀ r r', r ≠ r' → cov[X r, X r'; P] = 0) (hGG : ∀ r r', r ≠ r' → cov[G r, G r'; P] = 0)
    (hXG : ∀ r r', cov[X r, G r'; P] = 0) (hXm : ∀ r, ∫ ω, X r ω ∂P = a (start r))
    (hXv : ∀ r, Var[X r; P] = s2 (start r)) {g : ℝ} (hGm : ∀ r, ∫ ω, G r ω ∂P = g)
    (hGv : ∀ r, Var[G r; P] = v) {i : ι} (hi : 0 < runCount start i) :
    ∫ ω, ownAverage start γ X G i ω ∂P = a i + γ * g ∧
      ∫ ω, pooledEstimate start next γ X G i ω ∂P = a i + γ * g ∧
      Var[ownAverage start γ X G i; P] = (s2 i + γ ^ 2 * v) / runCount start i ∧
      Var[pooledEstimate start next γ X G i; P] =
        s2 i / runCount start i + γ ^ 2 * v / meetCount start next i ∧
      Var[pooledEstimate start next γ X G i; P] ≤ Var[ownAverage start γ X G i; P] := by
  have hm : ((meetCount start next i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (meetCount_pos next hi).ne'
  rw [ownAverage_eq, pooledEstimate_eq]
  have hVM : Var[fun ω ↦ ∑ r, (wt start i r * X r ω + γ * wt start i r * G r ω); P] =
      (s2 i + γ ^ 2 * v) / runCount start i := by
    rw [variance_lin hX hG hXX hGG hXG]
    simp only [hXv, hGv]
    rw [Finset.sum_add_distrib, sum_wt_sq_mul start s2 hi]
    have h := sum_wt_sq_mul start (fun _ ↦ γ ^ 2 * v) hi
    have h' : ∑ r, (γ * wt start i r) ^ 2 * v = ∑ r, wt start i r ^ 2 * (γ ^ 2 * v) :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h', h]
    ring
  have hVT : Var[fun ω ↦ ∑ r, (wt start i r * X r ω + wtC start next γ i r * G r ω); P] =
      s2 i / runCount start i + γ ^ 2 * v / meetCount start next i := by
    rw [variance_lin hX hG hXX hGG hXG]
    simp only [hXv, hGv]
    rw [Finset.sum_add_distrib, sum_wt_sq_mul start s2 hi, sum_wtC_sq start next γ v hi]
  refine ⟨?_, ?_, hVM, hVT, ?_⟩
  · rw [integral_lin hX hG]
    simp only [hXm, hGm]
    rw [Finset.sum_add_distrib, sum_wt_mul start a hi]
    have h := sum_wt_mul start (fun _ ↦ γ * g) hi
    rw [← h]
    exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by ring)
  · rw [integral_lin hX hG]
    simp only [hXm, hGm]
    rw [Finset.sum_add_distrib, sum_wt_mul start a hi,
      sum_wtC_mul start next γ (fun _ ↦ g) i, Finset.sum_const, nsmul_eq_mul]
    change a i + γ * (((meetCount start next i : ℕ) : ℝ) * g / _) = _
    field_simp
  · rw [hVM, hVT]
    obtain ⟨r, -⟩ := Finset.card_pos.1 hi
    have hv : 0 ≤ v := hGv r ▸ variance_nonneg _ _
    have hn : (0 : ℝ) < runCount start i := by exact_mod_cast hi
    have hle : ((runCount start i : ℕ) : ℝ) ≤ meetCount start next i := by
      exact_mod_cast card_le_card (monotone_filter_right _ fun r _ h ↦ by rw [h])
    rw [add_div]
    gcongr

/-- **For pairwise uncorrelated first payments and returns with finite second moments, a return with
the same variance $v$ after every start, two distinct starts with the same meeting point and at
least one run from each, the difference of the pooled estimates has the variance
$s_i^2/n_i + s_j^2/n_j$ and that of the own averages this variance plus
$\gamma^2 v (1/n_i + 1/n_j)$.** Let $(\Omega, P)$ be a probability space and $\gamma$ a real number.
Runs $r$ of a finite set each have a start $s(r)$ and pay $X_r$ and then the return $G_r$ from the
meeting point of their start; the random variables $X_r$ and $G_r$ have finite second moments, the
$X_r$ are pairwise uncorrelated, the $G_r$ are pairwise uncorrelated, and every $X_r$ is
uncorrelated with every $G_{r'}$, that of its own run included. Independent runs satisfy this if the
first payment and the return of each run are uncorrelated. The first payment $X_r$ has variance
$s^2_{s(r)}$ and the return $G_r$ variance $v$; nothing is assumed on their means. Let $i \ne j$ be
two distinct starts with the same meeting point, $n_i \ge 1$ and $n_j \ge 1$. Then

1. $\operatorname{Var}(T_i - T_j) = s_i^2/n_i + s_j^2/n_j$;
2. $\operatorname{Var}(M_i - M_j) = s_i^2/n_i + s_j^2/n_j + \gamma^2 v (1/n_i + 1/n_j)$.

The difference of the pooled estimates contains no return.

Source: derived here. -/
theorem variance_sub_estimates (hX : ∀ r, MemLp (X r) 2 P) (hG : ∀ r, MemLp (G r) 2 P)
    (hXX : ∀ r r', r ≠ r' → cov[X r, X r'; P] = 0) (hGG : ∀ r r', r ≠ r' → cov[G r, G r'; P] = 0)
    (hXG : ∀ r r', cov[X r, G r'; P] = 0) (hXv : ∀ r, Var[X r; P] = s2 (start r))
    (hGv : ∀ r, Var[G r; P] = v) {i j : ι} (hij : i ≠ j) (hnext : next i = next j)
    (hi : 0 < runCount start i) (hj : 0 < runCount start j) :
    Var[fun ω ↦ pooledEstimate start next γ X G i ω - pooledEstimate start next γ X G j ω; P] =
        s2 i / runCount start i + s2 j / runCount start j ∧
      Var[fun ω ↦ ownAverage start γ X G i ω - ownAverage start γ X G j ω; P] =
        s2 i / runCount start i + s2 j / runCount start j +
          γ ^ 2 * v * (1 / runCount start i + 1 / runCount start j) := by
  refine ⟨?_, ?_⟩
  · rw [pooledEstimate_sub_eq start next γ X G hnext, variance_lin hX hG hXX hGG hXG]
    simp only [hXv, hGv]
    rw [Finset.sum_add_distrib, sum_wt_sub_sq_mul start s2 hij hi hj]
    simp
  · rw [ownAverage_sub_eq start γ X G i j, variance_lin hX hG hXX hGG hXG]
    simp only [hXv, hGv]
    rw [Finset.sum_add_distrib, sum_wt_sub_sq_mul start s2 hij hi hj]
    have h := sum_wt_sub_sq_mul start (fun _ ↦ γ ^ 2 * v) hij hi hj
    have h' : ∑ r, (γ * wt start i r - γ * wt start j r) ^ 2 * v =
        ∑ r, (wt start i r - wt start j r) ^ 2 * (γ ^ 2 * v) :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h', h]
    ring

/-- **For pairwise uncorrelated first payments and returns with finite second moments, returns with
the mean $g_k$ after the start $k$ and the same variance $v$, two distinct starts with the same
meeting point and at least one run from each, the pooled estimate has the bias
$\gamma(\bar g - g_i)$, and for $\gamma \ne 0$ the mean squared error of the pooled estimate of the
difference is at most that of the own averages exactly when $(g_i - g_j)^2 \le v (1/n_i + 1/n_j)$.**
Let $(\Omega, P)$ be a probability space and $\gamma$ a real number. Runs $r$ of a finite set each
have a start $s(r)$ and pay $X_r$ and then the return $G_r$ from the meeting point of their start;
the random variables $X_r$ and $G_r$ have finite second moments, the $X_r$ are pairwise
uncorrelated, the $G_r$ are pairwise uncorrelated, and every $X_r$ is uncorrelated with every
$G_{r'}$, that of its own run included. Independent runs satisfy this if the first payment and the
return of each run are uncorrelated. The first payment $X_r$ has the mean $a_{s(r)}$ and the
variance $s^2_{s(r)}$, and the return of a run from the start $k$ has the mean $g_k$ and the
variance $v$. Let $i \ne j$ be two distinct starts with the same meeting point, $n_i \ge 1$ and
$n_j \ge 1$, and let $\Delta = (a_i + \gamma g_i) - (a_j + \gamma g_j)$ be the true difference. Then

1. $\mathbb E T_i = a_i + \gamma \bar g$, where $\bar g$ is the mean of $g_{s(r)}$ over the runs $r$
   that reach the meeting point of $i$;
2. $\mathbb E (T_i - T_j - \Delta)^2 = s_i^2/n_i + s_j^2/n_j + \gamma^2 (g_i - g_j)^2$;
3. $\mathbb E (M_i - M_j - \Delta)^2 = s_i^2/n_i + s_j^2/n_j + \gamma^2 v (1/n_i + 1/n_j)$;
4. if $\gamma \ne 0$, then $\mathbb E (T_i - T_j - \Delta)^2 \le \mathbb E (M_i - M_j - \Delta)^2$
   exactly when $(g_i - g_j)^2 \le v (1/n_i + 1/n_j)$.

Source: derived here, except that items 2 and 3 use the decomposition of the mean squared error into
the variance and the squared bias: Casella–Berger, equation (7.3.1) in expectation form (not read;
unverified). -/
theorem integral_sq_sub_estimates (hX : ∀ r, MemLp (X r) 2 P) (hG : ∀ r, MemLp (G r) 2 P)
    (hXX : ∀ r r', r ≠ r' → cov[X r, X r'; P] = 0) (hGG : ∀ r r', r ≠ r' → cov[G r, G r'; P] = 0)
    (hXG : ∀ r r', cov[X r, G r'; P] = 0) (hXm : ∀ r, ∫ ω, X r ω ∂P = a (start r))
    (hXv : ∀ r, Var[X r; P] = s2 (start r)) {g : ι → ℝ} (hGm : ∀ r, ∫ ω, G r ω ∂P = g (start r))
    (hGv : ∀ r, Var[G r; P] = v) {i j : ι} (hij : i ≠ j) (hnext : next i = next j)
    (hi : 0 < runCount start i) (hj : 0 < runCount start j) :
    ∫ ω, pooledEstimate start next γ X G i ω ∂P =
        a i + γ * ((∑ r ∈ univ.filter (fun r ↦ next (start r) = next i), g (start r)) /
          meetCount start next i) ∧
      ∫ ω, (pooledEstimate start next γ X G i ω - pooledEstimate start next γ X G j ω -
          (a i + γ * g i - (a j + γ * g j))) ^ 2 ∂P =
        s2 i / runCount start i + s2 j / runCount start j + γ ^ 2 * (g i - g j) ^ 2 ∧
      ∫ ω, (ownAverage start γ X G i ω - ownAverage start γ X G j ω -
          (a i + γ * g i - (a j + γ * g j))) ^ 2 ∂P =
        s2 i / runCount start i + s2 j / runCount start j +
          γ ^ 2 * v * (1 / runCount start i + 1 / runCount start j) ∧
      (γ ≠ 0 →
        (∫ ω, (pooledEstimate start next γ X G i ω - pooledEstimate start next γ X G j ω -
            (a i + γ * g i - (a j + γ * g j))) ^ 2 ∂P ≤
          ∫ ω, (ownAverage start γ X G i ω - ownAverage start γ X G j ω -
            (a i + γ * g i - (a j + γ * g j))) ^ 2 ∂P ↔
          (g i - g j) ^ 2 ≤ v * (1 / runCount start i + 1 / runCount start j))) := by
  obtain ⟨hvT, hvM⟩ := variance_sub_estimates (γ := γ) (next := next) hX hG hXX hGG hXG hXv hGv
    hij hnext hi hj
  have hmT : ∫ ω, (pooledEstimate start next γ X G i ω - pooledEstimate start next γ X G j ω)
      ∂P = a i - a j := by
    rw [pooledEstimate_sub_eq start next γ X G hnext, integral_lin hX hG]
    simp only [hXm, hGm, zero_mul, add_zero, sub_mul, Finset.sum_sub_distrib]
    rw [sum_wt_mul start a hi, sum_wt_mul start a hj]
  have hmM : ∫ ω, (ownAverage start γ X G i ω - ownAverage start γ X G j ω) ∂P =
      a i + γ * g i - (a j + γ * g j) := by
    rw [ownAverage_sub_eq start γ X G i j, integral_lin hX hG]
    simp only [hXm, hGm]
    have h1 := sum_wt_mul start a hi
    have h2 := sum_wt_mul start a hj
    have h3 := sum_wt_mul start g hi
    have h4 := sum_wt_mul start g hj
    have : ∑ r, ((wt start i r - wt start j r) * a (start r) +
        (γ * wt start i r - γ * wt start j r) * g (start r)) =
        (∑ r, wt start i r * a (start r)) - (∑ r, wt start j r * a (start r)) +
          γ * ((∑ r, wt start i r * g (start r)) - ∑ r, wt start j r * g (start r)) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [this, h1, h2, h3, h4]
    ring
  have hLT : MemLp (fun ω ↦ pooledEstimate start next γ X G i ω -
      pooledEstimate start next γ X G j ω) 2 P := by
    rw [pooledEstimate_sub_eq start next γ X G hnext]
    exact memLp_lin hX hG _ _
  have hLM : MemLp (fun ω ↦ ownAverage start γ X G i ω - ownAverage start γ X G j ω) 2 P := by
    rw [ownAverage_sub_eq start γ X G i j]
    exact memLp_lin hX hG _ _
  have hT := integral_sq_sub_eq hLT (a i + γ * g i - (a j + γ * g j))
  have hM := integral_sq_sub_eq hLM (a i + γ * g i - (a j + γ * g j))
  rw [hvT, hmT] at hT
  rw [hvM, hmM] at hM
  have hTe : ∫ ω, (pooledEstimate start next γ X G i ω - pooledEstimate start next γ X G j ω -
      (a i + γ * g i - (a j + γ * g j))) ^ 2 ∂P =
      s2 i / runCount start i + s2 j / runCount start j + γ ^ 2 * (g i - g j) ^ 2 := by
    rw [hT]
    ring
  have hMe : ∫ ω, (ownAverage start γ X G i ω - ownAverage start γ X G j ω -
      (a i + γ * g i - (a j + γ * g j))) ^ 2 ∂P =
      s2 i / runCount start i + s2 j / runCount start j +
        γ ^ 2 * v * (1 / runCount start i + 1 / runCount start j) := by
    rw [hM]
    ring
  refine ⟨?_, hTe, hMe, fun hγ ↦ ?_⟩
  · rw [pooledEstimate_eq, integral_lin hX hG]
    simp only [hXm, hGm]
    rw [Finset.sum_add_distrib, sum_wt_mul start a hi, sum_wtC_mul start next γ g i]
  · rw [hTe, hMe]
    have hγ2 : 0 < γ ^ 2 := by positivity
    constructor
    · intro h
      have : γ ^ 2 * (g i - g j) ^ 2 ≤
          γ ^ 2 * (v * (1 / runCount start i + 1 / runCount start j)) := by linarith
      exact le_of_mul_le_mul_left this hγ2
    · intro h
      have := mul_le_mul_of_nonneg_left h hγ2.le
      linarith

end Cslib.MachineLearning.SharedNextState
