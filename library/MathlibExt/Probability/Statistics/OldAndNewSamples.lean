/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.MonteCarloRate

/-!
# Old and new samples

A new version of a model is tested on a few questions; the earlier version was tested on many. The
two versions are similar but not equal. Should the old results be used for the new score, and how
much are they worth? Here $F$ and $O$ are square-integrable averages of the new and old results with
means $\mathbb{E}F$ and $\mathbb{E}F + b$ and variances $v$ and $u$, respectively. The estimate of
$\mathbb{E}F$ is $(1-w)F+wO$ for a real weight $w$.

* `weighted_error`: for uncorrelated $F$ and $O$, the mean squared error of $(1 - w)F + wO$ is
  $(1 - w)^2 v + w^2(u + b^2)$.
* `best_weight`: for uncorrelated $F$ and $O$ with $v + u + b^2 > 0$, the weight
  $w^* = v/(v + u + b^2)$ gives the least error $v(u + b^2)/(v + u + b^2)$, below $v$ when $v > 0$,
  with inverse $1/v + 1/(u + b^2)$ when also $u + b^2 > 0$; a weight $w > 0$ is at least as good as
  no old results exactly when $w \le 2w^*$.
* `bounded_bias`: for uncorrelated $F$ and $O$ with $|b| \le B$ and $v + u + B^2 > 0$, the weight
  $w_B = v/(v + u + B^2)$ has error at most $V_B = v(u + B^2)/(v + u + B^2)$, and when $|b| = B$
  every weight has error at least $V_B$.
* `pooling`: for $n,m \ge 1$, take $n$ new and $m$ old pairwise independent square-integrable
  results with respective means $\mu$ and $\mu+b$ and common variance $\sigma^2$. The average of all
  results estimates $\mu$ at least as well in mean square as the new average exactly when $b^2 \le
  \sigma^2(1/n+1/m)$, the variance of the difference of the two averages.
* `worth_of_old_results`: in the same setting with $\sigma^2 > 0$, the best weight gives the error
  $\sigma^2/(n + k)$ of $n + k$ new results, with $k = \sigma^2/(\sigma^2/m + b^2) \le m$, and
  $k < \sigma^2/b^2$ for $b \ne 0$.

**Reading.** With the best weight, which uses $v$, $u$ and $b$, old results lower the error for
every bias: for $v > 0$ the least error is below $v$. Their value has a ceiling set by the bias: $m$
old results are worth $k = \sigma^2/(\sigma^2/m + b^2)$ new ones in the sense of the formula
$\sigma^2/(n + k)$, fewer than $\sigma^2/b^2$ however many they are when $b \ne 0$. For $\sigma^2 =
1/4$ and $b = 1/20$, the formula gives $k < 100$ for every $m \ge 1$. Pooling is at least as good as
using the new results alone exactly when $|b|$ is at most one standard error
$\sqrt{\sigma^2(1/n+1/m)}$ of the difference of the two averages. For uncorrelated estimates with
$|b|\le B$ and $v+u+B^2>0$, the weight $w_B$ ensures error at most $V_B$, and every weight has error
at least $V_B$ when $|b|=B$. Not claimed: a rule that estimates the bias from the same data,
correlated results (the same questions for both versions), or more than two versions.

## References

* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1) and
  the display following Definition 7.3.2, p. 330 (not read; unverified).
* A. C. Aitken, *On least squares and linear combination of observations*, Proceedings of the Royal
  Society of Edinburgh 55 (1936), 42–48 (not read; unverified).
* W. G. Cochran, *The combination of estimates from different experiments*, Biometrics 10 (1954),
  101–129 (not read; unverified).
* K. P. Murphy, *Probabilistic Machine Learning: An Introduction*, MIT Press, 2022, Chapter 3
  (Bayes' rule for Gaussians) (not read; unverified).
* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §2.3.6 (not read;
  unverified).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024, §28.3, pp. 561–564 (minimax risk) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.OldAndNewSamples

open MeasureTheory ProbabilityTheory

/-- **For uncorrelated square-integrable $F$ and $O$ with variances $v$ and $u$ and
$\mathbb{E}O - \mathbb{E}F = b$, the weighted average $(1 - w)F + wO$ has mean squared error
$(1 - w)^2 v + w^2(u + b^2)$ about $\mathbb{E}F$, for every real $w$.** Let $F$ and $O$ be
square-integrable real random variables on a probability space that are uncorrelated,
$\operatorname{Cov}(F, O) = 0$, with variances $v$ and $u$ and with $\mathbb{E}O - \mathbb{E}F = b$.
For a real weight $w$ let $E(w) = \mathbb{E}\big[((1 - w)F + wO - \mathbb{E}F)^2\big]$, the mean
squared error of $(1 - w)F + wO$ as an estimate of $\mathbb{E}F$. Then
$E(w) = (1 - w)^2 v + w^2(u + b^2)$.

Source: the decomposition into variance and squared bias applies at every weight: G. Casella and R.
L. Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1), p. 330 (not read;
unverified). Derived here: its expansion for the two uncorrelated estimates, with bias $wb$ and
variance $(1-w)^2v+w^2u$. -/
theorem weighted_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F O : Ω → ℝ} (hF : MemLp F 2 P) (hO : MemLp O 2 P) (hcov : cov[F, O; P] = 0)
    {v u b : ℝ} (hv : variance F P = v) (hu : variance O P = u) (hb : P[O] - P[F] = b) (w : ℝ) :
    ∫ ω, ((1 - w) * F ω + w * O ω - P[F]) ^ 2 ∂P = (1 - w) ^ 2 * v + w ^ 2 * (u + b ^ 2) := by
  set c := P[F] with hc
  have hS : MemLp (fun ω => (1 - w) * F ω + w * O ω) 2 P := (hF.const_mul _).add (hO.const_mul _)
  have hG : MemLp (fun ω => (1 - w) * F ω + w * O ω - c) 2 P := hS.sub (memLp_const c)
  have hvar := variance_eq_sub hG
  have hmean : P[fun ω => (1 - w) * F ω + w * O ω - c] = w * b := by
    rw [integral_sub (hS.integrable one_le_two) (integrable_const c),
      integral_add ((hF.integrable one_le_two).const_mul _)
        ((hO.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [← hb, ← hc]
    ring
  have hvar2 : variance (fun ω => (1 - w) * F ω + w * O ω - c) P =
      (1 - w) ^ 2 * v + w ^ 2 * u := by
    rw [variance_sub_const hS.aestronglyMeasurable, variance_fun_add (hF.const_mul _)
      (hO.const_mul _), variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right, hcov, hv, hu]
    ring
  have hsq : ∫ ω, ((1 - w) * F ω + w * O ω - c) ^ 2 ∂P =
      P[(fun ω => (1 - w) * F ω + w * O ω - c) ^ 2] := rfl
  rw [hsq]
  rw [hvar2, hmean] at hvar
  linear_combination -hvar

-- The error as a function of the weight: a parabola with its least value at `v / (v + c)`.
private theorem parabola {v c D : ℝ} (hD : D = v + c) (hpos : 0 < D) (w : ℝ) :
    (1 - w) ^ 2 * v + w ^ 2 * c = D * (w - v / D) ^ 2 + v * c / D := by
  subst hD
  field_simp
  ring

/-- **For uncorrelated square-integrable $F$ and $O$ with variances $v$ and $u$,
$b = \mathbb{E}O - \mathbb{E}F$ and $v + u + b^2 > 0$, the weight $w^* = v/(v + u + b^2)$ gives the
least mean squared error $v(u + b^2)/(v + u + b^2)$, which is below $v$ when $v > 0$ and has inverse
$1/v + 1/(u + b^2)$ when also $u + b^2 > 0$.** Let $F$ and $O$ be square-integrable real random
variables on a probability space that are uncorrelated, $\operatorname{Cov}(F, O) = 0$, with
variances $v$ and $u$ and with $\mathbb{E}O - \mathbb{E}F = b$. For a real weight $w$ let
$E(w) = \mathbb{E}\big[((1 - w)F + wO - \mathbb{E}F)^2\big]$, the mean squared error of
$(1 - w)F + wO$ as an estimate of $\mathbb{E}F$.

1. $E(0) = v$.
2. $E(w) \ge v(u + b^2)/(v + u + b^2)$ for every real $w$.
3. $E(w) = v(u + b^2)/(v + u + b^2)$ if and only if $w = w^*$.
4. If $v > 0$ and $u + b^2 > 0$, then $1/E(w^*) = 1/v + 1/(u + b^2)$.
5. If $v > 0$, then $E(w^*) < v$.
6. For $w > 0$: $E(w) \le v$ if and only if $w \le 2w^*$.

Source: derived here, except for the following cases of known results. Item 1 is the case of an
unbiased estimate, whose mean squared error is its variance: G. Casella and R. L. Berger,
*Statistical Inference*, 2nd ed., Duxbury, 2002, the display following Definition 7.3.2, p. 330 (not
read; unverified). For $b = 0$, $v > 0$ and $u > 0$, items 2 and 3 are the case of two uncorrelated
estimates of the theorem that generalized least squares gives the unique minimum-variance linear
unbiased weights: A. C. Aitken, *On least squares and linear combination of observations*,
Proceedings of the Royal Society of Edinburgh 55 (1936), 42–48 (not read; unverified). For $b = 0$,
$v > 0$, $u > 0$ and independent $F$ and $O$, item 2 and the attainment at $w^*$ in item 3 also
follow from the case of two estimates of the theorem `variance_inverseVariance_le`, the smallest
variance of a weighted average of unbiased estimates with weights summing to one, whose source is W.
G. Cochran, *The combination of estimates from different experiments*, Biometrics 10 (1954), 101–129
(not read; unverified). Item 4 is the identity by which precisions add, for the variances $v$ and
$u + b^2$: K. P. Murphy, *Probabilistic Machine Learning: An Introduction*, MIT Press, 2022, Chapter
3 (Bayes' rule for Gaussians) (not read; unverified); C. M. Bishop, *Pattern Recognition and Machine
Learning*, Springer, 2006, §2.3.6 (not read; unverified). -/
theorem best_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F O : Ω → ℝ} (hF : MemLp F 2 P) (hO : MemLp O 2 P) (hcov : cov[F, O; P] = 0)
    {v u b : ℝ} (hv : variance F P = v) (hu : variance O P = u) (hb : P[O] - P[F] = b)
    (hpos : 0 < v + u + b ^ 2) :
    let E := fun w : ℝ => ∫ ω, ((1 - w) * F ω + w * O ω - P[F]) ^ 2 ∂P
    E 0 = v ∧
    (∀ w, v * (u + b ^ 2) / (v + u + b ^ 2) ≤ E w) ∧
    (∀ w, E w = v * (u + b ^ 2) / (v + u + b ^ 2) ↔ w = v / (v + u + b ^ 2)) ∧
    (0 < v → 0 < u + b ^ 2 → 1 / E (v / (v + u + b ^ 2)) = 1 / v + 1 / (u + b ^ 2)) ∧
    (0 < v → E (v / (v + u + b ^ 2)) < v) ∧
    (∀ w, 0 < w → (E w ≤ v ↔ w ≤ 2 * (v / (v + u + b ^ 2)))) := by
  intro E
  have hE : ∀ w, E w = (1 - w) ^ 2 * v + w ^ 2 * (u + b ^ 2) :=
    fun w => weighted_error hF hO hcov hv hu hb w
  have hD : v + u + b ^ 2 = v + (u + b ^ 2) := by ring
  have key : ∀ w, E w = (v + u + b ^ 2) * (w - v / (v + u + b ^ 2)) ^ 2 +
      v * (u + b ^ 2) / (v + u + b ^ 2) := fun w => by rw [hE, parabola hD hpos]
  refine ⟨by rw [hE]; ring, fun w => ?_, fun w => ?_, fun hv0 hc0 => ?_, fun hv0 => ?_,
    fun w hw => ?_⟩
  · rw [key]
    have := mul_nonneg hpos.le (sq_nonneg (w - v / (v + u + b ^ 2)))
    linarith
  · rw [key]
    constructor
    · intro h
      have h0 : (v + u + b ^ 2) * (w - v / (v + u + b ^ 2)) ^ 2 = 0 := by linarith
      have h1 := (mul_eq_zero.1 h0).resolve_left hpos.ne'
      have h2 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h1
      linarith
    · rintro rfl
      simp
  · rw [key, sub_self]
    have hc : u + b ^ 2 ≠ 0 := hc0.ne'
    have hvv : v ≠ 0 := hv0.ne'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    field_simp
    ring
  · rw [key, sub_self]
    have hu0 : 0 ≤ u := hu ▸ variance_nonneg _ _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    rw [div_lt_iff₀ hpos]
    nlinarith
  · rw [hE, show 2 * (v / (v + u + b ^ 2)) = 2 * v / (v + u + b ^ 2) by ring,
      le_div_iff₀ hpos]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

/-- **For uncorrelated square-integrable $F$ and $O$ with variances $v$ and $u$,
$|\mathbb{E}O - \mathbb{E}F| \le B$ and $v + u + B^2 > 0$, the weight $w_B = v/(v + u + B^2)$ has
mean squared error at most $V_B = v(u + B^2)/(v + u + B^2)$, which is below $v$ when $v > 0$, and
when $|\mathbb{E}O - \mathbb{E}F| = B$ every weight has mean squared error at least $V_B$.** Let $F$
and $O$ be square-integrable real random variables on a probability space that are uncorrelated,
$\operatorname{Cov}(F, O) = 0$, with variances $v$ and $u$ and with $\mathbb{E}O - \mathbb{E}F = b$.
For a real weight $w$ let $E(w) = \mathbb{E}\big[((1 - w)F + wO - \mathbb{E}F)^2\big]$, the mean
squared error of $(1 - w)F + wO$ as an estimate of $\mathbb{E}F$. Let $B$ be a real number with
$|b| \le B$.

1. $E(w) \le (1 - w)^2 v + w^2(u + B^2)$ for every real $w$.
2. $E(w_B) \le V_B$.
3. If $v > 0$, then $V_B < v$.
4. If $|b| = B$, then $E(w) \ge V_B$ for every real $w$.

Source: derived here, except that for $u = 0$, $v > 0$ and $1 - w \in [0, 1]$ items 1, 2 and 4 are a
case of a theorem of the library on minimax response weights, which proves the least favorable mean
and the optimal bounded response weights itself; its Source cites Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, author edition of August 16, 2024, §28.3, pp. 561–564
(minimax risk) (not read; unverified). -/
theorem bounded_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F O : Ω → ℝ} (hF : MemLp F 2 P) (hO : MemLp O 2 P) (hcov : cov[F, O; P] = 0)
    {v u b B : ℝ} (hv : variance F P = v) (hu : variance O P = u) (hb : P[O] - P[F] = b)
    (hbB : |b| ≤ B) (hpos : 0 < v + u + B ^ 2) :
    let E := fun w : ℝ => ∫ ω, ((1 - w) * F ω + w * O ω - P[F]) ^ 2 ∂P
    (∀ w, E w ≤ (1 - w) ^ 2 * v + w ^ 2 * (u + B ^ 2)) ∧
    E (v / (v + u + B ^ 2)) ≤ v * (u + B ^ 2) / (v + u + B ^ 2) ∧
    (0 < v → v * (u + B ^ 2) / (v + u + B ^ 2) < v) ∧
    (|b| = B → ∀ w, v * (u + B ^ 2) / (v + u + B ^ 2) ≤ E w) := by
  intro E
  have hE : ∀ w, E w = (1 - w) ^ 2 * v + w ^ 2 * (u + b ^ 2) :=
    fun w => weighted_error hF hO hcov hv hu hb w
  have hu0 : 0 ≤ u := hu ▸ variance_nonneg _ _
  have hb2 : b ^ 2 ≤ B ^ 2 := by
    have h0 : 0 ≤ B := (abs_nonneg b).trans hbB
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg b) hbB 2
  have hD : v + u + B ^ 2 = v + (u + B ^ 2) := by ring
  have hle : ∀ w, E w ≤ (1 - w) ^ 2 * v + w ^ 2 * (u + B ^ 2) := by
    intro w
    rw [hE]
    have := mul_le_mul_of_nonneg_left hb2 (sq_nonneg w)
    nlinarith
  refine ⟨hle, ?_, fun hv0 => ?_, fun hbB' w => ?_⟩
  · refine (hle _).trans (le_of_eq ?_)
    rw [parabola hD hpos, sub_self]
    simp
  · rw [div_lt_iff₀ hpos]
    nlinarith
  · have hbsq : b ^ 2 = B ^ 2 := by rw [← sq_abs b, hbB']
    rw [hE, hbsq, parabola hD hpos]
    have := mul_nonneg hpos.le (sq_nonneg (w - v / (v + u + B ^ 2)))
    linarith

-- The two averages: square-integrable, uncorrelated, with their means and variances.
private theorem sample_facts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ℝ}
    {Y : Fin m → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P)
    (hind : Pairwise fun i j => IndepFun (Sum.elim X Y i) (Sum.elim X Y j) P) {μ b σ2 : ℝ}
    (hmX : ∀ i, P[X i] = μ) (hmY : ∀ j, P[Y j] = μ + b) (hvX : ∀ i, variance (X i) P = σ2)
    (hvY : ∀ j, variance (Y j) P = σ2) :
    MemLp (fun ω => (∑ i, X i ω) / n) 2 P ∧ MemLp (fun ω => (∑ j, Y j ω) / m) 2 P ∧
    cov[fun ω => (∑ i, X i ω) / n, fun ω => (∑ j, Y j ω) / m; P] = 0 ∧
    variance (fun ω => (∑ i, X i ω) / n) P = σ2 / n ∧
    variance (fun ω => (∑ j, Y j ω) / m) P = σ2 / m ∧
    P[fun ω => (∑ i, X i ω) / n] = μ ∧ P[fun ω => (∑ j, Y j ω) / m] = μ + b := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hSX : MemLp (fun ω => ∑ i, X i ω) 2 P := memLp_finsetSum _ fun i _ => hX i
  have hSY : MemLp (fun ω => ∑ j, Y j ω) 2 P := memLp_finsetSum _ fun j _ => hY j
  have hFX : MemLp (fun ω => (∑ i, X i ω) / n) 2 P := by
    simpa [div_eq_inv_mul] using hSX.const_mul ((n : ℝ)⁻¹)
  have hFY : MemLp (fun ω => (∑ j, Y j ω) / m) 2 P := by
    simpa [div_eq_inv_mul] using hSY.const_mul ((m : ℝ)⁻¹)
  refine ⟨hFX, hFY, ?_, ?_, ?_, ?_, ?_⟩
  · rw [covariance_fun_div_left, covariance_fun_div_right, covariance_fun_sum_fun_sum hX hY]
    have h0 : ∀ i j, cov[X i, Y j; P] = 0 := fun i j =>
      (hind (show (Sum.inl i : Fin n ⊕ Fin m) ≠ Sum.inr j from Sum.inl_ne_inr)).covariance_eq_zero
        (hX i) (hY j)
    simp [h0]
  · have h := variance_sample_mean_of_pairwise (X := X) hX
      (fun i _ j _ hij => hind (show (Sum.inl i : Fin n ⊕ Fin m) ≠ Sum.inl j from
        fun h => hij (Sum.inl_injective h))) hvX
    rwa [Fintype.card_fin] at h
  · have h := variance_sample_mean_of_pairwise (X := Y) hY
      (fun i _ j _ hij => hind (show (Sum.inr i : Fin n ⊕ Fin m) ≠ Sum.inr j from
        fun h => hij (Sum.inr_injective h))) hvY
    rwa [Fintype.card_fin] at h
  · rw [integral_div, integral_finsetSum _ fun i _ => (hX i).integrable one_le_two]
    simp only [hmX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [integral_div, integral_finsetSum _ fun j _ => (hY j).integrable one_le_two]
    simp only [hmY, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- **For $n, m \ge 1$ pairwise independent square-integrable results, $n$ new ones with mean $\mu$
and $m$ old ones with mean $\mu + b$, all with variance $\sigma^2$, the average of all $n + m$
results has mean squared error $\sigma^2/(n + m) + (mb/(n + m))^2$ about $\mu$, which is at most the
error $\sigma^2/n$ of the average of the new results if and only if $b^2 \le \sigma^2(1/n + 1/m)$,
the variance of the difference of the two averages.** Let $X_1, \dots, X_n, Y_1, \dots, Y_m$ be
square-integrable real random variables on a probability space, pairwise independent, with
$\mathbb{E}X_i = \mu$, $\mathbb{E}Y_j = \mu + b$ and variance $\sigma^2$ each, and let $\bar X =
(X_1 + \dots + X_n)/n$ and $\bar Y = (Y_1 + \dots + Y_m)/m$. Let $A = (n\bar X + m\bar Y)/(n + m)$
be the average of all $n + m$ results.

1. $\mathbb{E}[(\bar X - \mu)^2] = \sigma^2/n$.
2. $\mathbb{E}[(A - \mu)^2] = \sigma^2/(n + m) + (mb/(n + m))^2$.
3. $\operatorname{Var}(\bar Y - \bar X) = \sigma^2(1/n + 1/m)$.
4. $\mathbb{E}[(A - \mu)^2] \le \mathbb{E}[(\bar X - \mu)^2]$ if and only if
   $b^2 \le \sigma^2(1/n + 1/m)$.

Source: item 1 uses the unbiased case of the mean squared error identity, and item 2 uses its
variance plus squared bias form: G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed.,
Duxbury, 2002, the display following Definition 7.3.2 and equation (7.3.1), p. 330 (not read;
unverified). Derived here: the specialization to the two samples, the difference variance and the
pooling criterion. -/
theorem pooling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P)
    (hind : Pairwise fun i j => IndepFun (Sum.elim X Y i) (Sum.elim X Y j) P)
    {μ b σ2 : ℝ} (hmX : ∀ i, P[X i] = μ) (hmY : ∀ j, P[Y j] = μ + b)
    (hvX : ∀ i, variance (X i) P = σ2) (hvY : ∀ j, variance (Y j) P = σ2) :
    ∫ ω, ((∑ i, X i ω) / n - μ) ^ 2 ∂P = σ2 / n ∧
    ∫ ω, ((∑ i, X i ω + ∑ j, Y j ω) / (n + m) - μ) ^ 2 ∂P =
      σ2 / (n + m) + (m * b / (n + m)) ^ 2 ∧
    variance (fun ω => (∑ j, Y j ω) / m - (∑ i, X i ω) / n) P = σ2 * (1 / n + 1 / m) ∧
    (∫ ω, ((∑ i, X i ω + ∑ j, Y j ω) / (n + m) - μ) ^ 2 ∂P ≤
        ∫ ω, ((∑ i, X i ω) / n - μ) ^ 2 ∂P ↔ b ^ 2 ≤ σ2 * (1 / n + 1 / m)) := by
  obtain ⟨hF, hO, hcov, hv, hu, hmF, hmO⟩ := sample_facts hn hm hX hY hind hmX hmY hvX hvY
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb' : P[fun ω => (∑ j, Y j ω) / m] - P[fun ω => (∑ i, X i ω) / n] = b := by
    rw [hmF, hmO]
    ring
  have hW := weighted_error hF hO hcov hv hu hb'
  rw [hmF] at hW
  have halone : ∫ ω, ((∑ i, X i ω) / n - μ) ^ 2 ∂P = σ2 / n := by
    have h := hW 0
    simp only [sub_zero, one_mul, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow] at h
    rw [h]
  have hpool : ∫ ω, ((∑ i, X i ω + ∑ j, Y j ω) / (n + m) - μ) ^ 2 ∂P =
      σ2 / (n + m) + (m * b / (n + m)) ^ 2 := by
    have h := hW (m / (n + m))
    have hpt : ∀ ω, (∑ i, X i ω + ∑ j, Y j ω) / (n + m) =
        (1 - m / (n + m)) * ((∑ i, X i ω) / n) + m / (n + m) * ((∑ j, Y j ω) / m) := by
      intro ω
      field_simp
      ring
    simp only [hpt]
    rw [h]
    field_simp
    ring
  have hdiff : variance (fun ω => (∑ j, Y j ω) / m - (∑ i, X i ω) / n) P =
      σ2 * (1 / n + 1 / m) := by
    rw [variance_fun_sub hO hF, covariance_comm, hcov, hv, hu]
    ring
  refine ⟨halone, hpool, hdiff, ?_⟩
  rw [hpool, halone]
  have hid : σ2 / (n + m) + (m * b / (n + m)) ^ 2 - σ2 / n =
      (m / (n + m)) ^ 2 * (b ^ 2 - σ2 * (1 / n + 1 / m)) := by
    field_simp
    ring
  have hpos : 0 < (m / (n + m) : ℝ) ^ 2 := by positivity
  constructor
  · intro h
    have : (m / (n + m) : ℝ) ^ 2 * (b ^ 2 - σ2 * (1 / n + 1 / m)) ≤ 0 := by linarith
    by_contra hcon
    have := mul_pos hpos (show 0 < b ^ 2 - σ2 * (1 / n + 1 / m) by linarith)
    linarith
  · intro h
    have : (m / (n + m) : ℝ) ^ 2 * (b ^ 2 - σ2 * (1 / n + 1 / m)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
    linarith

/-- **For $n, m \ge 1$ pairwise independent square-integrable results, $n$ new ones with mean $\mu$
and $m$ old ones with mean $\mu + b$, all with variance $\sigma^2 > 0$, the best weighted average of
the two averages has the mean squared error $\sigma^2/(n + k)$, with $k = \sigma^2/(\sigma^2/m +
b^2) \le m$, equal to $m$ if and only if $b = 0$ and below $\sigma^2/b^2$ for $b \ne 0$.** Let $X_1,
\dots, X_n, Y_1, \dots, Y_m$ be square-integrable real random variables on a probability space,
pairwise independent, with $\mathbb{E}X_i = \mu$, $\mathbb{E}Y_j = \mu + b$ and variance $\sigma^2$
each, and let $\bar X = (X_1 + \dots + X_n)/n$ and $\bar Y = (Y_1 + \dots + Y_m)/m$. For a real
weight $w$ let $E(w) = \mathbb{E}\big[((1 - w)\bar X + w\bar Y - \mu)^2\big]$. The number $k$ is
real; $\sigma^2/(n + k)$ is the value of the formula $\sigma^2/N$ for the error of $N$ new results
alone at $N = n + k$.

1. $E(0) = \sigma^2/n$.
2. $E(w) \ge \sigma^2/(n + k)$ for every real $w$.
3. Some real $w$ has $E(w) = \sigma^2/(n + k)$.
4. $k \le m$.
5. $k = m$ if and only if $b = 0$.
6. If $b \ne 0$, then $k < \sigma^2/b^2$.

Source: item 1 uses the unbiased case of the mean squared error identity: G. Casella and R. L.
Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, the display following Definition 7.3.2, p.
330 (not read; unverified). For $b = 0$, items 2 and 3 are the two-estimate case of generalized
least squares for uncorrelated estimates: A. C. Aitken, *On least squares and linear combination of
observations*, Proceedings of the Royal Society of Edinburgh 55 (1936), 42–48 (not read;
unverified). Derived here: the biased case and the comparisons for $k$. -/
theorem worth_of_old_results {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ℝ}
    {Y : Fin m → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P)
    (hind : Pairwise fun i j => IndepFun (Sum.elim X Y i) (Sum.elim X Y j) P) {μ b σ2 : ℝ}
    (hmX : ∀ i, P[X i] = μ)
    (hmY : ∀ j, P[Y j] = μ + b) (hvX : ∀ i, variance (X i) P = σ2)
    (hvY : ∀ j, variance (Y j) P = σ2)
    (hσ : 0 < σ2) :
    let E := fun w : ℝ =>
      ∫ ω, ((1 - w) * ((∑ i, X i ω) / n) + w * ((∑ j, Y j ω) / m) - μ) ^ 2 ∂P
    let k := σ2 / (σ2 / m + b ^ 2)
    E 0 = σ2 / n ∧ (∀ w, σ2 / (n + k) ≤ E w) ∧ (∃ w, E w = σ2 / (n + k)) ∧
    k ≤ m ∧ (k = m ↔ b = 0) ∧ (b ≠ 0 → k < σ2 / b ^ 2) := by
  intro E k
  obtain ⟨hF, hO, hcov, hv, hu, hmF, hmO⟩ := sample_facts hn hm hX hY hind hmX hmY hvX hvY
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb' : P[fun ω => (∑ j, Y j ω) / m] - P[fun ω => (∑ i, X i ω) / n] = b := by
    rw [hmF, hmO]
    ring
  have hc : 0 < σ2 / m + b ^ 2 := by positivity
  have hpos : 0 < σ2 / n + σ2 / m + b ^ 2 := by positivity
  have hB := best_weight hF hO hcov hv hu hb' hpos
  rw [hmF] at hB
  obtain ⟨h0, hmin, heq, -, -, -⟩ := hB
  have hval : σ2 / n * (σ2 / m + b ^ 2) / (σ2 / n + σ2 / m + b ^ 2) = σ2 / (n + k) := by
    simp only [k]
    field_simp
    ring
  have hk0 : 0 < k := by positivity
  refine ⟨h0, fun w => ?_, ⟨σ2 / n / (σ2 / n + σ2 / m + b ^ 2), ?_⟩, ?_, ?_, fun hb0 => ?_⟩
  · rw [← hval]
    exact hmin w
  · rw [← hval]
    exact (heq _).2 rfl
  · simp only [k]
    rw [div_le_iff₀ hc]
    have : 0 ≤ (m : ℝ) * b ^ 2 := by positivity
    field_simp
    linarith
  · simp only [k]
    rw [div_eq_iff hc.ne']
    constructor
    · intro h
      have h1 : (m : ℝ) * b ^ 2 = 0 := by
        field_simp at h
        linarith
      have := (mul_eq_zero.1 h1).resolve_left hm0.ne'
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    · rintro rfl
      field_simp
      ring
  · have hb2 : 0 < b ^ 2 := by positivity
    simp only [k]
    exact div_lt_div_of_pos_left hσ hb2 (by linarith [div_pos hσ hm0])

end MathlibExt.Probability.Statistics.OldAndNewSamples
