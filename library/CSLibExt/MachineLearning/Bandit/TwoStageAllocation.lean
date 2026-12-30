/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.Floor

/-!
# A two-stage allocation for estimating two means, with regret of order $n^{-2}$

A budget of $n$ samples is divided between two arms with unknown laws on $[0, 1]$, in order to
estimate both means. Arm $k$ has mean $\mu_k$ and variance $\sigma_k^2$; it gets $T_k$ samples,
with $T_0 + T_1 = n$, and its estimate $\hat\mu_k$ is the mean of its samples. The loss of an
allocation rule is $\max_k E[(\hat\mu_k - \mu_k)^2]$. If the variances were known, the allocation
$T_k = n\sigma_k^2/(\sigma_0^2 + \sigma_1^2)$ would give both arms the error
$(\sigma_0^2 + \sigma_1^2)/n$; the regret of a rule is its loss minus this quantity.

The two-stage rule with parameter $\theta$ takes $m = \lfloor\theta n\rfloor$ samples of each arm,
computes their unbiased empirical variances $v_0$ and $v_1$, gives the first arm the integer nearest
to $n v_0/(v_0 + v_1)$, or to $n/2$ when $v_0 + v_1 = 0$, moved into $[m, n - m]$, and gives the
second arm the rest (`samples`, `estimate`).

* `two_stage_allocation`: if both variances are at least $s > 0$ and both proportions
  $\sigma_k^2/(\sigma_0^2 + \sigma_1^2)$ are at least $\theta + \kappa$ with $\kappa > 0$, then for
  $\theta n \ge 2$ the error of each arm is within $C/n^2$ of $(\sigma_0^2 + \sigma_1^2)/n$, where
  $C$ depends only on $\theta$, $\kappa$ and $s$. In particular the regret is at most $C/n^2$.

So, for two arms whose variances are bounded away from $0$, a regret of order $n^{-3/2}$ is not
the best possible rate. Nothing is said about the worst case over all laws on $[0, 1]$, where an
arm may have variance $0$: the constant grows when a variance tends to $0$, and the rule needs
$\theta$ below both proportions.

## Implementation notes

The samples $x_k(i)$ are real random variables on any probability space, independent over all pairs
$(k, i)$, with values in $[0, 1]$; the samples of an arm share its mean and its variance but need
not have the same law. Given the first stage, the number $T$ of samples of arm $k$ is fixed and the
later samples are independent of it, so the error of the arm is
$\sigma_k^2 E[1/T] + E[(S^2 - m\sigma_k^2)/T^2]$, where $S$ is the sum of the first $m$ centred
samples. Expanding $1/T$ and $1/T^2$ around $T^* = n\sigma_k^2/(\sigma_0^2 + \sigma_1^2)$ leaves
four moments of $D = T - T^*$ to bound. The deviation $D$ is a centred linear function of the errors
$v_j - \sigma_j^2$ of the variance estimates, times $n$, plus a term of order $1 + n w^2$, where $w$
is the total error of the variance estimates and the term of order $1$ comes from the rounding. The
rate $n^{-2}$ comes from the covariance of $S^2 - m\sigma_k^2$ with $v_k$: it is bounded
independently of $m$, while the covariance with the variance estimate of the other arm is $0$.

## References

* [A. Carpentier, A. Lazaric, M. Ghavamzadeh, R. Munos, P. Auer and A. Antos,
  *Upper-Confidence-Bound Algorithms for Active Learning in Multi-Armed Bandits*, arXiv:1507.04523,
  version of 16 July 2015 (read: Sections 1 to 3)][carpentier2015upper].
* A. Antos, V. Grover and Cs. Szepesvári, *Active learning in heteroscedastic noise*, Theoretical
  Computer Science 411, 2010 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit.TwoStageAllocation

universe u

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### The two-stage rule -/

-- The unbiased empirical variance of the first `m` terms of a real sequence, the sum of the squared
-- deviations from their mean divided by `m - 1`; it is `0` for `m ≤ 1`.
@[nolint docBlame]
noncomputable def empVar (m : ℕ) (y : ℕ → ℝ) : ℝ :=
  MathlibExt.Probability.FiniteProbability.sampleVarUnbiased fun i : Fin m => y i

-- The share `a / (a + b)` of the first arm for the variance estimates `a` and `b`, and `1 / 2` when
-- `a + b = 0`.
@[nolint docBlame]
noncomputable def ratio (a b : ℝ) : ℝ := if a + b = 0 then 1 / 2 else a / (a + b)

-- The samples of the first arm for a budget of `n` samples, at least `m` for each arm, and the
-- variance estimates `a, b ≥ 0`: for `2 m ≤ n`, the integer nearest to `n a / (a + b)`, halves
-- being rounded up, moved into `[m, n - m]`. For `2 m > n` the formula gives `m`.
@[nolint docBlame]
noncomputable def alloc (n m : ℕ) (a b : ℝ) : ℕ :=
  max m (min (n - m) ⌊(n : ℝ) * ratio a b + 1 / 2⌋₊)

-- The samples of arm `k` in all: with `m = ⌊θ n⌋`, `alloc n m v₀ v₁` for the first arm and the rest
-- for the second, where `v₀` and `v₁` are the empirical variances of the first `m` samples of the
-- two arms.
@[nolint docBlame]
noncomputable def samples (θ : ℝ) (n : ℕ) (y : Fin 2 → ℕ → ℝ) (k : Fin 2) : ℕ :=
  if k = 0 then alloc n ⌊θ * n⌋₊ (empVar ⌊θ * n⌋₊ (y 0)) (empVar ⌊θ * n⌋₊ (y 1))
  else n - alloc n ⌊θ * n⌋₊ (empVar ⌊θ * n⌋₊ (y 0)) (empVar ⌊θ * n⌋₊ (y 1))

/-- **The estimates of the two-stage allocation.** Let $\theta$ be a real number, $n$ a budget of
samples and $y_k(0), y_k(1), \dots$ the samples of the arms $k = 0, 1$. With
$m = \lfloor \theta n \rfloor$, take $m$ samples of each arm and let $v_k$ be the unbiased empirical
variance of those of arm $k$. The first arm gets $T_0$ samples in all, the integer nearest to
$n v_0 / (v_0 + v_1)$, or to $n/2$ when $v_0 + v_1 = 0$, halves being rounded up, moved into
$[m, n - m]$; the second arm gets $T_1 = n - T_0$. The estimate of arm $k$ is the mean of
$y_k(0), \dots, y_k(T_k - 1)$. This describes the rule for $2m \le n$; the formula
$T_0 = \max(m, \min(n - m, \lfloor n r + 1/2 \rfloor))$, where $r$ is the share of the first arm and
differences are cut at $0$, defines the numbers of samples for all $\theta$ and $n$, and the
estimate is $0$ when $T_k = 0$.

Source: introduced here. Background: [A. Carpentier, A. Lazaric, M. Ghavamzadeh, R. Munos, P. Auer
and A. Antos, *Upper-Confidence-Bound Algorithms for Active Learning in Multi-Armed Bandits*,
arXiv:1507.04523, version of 16 July 2015 (read: Sections 1 to 3)][carpentier2015upper], who define
the problem of dividing a budget of samples between arms in order to estimate all their means. -/
noncomputable def estimate (θ : ℝ) (n : ℕ) (y : Fin 2 → ℕ → ℝ) (k : Fin 2) : ℝ :=
  (∑ i ∈ range (samples θ n y k), y k i) / samples θ n y k

/-! ### Elementary facts -/

-- The empirical variance as a sum over the first `m` indices.
private lemma empVar_eq_sum_range (m : ℕ) (y : ℕ → ℝ) :
    empVar m y = (∑ i ∈ range m, (y i - (∑ j ∈ range m, y j) / m) ^ 2) / (m - 1) := by
  rw [empVar, MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range
      (fun i => (y i - (∑ j ∈ range m, y j) / (m : ℝ)) ^ 2)]

-- The empirical variance around any centre `c`:
-- `(m - 1) v = ∑ (y i - c)² - (∑ (y i - c))² / m`.
private lemma empVar_eq {m : ℕ} (hm : 2 ≤ m) (y : ℕ → ℝ) (c : ℝ) :
    ((m : ℝ) - 1) * empVar m y =
      ∑ i ∈ range m, (y i - c) ^ 2 - (∑ i ∈ range m, (y i - c)) ^ 2 / m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set A := ∑ i ∈ range m, (y i - c) with hA
  have hmean : (∑ j ∈ range m, y j) / m = c + A / m := by
    rw [hA, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [empVar_eq_sum_range, mul_div_cancel₀ _ hm1, hmean]
  have e : ∀ i, (y i - (c + A / m)) ^ 2 = (y i - c) ^ 2 - 2 * (A / m) * (y i - c) + (A / m) ^ 2 :=
    fun i => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, ← hA]
  field_simp
  ring

-- The empirical variance is nonnegative.
private lemma empVar_nonneg {m : ℕ} (hm : 2 ≤ m) (y : ℕ → ℝ) : 0 ≤ empVar m y := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [empVar_eq_sum_range]
  exact div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (by linarith)

-- The ratio lies in `[0, 1]` for nonnegative estimates.
private lemma ratio_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ ratio a b ∧ ratio a b ≤ 1 := by
  unfold ratio
  split_ifs with h
  · norm_num
  · have hab : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm h)
    exact ⟨div_nonneg ha hab.le, (div_le_one hab).2 (by linarith)⟩

-- The allocation lies in `[m, n - m]`, and it is within `1/2` of `n r` when `n r` is.
private lemma alloc_facts {n m : ℕ} (hmn : m ≤ n - m) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    m ≤ alloc n m a b ∧ alloc n m a b ≤ n - m ∧
      ((m : ℝ) ≤ n * ratio a b → n * ratio a b ≤ ((n - m : ℕ) : ℝ) →
        |(alloc n m a b : ℝ) - n * ratio a b| ≤ 1 / 2) := by
  refine ⟨le_max_left _ _, max_le hmn (min_le_left _ _), fun h1 h2 => ?_⟩
  have hr0 : 0 ≤ (n : ℝ) * ratio a b := mul_nonneg (Nat.cast_nonneg n) (ratio_mem ha hb).1
  set z := (n : ℝ) * ratio a b with hz
  have hf1 : (⌊z + 1 / 2⌋₊ : ℝ) ≤ z + 1 / 2 := Nat.floor_le (by linarith)
  have hf2 : z + 1 / 2 < ⌊z + 1 / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  have hlo : m ≤ ⌊z + 1 / 2⌋₊ := Nat.le_floor (by linarith)
  have hhi : ⌊z + 1 / 2⌋₊ ≤ n - m := by
    have : (⌊z + 1 / 2⌋₊ : ℝ) < ((n - m : ℕ) : ℝ) + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have he : alloc n m a b = ⌊z + 1 / 2⌋₊ := by
    unfold alloc
    rw [← hz, min_eq_right hhi, max_eq_right hlo]
  rw [he, abs_le]
  constructor <;> linarith

-- A product of two numbers in `[0, 1]` is at most `1`.
private lemma mul_le_one_of {a b : ℝ} (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

-- `(a + b)⁴ ≤ 8 (a⁴ + b⁴)`.
private lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2),
    sq_nonneg (a * b), sq_nonneg (a ^ 2 + b ^ 2)]

-- The deviation `D = T - n λ` of the allocation of the first arm, against its linear part
-- `n U / Σ²`, with `U = σ₂² (v₁ - σ₁²) - σ₁² (v₂ - σ₂²)` and `w = |v₁ - σ₁²| + |v₂ - σ₂²|`:
-- `|D - n U / Σ²| ≤ 1/2 + K₃ n w²` and `|D| ≤ 1/2 + K₄ n w`.
private lemma D_bounds {n m : ℕ} {θ κ β v₁ v₂ a₁ a₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hv₁' : v₁ ≤ 2) (hv₂' : v₂ ≤ 2) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁' : a₁ ≤ 1)
    (ha₂' : a₂ ≤ 1) (hSS : 0 < a₁ + a₂) (hβ : 1 ≤ β * (a₁ + a₂)) (hκ : 0 < κ)
    (hl₁ : θ + κ ≤ a₁ / (a₁ + a₂)) (hl₂ : θ + κ ≤ a₂ / (a₁ + a₂)) (hm : (m : ℝ) ≤ θ * n)
    (hmn : m ≤ n - m) :
    |((alloc n m v₁ v₂ : ℕ) : ℝ) - n * (a₁ / (a₁ + a₂)) -
        n * (a₂ * (v₁ - a₁) - a₁ * (v₂ - a₂)) / (a₁ + a₂) ^ 2| ≤
      1 / 2 + ((2 * β ^ 3 + 4 * β ^ 2) + (1 + 6 * β ^ 2) * (2 * β ^ 2 + 2 * β) ^ 2 / κ ^ 2) *
        n * (|v₁ - a₁| + |v₂ - a₂|) ^ 2 ∧
    |((alloc n m v₁ v₂ : ℕ) : ℝ) - n * (a₁ / (a₁ + a₂))| ≤
      1 / 2 + (β ^ 2 + 6 * ((2 * β ^ 3 + 4 * β ^ 2) +
        (1 + 6 * β ^ 2) * (2 * β ^ 2 + 2 * β) ^ 2 / κ ^ 2)) *
        n * (|v₁ - a₁| + |v₂ - a₂|) := by
  set SS := a₁ + a₂ with hSSdef
  set lam1 := a₁ / SS with hlamdef
  set U := a₂ * (v₁ - a₁) - a₁ * (v₂ - a₂) with hU
  set w := |v₁ - a₁| + |v₂ - a₂| with hw
  set r := ratio v₁ v₂ with hr
  set C₂ := 2 * β ^ 2 + 2 * β with hC₂
  set C₁ := 2 * β ^ 3 + 4 * β ^ 2 with hC₁
  set K₃ := C₁ + (1 + 6 * β ^ 2) * C₂ ^ 2 / κ ^ 2 with hK₃
  have hβ0 : 0 < β := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hSS.le
    linarith
  have hiSS : 1 / SS ≤ β := by rw [div_le_iff₀ hSS]; linarith
  have hw0 : 0 ≤ w := by positivity
  have hw6 : w ≤ 6 := by
    have h1 : |v₁ - a₁| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |v₂ - a₂| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hUw : |U| ≤ w := by
    rw [hU]
    calc |a₂ * (v₁ - a₁) - a₁ * (v₂ - a₂)| ≤ |a₂ * (v₁ - a₁)| + |a₁ * (v₂ - a₂)| :=
          abs_sub _ _
      _ = a₂ * |v₁ - a₁| + a₁ * |v₂ - a₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂]
      _ ≤ w := by nlinarith [abs_nonneg (v₁ - a₁), abs_nonneg (v₂ - a₂)]
  have hVw : |v₁ + v₂ - SS| ≤ w := by
    rw [show v₁ + v₂ - SS = (v₁ - a₁) + (v₂ - a₂) by ring]
    exact abs_add_le _ _
  obtain ⟨hr0, hr1⟩ := ratio_mem hv₁ hv₂
  have hlam0 : 0 ≤ lam1 := div_nonneg ha₁ hSS.le
  have hlam1 : lam1 ≤ 1 := (div_le_one hSS).2 (by linarith)
  have hSS2 : 0 < SS ^ 2 := pow_pos hSS 2
  have hb2 : 1 ≤ β ^ 2 * SS ^ 2 := by
    have := one_le_pow₀ (n := 2) hβ
    rwa [mul_pow] at this
  have hUSS : |U / SS ^ 2| ≤ β ^ 2 * w := by
    rw [abs_div, abs_of_pos hSS2, div_le_iff₀ hSS2]
    calc |U| ≤ w * 1 := by rw [mul_one]; exact hUw
      _ ≤ w * (β ^ 2 * SS ^ 2) := mul_le_mul_of_nonneg_left hb2 hw0
      _ = β ^ 2 * w * SS ^ 2 := by ring
  have hβw : 0 ≤ β * w := mul_nonneg hβ0.le hw0
  -- (a) the share against the proportion.
  have ha : |r - lam1| ≤ C₂ * w ∧ |r - lam1 - U / SS ^ 2| ≤ C₁ * w ^ 2 := by
    by_cases hV : SS / 2 ≤ v₁ + v₂
    · have hV0 : 0 < v₁ + v₂ := by linarith
      have hrV : r = v₁ / (v₁ + v₂) := by
        rw [hr, ratio]
        simp only [hV0.ne', ↓reduceIte]
      have hid : r - lam1 = U / ((v₁ + v₂) * SS) := by
        rw [hrV, hlamdef, div_sub_div _ _ hV0.ne' hSS.ne']
        congr 1
        rw [hU, hSSdef]
        ring
      have hiV : 1 / (v₁ + v₂) ≤ 2 * β := by
        calc 1 / (v₁ + v₂) ≤ 1 / (SS / 2) := one_div_le_one_div_of_le (by positivity) hV
          _ = 2 * (1 / SS) := by field_simp
          _ ≤ 2 * β := by linarith
      have hiV0 : 0 ≤ 1 / (v₁ + v₂) := by positivity
      have hiS0 : 0 ≤ 1 / SS := by positivity
      constructor
      · rw [hid, abs_div, abs_of_pos (mul_pos hV0 hSS)]
        calc |U| / ((v₁ + v₂) * SS) = |U| * (1 / (v₁ + v₂)) * (1 / SS) := by
              field_simp
          _ ≤ w * (2 * β) * β :=
              mul_le_mul (mul_le_mul hUw hiV hiV0 hw0) hiSS hiS0 (by positivity)
          _ ≤ C₂ * w := by
              rw [hC₂]
              have e : w * (2 * β) * β = 2 * β ^ 2 * w := by ring
              rw [e, add_mul]
              have : 0 ≤ 2 * β * w := by positivity
              linarith
      · have hid2 : r - lam1 - U / SS ^ 2 = U * (SS - (v₁ + v₂)) / ((v₁ + v₂) * SS ^ 2) := by
          rw [hid]
          field_simp
        rw [hid2, abs_div, abs_mul, abs_of_pos (mul_pos hV0 hSS2), abs_sub_comm SS (v₁ + v₂)]
        calc |U| * |v₁ + v₂ - SS| / ((v₁ + v₂) * SS ^ 2) =
              |U| * |v₁ + v₂ - SS| * (1 / (v₁ + v₂)) * (1 / SS) ^ 2 := by
              field_simp
          _ ≤ w * w * (2 * β) * β ^ 2 :=
              mul_le_mul (mul_le_mul (mul_le_mul hUw hVw (abs_nonneg _) hw0) hiV hiV0
                (by positivity)) (pow_le_pow_left₀ hiS0 hiSS 2) (by positivity)
                (by positivity)
          _ ≤ C₁ * w ^ 2 := by
              rw [hC₁]
              have : 0 ≤ β ^ 2 * w ^ 2 := by positivity
              have e : w * w * (2 * β) * β ^ 2 = 2 * β ^ 3 * w ^ 2 := by ring
              rw [e, add_mul]
              linarith
    · have hwSS : SS / 2 < w := by
        have := (abs_le.1 hVw).1
        linarith
      have h1 : 1 ≤ 2 * β * w := by
        have h2 : 1 < 2 * w * (1 / SS) := by
          rw [mul_one_div, lt_div_iff₀ hSS]
          linarith
        have h3 : 2 * w * (1 / SS) ≤ 2 * w * β := mul_le_mul_of_nonneg_left hiSS (by linarith)
        linarith
      have hrl : |r - lam1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      constructor
      · calc |r - lam1| ≤ 2 * β * w := hrl.trans h1
          _ ≤ C₂ * w := by
              rw [hC₂, add_mul]
              have : 0 ≤ 2 * β ^ 2 * w := by positivity
              linarith
      · have h4 : 1 ≤ (2 * β * w) ^ 2 := one_le_pow₀ h1
        have h5 : β ^ 2 * w ≤ β ^ 2 * w * (2 * β * w) :=
          le_mul_of_one_le_right (by positivity) h1
        calc |r - lam1 - U / SS ^ 2| ≤ |r - lam1| + |U / SS ^ 2| := abs_sub _ _
          _ ≤ 1 + β ^ 2 * w := add_le_add hrl hUSS
          _ ≤ (2 * β * w) ^ 2 + β ^ 2 * w * (2 * β * w) := add_le_add h4 h5
          _ = C₁ * w ^ 2 := by rw [hC₁]; ring
  obtain ⟨hC₂w, hC₁w⟩ := ha
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hK₃0 : 0 ≤ K₃ := by positivity
  have hT := alloc_facts hmn v₁ v₂ hv₁ hv₂
  have hmn' : ((n - m : ℕ) : ℝ) = n - m := by
    rw [Nat.cast_sub (by omega)]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTn : ((alloc n m v₁ v₂ : ℕ) : ℝ) ≤ n := by
    have := hT.2.1
    have h2 : ((alloc n m v₁ v₂ : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast this
    rw [hmn'] at h2
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hl₂' : a₂ / SS = 1 - lam1 := by
    rw [hlamdef, eq_sub_iff_add_eq, ← add_div, add_comm]
    exact div_self hSS.ne'
  have hl₂'' : θ + κ ≤ 1 - lam1 := hl₂' ▸ hl₂
  have hT0 : (0 : ℝ) ≤ ((alloc n m v₁ v₂ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmain : |((alloc n m v₁ v₂ : ℕ) : ℝ) - n * lam1 - n * U / SS ^ 2| ≤
      1 / 2 + K₃ * n * w ^ 2 := by
    by_cases hG : |r - lam1| < κ
    · obtain ⟨hG1, hG2⟩ := abs_lt.1 hG
      have hlo : (m : ℝ) ≤ n * r := by
        have h1 : θ ≤ r := by linarith
        have h2 : n * θ ≤ n * r := mul_le_mul_of_nonneg_left h1 hn0
        linarith
      have hhi : n * r ≤ ((n - m : ℕ) : ℝ) := by
        rw [hmn']
        have h1 : r ≤ 1 - θ := by linarith
        have h2 : n * r ≤ n * (1 - θ) := mul_le_mul_of_nonneg_left h1 hn0
        linarith
      have h3 := hT.2.2 hlo hhi
      have e : ((alloc n m v₁ v₂ : ℕ) : ℝ) - n * lam1 - n * U / SS ^ 2 =
          (((alloc n m v₁ v₂ : ℕ) : ℝ) - n * r) + n * (r - lam1 - U / SS ^ 2) := by ring
      have h4 : |n * (r - lam1 - U / SS ^ 2)| ≤ n * (C₁ * w ^ 2) := by
        rw [abs_mul, abs_of_nonneg hn0]
        exact mul_le_mul_of_nonneg_left hC₁w hn0
      have h5 : C₁ ≤ K₃ := by rw [hK₃]; exact le_add_of_nonneg_right (by positivity)
      have h6 : n * (C₁ * w ^ 2) ≤ K₃ * n * w ^ 2 := by
        have := mul_le_mul_of_nonneg_right h5 (mul_nonneg hn0 (sq_nonneg w))
        linarith
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)
    · have hκw : κ ≤ C₂ * w := (not_lt.1 hG).trans hC₂w
      have hκ2 : 1 ≤ C₂ ^ 2 * w ^ 2 / κ ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ hκ.le hκw 2
      have hnl : n * lam1 ≤ n := mul_le_of_le_one_right hn0 hlam1
      have hnl0 : 0 ≤ n * lam1 := mul_nonneg hn0 hlam0
      have hD : |((alloc n m v₁ v₂ : ℕ) : ℝ) - n * lam1| ≤ n :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have hM : |n * U / SS ^ 2| ≤ 6 * β ^ 2 * n := by
        rw [mul_div_assoc, abs_mul, abs_of_nonneg hn0]
        have h1 : β ^ 2 * w ≤ β ^ 2 * 6 := mul_le_mul_of_nonneg_left hw6 (by positivity)
        have h2 := mul_le_mul_of_nonneg_left (hUSS.trans h1) hn0
        linarith
      have h7 : (1 + 6 * β ^ 2) * C₂ ^ 2 / κ ^ 2 ≤ K₃ := by
        rw [hK₃]; exact le_add_of_nonneg_left hC₁0
      have e : (1 + 6 * β ^ 2) * n * (C₂ ^ 2 * w ^ 2 / κ ^ 2) =
          ((1 + 6 * β ^ 2) * C₂ ^ 2 / κ ^ 2) * (n * w ^ 2) := by ring
      have h8 := mul_le_mul_of_nonneg_right h7 (mul_nonneg hn0 (sq_nonneg w))
      have h9 : (1 + 6 * β ^ 2) * n * 1 ≤ (1 + 6 * β ^ 2) * n * (C₂ ^ 2 * w ^ 2 / κ ^ 2) :=
        mul_le_mul_of_nonneg_left hκ2 (by positivity)
      have h10 := (abs_sub _ _).trans (add_le_add hD hM)
      rw [e] at h9
      linarith
  refine ⟨?_, ?_⟩
  · rw [show n * (a₂ * (v₁ - a₁) - a₁ * (v₂ - a₂)) = n * U from rfl]
    exact hmain
  · have hM : |n * U / SS ^ 2| ≤ β ^ 2 * n * w := by
      rw [mul_div_assoc, abs_mul, abs_of_nonneg hn0]
      have := mul_le_mul_of_nonneg_left hUSS hn0
      linarith
    have hsplit : ((alloc n m v₁ v₂ : ℕ) : ℝ) - n * lam1 =
        n * U / SS ^ 2 + (((alloc n m v₁ v₂ : ℕ) : ℝ) - n * lam1 - n * U / SS ^ 2) := by ring
    have hK : K₃ * n * w ^ 2 ≤ 6 * K₃ * n * w := by
      have h1 := mul_le_mul_of_nonneg_left hw6 (mul_nonneg hK₃0 (mul_nonneg hn0 hw0))
      have e1 : K₃ * n * w ^ 2 = K₃ * (n * w) * w := by ring
      have e2 : 6 * K₃ * n * w = K₃ * (n * w) * 6 := by ring
      rw [e1, e2]
      exact h1
    have e3 : (β ^ 2 + 6 * K₃) * n * w = β ^ 2 * n * w + 6 * K₃ * n * w := by ring
    rw [hsplit, e3]
    have := (abs_add_le _ _).trans (add_le_add hM hmain)
    linarith

/-! ### Independence of functions of disjoint sets of samples -/

-- The σ-algebra generated by the samples with index in `A`.
@[instance_reducible]
private def sig (x : Fin 2 → ℕ → Ω → ℝ) (A : Set (Fin 2 × ℕ)) : MeasurableSpace Ω :=
  ⨆ p ∈ A, MeasurableSpace.comap (x p.1 p.2) inferInstance

-- A sample with index in `A` is measurable for `sig x A`.
omit mΩ in
private lemma measurable_sig (x : Fin 2 → ℕ → Ω → ℝ) {A : Set (Fin 2 × ℕ)} {k : Fin 2} {i : ℕ}
    (h : (k, i) ∈ A) : Measurable[sig x A] (x k i) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun p (_ : p ∈ A) =>
    MeasurableSpace.comap (x p.1 p.2) inferInstance) (k, i) h)

-- `sig x A` is coarser than the σ-algebra of the space.
private lemma sig_le {x : Fin 2 → ℕ → Ω → ℝ} (hx : ∀ k i, Measurable (x k i))
    (A : Set (Fin 2 × ℕ)) : sig x A ≤ mΩ :=
  iSup₂_le fun p _ => (hx p.1 p.2).comap_le

-- `sig` is monotone in the set of indices.
omit mΩ in
private lemma sig_mono (x : Fin 2 → ℕ → Ω → ℝ) {A B : Set (Fin 2 × ℕ)} (h : A ⊆ B) :
    sig x A ≤ sig x B :=
  iSup₂_le fun p hp => le_iSup₂ (f := fun p (_ : p ∈ B) =>
    MeasurableSpace.comap (x p.1 p.2) inferInstance) p (h hp)

-- Functions of disjoint sets of independent samples: the mean of the product is the product of
-- the means.
private lemma integral_mul_of_disjoint {x : Fin 2 → ℕ → Ω → ℝ} (hx : ∀ k i, Measurable (x k i))
    (hind : iIndepFun (fun p : Fin 2 × ℕ => x p.1 p.2) P) {A B : Set (Fin 2 × ℕ)}
    (hAB : Disjoint A B) {Φ Ψ : Ω → ℝ} (hΦ : Measurable[sig x A] Φ)
    (hΨ : Measurable[sig x B] Ψ) : ∫ ω, Φ ω * Ψ ω ∂P = (∫ ω, Φ ω ∂P) * ∫ ω, Ψ ω ∂P := by
  have hI : Indep (sig x A) (sig x B) P :=
    indep_iSup_of_disjoint (m := fun p : Fin 2 × ℕ => MeasurableSpace.comap (x p.1 p.2)
      inferInstance) (fun p => (hx p.1 p.2).comap_le) hind.iIndep hAB
  have hF : IndepFun Φ Ψ P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hΦ.comap_le) hΨ.comap_le
  exact hF.integral_mul_eq_mul_integral
    ((hΦ.mono (sig_le hx A) le_rfl).aestronglyMeasurable)
    ((hΨ.mono (sig_le hx B) le_rfl).aestronglyMeasurable)

-- A bounded measurable function is integrable.
private lemma integrable_of_bound [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (C : ℝ) (h : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact h ω)

/-! ### Moments of sums of independent centred samples -/

section Moments

variable [IsProbabilityMeasure P] {x : Fin 2 → ℕ → Ω → ℝ} (hx : ∀ k i, Measurable (x k i))
  (hind : iIndepFun (fun p : Fin 2 × ℕ => x p.1 p.2) P)
include hx hind

-- For functions `Z i` of the single samples `(k, i)`, centred and bounded by `1`, the sums
-- `S_m = ∑_{i<m} Z i` satisfy `E S_m = 0`, `E S_m² = ∑_{i<m} E (Z i)²` and `E S_m⁴ ≤ 3 m²`.
private lemma moments_sum {k : Fin 2} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable[sig x {(k, i)}] (Z i)) (hZ1 : ∀ i ω, |Z i ω| ≤ 1)
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂P = 0) (m : ℕ) :
    Measurable[sig x {p | p.1 = k ∧ p.2 < m}] (fun ω => ∑ i ∈ range m, Z i ω) ∧
    ∫ ω, ∑ i ∈ range m, Z i ω ∂P = 0 ∧
    ∫ ω, (∑ i ∈ range m, Z i ω) ^ 2 ∂P = ∑ i ∈ range m, ∫ ω, Z i ω ^ 2 ∂P ∧
    ∫ ω, (∑ i ∈ range m, Z i ω) ^ 4 ∂P ≤ 3 * m ^ 2 := by
  have hZm : ∀ i, Measurable (Z i) := fun i => (hZ i).mono (sig_le hx _) le_rfl
  have hZint : ∀ i (q : ℕ), Integrable (fun ω => Z i ω ^ q) P := fun i q =>
    integrable_of_bound ((hZm i).pow_const q) 1 fun ω => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hZ1 i ω)
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hSm, hS0, hS2, hS4⟩ := ih
    set S : Ω → ℝ := fun ω => ∑ i ∈ range m, Z i ω with hSdef
    have hSmeas : Measurable S := hSm.mono (sig_le hx _) le_rfl
    have hSb : ∀ ω, |S ω| ≤ m := fun ω => by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ range m, |Z i ω| ≤ ∑ _i ∈ range m, (1 : ℝ) := sum_le_sum fun i _ => hZ1 i ω
        _ = m := by simp
    have hSint : ∀ q : ℕ, Integrable (fun ω => S ω ^ q) P := fun q =>
      integrable_of_bound (hSmeas.pow_const q) ((m : ℝ) ^ q) fun ω => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hSb ω) q
    have hdisj : Disjoint {p : Fin 2 × ℕ | p.1 = k ∧ p.2 < m} {(k, m)} := by
      rw [Set.disjoint_singleton_right]
      simp
    -- Independence of `S` and `Z m`.
    have hind' : ∀ (a b : ℕ), ∫ ω, S ω ^ a * Z m ω ^ b ∂P =
        (∫ ω, S ω ^ a ∂P) * ∫ ω, Z m ω ^ b ∂P := fun a b =>
      integral_mul_of_disjoint hx hind hdisj (hSm.pow_const a) ((hZ m).pow_const b)
    have hsplit : ∀ ω, ∑ i ∈ range (m + 1), Z i ω = S ω + Z m ω := fun ω => by
      rw [sum_range_succ]
    have hZ2 : ∫ ω, Z m ω ^ 2 ∂P ≤ 1 := by
      have h := integral_mono (hZint m 2) (integrable_const (1 : ℝ)) fun ω => by
        change Z m ω ^ 2 ≤ 1
        nlinarith [abs_le.1 (hZ1 m ω)]
      simpa using h
    have hmeas_new : Measurable[sig x {p | p.1 = k ∧ p.2 < m + 1}]
        (fun ω => ∑ i ∈ range (m + 1), Z i ω) := by
      have h1 : Measurable[sig x {p | p.1 = k ∧ p.2 < m + 1}] S :=
        hSm.mono (sig_mono x fun p hp => ⟨hp.1, Nat.lt_succ_of_lt hp.2⟩) le_rfl
      have h2 : Measurable[sig x {p | p.1 = k ∧ p.2 < m + 1}] (Z m) :=
        (hZ m).mono (sig_mono x fun p hp => by
          simp only [Set.mem_singleton_iff] at hp
          subst hp
          exact ⟨rfl, by omega⟩) le_rfl
      simp only [hsplit]
      exact h1.add h2
    have hI : ∀ a b : ℕ, Integrable (fun ω => S ω ^ a * Z m ω ^ b) P := fun a b =>
      integrable_of_bound ((hSmeas.pow_const a).mul ((hZm m).pow_const b)) ((m : ℝ) ^ a)
        fun ω => by
          rw [abs_mul, abs_pow, abs_pow]
          exact mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (abs_nonneg _) (hZ1 m ω)) |>.trans
            (pow_le_pow_left₀ (abs_nonneg _) (hSb ω) a)
    have hS1 : ∫ ω, S ω ^ 1 ∂P = 0 := by simpa using hS0
    have hpow0 : ∀ a : ℕ, ∫ ω, S ω ^ a * Z m ω ^ 0 ∂P = ∫ ω, S ω ^ a ∂P := fun a => by
      simp
    have hpow0' : ∀ b : ℕ, ∫ ω, S ω ^ 0 * Z m ω ^ b ∂P = ∫ ω, Z m ω ^ b ∂P := fun b => by
      simp
    refine ⟨hmeas_new, ?_, ?_, ?_⟩
    · simp only [hsplit]
      rw [integral_add (by simpa using hSint 1) (by simpa using hZint m 1), hZ0, add_zero]
      exact hS0
    · have e : ∀ ω, (∑ i ∈ range (m + 1), Z i ω) ^ 2 =
          S ω ^ 2 * Z m ω ^ 0 + 2 * (S ω ^ 1 * Z m ω ^ 1) + S ω ^ 0 * Z m ω ^ 2 := fun ω => by
        rw [hsplit]
        ring
      simp only [e]
      have i2 : Integrable (fun ω => 2 * (S ω ^ 1 * Z m ω ^ 1)) P := (hI 1 1).const_mul 2
      have i12 : Integrable (fun ω => S ω ^ 2 * Z m ω ^ 0 + 2 * (S ω ^ 1 * Z m ω ^ 1)) P :=
        (hI 2 0).add i2
      rw [integral_add i12 (hI 0 2), integral_add (hI 2 0) i2, integral_const_mul, hpow0, hpow0',
        hind' 1 1, hS1, sum_range_succ, ← hS2]
      ring
    · have e : ∀ ω, (∑ i ∈ range (m + 1), Z i ω) ^ 4 =
          S ω ^ 4 * Z m ω ^ 0 + 4 * (S ω ^ 3 * Z m ω ^ 1) + 6 * (S ω ^ 2 * Z m ω ^ 2) +
            4 * (S ω ^ 1 * Z m ω ^ 3) + S ω ^ 0 * Z m ω ^ 4 := fun ω => by
        rw [hsplit]
        ring
      simp only [e]
      have j2 : Integrable (fun ω => 4 * (S ω ^ 3 * Z m ω ^ 1)) P := (hI 3 1).const_mul 4
      have j3 : Integrable (fun ω => 6 * (S ω ^ 2 * Z m ω ^ 2)) P := (hI 2 2).const_mul 6
      have j4 : Integrable (fun ω => 4 * (S ω ^ 1 * Z m ω ^ 3)) P := (hI 1 3).const_mul 4
      have j12 : Integrable (fun ω => S ω ^ 4 * Z m ω ^ 0 + 4 * (S ω ^ 3 * Z m ω ^ 1)) P :=
        (hI 4 0).add j2
      have j123 : Integrable (fun ω => S ω ^ 4 * Z m ω ^ 0 + 4 * (S ω ^ 3 * Z m ω ^ 1) +
          6 * (S ω ^ 2 * Z m ω ^ 2)) P := j12.add j3
      have j1234 : Integrable (fun ω => S ω ^ 4 * Z m ω ^ 0 + 4 * (S ω ^ 3 * Z m ω ^ 1) +
          6 * (S ω ^ 2 * Z m ω ^ 2) + 4 * (S ω ^ 1 * Z m ω ^ 3)) P := j123.add j4
      rw [integral_add j1234 (hI 0 4), integral_add j123 j4, integral_add j12 j3,
        integral_add (hI 4 0) j2, integral_const_mul, integral_const_mul,
        integral_const_mul, hpow0, hpow0', hind' 3 1, hind' 2 2, hind' 1 3, hS1]
      simp only [pow_one, hZ0, mul_zero, zero_mul, add_zero]
      have hS2le : ∫ ω, S ω ^ 2 ∂P ≤ m := by
        rw [hS2]
        calc ∑ i ∈ range m, ∫ ω, Z i ω ^ 2 ∂P ≤ ∑ _i ∈ range m, (1 : ℝ) :=
              sum_le_sum fun i _ => by
                have h := integral_mono (hZint i 2) (integrable_const (1 : ℝ)) fun ω => by
                  change Z i ω ^ 2 ≤ 1
                  nlinarith [abs_le.1 (hZ1 i ω)]
                simpa using h
          _ = m := by simp
      have hS2nn : 0 ≤ ∫ ω, S ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      have hZ2nn : 0 ≤ ∫ ω, Z m ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      have hZ4 : ∫ ω, Z m ω ^ 4 ∂P ≤ 1 := by
        have h := integral_mono (hZint m 4) (integrable_const (1 : ℝ)) fun ω => by
          change Z m ω ^ 4 ≤ 1
          rw [show Z m ω ^ 4 = |Z m ω| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
          exact pow_le_one₀ (abs_nonneg _) (hZ1 m ω)
        simpa using h
      have h6 : 6 * ((∫ ω, S ω ^ 2 ∂P) * ∫ ω, Z m ω ^ 2 ∂P) ≤ 6 * m :=
        by nlinarith [mul_le_mul hS2le hZ2 hZ2nn (Nat.cast_nonneg m)]
      push_cast
      nlinarith

end Moments

-- The empirical variance of measurable samples is measurable.
omit mΩ in
private lemma measurable_empVar {mΩ' : MeasurableSpace Ω} {y : ℕ → Ω → ℝ} {m : ℕ}
    (hy : ∀ i < m, Measurable[mΩ'] (y i)) :
    Measurable[mΩ'] (fun ω => empVar m (fun i => y i ω)) := by
  simp only [empVar_eq_sum_range]
  refine Measurable.div_const (Finset.measurable_sum _ fun i hi => ?_) _
  exact ((hy i (mem_range.1 hi)).sub ((Finset.measurable_sum _ fun j hj =>
    hy j (mem_range.1 hj)).div_const _)).pow_const 2

/-! ### One arm -/

section Arm

variable [IsProbabilityMeasure P] {x : Fin 2 → ℕ → Ω → ℝ} {μ σ2 : Fin 2 → ℝ}
  (hx : ∀ k i, Measurable (x k i)) (hind : iIndepFun (fun p : Fin 2 × ℕ => x p.1 p.2) P)
  (hx01 : ∀ k i ω, x k i ω ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ k i, ∫ ω, x k i ω ∂P = μ k)
  (hσ : ∀ k i, ∫ ω, (x k i ω - μ k) ^ 2 ∂P = σ2 k)

-- The centred sum `S = ∑_{i<m} (x k i - μ k)` of the first stage.
private def cS (x : Fin 2 → ℕ → Ω → ℝ) (μ : Fin 2 → ℝ) (m : ℕ) (k : Fin 2) (ω : Ω) : ℝ :=
  ∑ i ∈ range m, (x k i ω - μ k)

-- The empirical variance of the first stage.
private noncomputable def cV (x : Fin 2 → ℕ → Ω → ℝ) (m : ℕ) (k : Fin 2) (ω : Ω) : ℝ :=
  empVar m (fun i => x k i ω)

include hx01 hμ in
-- The mean lies in `[0, 1]`, and the centred samples in `[-1, 1]`.
private lemma mean_mem (k : Fin 2) : μ k ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i ω, |x k i ω - μ k| ≤ 1 := by
  have h0 : 0 ≤ μ k := by
    rw [← hμ k 0]
    exact integral_nonneg fun ω => (hx01 k 0 ω).1
  have h1 : μ k ≤ 1 := by
    rw [← hμ k 0]
    have := integral_mono_of_nonneg (μ := P) (f := fun ω => x k 0 ω) (g := fun _ => (1 : ℝ))
      (ae_of_all _ fun ω => (hx01 k 0 ω).1) (integrable_const 1)
      (ae_of_all _ fun ω => (hx01 k 0 ω).2)
    simpa using this
  exact ⟨⟨h0, h1⟩, fun i ω => abs_le.2 ⟨by linarith [(hx01 k i ω).1],
    by linarith [(hx01 k i ω).2]⟩⟩

include hx01 hμ hσ in
-- The variance lies in `[0, 1]`.
private lemma var_mem (k : Fin 2) : σ2 k ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := (mean_mem hx01 hμ k).2 0
  rw [← hσ k 0]
  refine ⟨integral_nonneg fun ω => sq_nonneg _, ?_⟩
  have := integral_mono_of_nonneg (μ := P) (f := fun ω => (x k 0 ω - μ k) ^ 2)
    (g := fun _ => (1 : ℝ)) (ae_of_all _ fun ω => sq_nonneg _) (integrable_const 1)
    (ae_of_all _ fun ω => by
      change (x k 0 ω - μ k) ^ 2 ≤ 1
      nlinarith [abs_le.1 (hb ω)])
  simpa using this

include hx hind hx01 hμ hσ in
-- The first stage of one arm: measurability, `|S| ≤ m`, `E S = 0`, `E S² = m σ²`,
-- `E S⁴ ≤ 3 m²`, and `E (∑_{i<m} Y_i)⁴ ≤ 3 m²` for `Y_i = (x k i - μ k)² - σ²`.
private lemma stage_moments (k : Fin 2) (m : ℕ) :
    Measurable[sig x {p | p.1 = k ∧ p.2 < m}] (cS x μ m k) ∧ (∀ ω, |cS x μ m k ω| ≤ m) ∧
    ∫ ω, cS x μ m k ω ∂P = 0 ∧ ∫ ω, cS x μ m k ω ^ 2 ∂P = m * σ2 k ∧
    ∫ ω, cS x μ m k ω ^ 4 ∂P ≤ 3 * m ^ 2 ∧
    ∫ ω, (∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)) ^ 4 ∂P ≤ 3 * m ^ 2 ∧
    Measurable[sig x {p | p.1 = k ∧ p.2 < m}]
      (fun ω => ∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)) ∧
    ∫ ω, ∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k) ∂P = 0 := by
  obtain ⟨-, hb⟩ := mean_mem hx01 hμ k
  obtain ⟨hs0, hs1⟩ := var_mem hx01 hμ hσ k
  have hZ : ∀ i, Measurable[sig x {(k, i)}] (fun ω => x k i ω - μ k) := fun i =>
    (measurable_sig x (Set.mem_singleton _)).sub_const _
  have hxint : ∀ i, Integrable (x k i) P := fun i =>
    integrable_of_bound (hx k i) 1 fun ω => abs_le.2 ⟨by linarith [(hx01 k i ω).1],
      (hx01 k i ω).2⟩
  have hZ0 : ∀ i, ∫ ω, (x k i ω - μ k) ∂P = 0 := fun i => by
    rw [integral_sub (hxint i) (integrable_const _), hμ, integral_const]
    simp
  have hZ2 : ∀ i, ∫ ω, (x k i ω - μ k) ^ 2 ∂P = σ2 k := fun i => hσ k i
  have hY : ∀ i, Measurable[sig x {(k, i)}] (fun ω => (x k i ω - μ k) ^ 2 - σ2 k) := fun i =>
    ((hZ i).pow_const 2).sub_const _
  have hY1 : ∀ i ω, |(x k i ω - μ k) ^ 2 - σ2 k| ≤ 1 := fun i ω => by
    have h := hb i ω
    have h2 : (x k i ω - μ k) ^ 2 ≤ 1 := by nlinarith [abs_le.1 h]
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (x k i ω - μ k)],
      by nlinarith [sq_nonneg (x k i ω - μ k)]⟩
  have hY0 : ∀ i, ∫ ω, ((x k i ω - μ k) ^ 2 - σ2 k) ∂P = 0 := fun i => by
    have hint : Integrable (fun ω => (x k i ω - μ k) ^ 2) P :=
      integrable_of_bound (((hx k i).sub_const _).pow_const 2) 1 fun ω => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hb i ω)
    rw [integral_sub hint (integrable_const _), hZ2, integral_const]
    simp
  obtain ⟨hSm, hS0, hS2, hS4⟩ := moments_sum hx hind hZ hb hZ0 m
  obtain ⟨hYm, hYs0, -, hY4⟩ := moments_sum hx hind hY hY1 hY0 m
  refine ⟨hSm, fun ω => ?_, hS0, ?_, hS4, hY4, hYm, hYs0⟩
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range m, |x k i ω - μ k| ≤ ∑ _i ∈ range m, (1 : ℝ) :=
          sum_le_sum fun i _ => hb i ω
      _ = m := by simp
  · change ∫ ω, (∑ i ∈ range m, (x k i ω - μ k)) ^ 2 ∂P = m * σ2 k
    rw [hS2]
    simp [hZ2]

include hx hind hx01 hμ hσ in
-- The empirical variance of the first stage: measurability, `0 ≤ v ≤ 2`, the identity
-- `(m - 1)(v - σ²) = ∑ Y_i + σ² - S² / m`, `E v = σ²`, `E (v - σ²)⁴ ≤ 4000 / m²` and
-- `E (v - σ²)² ≤ 2001 / m`.
private lemma var_moments (k : Fin 2) {m : ℕ} (hm : 2 ≤ m) :
    Measurable[sig x {p | p.1 = k ∧ p.2 < m}] (cV x m k) ∧
    (∀ ω, 0 ≤ cV x m k ω ∧ cV x m k ω ≤ 2) ∧
    (∀ ω, ((m : ℝ) - 1) * (cV x m k ω - σ2 k) =
      ∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k) + (σ2 k - cS x μ m k ω ^ 2 / m)) ∧
    ∫ ω, cV x m k ω ∂P = σ2 k ∧
    ∫ ω, (cV x m k ω - σ2 k) ^ 4 ∂P ≤ 4000 / m ^ 2 ∧
    ∫ ω, (cV x m k ω - σ2 k) ^ 2 ∂P ≤ 2001 / m := by
  obtain ⟨-, hb⟩ := mean_mem hx01 hμ k
  obtain ⟨hs0, hs1⟩ := var_mem hx01 hμ hσ k
  obtain ⟨hSm, hSb, hS0, hS2, hS4, hY4, hYm, hYs0⟩ := stage_moments hx hind hx01 hμ hσ k m
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hVm : Measurable[sig x {p | p.1 = k ∧ p.2 < m}] (cV x m k) :=
    measurable_empVar fun i hi => measurable_sig x ⟨rfl, hi⟩
  -- The identity.
  have hid : ∀ ω, ((m : ℝ) - 1) * (cV x m k ω - σ2 k) =
      ∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k) + (σ2 k - cS x μ m k ω ^ 2 / m) := by
    intro ω
    have h := empVar_eq hm (fun i => x k i ω) (μ k)
    have e : ∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k) =
        ∑ i ∈ range m, (x k i ω - μ k) ^ 2 - m * σ2 k := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [e, mul_sub, cV, h, cS]
    ring
  have hZ2b : ∀ ω, ∑ i ∈ range m, (x k i ω - μ k) ^ 2 ≤ m := fun ω => by
    calc ∑ i ∈ range m, (x k i ω - μ k) ^ 2 ≤ ∑ _i ∈ range m, (1 : ℝ) :=
          sum_le_sum fun i _ => by nlinarith [abs_le.1 (hb i ω)]
      _ = m := by simp
  have hVb : ∀ ω, 0 ≤ cV x m k ω ∧ cV x m k ω ≤ 2 := fun ω => by
    refine ⟨empVar_nonneg hm _, ?_⟩
    have h := empVar_eq hm (fun i => x k i ω) (μ k)
    have h1 : ((m : ℝ) - 1) * cV x m k ω ≤ m := by
      rw [cV, h]
      have := hZ2b ω
      have : 0 ≤ (∑ i ∈ range m, (x k i ω - μ k)) ^ 2 / m := by positivity
      linarith
    nlinarith
  have hVmeas : Measurable (cV x m k) := hVm.mono (sig_le hx _) le_rfl
  have hSmeas : Measurable (cS x μ m k) := hSm.mono (sig_le hx _) le_rfl
  have hYmeas : Measurable (fun ω => ∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)) :=
    hYm.mono (sig_le hx _) le_rfl
  have hYb : ∀ ω, |∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)| ≤ m := fun ω => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range m, |(x k i ω - μ k) ^ 2 - σ2 k| ≤ ∑ _i ∈ range m, (1 : ℝ) :=
          sum_le_sum fun i _ => by
            have h := hb i ω
            have h2 : (x k i ω - μ k) ^ 2 ≤ 1 := by nlinarith [abs_le.1 h]
            exact abs_le.2 ⟨by nlinarith [sq_nonneg (x k i ω - μ k)],
              by nlinarith [sq_nonneg (x k i ω - μ k)]⟩
      _ = m := by simp
  have hYint : Integrable (fun ω => ∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)) P :=
    integrable_of_bound hYmeas m hYb
  have hS2int : Integrable (fun ω => cS x μ m k ω ^ 2 / m) P :=
    integrable_of_bound ((hSmeas.pow_const 2).div_const _) m fun ω => by
      rw [abs_div, abs_of_pos hm0, div_le_iff₀ hm0, abs_pow]
      have := hSb ω
      nlinarith [abs_nonneg (cS x μ m k ω)]
  have hVint : Integrable (cV x m k) P := integrable_of_bound hVmeas 2 fun ω => by
    rw [abs_of_nonneg (hVb ω).1]
    exact (hVb ω).2
  -- The mean.
  have hmean : ∫ ω, cV x m k ω ∂P = σ2 k := by
    have hc : Integrable (fun ω => σ2 k - cS x μ m k ω ^ 2 / m) P :=
      (integrable_const _).sub hS2int
    have h1 : ∫ ω, ((m : ℝ) - 1) * (cV x m k ω - σ2 k) ∂P = 0 := by
      simp only [hid]
      rw [integral_add hYint hc, hYs0, integral_sub (integrable_const _) hS2int,
        integral_const, integral_div, hS2]
      simp only [probReal_univ, one_smul]
      field_simp
      ring
    rw [integral_const_mul, integral_sub hVint (integrable_const _), integral_const] at h1
    simp only [probReal_univ, one_smul] at h1
    have := (mul_eq_zero.1 h1).resolve_left hm1.ne'
    linarith
  -- The fourth moment.
  have hpt : ∀ ω, ((m : ℝ) - 1) ^ 4 * (cV x m k ω - σ2 k) ^ 4 ≤
      8 * (∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)) ^ 4 + 64 + 64 * cS x μ m k ω ^ 4 := by
    intro ω
    rw [← mul_pow, hid]
    have h1 := add_pow_four_le (∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k))
      (σ2 k - cS x μ m k ω ^ 2 / m)
    have h2 := add_pow_four_le (σ2 k) (-(cS x μ m k ω ^ 2 / m))
    have h3 : σ2 k ^ 4 ≤ 1 := pow_le_one₀ hs0 hs1
    have h4 : (-(cS x μ m k ω ^ 2 / m)) ^ 4 ≤ cS x μ m k ω ^ 4 := by
      rw [neg_pow, show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul]
      have hS := hSb ω
      have h5 : cS x μ m k ω ^ 2 / m ≤ |cS x μ m k ω| := by
        rw [div_le_iff₀ hm0, ← sq_abs]
        nlinarith [abs_nonneg (cS x μ m k ω)]
      have h6 : 0 ≤ cS x μ m k ω ^ 2 / m := by positivity
      calc (cS x μ m k ω ^ 2 / m) ^ 4 ≤ |cS x μ m k ω| ^ 4 := pow_le_pow_left₀ h6 h5 4
        _ = cS x μ m k ω ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    rw [show σ2 k - cS x μ m k ω ^ 2 / m = σ2 k + -(cS x μ m k ω ^ 2 / m) by ring] at h1 ⊢
    nlinarith
  have hV4int : Integrable (fun ω => (cV x m k ω - σ2 k) ^ 4) P :=
    integrable_of_bound ((hVmeas.sub_const _).pow_const 4) 16 fun ω => by
      rw [abs_pow]
      have : |cV x m k ω - σ2 k| ≤ 2 := abs_le.2 ⟨by linarith [(hVb ω).1], by linarith [(hVb ω).2]⟩
      calc |cV x m k ω - σ2 k| ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) this 4
        _ = 16 := by norm_num
  have hS4int : Integrable (fun ω => cS x μ m k ω ^ 4) P :=
    integrable_of_bound (hSmeas.pow_const 4) ((m : ℝ) ^ 4) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 4
  have hY4int : Integrable (fun ω => (∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)) ^ 4) P :=
    integrable_of_bound (hYmeas.pow_const 4) ((m : ℝ) ^ 4) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hYb ω) 4
  have h4 : ((m : ℝ) - 1) ^ 4 * ∫ ω, (cV x m k ω - σ2 k) ^ 4 ∂P ≤ 216 * m ^ 2 + 64 := by
    have i1 : Integrable (fun ω => 8 * (∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)) ^ 4) P :=
      hY4int.const_mul 8
    have i2 : Integrable (fun ω => 8 * (∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)) ^ 4 +
        64) P := i1.add (integrable_const 64)
    have i3 : Integrable (fun ω => 64 * cS x μ m k ω ^ 4) P := hS4int.const_mul 64
    have i4 : Integrable (fun ω => 8 * (∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)) ^ 4 +
        64 + 64 * cS x μ m k ω ^ 4) P := i2.add i3
    have h := integral_mono (hV4int.const_mul _) i4 hpt
    rw [integral_add i2 i3, integral_add i1 (integrable_const 64), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const] at h
    simp only [probReal_univ, one_smul] at h
    linarith
  have hV4 : ∫ ω, (cV x m k ω - σ2 k) ^ 4 ∂P ≤ 4000 / m ^ 2 := by
    have hm14 : (m : ℝ) ^ 4 / 16 ≤ ((m : ℝ) - 1) ^ 4 := by
      have : (m : ℝ) / 2 ≤ m - 1 := by linarith
      have := pow_le_pow_left₀ (by positivity) this 4
      rw [div_pow] at this
      linarith
    have hnn : 0 ≤ ∫ ω, (cV x m k ω - σ2 k) ^ 4 ∂P :=
      integral_nonneg fun ω => by positivity
    rw [le_div_iff₀ (by positivity)]
    have h5 : (m : ℝ) ^ 4 / 16 * ∫ ω, (cV x m k ω - σ2 k) ^ 4 ∂P ≤ 216 * m ^ 2 + 64 :=
      (mul_le_mul_of_nonneg_right hm14 hnn).trans h4
    have h6 : 64 ≤ 16 * (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨hVm, hVb, hid, hmean, hV4, ?_⟩
  -- The second moment, by `z² ≤ (m z⁴ + 1 / m) / 2`.
  have hV2int : Integrable (fun ω => (cV x m k ω - σ2 k) ^ 2) P :=
    integrable_of_bound ((hVmeas.sub_const _).pow_const 2) 4 fun ω => by
      rw [abs_pow]
      have : |cV x m k ω - σ2 k| ≤ 2 := abs_le.2 ⟨by linarith [(hVb ω).1], by linarith [(hVb ω).2]⟩
      calc |cV x m k ω - σ2 k| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = 4 := by norm_num
  have hpt2 : ∀ ω, (cV x m k ω - σ2 k) ^ 2 ≤
      (m * (cV x m k ω - σ2 k) ^ 4 + 1 / m) / 2 := fun ω => by
    have h := sq_nonneg ((m : ℝ) * (cV x m k ω - σ2 k) ^ 2 - 1)
    rw [le_div_iff₀ two_pos]
    have e : (m : ℝ) * (cV x m k ω - σ2 k) ^ 4 + 1 / m =
        ((m * (cV x m k ω - σ2 k) ^ 2 - 1) ^ 2 + 2 * m * (cV x m k ω - σ2 k) ^ 2) / m := by
      field_simp
      ring
    rw [e, le_div_iff₀ hm0]
    nlinarith
  have j1 : Integrable (fun ω => (m : ℝ) * (cV x m k ω - σ2 k) ^ 4) P := hV4int.const_mul _
  have j2 : Integrable (fun ω => (m : ℝ) * (cV x m k ω - σ2 k) ^ 4 + 1 / m) P :=
    j1.add (integrable_const _)
  have j3 : Integrable (fun ω => ((m : ℝ) * (cV x m k ω - σ2 k) ^ 4 + 1 / m) / 2) P :=
    j2.div_const 2
  have h := integral_mono hV2int j3 hpt2
  rw [integral_div, integral_add j1 (integrable_const _), integral_const_mul,
    integral_const] at h
  simp only [probReal_univ, one_smul] at h
  refine h.trans ?_
  have h7 := mul_le_mul_of_nonneg_left hV4 hm0.le
  have e : (m : ℝ) * (4000 / m ^ 2) = 4000 / m := by field_simp
  rw [e] at h7
  calc ((m : ℝ) * ∫ ω, (cV x m k ω - σ2 k) ^ 4 ∂P + 1 / m) / 2 ≤ (4000 / m + 1 / m) / 2 := by
        linarith
    _ = (4001 / 2) / m := by field_simp; ring
    _ ≤ 2001 / m := div_le_div_of_nonneg_right (by norm_num) hm0.le

include hx hind hx01 hμ hσ in
-- `Q = S² - m σ²`: `E Q = 0`, `E Q² ≤ 3 m²`, and the covariance `|E [Q (v - σ²)]| ≤ 10`.
private lemma cov_moments (k : Fin 2) {m : ℕ} (hm : 2 ≤ m) :
    ∫ ω, (cS x μ m k ω ^ 2 - m * σ2 k) ∂P = 0 ∧
    ∫ ω, (cS x μ m k ω ^ 2 - m * σ2 k) ^ 2 ∂P ≤ 3 * m ^ 2 ∧
    |∫ ω, (cS x μ m k ω ^ 2 - m * σ2 k) * (cV x m k ω - σ2 k) ∂P| ≤ 10 := by
  obtain ⟨-, hb⟩ := mean_mem hx01 hμ k
  obtain ⟨hs0, hs1⟩ := var_mem hx01 hμ hσ k
  obtain ⟨hSm, hSb, hS0, hS2, hS4, -, hYm, -⟩ := stage_moments hx hind hx01 hμ hσ k m
  obtain ⟨hVm, hVb, hid, -, -, -⟩ := var_moments hx hind hx01 hμ hσ k hm
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hSmeas : Measurable (cS x μ m k) := hSm.mono (sig_le hx _) le_rfl
  have hVmeas : Measurable (cV x m k) := hVm.mono (sig_le hx _) le_rfl
  set S := cS x μ m k with hSdef
  set Q : Ω → ℝ := fun ω => S ω ^ 2 - m * σ2 k with hQdef
  have hQmeas : Measurable Q := (hSmeas.pow_const 2).sub_const _
  have hQb : ∀ ω, |Q ω| ≤ m ^ 2 + m := fun ω => by
    have h1 : S ω ^ 2 ≤ m ^ 2 := by
      have := hSb ω
      nlinarith [abs_nonneg (S ω), sq_abs (S ω)]
    have h2 : (m : ℝ) * σ2 k ≤ m := mul_le_of_le_one_right hm0.le hs1
    have h3 : 0 ≤ (m : ℝ) * σ2 k := mul_nonneg hm0.le hs0
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (S ω)], by linarith⟩
  have hS2int : Integrable (fun ω => S ω ^ 2) P :=
    integrable_of_bound (hSmeas.pow_const 2) ((m : ℝ) ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2
  have hS4int : Integrable (fun ω => S ω ^ 4) P :=
    integrable_of_bound (hSmeas.pow_const 4) ((m : ℝ) ^ 4) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 4
  have hQ0 : ∫ ω, Q ω ∂P = 0 := by
    rw [hQdef, integral_sub hS2int (integrable_const _), hS2, integral_const]
    simp
  refine ⟨hQ0, ?_, ?_⟩
  · -- `E Q² = E S⁴ - m² σ⁴ ≤ 3 m²`.
    have e : ∀ ω, (S ω ^ 2 - m * σ2 k) ^ 2 =
        S ω ^ 4 - (2 * m * σ2 k) * S ω ^ 2 + (m * σ2 k) ^ 2 := fun ω => by ring
    simp only [e]
    have i1 : Integrable (fun ω => S ω ^ 4 - (2 * m * σ2 k) * S ω ^ 2) P :=
      hS4int.sub (hS2int.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub hS4int (hS2int.const_mul _),
      integral_const_mul, hS2, integral_const]
    simp only [probReal_univ, one_smul]
    nlinarith [mul_nonneg hm0.le hs0]
  · -- The covariance.
    have hZ : ∀ i, Measurable[sig x {(k, i)}] (fun ω => x k i ω - μ k) := fun i =>
      (measurable_sig x (Set.mem_singleton _)).sub_const _
    have hxint : ∀ i, Integrable (x k i) P := fun i =>
      integrable_of_bound (hx k i) 1 fun ω => abs_le.2 ⟨by linarith [(hx01 k i ω).1],
        (hx01 k i ω).2⟩
    have hZ0 : ∀ i, ∫ ω, (x k i ω - μ k) ∂P = 0 := fun i => by
      rw [integral_sub (hxint i) (integrable_const _), hμ, integral_const]
      simp
    have hZint : ∀ i, Integrable (fun ω => x k i ω - μ k) P := fun i =>
      integrable_of_bound ((hx k i).sub_const _) 1 (hb i)
    have hYbd : ∀ i ω, |(x k i ω - μ k) ^ 2 - σ2 k| ≤ 1 := fun i ω => by
      have h := hb i ω
      have h2 : (x k i ω - μ k) ^ 2 ≤ 1 := by nlinarith [abs_le.1 h]
      exact abs_le.2 ⟨by nlinarith [sq_nonneg (x k i ω - μ k)],
        by nlinarith [sq_nonneg (x k i ω - μ k)]⟩
    have hYint : ∀ i, Integrable (fun ω => (x k i ω - μ k) ^ 2 - σ2 k) P := fun i =>
      integrable_of_bound ((((hx k i).sub_const _).pow_const 2).sub_const _) 1 (hYbd i)
    have hY0 : ∀ i, ∫ ω, ((x k i ω - μ k) ^ 2 - σ2 k) ∂P = 0 := fun i => by
      rw [integral_sub (integrable_of_bound (((hx k i).sub_const _).pow_const 2) 1
        fun ω => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb i ω))
        (integrable_const _), hσ, integral_const]
      simp
    -- `E [Q Y_i] = E [Z_i² Y_i]`, at most `1`.
    have hQY : ∀ i ∈ range m, |∫ ω, Q ω * ((x k i ω - μ k) ^ 2 - σ2 k) ∂P| ≤ 1 := by
      intro i hi
      set S' : Ω → ℝ := fun ω => ∑ j ∈ (range m).erase i, (x k j ω - μ k) with hS'
      have hS'm : Measurable[sig x {p | p.1 = k ∧ p.2 < m ∧ p.2 ≠ i}] S' :=
        Finset.measurable_sum _ fun j hj => (measurable_sig x
          (show (k, j) ∈ {p : Fin 2 × ℕ | p.1 = k ∧ p.2 < m ∧ p.2 ≠ i} from
            ⟨rfl, mem_range.1 (mem_of_mem_erase hj), ne_of_mem_erase hj⟩)).sub_const _
      have hdisj : Disjoint {p : Fin 2 × ℕ | p.1 = k ∧ p.2 < m ∧ p.2 ≠ i} {(k, i)} := by
        rw [Set.disjoint_singleton_right]
        simp
      have hS'meas : Measurable S' := hS'm.mono (sig_le hx _) le_rfl
      have hS'b : ∀ ω, |S' ω| ≤ m := fun ω => by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ (range m).erase i, |x k j ω - μ k| ≤ ∑ _j ∈ range m, (1 : ℝ) :=
              (sum_le_sum fun j _ => hb j ω).trans
                (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => zero_le_one)
          _ = m := by simp
      have hS'0 : ∫ ω, S' ω ∂P = 0 := by
        rw [hS', integral_finsetSum _ fun j _ => hZint j]
        exact sum_eq_zero fun j _ => hZ0 j
      have hsplit : ∀ ω, S ω = S' ω + (x k i ω - μ k) := fun ω =>
        (sum_erase_add _ _ hi).symm
      have hA := integral_mul_of_disjoint hx hind hdisj (Φ := fun ω => S' ω ^ 2)
        (Ψ := fun ω => (x k i ω - μ k) ^ 2 - σ2 k) (hS'm.pow_const 2)
        (((hZ i).pow_const 2).sub_const (σ2 k))
      have hB := integral_mul_of_disjoint hx hind hdisj (Φ := S')
        (Ψ := fun ω => (x k i ω - μ k) * ((x k i ω - μ k) ^ 2 - σ2 k)) hS'm
        ((hZ i).mul (((hZ i).pow_const 2).sub_const (σ2 k)))
      rw [hY0, mul_zero] at hA
      rw [hS'0, zero_mul] at hB
      have e : ∀ ω, Q ω * ((x k i ω - μ k) ^ 2 - σ2 k) =
          S' ω ^ 2 * ((x k i ω - μ k) ^ 2 - σ2 k) +
            2 * (S' ω * ((x k i ω - μ k) * ((x k i ω - μ k) ^ 2 - σ2 k))) +
            (x k i ω - μ k) ^ 2 * ((x k i ω - μ k) ^ 2 - σ2 k) -
            m * σ2 k * ((x k i ω - μ k) ^ 2 - σ2 k) := fun ω => by
        rw [hQdef]
        simp only
        rw [hsplit ω]
        ring
      simp only [e]
      have j1 : Integrable (fun ω => S' ω ^ 2 * ((x k i ω - μ k) ^ 2 - σ2 k)) P :=
        integrable_of_bound ((hS'meas.pow_const 2).mul ((((hx k i).sub_const _).pow_const
          2).sub_const _)) ((m : ℝ) ^ 2) fun ω => by
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_right (by positivity) (hYbd i ω) |>.trans
            (pow_le_pow_left₀ (abs_nonneg _) (hS'b ω) 2)
      have j2 : Integrable (fun ω => 2 * (S' ω * ((x k i ω - μ k) * ((x k i ω - μ k) ^ 2 -
          σ2 k)))) P :=
        (integrable_of_bound (hS'meas.mul (((hx k i).sub_const _).mul ((((hx k i).sub_const
          _).pow_const 2).sub_const _))) m fun ω => by
          change |S' ω * ((x k i ω - μ k) * ((x k i ω - μ k) ^ 2 - σ2 k))| ≤ m
          rw [abs_mul, abs_mul]
          have h1 : |x k i ω - μ k| * |(x k i ω - μ k) ^ 2 - σ2 k| ≤ 1 :=
            mul_le_one_of (hb i ω) (abs_nonneg _) (hYbd i ω)
          exact mul_le_of_le_one_right (abs_nonneg _) h1 |>.trans (hS'b ω)).const_mul 2
      have j3 : Integrable (fun ω => (x k i ω - μ k) ^ 2 * ((x k i ω - μ k) ^ 2 - σ2 k)) P :=
        integrable_of_bound ((((hx k i).sub_const _).pow_const 2).mul ((((hx k i).sub_const
          _).pow_const 2).sub_const _)) 1 fun ω => by
          rw [abs_mul, abs_pow]
          exact mul_le_one_of (pow_le_one₀ (abs_nonneg _) (hb i ω)) (abs_nonneg _) (hYbd i ω)
      have j4 : Integrable (fun ω => (m : ℝ) * σ2 k * ((x k i ω - μ k) ^ 2 - σ2 k)) P :=
        (hYint i).const_mul _
      have j12 : Integrable (fun ω => S' ω ^ 2 * ((x k i ω - μ k) ^ 2 - σ2 k) +
          2 * (S' ω * ((x k i ω - μ k) * ((x k i ω - μ k) ^ 2 - σ2 k)))) P := j1.add j2
      have j123 : Integrable (fun ω => S' ω ^ 2 * ((x k i ω - μ k) ^ 2 - σ2 k) +
          2 * (S' ω * ((x k i ω - μ k) * ((x k i ω - μ k) ^ 2 - σ2 k))) +
          (x k i ω - μ k) ^ 2 * ((x k i ω - μ k) ^ 2 - σ2 k)) P := j12.add j3
      rw [integral_sub j123 j4, integral_add j12 j3, integral_add j1 j2, integral_const_mul,
        integral_const_mul, hA, hB, hY0]
      simp only [mul_zero, zero_add, sub_zero]
      refine (abs_integral_le_integral_abs).trans ?_
      have := integral_mono (j3.abs) (integrable_const (1 : ℝ)) fun ω => by
        change |(x k i ω - μ k) ^ 2 * ((x k i ω - μ k) ^ 2 - σ2 k)| ≤ 1
        rw [abs_mul, abs_pow]
        exact mul_le_one_of (pow_le_one₀ (abs_nonneg _) (hb i ω)) (abs_nonneg _) (hYbd i ω)
      simpa using this
    -- `E [Q S²]` is at most `4 m²` in absolute value.
    have hQS : |∫ ω, Q ω * S ω ^ 2 ∂P| ≤ 4 * m ^ 2 := by
      have i1 : Integrable (fun ω => Q ω * S ω ^ 2) P :=
        integrable_of_bound (hQmeas.mul (hSmeas.pow_const 2)) ((m ^ 2 + m) * m ^ 2) fun ω => by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (hQb ω) (pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2) (by positivity)
            (by positivity)
      have i2 : Integrable (fun ω => S ω ^ 4 + m * S ω ^ 2) P := hS4int.add (hS2int.const_mul _)
      refine (abs_integral_le_integral_abs).trans ?_
      have h := integral_mono i1.abs i2 fun ω => by
        change |Q ω * S ω ^ 2| ≤ S ω ^ 4 + m * S ω ^ 2
        rw [hQdef]
        simp only
        rw [abs_le]
        have h1 := mul_nonneg hm0.le hs0
        have h2 := sq_nonneg (S ω)
        constructor <;> nlinarith [mul_le_of_le_one_right (mul_nonneg hm0.le h2) hs1]
      rw [integral_add hS4int (hS2int.const_mul _), integral_const_mul, hS2] at h
      nlinarith [mul_le_of_le_one_right hm0.le hs1]
    -- Putting the pieces together.
    have hYsint : Integrable (fun ω => Q ω * ∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k)) P :=
      integrable_of_bound (hQmeas.mul (Finset.measurable_sum _ fun i _ =>
        (((hx k i).sub_const _).pow_const 2).sub_const _)) ((m ^ 2 + m) * m) fun ω => by
        rw [abs_mul]
        refine mul_le_mul (hQb ω) ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
          (by positivity)
        calc ∑ i ∈ range m, |(x k i ω - μ k) ^ 2 - σ2 k| ≤ ∑ _i ∈ range m, (1 : ℝ) :=
              sum_le_sum fun i _ => hYbd i ω
          _ = m := by simp
    have hcint : Integrable (fun ω => Q ω * (σ2 k - S ω ^ 2 / m)) P := by
      have : (fun ω => Q ω * (σ2 k - S ω ^ 2 / m)) =
          fun ω => σ2 k * Q ω - (Q ω * S ω ^ 2) / m := by
        funext ω; field_simp
      rw [this]
      refine ((integrable_of_bound hQmeas _ hQb).const_mul _).sub
        (Integrable.div_const ?_ _)
      exact integrable_of_bound (hQmeas.mul (hSmeas.pow_const 2)) ((m ^ 2 + m) * m ^ 2)
        fun ω => by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (hQb ω) (pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2) (by positivity)
            (by positivity)
    have hc : ∫ ω, Q ω * (σ2 k - S ω ^ 2 / m) ∂P = -(∫ ω, Q ω * S ω ^ 2 ∂P) / m := by
      have e : (fun ω => Q ω * (σ2 k - S ω ^ 2 / m)) =
          fun ω => σ2 k * Q ω - (Q ω * S ω ^ 2) / m := by
        funext ω; field_simp
      have iQ : Integrable Q P := integrable_of_bound hQmeas _ hQb
      have iQS : Integrable (fun ω => Q ω * S ω ^ 2) P :=
        integrable_of_bound (hQmeas.mul (hSmeas.pow_const 2)) ((m ^ 2 + m) * m ^ 2) fun ω => by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (hQb ω) (pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2) (by positivity)
            (by positivity)
      rw [e, integral_sub (iQ.const_mul _) (iQS.div_const _), integral_const_mul, integral_div,
        hQ0]
      ring
    have hmain : ((m : ℝ) - 1) * ∫ ω, Q ω * (cV x m k ω - σ2 k) ∂P =
        ∫ ω, Q ω * ∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k) ∂P +
          ∫ ω, Q ω * (σ2 k - S ω ^ 2 / m) ∂P := by
      rw [← integral_const_mul, ← integral_add hYsint hcint]
      congr 1
      funext ω
      have h := hid ω
      rw [show ((m : ℝ) - 1) * (Q ω * (cV x m k ω - σ2 k)) =
        Q ω * (((m : ℝ) - 1) * (cV x m k ω - σ2 k)) by ring, h]
      ring
    have hsum : |∫ ω, Q ω * ∑ i ∈ range m, ((x k i ω - μ k) ^ 2 - σ2 k) ∂P| ≤ m := by
      simp only [mul_sum]
      rw [integral_finsetSum _ fun i _ => ?_]
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ range m, |∫ ω, Q ω * ((x k i ω - μ k) ^ 2 - σ2 k) ∂P|
            ≤ ∑ _i ∈ range m, (1 : ℝ) := sum_le_sum hQY
          _ = m := by simp
      · exact integrable_of_bound (hQmeas.mul ((((hx k i).sub_const _).pow_const 2).sub_const
          _)) (m ^ 2 + m) fun ω => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hYbd i ω) |>.trans (hQb ω)
    have h5 : ((m : ℝ) - 1) * |∫ ω, Q ω * (cV x m k ω - σ2 k) ∂P| ≤ 5 * m := by
      rw [← abs_of_pos (by linarith : (0 : ℝ) < m - 1), ← abs_mul, hmain, hc]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_neg, abs_of_pos hm0]
      have h6 : |∫ ω, Q ω * S ω ^ 2 ∂P| / m ≤ 4 * m := by
        rw [div_le_iff₀ hm0]; nlinarith
      linarith
    change |∫ ω, Q ω * (cV x m k ω - σ2 k) ∂P| ≤ 10
    have h7 : (m : ℝ) / 2 ≤ m - 1 := by linarith
    have hnn := abs_nonneg (∫ ω, Q ω * (cV x m k ω - σ2 k) ∂P)
    nlinarith [mul_le_mul_of_nonneg_right h7 hnn]

include hx hind hx01 hμ hσ in
-- The second stage: for a number of samples `T` of arm `k` fixed by the first stage, with
-- `m ≤ T ≤ n`, `E[(μ̂ - μ)²] = σ² E[1/T] + E[(S² - m σ²)/T²]`.
private lemma second_stage (k : Fin 2) {m n : ℕ} (hm : 1 ≤ m) {T : Ω → ℕ}
    (hT : Measurable[sig x {p | p.2 < m}] T) (hTm : ∀ ω, m ≤ T ω) (hTn : ∀ ω, T ω ≤ n) :
    ∫ ω, ((∑ i ∈ range (T ω), (x k i ω - μ k)) / T ω) ^ 2 ∂P =
      σ2 k * ∫ ω, 1 / (T ω : ℝ) ∂P + ∫ ω, (cS x μ m k ω ^ 2 - m * σ2 k) / (T ω : ℝ) ^ 2 ∂P := by
  obtain ⟨-, hb⟩ := mean_mem hx01 hμ k
  obtain ⟨hs0, hs1⟩ := var_mem hx01 hμ hσ k
  obtain ⟨hSm, hSb, -, -, -, -, -, -⟩ := stage_moments hx hind hx01 hμ hσ k m
  set F : Set (Fin 2 × ℕ) := {p | p.2 < m} with hF
  set S := cS x μ m k with hSdef
  have hSF : Measurable[sig x F] S := hSm.mono (sig_mono x fun p hp => hp.2) le_rfl
  have hτF : Measurable[sig x F] (fun ω => (T ω : ℝ)) := measurable_from_nat.comp hT
  have hτ1 : ∀ ω, (1 : ℝ) ≤ T ω := fun ω => by exact_mod_cast hm.trans (hTm ω)
  have hτ0 : ∀ ω, (0 : ℝ) < T ω := fun ω => by linarith [hτ1 ω]
  set a : ℕ → Ω → ℝ := fun j ω => if j < T ω then 1 else 0 with ha
  have haF : ∀ j, Measurable[sig x F] (a j) := fun j =>
    (measurable_from_nat (f := fun t : ℕ => if j < t then (1 : ℝ) else 0)).comp hT
  set X : ℕ → Ω → ℝ := fun j ω => x k j ω - μ k with hX
  have hXj : ∀ j, Measurable[sig x {(k, j)}] (X j) := fun j =>
    (measurable_sig x (Set.mem_singleton _)).sub_const _
  have hdisjF : ∀ j, m ≤ j → Disjoint F {(k, j)} := fun j hj => by
    rw [Set.disjoint_singleton_right]
    simp [hF]
    omega
  have hxint : ∀ i, Integrable (x k i) P := fun i =>
    integrable_of_bound (hx k i) 1 fun ω => abs_le.2 ⟨by linarith [(hx01 k i ω).1],
      (hx01 k i ω).2⟩
  have hX0 : ∀ j, ∫ ω, X j ω ∂P = 0 := fun j => by
    rw [hX, integral_sub (hxint j) (integrable_const _), hμ, integral_const]
    simp
  have hτmeas : Measurable (fun ω => (T ω : ℝ)) := hτF.mono (sig_le hx _) le_rfl
  have hSmeas : Measurable S := hSF.mono (sig_le hx _) le_rfl
  have hameas : ∀ j, Measurable (a j) := fun j => (haF j).mono (sig_le hx _) le_rfl
  have hXmeas : ∀ j, Measurable (X j) := fun j => (hXj j).mono (sig_le hx _) le_rfl
  have hab : ∀ j ω, |a j ω| ≤ 1 := fun j ω => by simp only [ha]; split_ifs <;> simp
  have hinv : ∀ ω, |1 / (T ω : ℝ) ^ 2| ≤ 1 := fun ω => by
    rw [abs_of_pos (one_div_pos.2 (pow_pos (hτ0 ω) 2)), div_le_one (pow_pos (hτ0 ω) 2)]
    nlinarith [hτ1 ω]
  -- The sum over the samples of the second stage.
  have hsum : ∀ ω, ∑ i ∈ range (T ω), X i ω = S ω + ∑ j ∈ Ico m n, a j ω * X j ω := by
    intro ω
    rw [← sum_range_add_sum_Ico _ (hTm ω)]
    congr 1
    rw [← sum_filter_add_sum_filter_not (Ico m n) (fun j => j < T ω)]
    have h1 : ∑ j ∈ (Ico m n).filter (fun j => j < T ω), a j ω * X j ω =
        ∑ j ∈ Ico m (T ω), X j ω := by
      rw [Ico_filter_lt, min_eq_right (hTn ω)]
      exact sum_congr rfl fun j hj => by
        simp only [ha, (mem_Ico.1 hj).2, ↓reduceIte, one_mul]
    have h2 : ∑ j ∈ (Ico m n).filter (fun j => ¬ j < T ω), a j ω * X j ω = 0 :=
      sum_eq_zero fun j hj => by
        simp only [ha, (mem_filter.1 hj).2, ↓reduceIte, zero_mul]
    rw [h1, h2, add_zero]
  set g : Ω → ℝ := fun ω => 1 / (T ω : ℝ) ^ 2 with hg
  have hgF : Measurable[sig x F] g := (measurable_const.div (hτF.pow_const 2))
  have hgmeas : Measurable g := hgF.mono (sig_le hx _) le_rfl
  have hXb : ∀ j ω, |X j ω| ≤ 1 := fun j ω => hb j ω
  -- The pointwise expansion.
  have hpt : ∀ ω, ((∑ i ∈ range (T ω), (x k i ω - μ k)) / T ω) ^ 2 =
      S ω ^ 2 * g ω + 2 * ∑ j ∈ Ico m n, S ω * a j ω * g ω * X j ω +
        ∑ j ∈ Ico m n, ∑ l ∈ Ico m n, a j ω * a l ω * g ω * X l ω * X j ω := by
    intro ω
    have h := hsum ω
    change ∑ i ∈ range (T ω), X i ω = _ at h
    change ((∑ i ∈ range (T ω), X i ω) / T ω) ^ 2 = _
    rw [h]
    set R := ∑ j ∈ Ico m n, a j ω * X j ω with hR
    have e1 : ((S ω + R) / T ω) ^ 2 = S ω ^ 2 * g ω + 2 * (S ω * R * g ω) + R * R * g ω := by
      rw [hg]
      have := hτ0 ω
      field_simp
      ring
    have e2 : S ω * R * g ω = ∑ j ∈ Ico m n, S ω * a j ω * g ω * X j ω := by
      rw [hR, mul_sum, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    have e3 : R * R * g ω = ∑ j ∈ Ico m n, ∑ l ∈ Ico m n, a j ω * a l ω * g ω * X l ω * X j ω := by
      rw [hR, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun l _ => by ring
    rw [e1, e2, e3]
  -- Integrability.
  have hgb : ∀ ω, |g ω| ≤ 1 := hinv
  have i1 : Integrable (fun ω => S ω ^ 2 * g ω) P :=
    integrable_of_bound ((hSmeas.pow_const 2).mul hgmeas) ((m : ℝ) ^ 2) fun ω => by
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (by positivity) (hgb ω) |>.trans
        (pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2)
  have i2 : ∀ j, Integrable (fun ω => S ω * a j ω * g ω * X j ω) P := fun j =>
    integrable_of_bound (((hSmeas.mul (hameas j)).mul hgmeas).mul (hXmeas j)) m fun ω => by
      rw [abs_mul, abs_mul, abs_mul]
      have h1 : |a j ω| * |g ω| * |X j ω| ≤ 1 :=
        mul_le_one_of (mul_le_one_of (hab j ω) (abs_nonneg _) (hgb ω)) (abs_nonneg _) (hXb j ω)
      calc |S ω| * |a j ω| * |g ω| * |X j ω| = |S ω| * (|a j ω| * |g ω| * |X j ω|) := by ring
        _ ≤ |S ω| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ m := by rw [mul_one]; exact hSb ω
  have i3 : ∀ j l, Integrable (fun ω => a j ω * a l ω * g ω * X l ω * X j ω) P := fun j l =>
    integrable_of_bound (((((hameas j).mul (hameas l)).mul hgmeas).mul (hXmeas l)).mul
      (hXmeas j)) 1 fun ω => by
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_one_of (mul_le_one_of (mul_le_one_of (mul_le_one_of (hab j ω) (abs_nonneg _)
        (hab l ω)) (abs_nonneg _) (hgb ω)) (abs_nonneg _) (hXb l ω)) (abs_nonneg _) (hXb j ω)
  -- The cross terms vanish.
  have h2 : ∀ j ∈ Ico m n, ∫ ω, S ω * a j ω * g ω * X j ω ∂P = 0 := fun j hj => by
    rw [integral_mul_of_disjoint hx hind (hdisjF j (mem_Ico.1 hj).1)
      (Φ := fun ω => S ω * a j ω * g ω) ((hSF.mul (haF j)).mul hgF) (hXj j), hX0, mul_zero]
  have h3 : ∀ j ∈ Ico m n, ∀ l ∈ Ico m n,
      ∫ ω, a j ω * a l ω * g ω * X l ω * X j ω ∂P =
        if j = l then σ2 k * ∫ ω, a j ω * g ω ∂P else 0 := by
    intro j hj l hl
    split_ifs with hjl
    · subst hjl
      have e : ∀ ω, a j ω * a j ω * g ω * X j ω * X j ω = (a j ω * g ω) * X j ω ^ 2 :=
        fun ω => by
          have : a j ω * a j ω = a j ω := by simp only [ha]; split_ifs <;> simp
          calc a j ω * a j ω * g ω * X j ω * X j ω = (a j ω * a j ω) * g ω * X j ω ^ 2 := by
                ring
            _ = a j ω * g ω * X j ω ^ 2 := by rw [this]
      simp only [e]
      rw [integral_mul_of_disjoint hx hind (hdisjF j (mem_Ico.1 hj).1)
        (Φ := fun ω => a j ω * g ω) ((haF j).mul hgF) ((hXj j).pow_const 2), hσ, mul_comm]
    · have hdisj : Disjoint (F ∪ {(k, l)}) {(k, j)} := by
        rw [Set.disjoint_singleton_right]
        simp only [Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq, true_and, not_or, hF,
          Set.mem_ofPred_eq]
        exact ⟨by have := (mem_Ico.1 hj).1; omega, hjl⟩
      have hΦ : Measurable[sig x (F ∪ {(k, l)})] (fun ω => a j ω * a l ω * g ω * X l ω) :=
        ((((haF j).mono (sig_mono x Set.subset_union_left) le_rfl).mul
          ((haF l).mono (sig_mono x Set.subset_union_left) le_rfl)).mul
          (hgF.mono (sig_mono x Set.subset_union_left) le_rfl)).mul
          ((hXj l).mono (sig_mono x Set.subset_union_right) le_rfl)
      rw [integral_mul_of_disjoint hx hind hdisj hΦ (hXj j), hX0, mul_zero]
  -- The number of samples of the second stage.
  have hcount : ∀ ω, ∑ j ∈ Ico m n, a j ω = (T ω : ℝ) - m := fun ω => by
    simp only [ha]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, Ico_filter_lt,
      min_eq_right (hTn ω), Nat.card_Ico, Nat.cast_sub (hTm ω)]
  have i4 : ∀ j, Integrable (fun ω => a j ω * g ω) P := fun j =>
    integrable_of_bound ((hameas j).mul hgmeas) 1 fun ω => by
      rw [abs_mul]
      exact mul_le_one_of (hab j ω) (abs_nonneg _) (hgb ω)
  have hfinal : ∫ ω, ((∑ i ∈ range (T ω), (x k i ω - μ k)) / T ω) ^ 2 ∂P =
      ∫ ω, S ω ^ 2 * g ω ∂P + σ2 k * ∫ ω, ((T ω : ℝ) - m) * g ω ∂P := by
    simp only [hpt]
    have j12 : Integrable (fun ω => S ω ^ 2 * g ω + 2 * ∑ j ∈ Ico m n,
        S ω * a j ω * g ω * X j ω) P :=
      i1.add ((integrable_finsetSum _ fun j _ => i2 j).const_mul 2)
    rw [integral_add j12 (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
        i3 j l), integral_add i1 ((integrable_finsetSum _ fun j _ => i2 j).const_mul 2),
      integral_const_mul, integral_finsetSum _ fun j _ => i2 j, sum_eq_zero h2, mul_zero,
      add_zero, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => i3 j l]
    congr 1
    rw [sum_congr rfl fun j hj => (integral_finsetSum _ fun l _ => i3 j l).trans
      (sum_congr rfl (h3 j hj)), ← mul_comm]
    simp only [sum_ite_eq, mem_Ico]
    rw [sum_congr rfl fun j hj => ite_eq_left (mem_Ico.1 hj), ← mul_sum,
      ← integral_finsetSum _ fun j _ => i4 j, mul_comm]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change ∑ j ∈ Ico m n, a j ω * g ω = ((T ω : ℝ) - m) * g ω
    rw [← sum_mul, hcount ω]
  rw [hfinal]
  have iT : Integrable (fun ω => 1 / (T ω : ℝ)) P :=
    integrable_of_bound (measurable_const.div hτmeas) 1 fun ω => by
      rw [abs_of_pos (one_div_pos.2 (hτ0 ω)), div_le_one (hτ0 ω)]
      exact hτ1 ω
  have ig : Integrable g P := integrable_of_bound hgmeas 1 hgb
  have e1 : ∫ ω, ((T ω : ℝ) - m) * g ω ∂P = ∫ ω, 1 / (T ω : ℝ) ∂P - m * ∫ ω, g ω ∂P := by
    rw [← integral_const_mul, ← integral_sub iT (ig.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change ((T ω : ℝ) - m) * (1 / (T ω : ℝ) ^ 2) = 1 / (T ω : ℝ) - m * (1 / (T ω : ℝ) ^ 2)
    have := hτ0 ω
    field_simp
  have e2 : ∫ ω, (S ω ^ 2 - m * σ2 k) / (T ω : ℝ) ^ 2 ∂P =
      ∫ ω, S ω ^ 2 * g ω ∂P - m * σ2 k * ∫ ω, g ω ∂P := by
    rw [← integral_const_mul, ← integral_sub i1 (ig.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change (S ω ^ 2 - m * σ2 k) / (T ω : ℝ) ^ 2 =
      S ω ^ 2 * (1 / (T ω : ℝ) ^ 2) - m * σ2 k * (1 / (T ω : ℝ) ^ 2)
    ring
  rw [e1, e2]
  ring

end Arm

/-! ### From the moments of the allocation to the error -/

-- The expansion around `T*`: with `D = T - T*`, `m ≤ T ≤ n`, `0 < T* ≤ n`, `0 ≤ σ ≤ 1` and
-- `E Q = 0`, the quantity `σ E[1/T] + E[Q/T²]` is within
-- `σ |E D| / T*² + σ E D² / (m T*²) + 2 |E[Q D]| / T*³ + 3 n E[|Q| D²] / (m² T*³)` of `σ / T*`.
private lemma expansion [IsProbabilityMeasure P] {T Q : Ω → ℝ} {m n Ts σ B : ℝ}
    (hT : Measurable T) (hQ : Measurable Q) (hB0 : 0 ≤ B) (hQb : ∀ ω, |Q ω| ≤ B) (hm : 1 ≤ m)
    (hTm : ∀ ω, m ≤ T ω) (hTn : ∀ ω, T ω ≤ n) (hTs : 0 < Ts) (hTsn : Ts ≤ n) (hσ0 : 0 ≤ σ)
    (hQ0 : ∫ ω, Q ω ∂P = 0) :
    |σ * ∫ ω, 1 / T ω ∂P + ∫ ω, Q ω / T ω ^ 2 ∂P - σ / Ts| ≤
      σ * |∫ ω, (T ω - Ts) ∂P| / Ts ^ 2 + σ * (∫ ω, (T ω - Ts) ^ 2 ∂P) / (m * Ts ^ 2) +
        2 * |∫ ω, Q ω * (T ω - Ts) ∂P| / Ts ^ 3 +
          3 * n * (∫ ω, |Q ω| * (T ω - Ts) ^ 2 ∂P) / (m ^ 2 * Ts ^ 3) := by
  have hT0 : ∀ ω, 0 < T ω := fun ω => by linarith [hTm ω]
  have hn0 : 0 ≤ n := by linarith
  have hDb : ∀ ω, |T ω - Ts| ≤ n := fun ω =>
    abs_le.2 ⟨by linarith [hT0 ω], by linarith [hTn ω]⟩
  -- The five terms.
  set h₁ : Ω → ℝ := fun ω => T ω - Ts with hh₁
  set h₂ : Ω → ℝ := fun ω => (T ω - Ts) ^ 2 / T ω with hh₂
  set h₄ : Ω → ℝ := fun ω => Q ω * (T ω - Ts) with hh₄
  set h₅ : Ω → ℝ := fun ω => Q ω * (T ω - Ts) ^ 2 * (2 * T ω + Ts) / T ω ^ 2 with hh₅
  have hpt : ∀ ω, σ * (1 / T ω) + Q ω / T ω ^ 2 = σ / Ts + (-(σ / Ts ^ 2) * h₁ ω +
      σ / Ts ^ 2 * h₂ ω + 1 / Ts ^ 2 * Q ω + -(2 / Ts ^ 3) * h₄ ω + 1 / Ts ^ 3 * h₅ ω) := by
    intro ω
    have := hT0 ω
    simp only [hh₁, hh₂, hh₄, hh₅]
    field_simp
    ring
  have hTmeas := hT
  have i1 : Integrable h₁ P := integrable_of_bound (hT.sub_const _) n hDb
  have i2 : Integrable h₂ P := integrable_of_bound ((hT.sub_const _).pow_const 2 |>.div hT)
    (n ^ 2) fun ω => by
      simp only [hh₂]
      rw [abs_div, abs_of_pos (hT0 ω), div_le_iff₀ (hT0 ω), abs_pow]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2
      nlinarith [hTm ω, sq_nonneg n]
  have iQ : Integrable Q P := integrable_of_bound hQ B hQb
  have i4 : Integrable h₄ P := integrable_of_bound (hQ.mul (hT.sub_const _)) (B * n) fun ω => by
    simp only [hh₄]
    rw [abs_mul]
    exact mul_le_mul (hQb ω) (hDb ω) (abs_nonneg _) hB0
  have i5 : Integrable h₅ P := integrable_of_bound
    (((hQ.mul ((hT.sub_const _).pow_const 2)).mul ((hT.const_mul 2).add_const _)).div
      (hT.pow_const 2)) (B * n ^ 2 * (3 * n)) fun ω => by
      simp only [hh₅]
      have hT1 : 1 ≤ T ω ^ 2 := by nlinarith [hTm ω]
      rw [abs_div, abs_of_pos (pow_pos (hT0 ω) 2), div_le_iff₀ (pow_pos (hT0 ω) 2), abs_mul,
        abs_mul, abs_pow, abs_of_pos (by linarith [hT0 ω] : 0 < 2 * T ω + Ts)]
      have h1 : |Q ω| * |T ω - Ts| ^ 2 * (2 * T ω + Ts) ≤ B * n ^ 2 * (3 * n) :=
        mul_le_mul (mul_le_mul (hQb ω) (pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2)
          (by positivity) hB0) (by linarith [hTn ω]) (by linarith [hT0 ω]) (by positivity)
      calc |Q ω| * |T ω - Ts| ^ 2 * (2 * T ω + Ts) ≤ B * n ^ 2 * (3 * n) := h1
        _ = B * n ^ 2 * (3 * n) * 1 := by ring
        _ ≤ B * n ^ 2 * (3 * n) * T ω ^ 2 :=
            mul_le_mul_of_nonneg_left hT1 (by positivity)
  have iT : Integrable (fun ω => 1 / T ω) P := integrable_of_bound (measurable_const.div hT) 1
    fun ω => by
      rw [abs_of_pos (one_div_pos.2 (hT0 ω)), div_le_one (hT0 ω)]
      linarith [hTm ω]
  have iQT : Integrable (fun ω => Q ω / T ω ^ 2) P := integrable_of_bound
    (hQ.div (hT.pow_const 2)) B fun ω => by
      have hT1 : 1 ≤ T ω ^ 2 := by nlinarith [hTm ω]
      rw [abs_div, abs_of_pos (pow_pos (hT0 ω) 2), div_le_iff₀ (pow_pos (hT0 ω) 2)]
      nlinarith [hQb ω, abs_nonneg (Q ω)]
  -- Integrating the expansion.
  have hint : σ * ∫ ω, 1 / T ω ∂P + ∫ ω, Q ω / T ω ^ 2 ∂P - σ / Ts =
      -(σ / Ts ^ 2) * ∫ ω, h₁ ω ∂P + σ / Ts ^ 2 * ∫ ω, h₂ ω ∂P +
        -(2 / Ts ^ 3) * ∫ ω, h₄ ω ∂P + 1 / Ts ^ 3 * ∫ ω, h₅ ω ∂P := by
    rw [← integral_const_mul, ← integral_add (iT.const_mul _) iQT]
    have j1 : Integrable (fun ω => -(σ / Ts ^ 2) * h₁ ω) P := i1.const_mul _
    have j2 : Integrable (fun ω => σ / Ts ^ 2 * h₂ ω) P := i2.const_mul _
    have j3 : Integrable (fun ω => 1 / Ts ^ 2 * Q ω) P := iQ.const_mul _
    have j4 : Integrable (fun ω => -(2 / Ts ^ 3) * h₄ ω) P := i4.const_mul _
    have j5 : Integrable (fun ω => 1 / Ts ^ 3 * h₅ ω) P := i5.const_mul _
    have j12 : Integrable (fun ω => -(σ / Ts ^ 2) * h₁ ω + σ / Ts ^ 2 * h₂ ω) P := j1.add j2
    have j123 : Integrable (fun ω => -(σ / Ts ^ 2) * h₁ ω + σ / Ts ^ 2 * h₂ ω +
        1 / Ts ^ 2 * Q ω) P := j12.add j3
    have j1234 : Integrable (fun ω => -(σ / Ts ^ 2) * h₁ ω + σ / Ts ^ 2 * h₂ ω +
        1 / Ts ^ 2 * Q ω + -(2 / Ts ^ 3) * h₄ ω) P := j123.add j4
    have j12345 : Integrable (fun ω => -(σ / Ts ^ 2) * h₁ ω + σ / Ts ^ 2 * h₂ ω +
        1 / Ts ^ 2 * Q ω + -(2 / Ts ^ 3) * h₄ ω + 1 / Ts ^ 3 * h₅ ω) P := j1234.add j5
    have e : ∫ ω, σ * (1 / T ω) + Q ω / T ω ^ 2 ∂P = σ / Ts + ∫ ω, (-(σ / Ts ^ 2) * h₁ ω +
        σ / Ts ^ 2 * h₂ ω + 1 / Ts ^ 2 * Q ω + -(2 / Ts ^ 3) * h₄ ω + 1 / Ts ^ 3 * h₅ ω) ∂P := by
      simp only [hpt]
      rw [integral_add (integrable_const _) j12345, integral_const]
      simp
    rw [e, integral_add j1234 j5, integral_add j123 j4, integral_add j12 j3, integral_add j1 j2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hQ0]
    ring
  rw [hint]
  -- Bounding the four terms.
  have b2 : 0 ≤ ∫ ω, h₂ ω ∂P ∧ ∫ ω, h₂ ω ∂P ≤ (∫ ω, (T ω - Ts) ^ 2 ∂P) / m := by
    refine ⟨integral_nonneg fun ω => div_nonneg (sq_nonneg _) (hT0 ω).le, ?_⟩
    rw [← integral_div]
    refine integral_mono i2 ((integrable_of_bound ((hT.sub_const _).pow_const 2) (n ^ 2)
      fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2).div_const _)
      fun ω => ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (hTm ω)
  have b5 : |∫ ω, h₅ ω ∂P| ≤ 3 * n * (∫ ω, |Q ω| * (T ω - Ts) ^ 2 ∂P) / m ^ 2 := by
    refine (abs_integral_le_integral_abs).trans ?_
    have iQD : Integrable (fun ω => |Q ω| * (T ω - Ts) ^ 2) P :=
      integrable_of_bound ((continuous_abs.measurable.comp hQ).mul
        ((hT.sub_const _).pow_const 2)) (B * n ^ 2) fun ω => by
        rw [abs_mul, abs_abs, abs_pow]
        exact mul_le_mul (hQb ω) (pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2) (by positivity) hB0
    rw [mul_div_assoc, ← integral_div, ← integral_const_mul]
    refine integral_mono i5.abs (iQD.div_const _ |>.const_mul _) fun ω => ?_
    simp only [hh₅]
    have hm2 : m ^ 2 ≤ T ω ^ 2 := pow_le_pow_left₀ (by linarith) (hTm ω) 2
    rw [abs_div, abs_of_pos (pow_pos (hT0 ω) 2), abs_mul, abs_mul,
      abs_of_pos (by linarith [hT0 ω] : 0 < 2 * T ω + Ts), abs_pow, sq_abs]
    rw [div_le_iff₀ (pow_pos (hT0 ω) 2)]
    have h1 : 2 * T ω + Ts ≤ 3 * n := by linarith [hTn ω]
    have h2 : 0 ≤ |Q ω| * (T ω - Ts) ^ 2 := by positivity
    calc |Q ω| * (T ω - Ts) ^ 2 * (2 * T ω + Ts) ≤ |Q ω| * (T ω - Ts) ^ 2 * (3 * n) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = 3 * n * (|Q ω| * (T ω - Ts) ^ 2 / m ^ 2) * m ^ 2 := by
          field_simp
      _ ≤ 3 * n * (|Q ω| * (T ω - Ts) ^ 2 / m ^ 2) * T ω ^ 2 :=
          mul_le_mul_of_nonneg_left hm2 (by positivity)
  have hTs2 : 0 < Ts ^ 2 := pow_pos hTs 2
  have hTs3 : 0 < Ts ^ 3 := pow_pos hTs 3
  have t1 : |-(σ / Ts ^ 2) * ∫ ω, h₁ ω ∂P| = σ * |∫ ω, (T ω - Ts) ∂P| / Ts ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hσ0 hTs2.le)]
    ring
  have t2 : |σ / Ts ^ 2 * ∫ ω, h₂ ω ∂P| ≤ σ * (∫ ω, (T ω - Ts) ^ 2 ∂P) / (m * Ts ^ 2) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hσ0 hTs2.le), abs_of_nonneg b2.1]
    calc σ / Ts ^ 2 * ∫ ω, h₂ ω ∂P ≤ σ / Ts ^ 2 * ((∫ ω, (T ω - Ts) ^ 2 ∂P) / m) :=
          mul_le_mul_of_nonneg_left b2.2 (div_nonneg hσ0 hTs2.le)
      _ = _ := by field_simp
  have t4 : |-(2 / Ts ^ 3) * ∫ ω, h₄ ω ∂P| = 2 * |∫ ω, Q ω * (T ω - Ts) ∂P| / Ts ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_pos (div_pos two_pos hTs3)]
    ring
  have t5 : |1 / Ts ^ 3 * ∫ ω, h₅ ω ∂P| ≤
      3 * n * (∫ ω, |Q ω| * (T ω - Ts) ^ 2 ∂P) / (m ^ 2 * Ts ^ 3) := by
    rw [abs_mul, abs_of_pos (one_div_pos.2 hTs3)]
    calc 1 / Ts ^ 3 * |∫ ω, h₅ ω ∂P| ≤
          1 / Ts ^ 3 * (3 * n * (∫ ω, |Q ω| * (T ω - Ts) ^ 2 ∂P) / m ^ 2) :=
          mul_le_mul_of_nonneg_left b5 (one_div_pos.2 hTs3).le
      _ = _ := by field_simp
  calc |-(σ / Ts ^ 2) * ∫ ω, h₁ ω ∂P + σ / Ts ^ 2 * ∫ ω, h₂ ω ∂P +
        -(2 / Ts ^ 3) * ∫ ω, h₄ ω ∂P + 1 / Ts ^ 3 * ∫ ω, h₅ ω ∂P|
      ≤ |-(σ / Ts ^ 2) * ∫ ω, h₁ ω ∂P| + |σ / Ts ^ 2 * ∫ ω, h₂ ω ∂P| +
        |-(2 / Ts ^ 3) * ∫ ω, h₄ ω ∂P| + |1 / Ts ^ 3 * ∫ ω, h₅ ω ∂P| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by rw [t1, t4]; linarith [t2, t5]

/-! ### The moments of the allocation -/

-- The allocation is a measurable function of the two variance estimates.
omit mΩ in
private lemma measurable_alloc {mΩ' : MeasurableSpace Ω} (n m : ℕ) {f g : Ω → ℝ}
    (hf : Measurable[mΩ'] f) (hg : Measurable[mΩ'] g) :
    Measurable[mΩ'] (fun ω => alloc n m (f ω) (g ω)) := by
  have hr : Measurable[mΩ'] (fun ω => ratio (f ω) (g ω)) := by
    unfold ratio
    exact Measurable.ite (measurableSet_eq_fun (hf.add hg) measurable_const) measurable_const
      (hf.div (hf.add hg))
  have h1 : Measurable[mΩ'] (fun ω => ⌊(n : ℝ) * ratio (f ω) (g ω) + 1 / 2⌋₊) :=
    ((hr.const_mul _).add_const _).nat_floor
  exact (measurable_from_nat (f := fun t : ℕ => max m (min (n - m) t))).comp h1

-- The constant `K₃` of the deviation of the allocation.
private noncomputable def cK3 (β κ : ℝ) : ℝ :=
  (2 * β ^ 3 + 4 * β ^ 2) + (1 + 6 * β ^ 2) * (2 * β ^ 2 + 2 * β) ^ 2 / κ ^ 2

-- The constant `K₄ = β² + 6 K₃` of the deviation of the allocation.
private noncomputable def cK4 (β κ : ℝ) : ℝ := β ^ 2 + 6 * cK3 β κ

-- The error `v_k - σ_k²` of the variance estimate of arm `k`.
private noncomputable def cZ (x : Fin 2 → ℕ → Ω → ℝ) (σ2 : Fin 2 → ℝ) (m : ℕ) (k : Fin 2)
    (ω : Ω) : ℝ :=
  cV x m k ω - σ2 k

-- The total error `w = |v₀ - σ₀²| + |v₁ - σ₁²|` of the variance estimates.
private noncomputable def cW (x : Fin 2 → ℕ → Ω → ℝ) (σ2 : Fin 2 → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  |cZ x σ2 m 0 ω| + |cZ x σ2 m 1 ω|

-- The linear part `U = σ₁² (v₀ - σ₀²) - σ₀² (v₁ - σ₁²)` of the error of the share.
private noncomputable def cU (x : Fin 2 → ℕ → Ω → ℝ) (σ2 : Fin 2 → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  σ2 1 * cZ x σ2 m 0 ω - σ2 0 * cZ x σ2 m 1 ω

-- The centred square `Q_k = S_k² - m σ_k²` of the first stage of arm `k`.
private def cQ (x : Fin 2 → ℕ → Ω → ℝ) (μ σ2 : Fin 2 → ℝ) (m : ℕ) (k : Fin 2) (ω : Ω) : ℝ :=
  cS x μ m k ω ^ 2 - m * σ2 k

-- The deviation `D = T - n λ` of the allocation of the first arm.
private noncomputable def cD (x : Fin 2 → ℕ → Ω → ℝ) (σ2 : Fin 2 → ℝ) (n m : ℕ) (ω : Ω) : ℝ :=
  (alloc n m (cV x m 0 ω) (cV x m 1 ω) : ℝ) - n * (σ2 0 / (σ2 0 + σ2 1))

section Allocation

variable [IsProbabilityMeasure P] {x : Fin 2 → ℕ → Ω → ℝ} {μ σ2 : Fin 2 → ℝ}
  (hx : ∀ k i, Measurable (x k i)) (hind : iIndepFun (fun p : Fin 2 × ℕ => x p.1 p.2) P)
  (hx01 : ∀ k i ω, x k i ω ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ k i, ∫ ω, x k i ω ∂P = μ k)
  (hσ : ∀ k i, ∫ ω, (x k i ω - μ k) ^ 2 ∂P = σ2 k)

include hx hind hx01 hμ hσ in
-- The facts behind the moments of the deviation of the allocation: the deterministic bounds
-- on `D`, `E w² ≤ 8004 / m`, `E U = 0`, `E |Q_k| ≤ 2 m`, `E [|Q_k| w²] ≤ 32002`,
-- `|E [Q_k U]| ≤ 10`, measurability and bounds.
private lemma alloc_prelim {θ κ β : ℝ} {m n : ℕ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hSS0 : 0 < σ2 0 + σ2 1) (hβ : 1 ≤ β * (σ2 0 + σ2 1))
    (hl₀ : θ + κ ≤ σ2 0 / (σ2 0 + σ2 1)) (hl₁ : θ + κ ≤ σ2 1 / (σ2 0 + σ2 1))
    (hm : 2 ≤ m) (hmθ : (m : ℝ) ≤ θ * n) (hmθ' : θ * n ≤ 2 * m) (hmn : m ≤ n - m) :
    (∀ ω, |cD x σ2 n m ω - n * cU x σ2 m ω / (σ2 0 + σ2 1) ^ 2| ≤
        1 / 2 + cK3 β κ * n * cW x σ2 m ω ^ 2 ∧
      |cD x σ2 n m ω| ≤ 1 / 2 + cK4 β κ * n * cW x σ2 m ω) ∧
    ∫ ω, cW x σ2 m ω ^ 2 ∂P ≤ 8004 / m ∧ ∫ ω, cU x σ2 m ω ∂P = 0 ∧
    (∀ k, ∫ ω, |cQ x μ σ2 m k ω| ∂P ≤ 2 * m) ∧
    (∀ k, ∫ ω, |cQ x μ σ2 m k ω| * cW x σ2 m ω ^ 2 ∂P ≤ 32002) ∧
    (∀ k, |∫ ω, cQ x μ σ2 m k ω * cU x σ2 m ω ∂P| ≤ 10) ∧
    Measurable (cD x σ2 n m) ∧ Measurable (cU x σ2 m) ∧ Measurable (cW x σ2 m) ∧
    (∀ k, Measurable (cQ x μ σ2 m k)) ∧ (∀ ω, |cD x σ2 n m ω| ≤ n) ∧
    (∀ ω, |cU x σ2 m ω| ≤ 4) ∧ (∀ ω, 0 ≤ cW x σ2 m ω ∧ cW x σ2 m ω ≤ 4) ∧
    (∀ k ω, |cQ x μ σ2 m k ω| ≤ m ^ 2 + m) := by
  set SS := σ2 0 + σ2 1 with hSS
  set K₃ := cK3 β κ with hK₃
  set K₄ := cK4 β κ with hK₄
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) * m ≤ n := by
      have h := Nat.add_le_of_le_sub (by omega) hmn
      exact_mod_cast (by omega : 2 * m ≤ n)
    linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : (2 : ℝ) * m ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
    linarith
  have hnm : (n : ℝ) / m ≤ 2 / θ := by
    rw [div_le_div_iff₀ hm0 hθ]
    linarith
  have hβ0 : 0 < β := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hSS0.le
    linarith
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃, cK3]; positivity
  have hK₄0 : 0 ≤ K₄ := by rw [hK₄, cK4]; positivity
  -- The facts on each arm.
  have hσm : ∀ k, 0 ≤ σ2 k ∧ σ2 k ≤ 1 := fun k => var_mem hx01 hμ hσ k
  have hV := fun k => var_moments hx hind hx01 hμ hσ k hm
  have hC := fun k => cov_moments hx hind hx01 hμ hσ k hm
  have hS := fun k => stage_moments hx hind hx01 hμ hσ k m
  set Z : Fin 2 → Ω → ℝ := fun k ω => cV x m k ω - σ2 k with hZ
  set w : Ω → ℝ := fun ω => |Z 0 ω| + |Z 1 ω| with hw
  set U : Ω → ℝ := fun ω => σ2 1 * Z 0 ω - σ2 0 * Z 1 ω with hU
  set T : Ω → ℝ := fun ω => (alloc n m (cV x m 0 ω) (cV x m 1 ω) : ℝ) with hT
  set D : Ω → ℝ := fun ω => T ω - n * (σ2 0 / SS) with hD
  set Q : Fin 2 → Ω → ℝ := fun k ω => cS x μ m k ω ^ 2 - m * σ2 k with hQ
  -- Measurability.
  have hVmeas : ∀ k, Measurable (cV x m k) := fun k => (hV k).1.mono (sig_le hx _) le_rfl
  have hZmeas : ∀ k, Measurable (Z k) := fun k => (hVmeas k).sub_const _
  have hwmeas : Measurable w := by
    have h0 : Measurable (fun ω => |Z 0 ω|) := continuous_abs.measurable.comp (hZmeas 0)
    have h1 : Measurable (fun ω => |Z 1 ω|) := continuous_abs.measurable.comp (hZmeas 1)
    exact h0.add h1
  have hUmeas : Measurable U := ((hZmeas 0).const_mul _).sub ((hZmeas 1).const_mul _)
  have hTmeas : Measurable T :=
    (measurable_from_nat (f := fun t : ℕ => (t : ℝ))).comp
      (measurable_alloc n m (hVmeas 0) (hVmeas 1))
  have hDmeas : Measurable D := hTmeas.sub_const _
  have hQmeas : ∀ k, Measurable (Q k) := fun k =>
    (((hS k).1.mono (sig_le hx _) le_rfl).pow_const 2).sub_const _
  -- Bounds.
  have hZb : ∀ k ω, |Z k ω| ≤ 2 := fun k ω => abs_le.2
    ⟨by linarith [((hV k).2.1 ω).1, (hσm k).2], by linarith [((hV k).2.1 ω).2, (hσm k).1]⟩
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => by positivity
  have hwb : ∀ ω, w ω ≤ 4 := fun ω => by linarith [hZb 0 ω, hZb 1 ω]
  have hQb : ∀ k ω, |Q k ω| ≤ m ^ 2 + m := fun k ω => by
    have h1 : cS x μ m k ω ^ 2 ≤ m ^ 2 := by
      have := (hS k).2.1 ω
      nlinarith [abs_nonneg (cS x μ m k ω), sq_abs (cS x μ m k ω)]
    have h2 : (m : ℝ) * σ2 k ≤ m := mul_le_of_le_one_right hm0.le (hσm k).2
    have h3 : 0 ≤ (m : ℝ) * σ2 k := mul_nonneg hm0.le (hσm k).1
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (cS x μ m k ω)], by linarith⟩
  have hlam0 : 0 ≤ σ2 0 / SS := div_nonneg (hσm 0).1 hSS0.le
  have hlam1 : σ2 0 / SS ≤ 1 := (div_le_one hSS0).2 (by linarith [(hσm 1).1])
  have hTb : ∀ ω, 0 ≤ T ω ∧ T ω ≤ n := fun ω => by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have := (alloc_facts hmn _ _ ((hV 0).2.1 ω).1 ((hV 1).2.1 ω).1).2.1
    have h : (alloc n m (cV x m 0 ω) (cV x m 1 ω) : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_sub (by omega)] at h
    change (alloc n m (cV x m 0 ω) (cV x m 1 ω) : ℝ) ≤ n
    linarith
  have hDb : ∀ ω, |D ω| ≤ n := fun ω => by
    have h1 := mul_le_of_le_one_right hn0.le hlam1
    have h2 := mul_nonneg hn0.le hlam0
    exact abs_le.2 ⟨by linarith [(hTb ω).1], by linarith [(hTb ω).2]⟩
  -- The deterministic bounds on the deviation.
  have hDB : ∀ ω, |D ω - n * U ω / SS ^ 2| ≤ 1 / 2 + K₃ * n * w ω ^ 2 ∧
      |D ω| ≤ 1 / 2 + K₄ * n * w ω := fun ω => by
    have h := D_bounds (n := n) (m := m) (θ := θ) (κ := κ) (β := β) ((hV 0).2.1 ω).1
      ((hV 1).2.1 ω).1 ((hV 0).2.1 ω).2 ((hV 1).2.1 ω).2 (hσm 0).1 (hσm 1).1 (hσm 0).2
      (hσm 1).2 hSS0 hβ hκ hl₀ hl₁ hmθ hmn
    rw [hK₄, cK4, hK₃, cK3]
    exact h
  -- Integrability.
  have iZ2 : ∀ k, Integrable (fun ω => Z k ω ^ 2) P := fun k =>
    integrable_of_bound ((hZmeas k).pow_const 2) 4 fun ω => by
      rw [abs_pow]
      calc |Z k ω| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hZb k ω) 2
        _ = 4 := by norm_num
  have iZ4 : ∀ k, Integrable (fun ω => Z k ω ^ 4) P := fun k =>
    integrable_of_bound ((hZmeas k).pow_const 4) 16 fun ω => by
      rw [abs_pow]
      calc |Z k ω| ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hZb k ω) 4
        _ = 16 := by norm_num
  have iw2 : Integrable (fun ω => w ω ^ 2) P :=
    integrable_of_bound (hwmeas.pow_const 2) 16 fun ω => by
      rw [abs_pow, abs_of_nonneg (hw0 ω)]
      calc w ω ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (hw0 ω) (hwb ω) 2
        _ = 16 := by norm_num
  have iQ2 : ∀ k, Integrable (fun ω => Q k ω ^ 2) P := fun k =>
    integrable_of_bound ((hQmeas k).pow_const 2) ((m ^ 2 + m) ^ 2) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hQb k ω) 2
  have iQa : ∀ k, Integrable (fun ω => |Q k ω|) P := fun k =>
    integrable_of_bound (continuous_abs.measurable.comp (hQmeas k)) (m ^ 2 + m) fun ω => by
      rw [abs_abs]; exact hQb k ω
  have iQw : ∀ k, Integrable (fun ω => |Q k ω| * w ω ^ 2) P := fun k =>
    integrable_of_bound ((continuous_abs.measurable.comp (hQmeas k)).mul (hwmeas.pow_const 2))
      ((m ^ 2 + m) * 16) fun ω => by
      rw [abs_mul, abs_abs, abs_pow, abs_of_nonneg (hw0 ω)]
      exact mul_le_mul (hQb k ω) (by nlinarith [hwb ω, hw0 ω]) (by positivity) (by positivity)
  -- Moments of `w`.
  have hw2 : ∫ ω, w ω ^ 2 ∂P ≤ 8004 / m := by
    have j : Integrable (fun ω => 2 * Z 0 ω ^ 2 + 2 * Z 1 ω ^ 2) P :=
      ((iZ2 0).const_mul 2).add ((iZ2 1).const_mul 2)
    have h := integral_mono iw2 j fun ω => by
      change (|Z 0 ω| + |Z 1 ω|) ^ 2 ≤ 2 * Z 0 ω ^ 2 + 2 * Z 1 ω ^ 2
      nlinarith [sq_nonneg (|Z 0 ω| - |Z 1 ω|), sq_abs (Z 0 ω), sq_abs (Z 1 ω)]
    rw [integral_add ((iZ2 0).const_mul 2) ((iZ2 1).const_mul 2), integral_const_mul,
      integral_const_mul] at h
    have h0 : ∫ ω, Z 0 ω ^ 2 ∂P ≤ 2001 / m := (hV 0).2.2.2.2.2
    have h1 : ∫ ω, Z 1 ω ^ 2 ∂P ≤ 2001 / m := (hV 1).2.2.2.2.2
    have e : (8004 : ℝ) / m = 2 * (2001 / m) + 2 * (2001 / m) := by ring
    linarith
  have hw4 : ∫ ω, w ω ^ 4 ∂P ≤ 64000 / m ^ 2 := by
    have iw4 : Integrable (fun ω => w ω ^ 4) P :=
      integrable_of_bound (hwmeas.pow_const 4) 256 fun ω => by
        rw [abs_pow, abs_of_nonneg (hw0 ω)]
        calc w ω ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ (hw0 ω) (hwb ω) 4
          _ = 256 := by norm_num
    have j : Integrable (fun ω => 8 * (Z 0 ω ^ 4 + Z 1 ω ^ 4)) P :=
      ((iZ4 0).add (iZ4 1)).const_mul 8
    have h := integral_mono iw4 j fun ω => by
      change (|Z 0 ω| + |Z 1 ω|) ^ 4 ≤ 8 * (Z 0 ω ^ 4 + Z 1 ω ^ 4)
      have := add_pow_four_le (|Z 0 ω|) (|Z 1 ω|)
      rwa [pow_abs, pow_abs, abs_of_nonneg (by positivity : 0 ≤ Z 0 ω ^ 4),
        abs_of_nonneg (by positivity : 0 ≤ Z 1 ω ^ 4)] at this
    rw [integral_const_mul, integral_add (iZ4 0) (iZ4 1)] at h
    have h0 : ∫ ω, Z 0 ω ^ 4 ∂P ≤ 4000 / m ^ 2 := (hV 0).2.2.2.2.1
    have h1 : ∫ ω, Z 1 ω ^ 4 ∂P ≤ 4000 / m ^ 2 := (hV 1).2.2.2.2.1
    have e : (64000 : ℝ) / m ^ 2 = 8 * (4000 / m ^ 2 + 4000 / m ^ 2) := by ring
    linarith
  -- `E U = 0`.
  have hZ0 : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k => by
    change ∫ ω, (cV x m k ω - σ2 k) ∂P = 0
    rw [integral_sub (integrable_of_bound (hVmeas k) 2 fun ω => by
      rw [abs_of_nonneg ((hV k).2.1 ω).1]; exact ((hV k).2.1 ω).2) (integrable_const _),
      (hV k).2.2.2.1, integral_const]
    simp
  have iZ : ∀ k, Integrable (Z k) P := fun k => integrable_of_bound (hZmeas k) 2 (hZb k)
  -- `E |Q| ≤ 2 m` and `E [|Q| w²] ≤ 32002`.
  have hQa : ∀ k, ∫ ω, |Q k ω| ∂P ≤ 2 * m := fun k => by
    have j : Integrable (fun ω => (Q k ω ^ 2 / m + m) / 2) P :=
      (((iQ2 k).div_const _).add (integrable_const _)).div_const _
    have h := integral_mono (iQa k) j fun ω => by
      change |Q k ω| ≤ (Q k ω ^ 2 / m + m) / 2
      rw [le_div_iff₀ two_pos, div_add' _ _ _ hm0.ne', le_div_iff₀ hm0]
      nlinarith [sq_nonneg (|Q k ω| - m), sq_abs (Q k ω)]
    rw [integral_div, integral_add ((iQ2 k).div_const _) (integrable_const _), integral_div,
      integral_const] at h
    simp only [probReal_univ, one_smul] at h
    have hq : ∫ ω, Q k ω ^ 2 ∂P ≤ 3 * m ^ 2 := (hC k).2.1
    have : (∫ ω, Q k ω ^ 2 ∂P) / m ≤ 3 * m := by
      rw [div_le_iff₀ hm0]; nlinarith
    linarith
  have hQw : ∀ k, ∫ ω, |Q k ω| * w ω ^ 2 ∂P ≤ 32002 := fun k => by
    have iw4 : Integrable (fun ω => w ω ^ 4) P :=
      integrable_of_bound (hwmeas.pow_const 4) 256 fun ω => by
        rw [abs_pow, abs_of_nonneg (hw0 ω)]
        calc w ω ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ (hw0 ω) (hwb ω) 4
          _ = 256 := by norm_num
    have j : Integrable (fun ω => (Q k ω ^ 2 / m ^ 2 + m ^ 2 * w ω ^ 4) / 2) P :=
      (((iQ2 k).div_const _).add (iw4.const_mul _)).div_const _
    have h := integral_mono (iQw k) j fun ω => by
      change |Q k ω| * w ω ^ 2 ≤ (Q k ω ^ 2 / m ^ 2 + m ^ 2 * w ω ^ 4) / 2
      have hm2' : (0 : ℝ) < m ^ 2 := by positivity
      have e : (Q k ω ^ 2 / m ^ 2 + m ^ 2 * w ω ^ 4) / 2 =
          ((|Q k ω| / m) ^ 2 + (m * w ω ^ 2) ^ 2) / 2 := by
        rw [div_pow, sq_abs]; ring
      have e2 : (|Q k ω| / m) * (m * w ω ^ 2) = |Q k ω| * w ω ^ 2 := by
        field_simp
      rw [e, ← e2]
      have := two_mul_le_add_sq (|Q k ω| / m) (m * w ω ^ 2)
      linarith
    rw [integral_div, integral_add ((iQ2 k).div_const _) (iw4.const_mul _), integral_div,
      integral_const_mul] at h
    have hq : ∫ ω, Q k ω ^ 2 ∂P ≤ 3 * m ^ 2 := (hC k).2.1
    have h1 : (∫ ω, Q k ω ^ 2 ∂P) / m ^ 2 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : (m : ℝ) ^ 2 * ∫ ω, w ω ^ 4 ∂P ≤ 64000 := by
      have := mul_le_mul_of_nonneg_left hw4 (by positivity : (0 : ℝ) ≤ m ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  -- `|E [Q_k U]| ≤ 10`.
  have hUb : ∀ ω, |U ω| ≤ 4 := fun ω => by
    have h0 := hZb 0 ω
    have h1 := hZb 1 ω
    calc |U ω| ≤ |σ2 1 * Z 0 ω| + |σ2 0 * Z 1 ω| := abs_sub _ _
      _ = σ2 1 * |Z 0 ω| + σ2 0 * |Z 1 ω| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hσm 1).1, abs_of_nonneg (hσm 0).1]
      _ ≤ 1 * 2 + 1 * 2 := add_le_add (mul_le_mul (hσm 1).2 h0 (abs_nonneg _) zero_le_one)
          (mul_le_mul (hσm 0).2 h1 (abs_nonneg _) zero_le_one)
      _ = 4 := by norm_num
  have iQZ : ∀ k k', Integrable (fun ω => Q k ω * Z k' ω) P := fun k k' =>
    integrable_of_bound ((hQmeas k).mul (hZmeas k')) ((m ^ 2 + m) * 2) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hQb k ω) (hZb k' ω) (abs_nonneg _) (by positivity)
  have hcross : ∀ k k', k ≠ k' → ∫ ω, Q k ω * Z k' ω ∂P = 0 := fun k k' hkk => by
    have hdisj : Disjoint {p : Fin 2 × ℕ | p.1 = k ∧ p.2 < m} {p | p.1 = k' ∧ p.2 < m} := by
      rw [Set.disjoint_left]
      rintro p ⟨h1, -⟩ ⟨h2, -⟩
      exact hkk (h1.symm.trans h2)
    rw [integral_mul_of_disjoint hx hind hdisj (((hS k).1.pow_const 2).sub_const _)
      ((hV k').1.sub_const _)]
    have h0 : ∫ ω, Q k ω ∂P = 0 := (hC k).1
    rw [h0, zero_mul]
  have hQU : ∀ k, |∫ ω, Q k ω * U ω ∂P| ≤ 10 := fun k => by
    have e : ∫ ω, Q k ω * U ω ∂P =
        σ2 1 * ∫ ω, Q k ω * Z 0 ω ∂P - σ2 0 * ∫ ω, Q k ω * Z 1 ω ∂P := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((iQZ k 0).const_mul _)
        ((iQZ k 1).const_mul _)]
      congr 1
      funext ω
      simp only [hU]
      ring
    rw [e]
    have hc : ∀ k, |∫ ω, Q k ω * Z k ω ∂P| ≤ 10 := fun k => (hC k).2.2
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hcross 0 1 (by decide), mul_zero, sub_zero, abs_mul, abs_of_nonneg (hσm 1).1]
      calc σ2 1 * |∫ ω, Q 0 ω * Z 0 ω ∂P| ≤ 1 * 10 :=
            mul_le_mul (hσm 1).2 (hc 0) (abs_nonneg _) zero_le_one
        _ = 10 := by norm_num
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hcross 1 0 (by decide), mul_zero, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (hσm 0).1]
      calc σ2 0 * |∫ ω, Q 1 ω * Z 1 ω ∂P| ≤ 1 * 10 :=
            mul_le_mul (hσm 0).2 (hc 1) (abs_nonneg _) zero_le_one
        _ = 10 := by norm_num
  have hU0 : ∫ ω, U ω ∂P = 0 := by
    change ∫ ω, (σ2 1 * Z 0 ω - σ2 0 * Z 1 ω) ∂P = 0
    rw [integral_sub ((iZ 0).const_mul _) ((iZ 1).const_mul _), integral_const_mul,
      integral_const_mul, hZ0, hZ0]
    ring
  exact ⟨hDB, hw2, hU0, hQa, hQw, hQU, hDmeas, hUmeas, hwmeas, hQmeas, hDb, hUb,
    fun ω => ⟨hw0 ω, hwb ω⟩, hQb⟩

include hx hind hx01 hμ hσ in
-- The moments of the deviation `D = T - n λ` of the allocation of the first arm, with
-- `Q_k = S_k² - m σ_k²`: `|E D| ≤ 1/2 + 16008 K₃ / θ`, `E D² ≤ (1/2 + 32016 K₄² / θ) n`,
-- `|E [Q_k D]| ≤ (10 β² + 1 + 32002 K₃) n` and `E [|Q_k| D²] ≤ (1 + 64004 K₄²) n²`.
private lemma alloc_moments {θ κ β : ℝ} {m n : ℕ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hSS0 : 0 < σ2 0 + σ2 1) (hβ : 1 ≤ β * (σ2 0 + σ2 1))
    (hl₀ : θ + κ ≤ σ2 0 / (σ2 0 + σ2 1)) (hl₁ : θ + κ ≤ σ2 1 / (σ2 0 + σ2 1))
    (hm : 2 ≤ m) (hmθ : (m : ℝ) ≤ θ * n) (hmθ' : θ * n ≤ 2 * m) (hmn : m ≤ n - m) :
    |∫ ω, cD x σ2 n m ω ∂P| ≤ 1 / 2 + 16008 * cK3 β κ / θ ∧
    ∫ ω, cD x σ2 n m ω ^ 2 ∂P ≤ (1 / 2 + 32016 * cK4 β κ ^ 2 / θ) * n ∧
    ∀ k, |∫ ω, cQ x μ σ2 m k ω * cD x σ2 n m ω ∂P| ≤ (10 * β ^ 2 + 1 + 32002 * cK3 β κ) * n ∧
      ∫ ω, |cQ x μ σ2 m k ω| * cD x σ2 n m ω ^ 2 ∂P ≤ (1 + 64004 * cK4 β κ ^ 2) * n ^ 2 := by
  obtain ⟨hDB, hw2, hU0, hQa, hQw, hQU, hDmeas, hUmeas, hwmeas, hQmeas, hDb, hUb, hwb', hQb⟩ :=
    alloc_prelim (P := P) hx hind hx01 hμ hσ hθ hκ hSS0 hβ hl₀ hl₁ hm hmθ hmθ' hmn
  set SS := σ2 0 + σ2 1 with hSS
  set K₃ := cK3 β κ with hK₃
  set K₄ := cK4 β κ with hK₄
  set D := cD x σ2 n m with hD
  set U := cU x σ2 m with hU
  set w := cW x σ2 m with hw
  set Q := cQ x μ σ2 m with hQ
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) * m ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
    linarith
  have hnm : (n : ℝ) / m ≤ 2 / θ := by
    rw [div_le_div_iff₀ hm0 hθ]
    linarith
  have hβ0 : 0 < β := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hSS0.le
    linarith
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃, cK3]; positivity
  have hK₄0 : 0 ≤ K₄ := by rw [hK₄, cK4]; positivity
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => (hwb' ω).1
  have hwb : ∀ ω, w ω ≤ 4 := fun ω => (hwb' ω).2
  have iw2 : Integrable (fun ω => w ω ^ 2) P :=
    integrable_of_bound (hwmeas.pow_const 2) 16 fun ω => by
      rw [abs_pow, abs_of_nonneg (hw0 ω)]
      calc w ω ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (hw0 ω) (hwb ω) 2
        _ = 16 := by norm_num
  have iQa : ∀ k, Integrable (fun ω => |Q k ω|) P := fun k =>
    integrable_of_bound (continuous_abs.measurable.comp (hQmeas k)) (m ^ 2 + m) fun ω => by
      rw [abs_abs]; exact hQb k ω
  have iQw : ∀ k, Integrable (fun ω => |Q k ω| * w ω ^ 2) P := fun k =>
    integrable_of_bound ((continuous_abs.measurable.comp (hQmeas k)).mul (hwmeas.pow_const 2))
      ((m ^ 2 + m) * 16) fun ω => by
      rw [abs_mul, abs_abs, abs_pow, abs_of_nonneg (hw0 ω)]
      exact mul_le_mul (hQb k ω) (by nlinarith [hwb ω, hw0 ω]) (by positivity) (by positivity)
  -- The four moments.
  have hSS2 : 0 < SS ^ 2 := pow_pos hSS0 2
  have hiSS : 1 / SS ^ 2 ≤ β ^ 2 := by
    rw [div_le_iff₀ hSS2, ← mul_pow]
    exact one_le_pow₀ hβ
  have iD : Integrable D P := integrable_of_bound hDmeas n hDb
  have iU : Integrable U P := integrable_of_bound hUmeas 4 hUb
  have iE : Integrable (fun ω => D ω - n * U ω / SS ^ 2) P := iD.sub ((iU.const_mul _).div_const _)
  have hnm8 : (n : ℝ) * (8004 / m) ≤ 16008 / θ := by
    have : (n : ℝ) * (8004 / m) = 8004 * (n / m) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hnm (by norm_num : (0 : ℝ) ≤ 8004)
    linarith [show (8004 : ℝ) * (2 / θ) = 16008 / θ by ring]
  have hKw : ∀ K : ℝ, 0 ≤ K → K * n * ∫ ω, w ω ^ 2 ∂P ≤ K * (16008 / θ) := fun K hK => by
    have h1 := mul_le_mul_of_nonneg_left hw2 (by positivity : (0 : ℝ) ≤ K * n)
    have h2 := mul_le_mul_of_nonneg_left hnm8 hK
    linarith [show K * n * (8004 / m) = K * (n * (8004 / m)) by ring]
  have j1 : ∀ K : ℝ, Integrable (fun ω => 1 / 2 + K * n * w ω ^ 2) P := fun K =>
    (integrable_const _).add (iw2.const_mul _)
  have hint1 : ∀ K : ℝ, ∫ ω, (1 / 2 + K * n * w ω ^ 2) ∂P = 1 / 2 + K * n * ∫ ω, w ω ^ 2 ∂P :=
    fun K => by
      rw [integral_add (integrable_const _) (iw2.const_mul _), integral_const_mul,
        integral_const]
      simp
  refine ⟨?_, ?_, fun k => ⟨?_, ?_⟩⟩
  · -- `|E D|`.
    have e : ∫ ω, D ω ∂P = ∫ ω, (D ω - n * U ω / SS ^ 2) ∂P := by
      have h := integral_add iE ((iU.const_mul (n / SS ^ 2)))
      rw [integral_const_mul, hU0, mul_zero, add_zero] at h
      rw [← h]
      congr 1
      funext ω
      ring
    rw [e]
    refine (abs_integral_le_integral_abs).trans ?_
    have h := integral_mono iE.abs (j1 K₃) fun ω => (hDB ω).1
    rw [hint1] at h
    have := hKw K₃ hK₃0
    linarith [show K₃ * (16008 / θ) = 16008 * K₃ / θ by ring]
  · -- `E D²`.
    have iD2 : Integrable (fun ω => D ω ^ 2) P :=
      integrable_of_bound (hDmeas.pow_const 2) (n ^ 2) fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2
    have h := integral_mono iD2 (j1 (2 * K₄ ^ 2 * n)) fun ω => by
      change D ω ^ 2 ≤ 1 / 2 + 2 * K₄ ^ 2 * n * n * w ω ^ 2
      have h1 := (hDB ω).2
      have h2 : D ω ^ 2 ≤ (1 / 2 + K₄ * n * w ω) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have e : 1 / 2 + 2 * K₄ ^ 2 * n * n * w ω ^ 2 - (1 / 2 + K₄ * n * w ω) ^ 2 =
          (1 / 2 - K₄ * n * w ω) ^ 2 := by ring
      linarith [sq_nonneg (1 / 2 - K₄ * n * w ω)]
    rw [hint1] at h
    have h4 := hKw (2 * K₄ ^ 2 * n) (by positivity)
    have e : 2 * K₄ ^ 2 * n * (16008 / θ) = 32016 * K₄ ^ 2 / θ * n := by ring
    have e2 : (1 / 2 + 32016 * K₄ ^ 2 / θ) * n = 1 / 2 * n + 32016 * K₄ ^ 2 / θ * n := by ring
    have hn1 : (1 : ℝ) ≤ n := by
      have : (2 : ℝ) * m ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
      linarith
    linarith
  · -- `|E [Q D]|`.
    have iQE : Integrable (fun ω => Q k ω * (D ω - n * U ω / SS ^ 2)) P :=
      integrable_of_bound ((hQmeas k).mul (hDmeas.sub ((hUmeas.const_mul _).div_const _)))
        ((m ^ 2 + m) * (n + n * 4 / SS ^ 2)) fun ω => by
        rw [abs_mul]
        refine mul_le_mul (hQb k ω) ((abs_sub _ _).trans (add_le_add (hDb ω) ?_))
          (abs_nonneg _) (by positivity)
        rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hSS2]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hUb ω) (by positivity))
          hSS2.le
    have iQU : Integrable (fun ω => Q k ω * U ω) P :=
      integrable_of_bound ((hQmeas k).mul hUmeas) ((m ^ 2 + m) * 4) fun ω => by
        rw [abs_mul]
        exact mul_le_mul (hQb k ω) (hUb ω) (abs_nonneg _) (by positivity)
    have e : ∫ ω, Q k ω * D ω ∂P =
        ∫ ω, Q k ω * (D ω - n * U ω / SS ^ 2) ∂P + n / SS ^ 2 * ∫ ω, Q k ω * U ω ∂P := by
      rw [← integral_const_mul, ← integral_add iQE (iQU.const_mul _)]
      congr 1
      funext ω
      ring
    rw [e]
    have h1 : |∫ ω, Q k ω * (D ω - n * U ω / SS ^ 2) ∂P| ≤ m + 32002 * K₃ * n := by
      refine (abs_integral_le_integral_abs).trans ?_
      have j : Integrable (fun ω => 1 / 2 * |Q k ω| + K₃ * n * (|Q k ω| * w ω ^ 2)) P :=
        ((iQa k).const_mul _).add ((iQw k).const_mul _)
      have h := integral_mono iQE.abs j fun ω => by
        change |Q k ω * (D ω - n * U ω / SS ^ 2)| ≤
          1 / 2 * |Q k ω| + K₃ * n * (|Q k ω| * w ω ^ 2)
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (hDB ω).1 (abs_nonneg (Q k ω))
        linarith
      rw [integral_add ((iQa k).const_mul _) ((iQw k).const_mul _), integral_const_mul,
        integral_const_mul] at h
      have h2 := mul_le_mul_of_nonneg_left (hQw k) (by positivity : (0 : ℝ) ≤ K₃ * n)
      have h3 := hQa k
      linarith
    have h2 : |n / SS ^ 2 * ∫ ω, Q k ω * U ω ∂P| ≤ 10 * β ^ 2 * n := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h4 : (n : ℝ) / SS ^ 2 ≤ β ^ 2 * n := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hiSS hn0.le
      calc n / SS ^ 2 * |∫ ω, Q k ω * U ω ∂P| ≤ β ^ 2 * n * 10 :=
            mul_le_mul h4 (hQU k) (abs_nonneg _) (by positivity)
        _ = 10 * β ^ 2 * n := by ring
    have hmn' : (m : ℝ) ≤ n := by
      have : (2 : ℝ) * m ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
      linarith
    calc |∫ ω, Q k ω * (D ω - n * U ω / SS ^ 2) ∂P + n / SS ^ 2 * ∫ ω, Q k ω * U ω ∂P|
        ≤ (m + 32002 * K₃ * n) + 10 * β ^ 2 * n := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (10 * β ^ 2 + 1 + 32002 * K₃) * n := by
          have e : (10 * β ^ 2 + 1 + 32002 * K₃) * n = 10 * β ^ 2 * n + n + 32002 * K₃ * n := by
            ring
          linarith
  · -- `E [|Q| D²]`.
    have iQD : Integrable (fun ω => |Q k ω| * D ω ^ 2) P :=
      integrable_of_bound ((continuous_abs.measurable.comp (hQmeas k)).mul (hDmeas.pow_const 2))
        ((m ^ 2 + m) * n ^ 2) fun ω => by
        rw [abs_mul, abs_abs, abs_pow]
        exact mul_le_mul (hQb k ω) (pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2) (by positivity)
          (by positivity)
    have j : Integrable (fun ω => 1 / 2 * |Q k ω| + 2 * K₄ ^ 2 * n ^ 2 * (|Q k ω| * w ω ^ 2)) P :=
      ((iQa k).const_mul _).add ((iQw k).const_mul _)
    have h := integral_mono iQD j fun ω => by
      change |Q k ω| * D ω ^ 2 ≤ 1 / 2 * |Q k ω| + 2 * K₄ ^ 2 * n ^ 2 * (|Q k ω| * w ω ^ 2)
      have h1 := (hDB ω).2
      have h2 : D ω ^ 2 ≤ 1 / 2 + 2 * K₄ ^ 2 * n ^ 2 * w ω ^ 2 := by
        have h3 : D ω ^ 2 ≤ (1 / 2 + K₄ * n * w ω) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have e : 1 / 2 + 2 * K₄ ^ 2 * n ^ 2 * w ω ^ 2 - (1 / 2 + K₄ * n * w ω) ^ 2 =
            (1 / 2 - K₄ * n * w ω) ^ 2 := by ring
        linarith [sq_nonneg (1 / 2 - K₄ * n * w ω)]
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (Q k ω))
      linarith
    rw [integral_add ((iQa k).const_mul _) ((iQw k).const_mul _), integral_const_mul,
      integral_const_mul] at h
    have h2 := mul_le_mul_of_nonneg_left (hQw k) (by positivity : (0 : ℝ) ≤ 2 * K₄ ^ 2 * n ^ 2)
    have h3 := hQa k
    have hmn' : (m : ℝ) ≤ n ^ 2 := by
      have : (2 : ℝ) * m ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
      nlinarith
    have e : (1 + 64004 * K₄ ^ 2) * n ^ 2 = n ^ 2 + 2 * K₄ ^ 2 * n ^ 2 * 32002 := by ring
    linarith


include hx hind hx01 hμ hσ in
-- One arm: from the moments of the deviation `T - T*` of its number of samples to the bound
-- on its mean squared error.
private lemma arm_final {θ A B Cc Dd : ℝ} {m n : ℕ} (k : Fin 2) (hθ : 0 < θ) (hm : 2 ≤ m)
    (hθn : 2 ≤ θ * n) (hmθ' : θ * n ≤ 2 * m) {T : Ω → ℕ}
    (hT : Measurable[sig x {p | p.2 < m}] T) (hTm : ∀ ω, m ≤ T ω) (hTn : ∀ ω, T ω ≤ n)
    {Ts : ℝ} (hTsθ : θ * n ≤ Ts) (hTsn : Ts ≤ n) (hratio : σ2 k / Ts = (σ2 0 + σ2 1) / n)
    (hA : |∫ ω, ((T ω : ℝ) - Ts) ∂P| ≤ A) (hB : ∫ ω, ((T ω : ℝ) - Ts) ^ 2 ∂P ≤ B * n)
    (hC : |∫ ω, cQ x μ σ2 m k ω * ((T ω : ℝ) - Ts) ∂P| ≤ Cc * n)
    (hD : ∫ ω, |cQ x μ σ2 m k ω| * ((T ω : ℝ) - Ts) ^ 2 ∂P ≤ Dd * n ^ 2) :
    |∫ ω, ((∑ i ∈ range (T ω), (x k i ω - μ k)) / T ω) ^ 2 ∂P - (σ2 0 + σ2 1) / n| ≤
      (A / θ ^ 2 + 2 * B / θ ^ 3 + 2 * Cc / θ ^ 3 + 12 * Dd / θ ^ 5) / n ^ 2 := by
  obtain ⟨hs0, hs1⟩ := var_mem hx01 hμ hσ k
  obtain ⟨hSm, hSb, -⟩ := stage_moments hx hind hx01 hμ hσ k m
  obtain ⟨hQ0, -, -⟩ := cov_moments hx hind hx01 hμ hσ k hm
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hθn0 : 0 < θ * n := by linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hθ.le (not_lt.1 h)
    linarith
  have hTs0 : 0 < Ts := by linarith
  have hTmeas : Measurable (fun ω => (T ω : ℝ)) :=
    (measurable_from_nat (f := fun t : ℕ => (t : ℝ))).comp (hT.mono (sig_le hx _) le_rfl)
  have hQmeas : Measurable (cQ x μ σ2 m k) :=
    ((hSm.mono (sig_le hx _) le_rfl).pow_const 2).sub_const _
  have hQb : ∀ ω, |cQ x μ σ2 m k ω| ≤ m ^ 2 + m := fun ω => by
    have h1 : cS x μ m k ω ^ 2 ≤ m ^ 2 := by
      have := hSb ω
      nlinarith [abs_nonneg (cS x μ m k ω), sq_abs (cS x μ m k ω)]
    have h2 : (m : ℝ) * σ2 k ≤ m := mul_le_of_le_one_right hm0.le hs1
    have h3 : 0 ≤ (m : ℝ) * σ2 k := mul_nonneg hm0.le hs0
    exact abs_le.2 ⟨by unfold cQ; nlinarith [sq_nonneg (cS x μ m k ω)], by unfold cQ; linarith⟩
  have hTm' : ∀ ω, (m : ℝ) ≤ T ω := fun ω => by exact_mod_cast hTm ω
  have hTn' : ∀ ω, (T ω : ℝ) ≤ n := fun ω => by exact_mod_cast hTn ω
  have hexp := expansion (P := P) (T := fun ω => (T ω : ℝ)) (Q := cQ x μ σ2 m k) (σ := σ2 k)
    hTmeas hQmeas (by positivity) hQb (by linarith) hTm' hTn' hTs0 hTsn hs0 hQ0
  rw [second_stage hx hind hx01 hμ hσ k (by omega : 1 ≤ m) hT hTm hTn, ← hratio]
  refine (le_of_eq_of_le rfl hexp).trans ?_
  -- The arithmetic.
  set a := |∫ ω, ((T ω : ℝ) - Ts) ∂P| with ha
  set b := ∫ ω, ((T ω : ℝ) - Ts) ^ 2 ∂P with hb
  set c := |∫ ω, cQ x μ σ2 m k ω * ((T ω : ℝ) - Ts) ∂P| with hc
  set d := ∫ ω, |cQ x μ σ2 m k ω| * ((T ω : ℝ) - Ts) ^ 2 ∂P with hd
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := integral_nonneg fun ω => sq_nonneg _
  have hc0 : 0 ≤ c := abs_nonneg _
  have hd0 : 0 ≤ d := integral_nonneg fun ω => by positivity
  have hmθ : θ * n / 2 ≤ m := by linarith
  have hTs2 : (θ * n) ^ 2 ≤ Ts ^ 2 := pow_le_pow_left₀ hθn0.le hTsθ 2
  have hTs3 : (θ * n) ^ 3 ≤ Ts ^ 3 := pow_le_pow_left₀ hθn0.le hTsθ 3
  have t1 : σ2 k * a / Ts ^ 2 ≤ A / θ ^ 2 / n ^ 2 := by
    have h1 : σ2 k * a ≤ A := by nlinarith
    calc σ2 k * a / Ts ^ 2 ≤ A / (θ * n) ^ 2 :=
          div_le_div₀ (ha0.trans hA) h1 (by positivity) hTs2
      _ = A / θ ^ 2 / n ^ 2 := by rw [mul_pow, div_div]
  have t2 : σ2 k * b / (m * Ts ^ 2) ≤ 2 * B / θ ^ 3 / n ^ 2 := by
    have h1 : σ2 k * b ≤ B * n := by nlinarith
    calc σ2 k * b / (m * Ts ^ 2) ≤ B * n / (θ * n / 2 * (θ * n) ^ 2) :=
          div_le_div₀ (hb0.trans hB) h1 (by positivity)
            (mul_le_mul hmθ hTs2 (by positivity) hm0.le)
      _ = 2 * B / θ ^ 3 / n ^ 2 := by field_simp
  have t3 : 2 * c / Ts ^ 3 ≤ 2 * Cc / θ ^ 3 / n ^ 2 := by
    calc 2 * c / Ts ^ 3 ≤ 2 * (Cc * n) / (θ * n) ^ 3 :=
          div_le_div₀ (by linarith) (by linarith) (by positivity) hTs3
      _ = 2 * Cc / θ ^ 3 / n ^ 2 := by field_simp
  have t4 : 3 * n * d / (m ^ 2 * Ts ^ 3) ≤ 12 * Dd / θ ^ 5 / n ^ 2 := by
    have h1 : 3 * n * d ≤ 3 * n * (Dd * n ^ 2) := by
      exact mul_le_mul_of_nonneg_left hD (by positivity)
    have hm2' : (θ * n / 2) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hmθ 2
    calc 3 * n * d / (m ^ 2 * Ts ^ 3) ≤ 3 * n * (Dd * n ^ 2) / ((θ * n / 2) ^ 2 * (θ * n) ^ 3) :=
          div_le_div₀ (by nlinarith) h1 (by positivity)
            (mul_le_mul hm2' hTs3 (by positivity) (by positivity))
      _ = 12 * Dd / θ ^ 5 / n ^ 2 := by field_simp; ring
  have e : (A / θ ^ 2 + 2 * B / θ ^ 3 + 2 * Cc / θ ^ 3 + 12 * Dd / θ ^ 5) / n ^ 2 =
      A / θ ^ 2 / n ^ 2 + 2 * B / θ ^ 3 / n ^ 2 + 2 * Cc / θ ^ 3 / n ^ 2 +
        12 * Dd / θ ^ 5 / n ^ 2 := by ring
  rw [e]
  linarith

end Allocation

/-! ### The theorem -/

/-- **A two-stage allocation estimates the means of two arms with regret of order $n^{-2}$.** Fix
$\theta, \kappa, s > 0$. There is a constant $C$ such that the following holds. Let $x_k(i)$, for
the arms $k = 0, 1$ and $i = 0, 1, 2, \dots$, be independent random variables with values in
$[0, 1]$, where every $x_k(i)$ has mean $\mu_k$ and variance $\sigma_k^2$, with $\sigma_k^2 \ge s$
and $\sigma_k^2 / (\sigma_0^2 + \sigma_1^2) \ge \theta + \kappa$ for both arms. Let $n$ be a budget
of samples with $\theta n \ge 2$.

With $m = \lfloor \theta n \rfloor$, take $m$ samples of each arm and let $v_k$ be the unbiased
empirical variance of those of arm $k$. The first arm gets $T_0$ samples in all, the integer nearest
to $n v_0 / (v_0 + v_1)$, or to $n/2$ when $v_0 + v_1 = 0$, halves being rounded up, moved into
$[m, n - m]$; the second arm gets $T_1 = n - T_0$. The estimate $\hat\mu_k$ is the mean of
$x_k(0), \dots, x_k(T_k - 1)$. Then for both arms
$$\left| \mathbb{E}\left[(\hat\mu_k - \mu_k)^2\right] - \frac{\sigma_0^2 + \sigma_1^2}{n}
  \right| \le \frac{C}{n^2}.$$

The quantity $(\sigma_0^2 + \sigma_1^2)/n$ is the error of both arms for
$n \sigma_k^2 / (\sigma_0^2 + \sigma_1^2)$ samples of each arm $k$, not rounded to integers, and the
regret of a rule is $\max_k \mathbb{E}[(\hat\mu_k - \mu_k)^2]$ minus this quantity; so the regret of
the two-stage rule is at most $C/n^2$. A law on $[0, 1]$ has variance at most $1/4$, so when both
variances are at least $s$, both shares are at least $4s/(4s + 1)$ and
$\theta = \kappa = 2s/(4s + 1)$ can be used. Nothing is said about the worst case over all laws on
$[0, 1]$: the constant grows when a variance tends to $0$.

Source: derived here, for this two-stage rule. Background: [A. Carpentier, A. Lazaric, M.
Ghavamzadeh, R. Munos, P. Auer and A. Antos, *Upper-Confidence-Bound Algorithms for Active Learning
in Multi-Armed Bandits*, arXiv:1507.04523, version of 16 July 2015 (read: Sections 1 to
3)][carpentier2015upper], who define the loss and the regret. Their Section 1 reports a regret of
order $n^{-3/2}$, up to logarithmic factors, for the allocation rule of A. Antos, V. Grover and Cs.
Szepesvári, *Active learning in heteroscedastic noise*, Theoretical Computer Science 411, 2010 (not
read; unverified), and a conjecture that this rate is optimal. -/
theorem two_stage_allocation {θ κ s : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hs : 0 < s) :
    ∃ C : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (x : Fin 2 → ℕ → Ω → ℝ) (μ σ2 : Fin 2 → ℝ),
      (∀ k j, Measurable (x k j)) → iIndepFun (fun p : Fin 2 × ℕ => x p.1 p.2) P →
      (∀ k j ω, x k j ω ∈ Set.Icc (0 : ℝ) 1) → (∀ k j, ∫ ω, x k j ω ∂P = μ k) →
      (∀ k j, ∫ ω, (x k j ω - μ k) ^ 2 ∂P = σ2 k) → (∀ k, s ≤ σ2 k) →
      (∀ k, θ + κ ≤ σ2 k / (σ2 0 + σ2 1)) → ∀ n : ℕ, 2 ≤ θ * n → ∀ k,
        |∫ ω, (estimate θ n (fun k j => x k j ω) k - μ k) ^ 2 ∂P - (σ2 0 + σ2 1) / n| ≤
          C / n ^ 2 := by
  set β := 1 / (2 * s) with hβdef
  set A := 1 / 2 + 16008 * cK3 β κ / θ with hAdef
  set B := 1 / 2 + 32016 * cK4 β κ ^ 2 / θ with hBdef
  set Cc := 10 * β ^ 2 + 1 + 32002 * cK3 β κ with hCcdef
  set Dd := 1 + 64004 * cK4 β κ ^ 2 with hDddef
  refine ⟨A / θ ^ 2 + 2 * B / θ ^ 3 + 2 * Cc / θ ^ 3 + 12 * Dd / θ ^ 5, ?_⟩
  intro Ω _ P _ x μ σ2 hx hind hx01 hμ hσ hs' hl n hθn k
  set m := ⌊θ * n⌋₊ with hmdef
  have hθn0 : 0 ≤ θ * n := by linarith
  have hm : 2 ≤ m := Nat.le_floor (by exact_mod_cast hθn)
  have hmθ : (m : ℝ) ≤ θ * n := Nat.floor_le hθn0
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmθ' : θ * n ≤ 2 * m := by
    have h1 := Nat.lt_floor_add_one (θ * n)
    linarith
  have hs0 := hs' 0
  have hs1 := hs' 1
  have hSS0 : 0 < σ2 0 + σ2 1 := by linarith
  have hβ : 1 ≤ β * (σ2 0 + σ2 1) := by
    rw [hβdef, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hlsum : σ2 0 / (σ2 0 + σ2 1) + σ2 1 / (σ2 0 + σ2 1) = 1 := by
    rw [← add_div]; exact div_self hSS0.ne'
  have hl0 := hl 0
  have hl1 := hl 1
  have h2θ : 2 * θ ≤ 1 := by linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hθ.le (not_lt.1 h)
    linarith
  have hmn : m ≤ n - m := by
    have h : (2 : ℝ) * m ≤ n := by nlinarith
    have h' : 2 * m ≤ n := by exact_mod_cast h
    omega
  obtain ⟨hA, hB, hCD⟩ := alloc_moments (P := P) (β := β) hx hind hx01 hμ hσ hθ hκ hSS0 hβ
    hl0 hl1 hm hmθ hmθ' hmn
  -- The allocation of the first stage.
  set T₁ : Ω → ℕ := fun ω => alloc n m (cV x m 0 ω) (cV x m 1 ω) with hT₁
  have hV0 := (var_moments hx hind hx01 hμ hσ 0 hm).1
  have hV1 := (var_moments hx hind hx01 hμ hσ 1 hm).1
  have hT₁m : Measurable[sig x {p | p.2 < m}] T₁ :=
    measurable_alloc n m (hV0.mono (sig_mono x fun p hp => hp.2) le_rfl)
      (hV1.mono (sig_mono x fun p hp => hp.2) le_rfl)
  have hT₁b : ∀ ω, m ≤ T₁ ω ∧ T₁ ω ≤ n - m := fun ω =>
    ⟨(alloc_facts hmn _ _ (empVar_nonneg hm _) (empVar_nonneg hm _)).1,
      (alloc_facts hmn _ _ (empVar_nonneg hm _) (empVar_nonneg hm _)).2.1⟩
  -- The estimate is the mean of the centred samples.
  have hest : ∀ ω, estimate θ n (fun k i => x k i ω) k - μ k =
      (∑ i ∈ range (samples θ n (fun k i => x k i ω) k), (x k i ω - μ k)) /
        samples θ n (fun k i => x k i ω) k := fun ω => by
    have hpos : (0 : ℝ) < samples θ n (fun k i => x k i ω) k := by
      have h1 := hT₁b ω
      have : 2 ≤ samples θ n (fun k i => x k i ω) k := by
        unfold samples
        split_ifs
        · exact hm.trans h1.1
        · change 2 ≤ n - T₁ ω
          omega
      exact_mod_cast (by omega : 0 < samples θ n (fun k i => x k i ω) k)
    rw [estimate, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  have hnl : ∀ k, θ * n ≤ n * (σ2 k / (σ2 0 + σ2 1)) := fun k => by
    have := hl k
    nlinarith
  have hl1' : ∀ k, σ2 k / (σ2 0 + σ2 1) ≤ 1 := fun k => by
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]; linarith [div_nonneg (by linarith : (0:ℝ) ≤ σ2 1)
        hSS0.le]
    · simp only [Fin.mk_one, Fin.isValue]; linarith [div_nonneg (by linarith : (0:ℝ) ≤ σ2 0)
        hSS0.le]
  have hratio : ∀ k, σ2 k / (n * (σ2 k / (σ2 0 + σ2 1))) = (σ2 0 + σ2 1) / n := fun k => by
    have : σ2 k ≠ 0 := by linarith [hs' k]
    field_simp
  simp only [hest]
  fin_cases k
  · -- The first arm.
    simp only [Fin.zero_eta, Fin.isValue]
    have hs : ∀ ω, samples θ n (fun k i => x k i ω) 0 = T₁ ω := fun ω => by
      simp [samples, hT₁, hmdef, cV]
    simp only [hs]
    exact arm_final hx hind hx01 hμ hσ 0 hθ hm hθn hmθ' hT₁m (fun ω => (hT₁b ω).1)
      (fun ω => (hT₁b ω).2.trans (Nat.sub_le n m)) (hnl 0)
      (mul_le_of_le_one_right hn0.le (hl1' 0)) (hratio 0) hA hB (hCD 0).1 (hCD 0).2
  · -- The second arm, whose deviation is the opposite of the first one.
    simp only [Fin.mk_one, Fin.isValue]
    set T₂ : Ω → ℕ := fun ω => n - T₁ ω with hT₂
    have hs : ∀ ω, samples θ n (fun k i => x k i ω) 1 = T₂ ω := fun ω => by
      simp [samples, hT₂, hT₁, hmdef, cV]
    simp only [hs]
    have hT₂m : Measurable[sig x {p | p.2 < m}] T₂ :=
      (measurable_from_nat (f := fun t : ℕ => n - t)).comp hT₁m
    have hneg : ∀ ω, ((T₂ ω : ℕ) : ℝ) - n * (σ2 1 / (σ2 0 + σ2 1)) = -cD x σ2 n m ω :=
      fun ω => by
        have h1 : T₁ ω ≤ n := (hT₁b ω).2.trans (Nat.sub_le n m)
        simp only [hT₂, cD]
        rw [Nat.cast_sub h1]
        have : σ2 1 / (σ2 0 + σ2 1) = 1 - σ2 0 / (σ2 0 + σ2 1) := by linarith
        rw [this]
        ring
    have hA' : |∫ ω, ((T₂ ω : ℝ) - n * (σ2 1 / (σ2 0 + σ2 1))) ∂P| ≤ A := by
      simp only [hneg, integral_neg, abs_neg]
      exact hA
    have hB' : ∫ ω, ((T₂ ω : ℝ) - n * (σ2 1 / (σ2 0 + σ2 1))) ^ 2 ∂P ≤ B * n := by
      simp only [hneg, neg_sq]
      exact hB
    have hC' : |∫ ω, cQ x μ σ2 m 1 ω * ((T₂ ω : ℝ) - n * (σ2 1 / (σ2 0 + σ2 1))) ∂P| ≤
        Cc * n := by
      simp only [hneg, mul_neg, integral_neg, abs_neg]
      exact (hCD 1).1
    have hD' : ∫ ω, |cQ x μ σ2 m 1 ω| * ((T₂ ω : ℝ) - n * (σ2 1 / (σ2 0 + σ2 1))) ^ 2 ∂P ≤
        Dd * n ^ 2 := by
      simp only [hneg, neg_sq]
      exact (hCD 1).2
    exact arm_final hx hind hx01 hμ hσ 1 hθ hm hθn hmθ' hT₂m
      (fun ω => by have := hT₁b ω; simp only [hT₂]; omega)
      (fun ω => Nat.sub_le n _) (hnl 1) (mul_le_of_le_one_right hn0.le (hl1' 1)) (hratio 1)
      hA' hB' hC' hD'

end Cslib.MachineLearning.Bandit.TwoStageAllocation
