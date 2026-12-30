/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Probability.Statistics.Sequential.Ville

/-! # The norm of a martingale in a Hilbert space

Along a training run the noise of each gradient estimate is bounded, but the parameters, and so the
law of the next noise, depend on the past. How large can the sum of the noises become, in norm, when
there are millions of parameters?

Let $(\Omega, P)$ be a probability space with a filtration $(\mathcal F_k)_{k \ge 0}$, the
information available after $k$ steps, and let $E$ be a real Hilbert space. Let $(M_k)_{k \ge 0}$ be
a martingale with values in $E$: $M_k$ is $\mathcal F_k$-measurable and integrable and
$\mathbb E[M_{k+1} \mid \mathcal F_k] = M_k$, so that each increment $M_{k+1} - M_k$ has mean zero
given the past. Assume $M_0 = 0$ and $\|M_{k+1} - M_k\| \le b_k$ almost surely, where the bounds
$b_k$ are numbers, and let $B_n = \sum_{k < n} b_k^2$.

* `cosh_norm_add_le`: for vectors $x$, $d$ with $\|d\| \le b$ and every real $\lambda$,
  $\cosh(\lambda \|x + d\|) \le \cosh(\lambda \|x\|) \cosh(\lambda b) + s \langle x, d \rangle$,
  with $s = \sinh(\lambda \|x\|) \sinh(\lambda b)/(\|x\| b)$ ($0$ when $x = 0$ or $b = 0$).
* `supermartingale_cosh_norm`: $\cosh(\lambda \|M_k\|)/\prod_{j < k} \cosh(\lambda b_j)$ is a
  supermartingale, so
  $\mathbb E \cosh(\lambda \|M_n\|) \le \prod_{j < n} \cosh(\lambda b_j) \le \exp(\lambda^2 B_n/2)$.
* `measureReal_exists_norm_ge_le`: for $t \ge 0$ and $B_n > 0$,
  $P(\max_{k \le n} \|M_k\| \ge t) \le 2 \exp(-t^2/(2 B_n))$, with no constant that depends on $E$.
* `measureReal_exists_norm_ge_log_le`: for $\lambda > 0$ and $\delta > 0$, with probability at least
  $1 - \delta$, $\|M_k\| < \log(2/\delta)/\lambda + \lambda B_k/2$ for every $k$ at once.
* `norm_smul_mean_le`: if every increment has norm at most $c$, then for $n \ge 1$ the mean $M_n/n$
  has $P(\|M_n/n\| \ge \varepsilon) \le 2 \exp(-n \varepsilon^2/(2c^2))$ for $\varepsilon \ge 0$ and
  $c > 0$, and $\mathbb E \|M_n/n\|^2 \le c^2/n$.

The bound $b_k$ is a number, not a random variable. For $t = 0$ the tail bound is at least $1$, and
for $b_k = 0$ the increment vanishes. In the plane, the walk whose two steps are independent and
uniform among the four unit vectors has $P(\max_{k \le 2} \|M_k\| \ge 2) = 1/4$, against the bound
$2e^{-1}$.

**Reading.** For gradient noises with values in a real Hilbert space, each of mean zero given the
past and of norm at most a number $c > 0$, whose laws may depend on the past, the mean of $n \ge 1$
noises has root-mean-square norm at most $c/\sqrt n$, and its norm is at least $\varepsilon \ge 0$
with probability at most $2 \exp(-n \varepsilon^2/(2c^2))$. These numbers are the same for every
Hilbert space, so they do not depend on the number of parameters.

**Not claimed:** unbounded noise, a variance in place of the bound $b_k$, norms that do not come
from an inner product.

## References

* I. Pinelis, *Optimum bounds for the distributions of martingales in Banach spaces*, Annals of
  Probability 22 (1994), 1679–1706 (not read; unverified).
* K. Azuma, *Weighted sums of certain dependent random variables*, Tôhoku Mathematical Journal 19
  (1967), 357–367 (not read; unverified); Y. Zhao, *The Probabilistic Method in Combinatorics*, MIT
  18.218 notes, 2019, Theorem 8.6 (not read; unverified).
* Y. Zhao, *The Probabilistic Method in Combinatorics*, MIT 18.218 notes, 2019, Theorem 8.6 and
  Lemma 8.7 (not read; unverified).
* S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic
  confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, Section 2, Lemma 1, equation (2.5),
  p. 1061.
* J. Ville, *Étude critique de la notion de collectif* (1939) (not read; unverified); R. Durrett,
  *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019, Exercise 4.8.2 (not
  read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Concentration.HilbertMartingale

open MeasureTheory Real Finset


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `u ≥ 0`, `cosh (l √u)` is the sum of `(l²)ⁿ uⁿ / (2n)!`. -/
private theorem hasSum_cosh_mul_sqrt (l : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun n : ℕ ↦ (l ^ 2) ^ n * u ^ n / (2 * n).factorial) (cosh (l * √u)) := by
  have h := Real.hasSum_cosh (l * √u)
  convert h using 2 with n
  rw [mul_pow, pow_mul, pow_mul, Real.sq_sqrt hu]

/-- `u ↦ cosh (l √u)` is convex on `[0, ∞)`, term by term in its power series. -/
private theorem convexOn_cosh_mul_sqrt (l : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (fun u ↦ cosh (l * √u)) := by
  refine ⟨convex_Ici 0, fun u hu v hv a c ha hc hac ↦ ?_⟩
  have hu' : 0 ≤ u := hu
  have hv' : 0 ≤ v := hv
  simp only [smul_eq_mul]
  have h1 := hasSum_cosh_mul_sqrt l (show 0 ≤ a * u + c * v by positivity)
  have h2 := ((hasSum_cosh_mul_sqrt l hu').mul_left a).add ((hasSum_cosh_mul_sqrt l hv').mul_left c)
  refine hasSum_le (fun n ↦ ?_) h1 h2
  have hp := (convexOn_pow n).2 hu hv ha hc hac
  simp only [smul_eq_mul] at hp
  have hk : 0 ≤ (l ^ 2) ^ n / ((2 * n).factorial : ℝ) := by positivity
  calc (l ^ 2) ^ n * (a * u + c * v) ^ n / ((2 * n).factorial : ℝ) =
        (l ^ 2) ^ n / ((2 * n).factorial : ℝ) * (a * u + c * v) ^ n := by ring
    _ ≤ (l ^ 2) ^ n / ((2 * n).factorial : ℝ) * (a * u ^ n + c * v ^ n) :=
        mul_le_mul_of_nonneg_left hp hk
    _ = _ := by ring

/-- `cosh (l |y|) = cosh (l y)`. -/
private theorem cosh_mul_abs (l y : ℝ) : cosh (l * |y|) = cosh (l * y) := by
  rcases abs_choice y with h | h <;> rw [h]
  rw [mul_neg, cosh_neg]

/-- **For vectors $x$ and $d$ of a real inner product space with $\|d\| \le b$ and every real
$\lambda$, $\cosh(\lambda \|x + d\|)$ is at most
$\cosh(\lambda \|x\|) \cosh(\lambda b) + s \langle x, d \rangle$ with
$s = \sinh(\lambda \|x\|) \sinh(\lambda b)/(\|x\| b)$.** Let $E$ be a real inner product space,
$x, d \in E$, $b$ a real number with $\|d\| \le b$ and $\lambda$ a real number. Then

$$\cosh(\lambda \|x + d\|) \le \cosh(\lambda \|x\|) \cosh(\lambda b)
  {} + \frac{\sinh(\lambda \|x\|) \sinh(\lambda b)}{\|x\| b} \langle x, d \rangle,$$

where the fraction is $0$ when $x = 0$ or $b = 0$.

Source: derived here. -/
theorem cosh_norm_add_le (x d : E) {b : ℝ} (hd : ‖d‖ ≤ b) (l : ℝ) :
    cosh (l * ‖x + d‖) ≤ cosh (l * ‖x‖) * cosh (l * b) +
      sinh (l * ‖x‖) * sinh (l * b) / (‖x‖ * b) * inner ℝ x d := by
  have hb : 0 ≤ b := (norm_nonneg d).trans hd
  rcases hb.eq_or_lt with hb0 | hbpos
  · subst hb0
    have hd0 : d = 0 := norm_le_zero_iff.1 hd
    subst hd0
    simp
  rcases (norm_nonneg x).eq_or_lt with hx0 | hxpos
  · have hx : x = 0 := norm_eq_zero.1 hx0.symm
    subst hx
    simp only [zero_add, norm_zero, mul_zero, cosh_zero, one_mul, sinh_zero, zero_mul, zero_div,
      inner_zero_left, add_zero]
    rw [cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg d), abs_of_pos hbpos]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg l)
  set a := ‖x‖ with ha
  set c := inner ℝ x d with hc
  have hab : 0 < a * b := mul_pos hxpos hbpos
  have hcs : |c| ≤ a * b :=
    (abs_real_inner_le_norm x d).trans (mul_le_mul_of_nonneg_left hd hxpos.le)
  set θ := c / (a * b) with hθ
  have hθ1 : θ ≤ 1 := (div_le_one hab).2 ((le_abs_self c).trans hcs)
  have hθ2 : -1 ≤ θ := by
    rw [hθ, le_div_iff₀ hab]
    linarith [neg_abs_le c]
  have hθc : θ * (a * b) = c := div_mul_cancel₀ c hab.ne'
  set t := (1 + θ) / 2 with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have ht1 : 0 ≤ 1 - t := by rw [ht]; linarith
  have hw : ‖x + d‖ ^ 2 ≤ t * (a + b) ^ 2 + (1 - t) * (a - b) ^ 2 := by
    have h1 := norm_add_sq_real x d
    have h2 : ‖d‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd 2
    have h3 : t * (a + b) ^ 2 + (1 - t) * (a - b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (θ * (a * b)) := by
      rw [ht]; ring
    rw [h3, hθc, h1]
    linarith
  have hmono : cosh (l * ‖x + d‖) ≤ cosh (l * √(t * (a + b) ^ 2 + (1 - t) * (a - b) ^ 2)) := by
    rw [cosh_le_cosh, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg l)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.abs_le_sqrt hw
  have hconv := (convexOn_cosh_mul_sqrt l).2 (Set.mem_Ici.2 (sq_nonneg (a + b)))
    (Set.mem_Ici.2 (sq_nonneg (a - b))) ht0 ht1 (by ring)
  simp only [smul_eq_mul, Real.sqrt_sq_eq_abs, cosh_mul_abs, mul_add, mul_sub, cosh_add,
    cosh_sub] at hconv
  refine hmono.trans (hconv.trans (le_of_eq ?_))
  rw [ht, hθ]
  field_simp
  ring

variable [CompleteSpace E] {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → E} {b : ℕ → ℝ}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The bounds of the increments are nonnegative. -/
private theorem bound_nonneg (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) (k : ℕ) :
    0 ≤ b k := by
  obtain ⟨ω, hω⟩ := (hb k).exists
  exact (norm_nonneg _).trans hω

omit [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] in
/-- Starting from `0`, the value at time `k` is at most the sum of the first `k` bounds. -/
private theorem ae_norm_le (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) (k : ℕ) :
    ∀ᵐ ω ∂μ, ‖M k ω‖ ≤ ∑ j ∈ range k, b j := by
  induction k with
  | zero =>
    filter_upwards [h0] with ω hω
    simp [hω]
  | succ k ih =>
    filter_upwards [ih, hb k] with ω h1 h2
    rw [sum_range_succ]
    calc ‖M (k + 1) ω‖ = ‖M k ω + (M (k + 1) ω - M k ω)‖ := by rw [add_sub_cancel]
      _ ≤ ‖M k ω‖ + ‖M (k + 1) ω - M k ω‖ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2

omit [IsProbabilityMeasure μ] in
/-- The increments have conditional mean `0` given the past. -/
private theorem condExp_increment (hM : Martingale M ℱ μ) (k : ℕ) :
    μ[fun ω ↦ M (k + 1) ω - M k ω | ℱ k] =ᵐ[μ] 0 := by
  have h1 := hM.2 k (k + 1) k.le_succ
  have h2 := hM.2 k k le_rfl
  have h := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
  filter_upwards [h, h1, h2] with ω h h1 h2
  change μ[M (k + 1) - M k | ℱ k] ω = 0
  rw [h, Pi.sub_apply, h1, h2, sub_self]

/-- An increment is conditionally orthogonal to every bounded vector known in the past. -/
private theorem condExp_inner_increment (hM : Martingale M ℱ μ)
    (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) (k : ℕ) {F : Ω → E}
    (hF : StronglyMeasurable[ℱ k] F) {C : ℝ} (hFC : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ C) :
    Integrable (fun ω ↦ inner ℝ (F ω) (M (k + 1) ω - M k ω)) μ ∧
      μ[fun ω ↦ inner ℝ (F ω) (M (k + 1) ω - M k ω) | ℱ k] =ᵐ[μ] 0 := by
  have hD : Integrable (fun ω ↦ M (k + 1) ω - M k ω) μ :=
    (hM.integrable (k + 1)).sub (hM.integrable k)
  have hint : Integrable (fun ω ↦ inner ℝ (F ω) (M (k + 1) ω - M k ω)) μ := by
    refine Integrable.of_bound ((hF.mono (ℱ.le k)).aestronglyMeasurable.inner
      hD.aestronglyMeasurable) (C * b k) ?_
    filter_upwards [hFC, hb k] with ω h1 h2
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
  refine ⟨hint, ?_⟩
  have h : μ[fun ω ↦ inner ℝ (F ω) (M (k + 1) ω - M k ω) | ℱ k] =ᵐ[μ]
      fun ω ↦ inner ℝ (F ω) (μ[fun ω ↦ M (k + 1) ω - M k ω | ℱ k] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hF hint hD
  filter_upwards [h, condExp_increment hM k] with ω h1 h2
  rw [h1, h2, Pi.zero_apply, inner_zero_right, Pi.zero_apply]

/-- `|sinh x| ≤ cosh x`. -/
private theorem abs_sinh_le_cosh (x : ℝ) : |sinh x| ≤ cosh x := by
  refine abs_le.2 ⟨?_, (sinh_lt_cosh x).le⟩
  have := sinh_lt_cosh (-x)
  rw [sinh_neg, cosh_neg] at this
  linarith

/-- One step of the supermartingale: `E[cosh (l ‖M_{k+1}‖) | ℱ_k] ≤ cosh (l ‖M_k‖) cosh (l b_k)`. -/
private theorem condExp_cosh_le (hM : Martingale M ℱ μ) (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) (l : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ cosh (l * ‖M k ω‖)) μ ∧
      μ[fun ω ↦ cosh (l * ‖M (k + 1) ω‖) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ cosh (l * ‖M k ω‖) * cosh (l * b k) := by
  have hmeas : ∀ j, StronglyMeasurable[ℱ j] (fun ω ↦ cosh (l * ‖M j ω‖)) := fun j ↦
    (continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
      (hM.1 j)
  have hintg : ∀ j, Integrable (fun ω ↦ cosh (l * ‖M j ω‖)) μ := by
    intro j
    refine Integrable.of_bound ((hmeas j).mono (ℱ.le j)).aestronglyMeasurable
      (cosh (l * ∑ i ∈ range j, b i)) ?_
    filter_upwards [ae_norm_le h0 hb j] with ω h
    rw [Real.norm_eq_abs, abs_of_pos (cosh_pos _), cosh_le_cosh, abs_mul, abs_mul,
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (sum_nonneg fun i _ ↦ bound_nonneg hb i)]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg l)
  refine ⟨hintg k, ?_⟩
  set S := ∑ i ∈ range k, b i
  set F : Ω → E := fun ω ↦ (sinh (l * ‖M k ω‖) * sinh (l * b k) / (‖M k ω‖ * b k)) • M k ω
  have hF : StronglyMeasurable[ℱ k] F := by
    refine StronglyMeasurable.smul ?_ (hM.1 k)
    exact ((continuous_sinh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
      (hM.1 k)).mul_const _ |>.div ((hM.1 k).norm.mul_const _)
  have hFC : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ cosh (l * S) * |sinh (l * b k)| / b k := by
    filter_upwards [ae_norm_le h0 hb k] with ω h
    simp only [F, norm_smul, Real.norm_eq_abs]
    rcases (norm_nonneg (M k ω)).eq_or_lt with h0' | hpos
    · rw [← h0']
      simp only [mul_zero, sinh_zero, zero_mul, zero_div, abs_zero]
      exact div_nonneg (mul_nonneg (cosh_pos _).le (abs_nonneg _)) (bound_nonneg hb k)
    rcases (bound_nonneg hb k).eq_or_lt with hb0 | hbpos
    · rw [← hb0]
      simp
    have heq : |sinh (l * ‖M k ω‖) * sinh (l * b k) / (‖M k ω‖ * b k)| * ‖M k ω‖ =
        |sinh (l * ‖M k ω‖)| * |sinh (l * b k)| / b k := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos hbpos]
      field_simp
    rw [heq, div_le_div_iff_of_pos_right hbpos]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_sinh_le_cosh _).trans ?_
    rw [cosh_le_cosh, abs_mul, abs_mul, abs_of_pos hpos,
      abs_of_nonneg (sum_nonneg fun i _ ↦ bound_nonneg hb i)]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg l)
  obtain ⟨hint_inner, hzero⟩ := condExp_inner_increment hM hb k hF hFC
  have hstep : (fun ω ↦ cosh (l * ‖M (k + 1) ω‖)) ≤ᵐ[μ]
      (fun ω ↦ cosh (l * ‖M k ω‖) * cosh (l * b k)) +
        fun ω ↦ inner ℝ (F ω) (M (k + 1) ω - M k ω) := by
    filter_upwards [hb k] with ω h
    have := cosh_norm_add_le (M k ω) (M (k + 1) ω - M k ω) h l
    rw [add_sub_cancel] at this
    simp only [Pi.add_apply, F, real_inner_smul_left]
    exact this
  have hint1 : Integrable (fun ω ↦ cosh (l * ‖M k ω‖) * cosh (l * b k)) μ :=
    (hintg k).mul_const _
  have hmono := condExp_mono (m := ℱ k) (hintg (k + 1)) (hint1.add hint_inner) hstep
  have hadd := condExp_add hint1 hint_inner (ℱ k)
  have hself : μ[fun ω ↦ cosh (l * ‖M k ω‖) * cosh (l * b k) | ℱ k] =
      fun ω ↦ cosh (l * ‖M k ω‖) * cosh (l * b k) :=
    condExp_of_stronglyMeasurable (ℱ.le k) ((hmeas k).mul_const _) hint1
  filter_upwards [hmono, hadd, hzero] with ω h1 h2 h3
  refine h1.trans (le_of_eq ?_)
  rw [h2, Pi.add_apply, hself, h3, Pi.zero_apply, add_zero]

/-- **For a martingale with values in a real Hilbert space, starting at $0$, whose increments of
mean zero given the past have norms at most numbers $b_k$, the process
$\cosh(\lambda \|M_k\|)/\prod_{j < k} \cosh(\lambda b_j)$ is a supermartingale for every real
$\lambda$, and
$\mathbb E \cosh(\lambda \|M_n\|) \le \prod_{j < n} \cosh(\lambda b_j) \le \exp(\lambda^2 B_n/2)$.**
Let $(\Omega, P)$ be a probability space with a filtration $(\mathcal F_k)_{k \ge 0}$, the
information available after $k$ steps, and let $E$ be a real Hilbert space. Let $(M_k)_{k \ge 0}$ be
a martingale with values in $E$: $M_k$ is $\mathcal F_k$-measurable and integrable and
$\mathbb E[M_{k+1} \mid \mathcal F_k] = M_k$, so that each increment $M_{k+1} - M_k$ has mean zero
given the past. Assume $M_0 = 0$ and $\|M_{k+1} - M_k\| \le b_k$ almost surely, where the bounds
$b_k$ are numbers, and let $B_n = \sum_{k < n} b_k^2$. Then for every real $\lambda$:

1. $Z_k = \cosh(\lambda \|M_k\|)/\prod_{j < k} \cosh(\lambda b_j)$ is a supermartingale: $Z_k$ is
   integrable and $\mathbb E[Z_{k+1} \mid \mathcal F_k] \le Z_k$;
2. $\mathbb E \cosh(\lambda \|M_n\|) \le \prod_{j < n} \cosh(\lambda b_j)$ for every $n$;
3. $\prod_{j < n} \cosh(\lambda b_j) \le \exp(\lambda^2 B_n/2)$.

Source: for martingales with values in a Hilbert space whose increments have norms at most $b_k$, a
supermartingale built on $\cosh(\lambda \|x\|)$ and the bound $2 \exp(-t^2/(2 \sum_k b_k^2))$ for
the probability that the largest norm is at least $t$ are known: I. Pinelis, *Optimum bounds for the
distributions of martingales in Banach spaces*, Annals of Probability 22 (1994), 1679–1706 (not
read; unverified). For $E = \mathbb R$ the consequence $\mathbb E \cosh(\lambda M_n) \le
\exp(\lambda^2 B_n/2)$ of items 2 and 3 also follows from the sub-Gaussian bound $\mathbb E\, e^{\pm
\lambda M_n} \le \exp(\lambda^2 B_n/2)$ for real martingales with bounded increments: Y. Zhao, *The
Probabilistic Method in Combinatorics*, MIT 18.218 notes, 2019, Theorem 8.6 and Lemma 8.7 (not read;
unverified). Derived here: the statement in this form. -/
theorem supermartingale_cosh_norm (hM : Martingale M ℱ μ) (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) (l : ℝ) :
    Supermartingale (fun k ω ↦ cosh (l * ‖M k ω‖) / ∏ j ∈ range k, cosh (l * b j)) ℱ μ ∧
      ∀ n, ∫ ω, cosh (l * ‖M n ω‖) ∂μ ≤ ∏ j ∈ range n, cosh (l * b j) ∧
        ∏ j ∈ range n, cosh (l * b j) ≤ exp (l ^ 2 * (∑ j ∈ range n, b j ^ 2) / 2) := by
  have hc : ∀ k, 0 < ∏ j ∈ range k, cosh (l * b j) := fun k ↦ prod_pos fun j _ ↦ cosh_pos _
  have hZ : ∀ k, (fun ω ↦ cosh (l * ‖M k ω‖) / ∏ j ∈ range k, cosh (l * b j)) =
      (∏ j ∈ range k, cosh (l * b j))⁻¹ • fun ω ↦ cosh (l * ‖M k ω‖) := fun k ↦ by
    funext ω
    simp [div_eq_inv_mul]
  have hsup : Supermartingale
      (fun k ω ↦ cosh (l * ‖M k ω‖) / ∏ j ∈ range k, cosh (l * b j)) ℱ μ := by
    refine supermartingale_nat (fun k ↦ ?_) (fun k ↦ ?_) fun k ↦ ?_
    · exact ((continuous_cosh.comp (continuous_const.mul continuous_norm)).div_const
        (∏ j ∈ range k, cosh (l * b j))).comp_stronglyMeasurable (hM.1 k)
    · exact (condExp_cosh_le hM h0 hb l k).1.div_const _
    · rw [hZ (k + 1)]
      have h1 := condExp_smul (m := ℱ k) (μ := μ)
        (∏ j ∈ range (k + 1), cosh (l * b j))⁻¹ (fun ω ↦ cosh (l * ‖M (k + 1) ω‖))
      have h2 := (condExp_cosh_le hM h0 hb l k).2
      filter_upwards [h1, h2] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      have hpos : 0 ≤ (∏ j ∈ range (k + 1), cosh (l * b j))⁻¹ := (inv_pos.2 (hc (k + 1))).le
      calc (∏ j ∈ range (k + 1), cosh (l * b j))⁻¹ * μ[fun ω ↦ cosh (l * ‖M (k + 1) ω‖) | ℱ k] ω
          ≤ (∏ j ∈ range (k + 1), cosh (l * b j))⁻¹ * (cosh (l * ‖M k ω‖) * cosh (l * b k)) :=
            mul_le_mul_of_nonneg_left h2 hpos
        _ = cosh (l * ‖M k ω‖) / ∏ j ∈ range k, cosh (l * b j) := by
            rw [prod_range_succ]
            field_simp [(cosh_pos (l * b k)).ne', (hc k).ne']
  refine ⟨hsup, fun n ↦ ⟨?_, ?_⟩⟩
  · have hle := hsup.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at hle
    have hZ0 : ∫ ω, cosh (l * ‖M 0 ω‖) / ∏ j ∈ range 0, cosh (l * b j) ∂μ = 1 := by
      rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ))]
      · simp
      · filter_upwards [h0] with ω hω
        simp [hω]
    rw [hZ0, integral_div] at hle
    rwa [div_le_one (hc n)] at hle
  · calc ∏ j ∈ range n, cosh (l * b j) ≤ ∏ j ∈ range n, exp ((l * b j) ^ 2 / 2) :=
          prod_le_prod₀ (fun j _ ↦ (cosh_pos _).le) fun j _ ↦ cosh_le_exp_half_sq _
      _ = exp (l ^ 2 * (∑ j ∈ range n, b j ^ 2) / 2) := by
          rw [← exp_sum]
          congr 1
          rw [mul_sum, sum_div]
          exact sum_congr rfl fun j _ ↦ by ring

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The process of the supermartingale is nonnegative and starts with mean `1`. -/
private theorem cosh_process_facts (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0) (l : ℝ) :
    (0 : ℕ → Ω → ℝ) ≤ (fun k ω ↦ cosh (l * ‖M k ω‖) / ∏ j ∈ range k, cosh (l * b j)) ∧
      ∫ ω, cosh (l * ‖M 0 ω‖) / ∏ j ∈ range 0, cosh (l * b j) ∂μ = 1 := by
  refine ⟨fun k ω ↦ div_nonneg (cosh_pos _).le (prod_pos fun j _ ↦ cosh_pos _).le, ?_⟩
  rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ))]
  · simp
  · filter_upwards [h0] with ω hω
    simp [hω]

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
/-- `cosh x ≥ eˣ / 2`. -/
private theorem exp_div_two_le_cosh (x : ℝ) : exp x / 2 ≤ cosh x := by
  rw [cosh_eq]
  linarith [exp_pos (-x)]

/-- **For a martingale with values in a real Hilbert space, starting at $0$, whose increments of
mean zero given the past have norms at most numbers $b_k$, and for $t \ge 0$ and $B_n > 0$, the
largest norm up to time $n$ is at least $t$ with probability at most $2 \exp(-t^2/(2 B_n))$.** Let
$(\Omega, P)$ be a probability space with a filtration $(\mathcal F_k)_{k \ge 0}$, the information
available after $k$ steps, and let $E$ be a real Hilbert space. Let $(M_k)_{k \ge 0}$ be a
martingale with values in $E$: $M_k$ is $\mathcal F_k$-measurable and integrable and
$\mathbb E[M_{k+1} \mid \mathcal F_k] = M_k$, so that each increment $M_{k+1} - M_k$ has mean zero
given the past. Assume $M_0 = 0$ and $\|M_{k+1} - M_k\| \le b_k$ almost surely, where the bounds
$b_k$ are numbers, and let $B_n = \sum_{k < n} b_k^2$. Let $n$ be a natural number with $B_n > 0$
and $t \ge 0$. Then

$$P\Bigl(\max_{k \le n} \|M_k\| \ge t\Bigr) \le 2 \exp\Bigl(-\frac{t^2}{2 B_n}\Bigr).$$

No constant depends on $E$. For $t = 0$ the bound is $2$.

Source: for martingales with values in a Hilbert space whose increments have norms at most $b_k$, a
supermartingale built on $\cosh(\lambda \|x\|)$ and the bound $2 \exp(-t^2/(2 \sum_k b_k^2))$ for
the probability that the largest norm is at least $t$ are known: I. Pinelis, *Optimum bounds for the
distributions of martingales in Banach spaces*, Annals of Probability 22 (1994), 1679–1706 (not
read; unverified). For $E = \mathbb R$, increments bounded at every outcome and the last value
alone, the bound $P(|M_n| \ge t) \le 2 \exp(-t^2/(2 B_n))$ for $t > 0$ also follows from Azuma's
inequality applied to $M$ and to $-M$: K. Azuma, *Weighted sums of certain dependent random
variables*, Tôhoku Mathematical Journal 19 (1967), 357–367 (not read; unverified); Y. Zhao, *The
Probabilistic Method in Combinatorics*, MIT 18.218 notes, 2019, Theorem 8.6 (not read; unverified).
Derived here: the statement in this form. -/
theorem measureReal_exists_norm_ge_le (hM : Martingale M ℱ μ) (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hB : 0 < ∑ j ∈ range n, b j ^ 2) :
    μ.real {ω | ∃ k ≤ n, t ≤ ‖M k ω‖} ≤ 2 * exp (-t ^ 2 / (2 * ∑ j ∈ range n, b j ^ 2)) := by
  set B := ∑ j ∈ range n, b j ^ 2 with hBdef
  set l := t / B with hl
  have hl0 : 0 ≤ l := div_nonneg ht hB.le
  obtain ⟨hsup, hint⟩ := supermartingale_cosh_norm hM h0 hb l
  obtain ⟨hnn, hZ0⟩ := cosh_process_facts (b := b) h0 l
  set c := ∏ j ∈ range n, cosh (l * b j) with hcdef
  have hcpos : 0 < c := prod_pos fun j _ ↦ cosh_pos _
  have ha : 0 < cosh (l * t) / c := div_pos (cosh_pos _) hcpos
  have hville := hsup.ville_maximal_ineq_finite (N := n) hnn ha
  rw [hZ0] at hville
  have hsub : {ω | ∃ k ≤ n, t ≤ ‖M k ω‖} ⊆
      {ω | ∃ k ≤ n, cosh (l * t) / c ≤ cosh (l * ‖M k ω‖) / ∏ j ∈ range k, cosh (l * b j)} := by
    rintro ω ⟨k, hk, htk⟩
    refine ⟨k, hk, ?_⟩
    have hck : ∏ j ∈ range k, cosh (l * b j) ≤ c :=
      prod_le_prod_of_subset_of_one_le₀ (range_subset_range.2 hk)
        (fun j _ ↦ (cosh_pos _).le) fun j _ _ ↦ one_le_cosh _
    have hckpos : 0 < ∏ j ∈ range k, cosh (l * b j) := prod_pos fun j _ ↦ cosh_pos _
    calc cosh (l * t) / c ≤ cosh (l * ‖M k ω‖) / c := by
          gcongr
          rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg hl0 ht),
            abs_of_nonneg (mul_nonneg hl0 (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left htk hl0
      _ ≤ cosh (l * ‖M k ω‖) / ∏ j ∈ range k, cosh (l * b j) :=
          div_le_div_of_nonneg_left (cosh_pos _).le hckpos hck
  have hP : μ.real {ω | ∃ k ≤ n, t ≤ ‖M k ω‖} ≤ c / cosh (l * t) := by
    rw [le_div_iff₀ (cosh_pos _)]
    have := (measureReal_mono hsub).trans ((le_div_iff₀' ha).2 hville)
    rw [one_div_div] at this
    rwa [le_div_iff₀ (cosh_pos _)] at this
  refine hP.trans ?_
  have hc := (hint n).2
  rw [← hBdef] at hc
  calc c / cosh (l * t) ≤ exp (l ^ 2 * B / 2) / (exp (l * t) / 2) :=
        div_le_div₀ (exp_pos _).le hc (by positivity) (exp_div_two_le_cosh _)
    _ = 2 * exp (l ^ 2 * B / 2 - l * t) := by
        rw [exp_sub]
        field_simp
    _ = 2 * exp (-t ^ 2 / (2 * B)) := by
        congr 2
        rw [hl]
        field_simp
        ring

/-- **For a martingale with values in a real Hilbert space, starting at $0$, whose increments of
mean zero given the past have norms at most numbers $b_k$, and for $\lambda > 0$ and $\delta > 0$,
the probability that $\|M_k\| \ge \log(2/\delta)/\lambda + \lambda B_k/2$ for some $k$ is at most
$\delta$.** Let $(\Omega, P)$ be a probability space with a filtration $(\mathcal F_k)_{k \ge 0}$,
the information available after $k$ steps, and let $E$ be a real Hilbert space. Let
$(M_k)_{k \ge 0}$ be a martingale with values in $E$: $M_k$ is $\mathcal F_k$-measurable and
integrable and $\mathbb E[M_{k+1} \mid \mathcal F_k] = M_k$, so that each increment $M_{k+1} - M_k$
has mean zero given the past. Assume $M_0 = 0$ and $\|M_{k+1} - M_k\| \le b_k$ almost surely, where
the bounds $b_k$ are numbers, and let $B_n = \sum_{k < n} b_k^2$. Let $\lambda > 0$ and
$\delta > 0$. Then

$$P\Bigl(\exists k,\ \|M_k\| \ge \frac{\log(2/\delta)}{\lambda} + \frac{\lambda B_k}{2}\Bigr)
  \le \delta:$$

with probability at least $1 - \delta$, $\|M_k\| < \log(2/\delta)/\lambda + \lambda B_k/2$ at every
time $k$ at once.

Source: derived here, except that for $E = \mathbb R$, a constant bound $b_k = b$ and a standard
Borel space it follows, through the conditional Hoeffding lemma, from the time-uniform linear
boundary for conditionally sub-Gaussian increments with variance proxy $b^2$, applied to both sides:
S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic
confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, Section 2, Lemma 1, equation (2.5),
p. 1061. Derived here are bounds that change with $k$ and every Hilbert space. -/
theorem measureReal_exists_norm_ge_log_le (hM : Martingale M ℱ μ) (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) :
    μ.real {ω | ∃ k, log (2 / δ) / l + l * (∑ j ∈ range k, b j ^ 2) / 2 ≤ ‖M k ω‖} ≤ δ := by
  obtain ⟨hsup, hint⟩ := supermartingale_cosh_norm hM h0 hb l
  obtain ⟨hnn, hZ0⟩ := cosh_process_facts (b := b) h0 l
  have ha : 0 < 1 / δ := one_div_pos.2 hδ
  have hville := hsup.ville_maximal_ineq hnn ha
  rw [hZ0] at hville
  have hsub : {ω | ∃ k, log (2 / δ) / l + l * (∑ j ∈ range k, b j ^ 2) / 2 ≤ ‖M k ω‖} ⊆
      {ω | ∃ k, 1 / δ ≤ cosh (l * ‖M k ω‖) / ∏ j ∈ range k, cosh (l * b j)} := by
    rintro ω ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hckpos : 0 < ∏ j ∈ range k, cosh (l * b j) := prod_pos fun j _ ↦ cosh_pos _
    have hc := (hint k).2
    have hexp : log (2 / δ) + l ^ 2 * (∑ j ∈ range k, b j ^ 2) / 2 ≤ l * ‖M k ω‖ := by
      have := mul_le_mul_of_nonneg_left hk hl.le
      rw [mul_add, mul_div_cancel₀ _ hl.ne'] at this
      linarith
    rw [le_div_iff₀ hckpos]
    calc 1 / δ * ∏ j ∈ range k, cosh (l * b j) ≤
          1 / δ * exp (l ^ 2 * (∑ j ∈ range k, b j ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hc ha.le
      _ = exp (log (2 / δ) + l ^ 2 * (∑ j ∈ range k, b j ^ 2) / 2) / 2 := by
          rw [exp_add, exp_log (div_pos two_pos hδ)]
          field_simp
      _ ≤ exp (l * ‖M k ω‖) / 2 := by gcongr
      _ ≤ cosh (l * ‖M k ω‖) := exp_div_two_le_cosh _
  have := (measureReal_mono hsub).trans ((le_div_iff₀' ha).2 hville)
  rwa [one_div_one_div] at this

/-- The mean square norm is at most the sum of the squared bounds (orthogonal increments). -/
private theorem integral_norm_sq_le (hM : Martingale M ℱ μ) (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) (n : ℕ) :
    ∫ ω, ‖M n ω‖ ^ 2 ∂μ ≤ ∑ j ∈ range n, b j ^ 2 := by
  have hsqint : ∀ k, Integrable (fun ω ↦ ‖M k ω‖ ^ 2) μ := fun k ↦
    Integrable.of_bound (((hM.1 k).mono (ℱ.le k)).aestronglyMeasurable.norm.pow 2)
      ((∑ j ∈ range k, b j) ^ 2) (by
        filter_upwards [ae_norm_le h0 hb k] with ω h
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2)
  induction n with
  | zero =>
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))]
    · simp
    · filter_upwards [h0] with ω hω
      simp [hω]
  | succ k ih =>
    obtain ⟨hint_inner, hzero⟩ := condExp_inner_increment hM hb k (hM.1 k) (ae_norm_le h0 hb k)
    have hcross : ∫ ω, inner ℝ (M k ω) (M (k + 1) ω - M k ω) ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hzero]
      simp
    have hDsq : Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ :=
      Integrable.of_bound ((((hM.1 (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hM.1 k).mono (ℱ.le k))).aestronglyMeasurable.norm.pow 2) (b k ^ 2) (by
        filter_upwards [hb k] with ω h
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2)
    have hexp : ∀ ω, ‖M (k + 1) ω‖ ^ 2 = ‖M k ω‖ ^ 2 +
        2 * inner ℝ (M k ω) (M (k + 1) ω - M k ω) + ‖M (k + 1) ω - M k ω‖ ^ 2 := fun ω ↦ by
      rw [← norm_add_sq_real, add_sub_cancel]
    simp only [hexp]
    have hA : Integrable (fun ω ↦ ‖M k ω‖ ^ 2 +
        2 * inner ℝ (M k ω) (M (k + 1) ω - M k ω)) μ := (hsqint k).add (hint_inner.const_mul 2)
    rw [integral_add hA hDsq, integral_add (hsqint k) (hint_inner.const_mul 2),
      integral_const_mul, hcross, mul_zero, add_zero, sum_range_succ]
    have hD : ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ 2 ∂μ ≤ b k ^ 2 := by
      calc ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ 2 ∂μ ≤ ∫ _ω, b k ^ 2 ∂μ := by
            refine integral_mono_ae hDsq (integrable_const _) ?_
            filter_upwards [hb k] with ω h
            exact pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = b k ^ 2 := by simp
    linarith

/-- **For a martingale with values in a real Hilbert space, starting at $0$, whose increments of
mean zero given the past have norms at most a number $c$, and for $n \ge 1$, the mean $M_n/n$ has
norm at least $\varepsilon \ge 0$ with probability at most $2 \exp(-n \varepsilon^2/(2c^2))$ when
$c > 0$, and mean square norm at most $c^2/n$.** Let $(\Omega, P)$ be a probability space with a
filtration $(\mathcal F_k)_{k \ge 0}$ and $E$ a real Hilbert space, and let $(M_k)$ be a martingale
with values in $E$, so that each increment has mean zero given the past, with $M_0 = 0$ and
$\|M_{k+1} - M_k\| \le c$ almost surely for a number $c$. Let $n \ge 1$. Then

1. for $\varepsilon \ge 0$ and $c > 0$,
   $P(\|M_n/n\| \ge \varepsilon) \le 2 \exp(-n \varepsilon^2/(2c^2))$;
2. $\mathbb E \|M_n/n\|^2 \le c^2/n$.

Source: derived here, except that for $E = \mathbb R$ and increments bounded at every outcome, item
1 follows from Azuma's inequality applied to $M$ and to $-M$: K. Azuma, *Weighted sums of certain
dependent random variables*, Tôhoku Mathematical Journal 19 (1967), 357–367 (not read; unverified);
Y. Zhao, *The Probabilistic Method in Combinatorics*, MIT 18.218 notes, 2019, Theorem 8.6 (not read;
unverified). -/
theorem norm_smul_mean_le (hM : Martingale M ℱ μ) (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0) {c : ℝ}
    (hc : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (∀ ε, 0 ≤ ε → 0 < c →
      μ.real {ω | ε ≤ ‖(n : ℝ)⁻¹ • M n ω‖} ≤ 2 * exp (-(n * ε ^ 2) / (2 * c ^ 2))) ∧
      ∫ ω, ‖(n : ℝ)⁻¹ • M n ω‖ ^ 2 ∂μ ≤ c ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun ε hε hc0 ↦ ?_, ?_⟩
  · have hB : ∑ j ∈ range n, c ^ 2 = n * c ^ 2 := by simp
    have h := measureReal_exists_norm_ge_le hM h0 hc n (mul_nonneg hn'.le hε)
      (by rw [hB]; positivity)
    rw [hB] at h
    have hsub : {ω | ε ≤ ‖(n : ℝ)⁻¹ • M n ω‖} ⊆ {ω | ∃ k ≤ n, (n : ℝ) * ε ≤ ‖M k ω‖} := by
      intro ω hω
      refine ⟨n, le_rfl, ?_⟩
      have hω' : ε ≤ ‖(n : ℝ)⁻¹ • M n ω‖ := hω
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn', inv_mul_eq_div,
        le_div_iff₀ hn'] at hω'
      linarith
    refine (measureReal_mono hsub).trans (h.trans (le_of_eq ?_))
    congr 2
    field_simp
  · have hsq := integral_norm_sq_le hM h0 hc n
    simp only [sum_const, card_range, nsmul_eq_mul] at hsq
    have : ∀ ω, ‖(n : ℝ)⁻¹ • M n ω‖ ^ 2 = (n : ℝ)⁻¹ ^ 2 * ‖M n ω‖ ^ 2 := fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn', mul_pow]
    simp only [this]
    rw [integral_const_mul]
    calc (n : ℝ)⁻¹ ^ 2 * ∫ ω, ‖M n ω‖ ^ 2 ∂μ ≤ (n : ℝ)⁻¹ ^ 2 * (n * c ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = c ^ 2 / n := by field_simp

end MathlibExt.Probability.Concentration.HilbertMartingale
