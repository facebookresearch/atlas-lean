/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLUCB.Policy
public import CSLibExt.MachineLearning.UCB.RegretBound
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Fixed-sample remainder for a suboptimal kl-UCB arm

In the analysis of kl-UCB, a suboptimal arm of mean $p$ keeps being pulled while the mean
$\overline X_n$ of its first $n$ rewards is at least the optimal mean $q$, or while
$n\, d(\overline X_n, q)$ stays below the exploration budget $F$, $d$ being the Bernoulli relative
entropy. Past $n_0 = \lceil F / D \rceil$ pulls, with $D = d(p, q)$, both events force
$\overline X_n$ to exceed $p$ by a margin that grows with $n$, so their probabilities are small and
add up to a bounded remainder (`tsum_measure_far_le`):

$$
\sum_{n > n_0} \mathbb{P}\bigl\{\overline X_n \ge q \ \text{or}\
  n\, d(\overline X_n, q) \le F\bigr\} \le \frac{\sqrt{2\pi}\, L}{D^{3/2}} \sqrt F
  + \frac{2 L^2}{D^2}, \qquad L = \log \frac{q (1 - p)}{p (1 - q)}.
$$

## Implementation notes

The map $x \mapsto d(x, q) - d(x, p)$ is affine, so $d(x, q) \ge D - L (x - p)$ on $[0, 1]$; at
$x = q$ this gives $q - p \ge D / L$. Either event therefore forces
$\overline X_n \ge p + u_n$ with $u_n = (D - F/n)/L > 0$, whose probability is at most
$e^{-2 n u_n^2}$ by Hoeffding's inequality. With $r = F/D$, $s = n - r$ and $c = D^2/(2L^2)$,
$2 n u_n^2 = 4 c s^2 / (r + s) \ge c \min(s^2/r, s)$, and $s \ge j + 1$ for $n = n_0 + 1 + j$. The
sums of $e^{-c (j+1)^2 / r}$ and $e^{-c (j+1)}$ are at most the integrals over $(0, \infty)$, which
are $\frac12 \sqrt{\pi r / c}$ and $1/c$.

## References

* O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
  confidence bounds for optimal sequential allocation*, Annals of Statistics 41 (2013).
-/

public section

open Finset MeasureTheory ProbabilityTheory Real
open MathlibExt.InformationTheory
open scoped ENNReal unitInterval

namespace Cslib.MachineLearning.KLUCB

-- A nonnegative function, nonincreasing on `[0, ∞)` and integrable on `(0, ∞)`, has its values at
-- `1, …, N` summing to at most its integral over `(0, ∞)`.
private theorem sum_le_integral_Ioi {g : ℝ → ℝ} (hmono : AntitoneOn g (Set.Ici 0))
    (hpos : ∀ x, 0 ≤ g x) (hint : IntegrableOn g (Set.Ioi 0)) (N : ℕ) :
    ∑ j ∈ range N, g (j + 1) ≤ ∫ x in Set.Ioi 0, g x := by
  have h1 := (hmono.mono
    (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) (0 + N) ⊆ Set.Ici 0)).sum_le_integral
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at h1
  refine h1.trans ?_
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
  exact setIntegral_mono_set hint (ae_of_all _ fun x ↦ hpos x)
    (Filter.Eventually.of_forall fun x hx ↦ Set.Ioc_subset_Ioi_self hx)

-- The tangent line of the binary relative entropy at `p`: for `0 < p, q < 1`, with
-- `D = d(p, q)` and `L = log (q (1 - p) / (p (1 - q)))`, every `x ∈ [0, 1]` has
-- `D - L (x - p) ≤ d(x, q)`.
private theorem le_toReal_binaryRelativeEntropy {p q : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (x : I) :
    (binaryRelativeEntropy p q).toReal -
        Real.log (q * (1 - p) / (p * (1 - q))) * (x - p) ≤
      (binaryRelativeEntropy x q).toReal := by
  have hp0' : p ≠ 0 := fun h ↦ by simp [h] at hp0
  have hp1' : p ≠ 1 := fun h ↦ by simp [h] at hp1
  have hq0' : q ≠ 0 := fun h ↦ by simp [h] at hq0
  have hq1' : q ≠ 1 := fun h ↦ by simp [h] at hq1
  have hx := toReal_binaryRelativeEntropy_sub_toReal (x := x) hq0' hq1' hp0' hp1'
  have hpx := toReal_binaryRelativeEntropy_sub_toReal (x := p) hq0' hq1' hp0' hp1'
  rw [(binaryRelativeEntropy_eq_zero_iff p p).2 rfl, ENNReal.toReal_zero] at hpx
  have hL : Real.log (q * (1 - p) / (p * (1 - q))) =
      Real.log (q / p) - Real.log ((1 - q) / (1 - p)) := by
    rw [← Real.log_div (by positivity) (div_pos (by linarith) (by linarith)).ne']
    congr 1
    field_simp
  have hnn : 0 ≤ (binaryRelativeEntropy x p).toReal := ENNReal.toReal_nonneg
  rw [hL]
  nlinarith

-- The exponent: for `c, r > 0` and `s ≥ j + 1`, `exp (-4 c s² / (r + s))` is at most
-- `exp (-(c / r) (j + 1)²) + exp (-c (j + 1))`.
private theorem exp_neg_le_add {c r s : ℝ} (j : ℕ) (hc : 0 < c) (hr : 0 < r)
    (hs : (j : ℝ) + 1 ≤ s) :
    exp (-(4 * c * s ^ 2 / (r + s))) ≤
      exp (-(c / r) * ((j : ℝ) + 1) ^ 2) + exp (-c * ((j : ℝ) + 1)) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hspos : 0 < s := by linarith
  have hrs : 0 < r + s := by linarith
  rcases le_or_gt s r with hsr | hsr
  · have hle : (c / r) * ((j : ℝ) + 1) ^ 2 ≤ 4 * c * s ^ 2 / (r + s) := by
      have h1 : ((j : ℝ) + 1) ^ 2 ≤ s ^ 2 := by nlinarith
      have h2 : ((j : ℝ) + 1) ^ 2 * (r + s) ≤ s ^ 2 * (2 * r) :=
        mul_le_mul h1 (by linarith) hrs.le (sq_nonneg s)
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hr hrs]
      nlinarith [mul_le_mul_of_nonneg_left h2 hc.le,
        mul_nonneg (mul_nonneg hc.le (sq_nonneg s)) hr.le]
    have h := Real.exp_le_exp.2 (neg_le_neg hle)
    rw [neg_mul_eq_neg_mul] at h
    linarith [Real.exp_pos (-c * ((j : ℝ) + 1))]
  · have hle : c * ((j : ℝ) + 1) ≤ 4 * c * s ^ 2 / (r + s) := by
      rw [le_div_iff₀ hrs]
      nlinarith [mul_le_mul_of_nonneg_left hs hc.le, mul_pos hc hspos]
    have h := Real.exp_le_exp.2 (neg_le_neg hle)
    rw [neg_mul_eq_neg_mul] at h
    linarith [Real.exp_pos (-(c / r) * ((j : ℝ) + 1) ^ 2)]

-- One term of the sum: for `n ≥ r + (j + 1)`, with `r = F / D` and `c = D² / (2 L²)`, the event
-- of `n` samples has probability at most `exp (-(c / r) (j + 1)²) + exp (-c (j + 1))`.
private theorem measure_far_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ)
    (hmeas : ∀ n, AEMeasurable (X n) μ) (hbd : ∀ n, ∀ᵐ ω ∂μ, X n ω ∈ Set.Icc 0 1)
    {p q : I} (hmean : ∀ n, μ[X n] = (p : ℝ)) {F D L : ℝ} (hF : 0 < F) (hDpos : 0 < D)
    (hLpos : 0 < L) (htan : ∀ x : I, D - L * (x - p) ≤ (binaryRelativeEntropy x q).toReal)
    (hgap : D / L ≤ q - p) (j n : ℕ) (hn : F / D + (j + 1) ≤ n) :
    μ {ω | (q : ℝ) ≤ UCB.empMean (fun s ↦ X s ω) n ∨
        (n : ℝ≥0∞) * binaryRelativeEntropy (Set.projIcc 0 1 zero_le_one
          (UCB.empMean (fun s ↦ X s ω) n)) q ≤ ENNReal.ofReal F} ≤
      ENNReal.ofReal (exp (-(D ^ 2 / (2 * L ^ 2) / (F / D)) * ((j : ℝ) + 1) ^ 2) +
        exp (-(D ^ 2 / (2 * L ^ 2)) * ((j : ℝ) + 1))) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hr : 0 < F / D := div_pos hF hDpos
  have hnpos : (0 : ℝ) < n := by linarith
  set u := (D - F / n) / L with hu
  have hFn : F / n < D := by
    rw [div_lt_iff₀ hnpos]
    have h1 : F = F / D * D := by field_simp
    nlinarith
  have hupos : 0 < u := div_pos (by linarith) hLpos
  have huD : u < D / L := div_lt_div_of_pos_right (by linarith [div_pos hF hnpos]) hLpos
  -- The event forces `p + u ≤ X̄_n`, the deviation of Hoeffding's inequality.
  have hsub : {ω | (q : ℝ) ≤ UCB.empMean (fun s ↦ X s ω) n ∨
      (n : ℝ≥0∞) * binaryRelativeEntropy (Set.projIcc 0 1 zero_le_one
        (UCB.empMean (fun s ↦ X s ω) n)) q ≤ ENNReal.ofReal F} ⊆
      {ω | u ≤ (1 / n : ℝ) * ∑ s : Fin n, X s ω - (1 / n : ℝ) * ∑ s : Fin n, μ[X s]} := by
    intro ω hω
    have hmeanp : (1 / n : ℝ) * ∑ s : Fin n, μ[X s] = p := by
      simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hbar : (1 / n : ℝ) * ∑ s : Fin n, X s ω = UCB.empMean (fun s ↦ X s ω) n := by
      rw [UCB.empMean, Fin.sum_univ_eq_sum_range (fun s ↦ X s ω) n]
      field_simp
    simp only [Set.mem_ofPred_eq, hmeanp, hbar] at hω ⊢
    rcases hω with hge | hle
    · linarith
    · set x : I := Set.projIcc 0 1 zero_le_one (UCB.empMean (fun s ↦ X s ω) n) with hx
      have hfin : binaryRelativeEntropy x q ≠ ∞ := by
        intro htop
        rw [htop, ENNReal.mul_top (by exact_mod_cast hnpos.ne')] at hle
        exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
      have hle' : (n : ℝ) * (binaryRelativeEntropy x q).toReal ≤ F := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hF.le] at this
      have hxq := htan x
      have hdx : (binaryRelativeEntropy x q).toReal ≤ F / n := by
        rw [le_div_iff₀ hnpos]
        linarith
      have hxu : (p : ℝ) + u ≤ x := by
        have h1 : D - F / n ≤ L * (x - p) := by linarith
        have h2 : u ≤ x - p := by rw [hu, div_le_iff₀ hLpos]; linarith
        linarith
      have hxpos : 0 < (x : ℝ) := by linarith [p.2.1]
      rw [hx, Set.coe_projIcc] at hxu hxpos
      rcases le_or_gt (UCB.empMean (fun s ↦ X s ω) n) 0 with hneg | hpos
      · rw [max_eq_left (by linarith [min_le_right (1 : ℝ) (UCB.empMean (fun s ↦ X s ω) n)])]
          at hxpos
        exact absurd hxpos (lt_irrefl 0)
      · linarith [max_eq_right (le_min zero_le_one hpos.le), min_le_right (1 : ℝ)
          (UCB.empMean (fun s ↦ X s ω) n)]
  -- Hoeffding's inequality.
  have hhoef := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le
    (Z := fun s : Fin n ↦ X s) (hX.precomp Fin.val_injective) (fun s ↦ hmeas s)
    (fun s ↦ hbd s) hupos.le
  simp only [sub_zero, one_pow, div_one] at hhoef
  -- The exponent, with `s = n - F / D`.
  have hkey : -2 * n * u ^ 2 = -(4 * (D ^ 2 / (2 * L ^ 2)) * (n - F / D) ^ 2 /
      (F / D + (n - F / D))) := by
    rw [hu]
    field_simp
    ring
  have hexp := exp_neg_le_add (c := D ^ 2 / (2 * L ^ 2)) (r := F / D) (s := n - F / D) j
    (by positivity) hr (by linarith)
  rw [← hkey] at hexp
  calc μ _ ≤ μ {ω | u ≤ (1 / n : ℝ) * ∑ s : Fin n, X s ω -
        (1 / n : ℝ) * ∑ s : Fin n, μ[X s]} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | u ≤ (1 / n : ℝ) * ∑ s : Fin n, X s ω -
        (1 / n : ℝ) * ∑ s : Fin n, μ[X s]}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hhoef.trans hexp)

/-- **For independent variables in $[0, 1]$ of mean $p$, $0 < p < q < 1$ and $F > 0$, with
$D = d(p, q)$, $L = \log \frac{q(1-p)}{p(1-q)}$ and $n_0 = \lceil F/D \rceil$, the probabilities
that $\overline X_n \ge q$ or $n\, d(\overline X_n, q) \le F$ sum over $n > n_0$ to at most
$\frac{\sqrt{2\pi}\, L}{D^{3/2}} \sqrt F + \frac{2 L^2}{D^2}$.** Let $X_0, X_1, \dots$ be
independent random variables with values in $[0, 1]$, each with mean $p$, where $0 < p < q < 1$,
and let $\overline X_n = \frac1n \sum_{s < n} X_s$. Let $F > 0$, let $d$ be the Bernoulli relative
entropy, $D = d(p, q) > 0$, $L = \log \frac{q(1-p)}{p(1-q)} > 0$ and $n_0 = \lceil F/D \rceil$.
Then

$$
\sum_{n = n_0 + 1}^{\infty} \mathbb{P}\bigl\{\overline X_n \ge q \ \text{or}\
  n\, d(\overline X_n, q) \le F\bigr\} \le \frac{\sqrt{2\pi}\, L}{D \sqrt D} \sqrt F
  + \frac{2 L^2}{D^2}.
$$

Inside $d$, the mean $\overline X_n$ is clipped to $[0, 1]$, which changes nothing for values in
$[0, 1]$; the variables need not be identically distributed.

Source: derived here; in substance, O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and
G. Stoltz, *Kullback–Leibler upper confidence bounds for optimal sequential allocation*, Annals of
Statistics 41 (2013). -/
theorem tsum_measure_far_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ)
    (hmeas : ∀ n, AEMeasurable (X n) μ) (hbd : ∀ n, ∀ᵐ ω ∂μ, X n ω ∈ Set.Icc 0 1)
    {p q : I} (hmean : ∀ n, μ[X n] = (p : ℝ)) (hp : 0 < (p : ℝ)) (hpq : p < q)
    (hq : (q : ℝ) < 1) {F : ℝ} (hF : 0 < F) {D L : ℝ}
    (hD : D = (binaryRelativeEntropy p q).toReal)
    (hL : L = Real.log (q * (1 - p) / (p * (1 - q)))) :
    ∑' j : ℕ, μ {ω | (q : ℝ) ≤ UCB.empMean (fun s ↦ X s ω) (⌈F / D⌉₊ + 1 + j) ∨
        ((⌈F / D⌉₊ + 1 + j : ℕ) : ℝ≥0∞) * binaryRelativeEntropy (Set.projIcc 0 1 zero_le_one
          (UCB.empMean (fun s ↦ X s ω) (⌈F / D⌉₊ + 1 + j))) q ≤ ENNReal.ofReal F} ≤
      ENNReal.ofReal (√(2 * π) * L / (D * √D) * √F + 2 * L ^ 2 / D ^ 2) := by
  have hpq' : (p : ℝ) < q := hpq
  have hp1 : (p : ℝ) < 1 := hpq'.trans hq
  have hq0 : 0 < (q : ℝ) := hp.trans hpq'
  -- `D > 0` and `L > 0`.
  have hDpos : 0 < D := by
    rw [hD]
    exact toReal_binaryRelativeEntropy_pos hpq.ne (fun h ↦ by simp [h] at hq0)
      (fun h ↦ by simp [h] at hq)
  have hLpos : 0 < L := by
    rw [hL]
    refine Real.log_pos ?_
    rw [one_lt_div (mul_pos hp (by linarith))]
    nlinarith
  have htan : ∀ x : I, D - L * (x - p) ≤ (binaryRelativeEntropy x q).toReal := fun x ↦ by
    have h := le_toReal_binaryRelativeEntropy hp hp1 hq0 hq x
    rwa [← hD, ← hL] at h
  -- At `x = q`: `q - p ≥ D / L`.
  have hgap : D / L ≤ q - p := by
    have h := htan q
    rw [(binaryRelativeEntropy_eq_zero_iff q q).2 rfl, ENNReal.toReal_zero] at h
    rw [div_le_iff₀ hLpos]
    linarith
  set c := D ^ 2 / (2 * L ^ 2) with hc
  set r := F / D with hr
  have hrpos : 0 < r := div_pos hF hDpos
  have hcpos : 0 < c := by positivity
  -- The sums of the two exponentials.
  have hg1 : ∀ N : ℕ, ∑ j ∈ range N, exp (-(c / r) * ((j : ℝ) + 1) ^ 2) ≤
      √(π / (c / r)) / 2 := by
    intro N
    rw [← integral_gaussian_Ioi]
    refine sum_le_integral_Ioi (g := fun x ↦ exp (-(c / r) * x ^ 2)) ?_ (fun x ↦ (exp_pos _).le)
      (integrable_exp_neg_mul_sq (div_pos hcpos hrpos)).integrableOn N
    intro x hx y hy hxy
    refine Real.exp_le_exp.2 ?_
    have : x ^ 2 ≤ y ^ 2 := by nlinarith [Set.mem_Ici.1 hx]
    nlinarith [div_pos hcpos hrpos]
  have hg2 : ∀ N : ℕ, ∑ j ∈ range N, exp (-c * ((j : ℝ) + 1)) ≤ 1 / c := by
    intro N
    have hI : ∫ x in Set.Ioi (0 : ℝ), exp (-c * x) = 1 / c := by
      rw [integral_exp_mul_Ioi (by linarith) 0]
      simp
    rw [← hI]
    refine sum_le_integral_Ioi (g := fun x ↦ exp (-c * x)) ?_ (fun x ↦ (exp_pos _).le)
      (integrableOn_exp_mul_Ioi (by linarith) 0) N
    intro x _ y _ hxy
    exact Real.exp_le_exp.2 (by nlinarith)
  -- The final constant.
  have hconst : √(π / (c / r)) / 2 + 1 / c ≤
      √(2 * π) * L / (D * √D) * √F + 2 * L ^ 2 / D ^ 2 := by
    have hR : √(π / (c / r)) = √(2 * π) * L / (D * √D) * √F := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have hsq : √(2 * π) * L / (D * √D) * √F * (√(2 * π) * L / (D * √D) * √F) =
          √(2 * π) ^ 2 * L ^ 2 * √F ^ 2 / (D ^ 2 * √D ^ 2) := by
        field_simp
      rw [hsq, Real.sq_sqrt (by positivity), Real.sq_sqrt hF.le, Real.sq_sqrt hDpos.le, hc, hr]
      field_simp
    have h1c : 1 / c = 2 * L ^ 2 / D ^ 2 := by rw [hc]; field_simp
    rw [hR, h1c]
    have : 0 ≤ √(2 * π) * L / (D * √D) * √F := by positivity
    linarith
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  calc ∑ j ∈ range N, _ ≤ ∑ j ∈ range N,
        ENNReal.ofReal (exp (-(c / r) * ((j : ℝ) + 1) ^ 2) + exp (-c * ((j : ℝ) + 1))) :=
        sum_le_sum fun j _ ↦ measure_far_le hX hmeas hbd hmean hF hDpos hLpos htan hgap j _
          (by push_cast; linarith [Nat.le_ceil (F / D)])
    _ = ENNReal.ofReal (∑ j ∈ range N,
        (exp (-(c / r) * ((j : ℝ) + 1) ^ 2) + exp (-c * ((j : ℝ) + 1)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sum_add_distrib]
        linarith [hg1 N, hg2 N]

end Cslib.MachineLearning.KLUCB
