/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.PrimeMean

/-!
# Recovering the sum of logarithms of primes

An affine lower bound for the first mean multiplied by the cutoff has slope
equal to the partial sum, including any term at the cutoff. Evaluate this
lower bound to the left and to the right. Doubling the exponent in the
modulus allowance keeps all shifted cutoffs in range.
-/

open Finset Filter PerronKernel Real
noncomputable section

namespace PerronKernel

private lemma mul_mean {x : ℝ} (hx : 0 < x) (f : ℕ → ℝ) :
    x * firstMean f x = ∑ n ∈ Icc 0 ⌊x⌋₊, f n * (x - n) := by
  rw [firstMean, Nat.range_succ_eq_Icc_zero, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  field_simp

/-- For $x,y>0$ and nonnegative real weights $f(n)$, let $F(t)$ be $t$ times `firstMean f t`.
Then $F(y) ≥ F(x)+(y-x)\sum_{0 ≤ n ≤ x}f(n)$, including when $x$ is an integer. -/
public lemma firstMean_support {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    x * firstMean f x + (y - x) * (∑ n ∈ Icc 0 ⌊x⌋₊, f n) ≤ y * firstMean f y := by
  rw [mul_mean hx, mul_mean hy, mul_sum, ← sum_add_distrib]
  simp_rw [show ∀ n : ℕ, f n * (x - n) + (y - x) * f n = f n * (y - n) from fun n ↦ by ring]
  rcases le_total x y with h | h
  · refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono h)) ?_
    intro n hn _
    exact mul_nonneg (hf n) (sub_nonneg.mpr ((Nat.le_floor_iff hy.le).mp (mem_Icc.mp hn).2))
  · refine sum_le_sum_of_subset_of_nonpos (Icc_subset_Icc_right (Nat.floor_mono h)) ?_
    intro n _ hn
    exact mul_nonpos_of_nonneg_of_nonpos (hf n) (sub_nonpos.mpr (le_of_not_ge fun he ↦
      hn (mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor he⟩)))

private lemma slopes {x h K m : ℝ} (hx : 0 < x) (hh : 0 < h) (hu : h ≤ 1 / 2)
    (hm : 1 ≤ m) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (he : ∀ t : ℝ, x / 2 ≤ t → t ≤ 2 * x →
      |t * firstMean f t - t ^ 2 / (2 * m)| ≤ 4 * K * x ^ 2 * h ^ 2) :
    |(∑ n ∈ Icc 0 ⌊x⌋₊, f n) - x / m| ≤ (8 * K + 1) * x * h := by
  have hp : 0 < x * h := by positivity
  have hs : x * h ≤ x / 2 := by nlinarith
  have hv : 0 < x - x * h := by linarith
  have h₀ := (abs_le.mp (he x (by linarith) (by linarith))).1
  have h₁ := (abs_le.mp (he (x - x * h) (by linarith) (by linarith))).2
  have h₂ := (abs_le.mp (he (x + x * h) (by linarith) (by linarith))).2
  have hl := firstMean_support hx hv hf
  have hr := firstMean_support hx (show 0 < x + x * h by linarith) hf
  have hq : m⁻¹ * (x * h) ^ 2 ≤ (x * h) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hm)
  simp only [div_eq_mul_inv, mul_inv_rev] at h₀ h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [h₀, h₁, h₂, hl, hr, hq, sq_nonneg (x * h)]

end PerronKernel

namespace Chebyshev

/-- For $B,a>0$, $x>0$ with $\log x ≥ 4$, and $t ≥ \sqrt x$, one has $(\log x)^B ≤ (\log
t)^{2B}$ and $\exp(-a\sqrt{\log t}) ≤ \exp(-(a/2)\sqrt{\log x})$. -/
public lemma compare_cutoffs {B x t a : ℝ} (hB : 0 < B) (hx : 0 < x) (hl : 4 ≤ log x)
    (ht : √x ≤ t) (ha : 0 < a) :
    log x ^ B ≤ log t ^ (2 * B) ∧
      exp (-a * √(log t)) ≤ exp (-(a / 2) * √(log x)) := by
  have h := log_le_log (sqrt_pos.mpr hx) ht
  rw [log_sqrt hx.le] at h
  have htp : 0 ≤ log t := by linarith
  constructor
  · rw [← Nat.cast_ofNat (R := ℝ) (n := 2), rpow_natCast_mul htp]
    exact rpow_le_rpow (by linarith) (by nlinarith) hB.le
  · have hs : √(log x) ≤ 2 * √(log t) := by
      rw [sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [sq_sqrt htp]⟩
    exact exp_le_exp.mpr (by nlinarith)

/-- For each $B>0$ there are $0<b ≤ 1$ and $C>0$ such that for all sufficiently large real
$x$, every positive $q ≤ (\log x)^B$, and every unit class modulo $q$, the sum of $\log p$
over primes $p ≤ x$ in that class differs from $x/φ(q)$ by at most $Cx\exp(-b\sqrt{\log x})$. -/
public theorem exists_primeClassWeight_error {B : ℝ} (hB : 0 < B) :
    ∃ b C : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ log x ^ B → ∀ r : ZMod q, IsUnit r →
        |(∑ n ∈ Icc 0 ⌊x⌋₊, primeClassWeight r n) - x / q.totient| ≤
          C * x * exp (-b * √(log x)) := by
  obtain ⟨a, K, ha, hu, hK, h⟩ := exists_primeMean_error (show 0 < 2 * B by positivity)
  refine ⟨a / 4, 8 * K + 1, by positivity, by linarith, by positivity, ?_⟩
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  have hlim := tendsto_sqrt_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (4 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop 4), tendsto_sqrt_atTop.eventually (eventually_ge_atTop X),
    hlim.eventually (eventually_ge_atTop (4 / a))] with x hx hl he hy
  have hp : 0 < x := by linarith
  let δ := exp (-(a / 4) * √(log x))
  have hd : 0 < δ := exp_pos _
  have hd' : δ ≤ 1 / 2 := by
    change 4 / a ≤ √(log x) at hy
    have hs := (div_le_iff₀ ha).mp hy
    unfold δ
    rw [neg_mul, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (a / 4 * √(log x))])
  intro q _ hq r hr
  have hm : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  refine PerronKernel.slopes hp hd hd' hm (primeClassWeight_nonneg r) ?_
  intro t ht ht'
  have hs : √x ≤ t := (sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩ : √x ≤ x / 2).trans ht
  obtain ⟨hq', hb⟩ := compare_cutoffs hB hp hl hs ha
  have hv : exp (-(a / 2) * √(log x)) = δ ^ 2 := by
    unfold δ
    rw [sq, ← exp_add]
    congr 1
    ring
  rw [hv] at hb
  refine (hX t (he.trans hs) (hq.trans hq') r hr).trans ?_
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ t) ht' 2) hK.le
  exact mul_le_mul (by linarith) hb (exp_pos _).le (by positivity)

end Chebyshev
