/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.TwoTermSemiprimeCount
public import Mathlib.Analysis.Asymptotics.Defs
import MathlibExt.NumberTheory.PrimeCounting.TwoTermPrimeCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Topology.Algebra.Polynomial

/-!
# Asymptotic expansion of the semiprime count

Normalize both counts at `exp T` by multiplying by `T / exp T`. After subtracting the normalized
prime count times `log T`, the normalized semiprime count admits polynomial approximations in
`1 / T` to arbitrary order. Successive limits give a single sequence of coefficients.
-/

open Filter Asymptotics Topology Real Polynomial

namespace MetaMathlibExt
namespace SemiprimeExpansion

private noncomputable abbrev primes (T : ℝ) : ℝ := Nat.primeCounting ⌊exp T⌋₊

private noncomputable def P (T : ℝ) := T / exp T * primes T

private noncomputable def M (T : ℝ) := T / exp T * (almostPrimeCounting 2 ⌊exp T⌋₊ : ℝ)

private noncomputable def mainPoly (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range n, C (j.factorial : ℝ) * X ^ j

private lemma eval_mainPoly (n : ℕ) (T : ℝ) :
    (mainPoly n).eval T⁻¹ = ∑ j ∈ Finset.range n, (j.factorial : ℝ) / T ^ j := by
  simp only [mainPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, inv_pow,
    div_eq_mul_inv]

private lemma prime_estimate (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, |P T - (mainPoly n).eval T⁻¹| ≤ A / T ^ n := by
  obtain ⟨A, ha, h⟩ := primeCounting_factorial_estimate n
  refine ⟨A, ha, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with T ht hp
  rw [eval_mainPoly, P, primes]
  have e (a b : ℝ) : T / exp T * a - b = T / exp T * (a - exp T / T * b) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < T / exp T)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq
    (by rw [pow_succ]; field_simp)

private lemma prime_bounded : ∀ᶠ T : ℝ in atTop, |P T| ≤ 2 := by
  obtain ⟨A, ha, h⟩ := prime_estimate 1
  filter_upwards [h, eventually_ge_atTop A] with T ht hT
  simp [mainPoly] at ht
  have h₁ := div_le_one_of_le₀ hT (ha.le.trans hT)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ht]

private abbrev ErrorAt (n : ℕ) (f : ℝ → ℝ) : Prop :=
  f =O[atTop] fun T => log T / T ^ n

private def Approximable (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ Q : ℝ[X], ErrorAt n fun T => f T - Q.eval T⁻¹

private lemma error_of_bound {n : ℕ} {f : ℝ → ℝ} (A : ℝ)
    (h : ∀ᶠ T in atTop, |f T| ≤ A * (log T / T ^ n)) : ErrorAt n f := by
  apply IsBigO.of_bound A
  filter_upwards [h, eventually_ge_atTop 1] with T ht hT
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (div_nonneg (log_nonneg hT) (pow_nonneg (by linarith) _))]
  exact ht

private lemma mul_log_error (n : ℕ) :
    ErrorAt n fun T => log T * (P T - (mainPoly n).eval T⁻¹) := by
  obtain ⟨A, _, h⟩ := prime_estimate n
  apply error_of_bound A
  filter_upwards [h, eventually_ge_atTop 1] with T ht hp
  rw [abs_mul, abs_of_nonneg (log_nonneg hp)]
  exact (mul_le_mul_of_nonneg_left ht (log_nonneg hp)).trans_eq (by ring)

private noncomputable abbrev S (T : ℝ) := Nat.primesLE ⌊exp (T / 2)⌋₊

private noncomputable def weight (j : ℕ) (T : ℝ) (p : ℕ) :=
  ((1 - log p / T)⁻¹) ^ (j + 1) / p

private noncomputable def primeSum (T : ℝ) :=
  T / exp T * ∑ p ∈ S T, primes (T - log p)

private noncomputable def model (n : ℕ) (T : ℝ) :=
  ∑ j ∈ Finset.range n, (j.factorial : ℝ) / T ^ j * ∑ p ∈ S T, weight j T p

private lemma model_eq (n : ℕ) {T : ℝ} (hp : 0 < T) :
    model n T = T / exp T * ∑ p ∈ S T,
      exp (T - log p) / (T - log p) * (mainPoly n).eval (T - log p)⁻¹ := by
  unfold model
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hpr => ?_
  have h₀ : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hpr).pos
  have hz : 1 - log p / T = (T - log p) / T := by rw [sub_div, div_self hp.ne']
  rw [eval_mainPoly, exp_sub, exp_log h₀, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weight, hz, inv_div, pow_succ, div_pow]
  field_simp

private lemma sum_error (n : ℕ) : ErrorAt n fun T => primeSum T - model n T := by
  obtain ⟨A, ha, h⟩ := primeCounting_factorial_estimate n
  obtain ⟨N, hn⟩ := eventually_atTop.1 h
  obtain ⟨D, hd, hD⟩ := PrimeCounting.reciprocal_estimate
  have hh : Tendsto (fun T : ℝ => T / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  apply error_of_bound (2 * (A * 2 ^ (n + 1)))
  filter_upwards [hh.eventually hD, eventually_ge_atTop (2 * N), eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop (D + meisselMertensConstant)] with T hr ht ht' hl
  have hp : 0 < T := by linarith
  have hR : (∑ p ∈ S T, (1 : ℝ) / p) ≤ 2 * log T := by
    rw [log_div hp.ne' (by norm_num)] at hr
    unfold S
    have : D / (T / 2) ^ 2 ≤ D := div_le_self hd.le (one_le_pow₀ (by linarith))
    linarith [abs_le.mp hr, log_pos (by norm_num : (1 : ℝ) < 2)]
  rw [primeSum, model_eq n hp, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by positivity : 0 < T / exp T)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  let K := A * (exp T / (T / 2) ^ (n + 1))
  have hk : 0 ≤ K := by unfold K; positivity
  apply le_trans (b := T / exp T * ∑ p ∈ S T, K * (1 / (p : ℝ)))
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hpr => ?_) (by positivity)
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpr
    have h₀ : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hlog := (log_le_iff_le_exp h₀).mpr ((Nat.le_floor_iff (exp_pos _).le).mp hle)
    have hx : T / 2 ≤ T - log p := by linarith
    rw [eval_mainPoly]
    refine (hn (T - log p) (by linarith)).trans ?_
    rw [exp_sub, exp_log h₀]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < (T / 2) ^ (n + 1))
      (pow_le_pow_left₀ (by positivity) hx _)) ha.le).trans_eq (by unfold K; ring)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hk)
    (by positivity)).trans_eq ?_
  unfold K
  rw [div_pow, div_div_eq_mul_div, pow_succ T n]
  field_simp

private lemma model_approx (n : ℕ) :
    Approximable n fun T => model n T - log T * (mainPoly n).eval T⁻¹ := by
  choose Q D hd h using fun j : ℕ => PrimeCounting.weighted_reciprocal_expansion (j + 1) n
  refine ⟨∑ j ∈ Finset.range n, C (j.factorial : ℝ) * X ^ j * Q j, ?_⟩
  apply error_of_bound (∑ j ∈ Finset.range n, j.factorial * D j)
  have he : ∀ᶠ T : ℝ in atTop, ∀ j ∈ Finset.range n,
      |(∑ p ∈ S T, weight j T p) - log T - (Q j).eval T⁻¹| ≤ D j / T ^ n :=
    (eventually_all_finset _).mpr fun j _ => h j
  filter_upwards [he, eventually_ge_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT ht hl
  have hp := zero_lt_one.trans_le ht
  rw [model, eval_mainPoly, Finset.mul_sum, eval_finsetSum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  let a := (j.factorial : ℝ) / T ^ j
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ j.factorial := div_le_self (by positivity) (one_le_pow₀ ht)
  rw [eval_mul, eval_mul, eval_pow, eval_X, eval_C, inv_pow, ← div_eq_mul_inv,
    mul_comm (log T), ← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg ha]
  exact (mul_le_mul ha' (hT j hj) (abs_nonneg _) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (hd j).le hl) (pow_nonneg hp.le n))
        (by positivity : 0 ≤ (j.factorial : ℝ))).trans_eq (by ring))

private noncomputable def pairs (T : ℝ) :=
  2 / T * P (T / 2) ^ 2 - P (T / 2) / exp (T / 2)

private lemma hyperbola {T : ℝ} (ht : 0 < T) : M T = primeSum T - pairs T := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (semiprime_hyperbola T)
  rw [Nat.cast_add, Nat.cast_choose_two, Nat.cast_sum] at he
  change (almostPrimeCounting 2 ⌊exp T⌋₊ : ℝ) + primes (T / 2) * (primes (T / 2) - 1) / 2 =
    ∑ p ∈ S T, primes (T - log p) at he
  have hex : exp T = exp (T / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  rw [M, primeSum, ← he, pairs, P, hex]
  field_simp
  ring

private lemma pair_approx (n : ℕ) : Approximable n pairs := by
  obtain ⟨A, ha, h⟩ := prime_estimate n
  let Q := (mainPoly n).comp (C 2 * X)
  let K := A * 2 ^ n
  have hk : 0 < K := by unfold K; positivity
  have hh : Tendsto (fun T : ℝ => T / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  refine ⟨C 2 * X * Q ^ 2, ?_⟩
  apply error_of_bound (K * (4 + K) + 2 * 2 ^ n)
  filter_upwards [hh.eventually h, hh.eventually prime_bounded, eventually_ge_atTop 2,
    hh.eventually ((tendsto_exp_div_pow_atTop n).eventually_ge_atTop 1),
    tendsto_log_atTop.eventually_ge_atTop 1] with T ht hb hT he hl
  have hp : 0 < T := by linarith
  have hq : |P (T / 2) - Q.eval T⁻¹| ≤ K / T ^ n := by
    rw [show Q.eval T⁻¹ = (mainPoly n).eval (T / 2)⁻¹ by
      unfold Q; rw [eval_comp, eval_mul, eval_C, eval_X, inv_div, div_eq_mul_inv]]
    exact ht.trans_eq (by rw [div_pow, div_div_eq_mul_div])
  have hsum : |P (T / 2) + Q.eval T⁻¹| ≤ 4 + K := by
    have hle := div_le_self hk.le (one_le_pow₀ (by linarith : 1 ≤ T) (n := n))
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hq, abs_le.mp hb]
  have hs : |2 / T * (P (T / 2) ^ 2 - Q.eval T⁻¹ ^ 2)| ≤ K * (4 + K) / T ^ n := by
    rw [sq_sub_sq, abs_mul, abs_of_pos (by positivity : 0 < 2 / T), abs_mul]
    exact (mul_le_of_le_one_left (by positivity) ((div_le_one hp).mpr hT)).trans
      ((mul_le_mul hsum hq (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have hw : |P (T / 2) / exp (T / 2)| ≤ 2 * 2 ^ n / T ^ n := by
    have he' := (one_le_div (by positivity : 0 < (T / 2) ^ n)).mp he
    rw [abs_div, abs_of_pos (exp_pos _)]
    exact (div_le_div₀ (by norm_num) hb (by positivity) he').trans_eq
      (by rw [div_pow, div_div_eq_mul_div])
  rw [pairs, eval_mul, eval_mul, eval_C, eval_X, eval_pow, ← div_eq_mul_inv,
    sub_right_comm, ← mul_sub]
  refine (abs_sub _ _).trans ((add_le_add hs hw).trans ?_)
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hl) (by positivity)

private noncomputable def remainder (T : ℝ) := M T - log T * P T

private lemma remainder_approx (n : ℕ) : Approximable n remainder := by
  obtain ⟨Q, hQ⟩ := model_approx n
  obtain ⟨R, hR⟩ := pair_approx n
  refine ⟨Q - R, ?_⟩
  refine ((((sum_error n).add hQ).sub hR).sub (mul_log_error n)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with T ht
  rw [remainder, hyperbola ht, eval_sub]
  ring

private lemma approx_limit {n : ℕ} {f : ℝ → ℝ} {Q : ℝ[X]}
    (h : ErrorAt (n + 1) fun T => f T - Q.eval T⁻¹) :
    Tendsto f atTop (𝓝 (Q.coeff 0)) := by
  have h' : (fun T : ℝ => log T / T ^ (n + 1)) =O[atTop] fun T => log T / T := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht
    have hp := zero_lt_one.trans_le ht
    rw [Real.norm_of_nonneg (div_nonneg (log_nonneg ht) (by positivity)),
      Real.norm_of_nonneg (div_nonneg (log_nonneg ht) hp.le)]
    exact div_le_div_of_nonneg_left (log_nonneg ht) hp (le_self_pow₀ ht (Nat.succ_ne_zero n))
  have he := (h.trans h').trans_tendsto Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hq : Tendsto (fun T : ℝ => Q.eval T⁻¹) atTop (𝓝 (Q.eval 0)) :=
    Q.continuous.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  rw [coeff_zero_eq_eval_zero]
  simpa only [sub_add_cancel, zero_add] using he.add hq

private noncomputable def nextTerm (f : ℝ → ℝ) (T : ℝ) := T * (f T - limUnder atTop f)

private lemma approx_step {n : ℕ} {f : ℝ → ℝ} {Q : ℝ[X]}
    (h : ErrorAt (n + 1) fun T => f T - Q.eval T⁻¹) :
    ErrorAt n fun T => nextTerm f T - Q.divX.eval T⁻¹ := by
  have hl := (approx_limit h).limUnder_eq
  refine (h.mul (isBigO_refl (fun T : ℝ => T) atTop)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    have hQ := congrArg (Polynomial.eval T⁻¹) (Polynomial.divX_mul_X_add Q)
    rw [eval_add, eval_mul, eval_C, eval_X] at hQ
    rw [nextTerm, hl, ← hQ]
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    rw [pow_succ]
    field_simp

private noncomputable def rest : ℕ → ℝ → ℝ
  | 0 => remainder
  | i + 1 => nextTerm (rest i)

private noncomputable def d (i : ℕ) := limUnder atTop (rest i)

private lemma rest_approx (i n : ℕ) : Approximable n (rest i) := by
  induction i generalizing n with
  | zero => exact remainder_approx n
  | succ i ih =>
    obtain ⟨Q, h⟩ := ih (n + 1)
    exact ⟨Q.divX, approx_step h⟩

private lemma sum_rest (n : ℕ) {T : ℝ} (ht : 0 < T) :
    remainder T - (∑ i ∈ Finset.range n, d i / T ^ i) = rest n T / T ^ n := by
  induction n with
  | zero => simp [rest]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, rest, nextTerm, pow_succ, d]
    field_simp

private lemma series_bound (n : ℕ) :
    ErrorAt n fun T => remainder T - ∑ i ∈ Finset.range n, d i / T ^ i := by
  obtain ⟨Q, h⟩ := rest_approx n 1
  have hb := (approx_limit h).norm.eventually
    (gt_mem_nhds (lt_add_one ‖Q.coeff 0‖))
  apply error_of_bound (‖Q.coeff 0‖ + 1)
  filter_upwards [hb, eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT ht hl
  rw [sum_rest n ht, abs_div, abs_of_pos (pow_pos ht _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((le_of_lt hT).trans (le_mul_of_one_le_right (by positivity) hl)) (by positivity)

private noncomputable abbrev second := meisselMertensConstant - 1 - eulerMascheroniConstant -
  ∑' p : Nat.Primes, log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))

private lemma first_terms : d 0 = meisselMertensConstant ∧ d 1 = second := by
  have hM : ErrorAt 2 fun T => M T -
      (log T + meisselMertensConstant + (log T + second) / T) := by
    obtain ⟨A, _, h⟩ := semiprime_count_two_terms
    apply error_of_bound A
    filter_upwards [h, eventually_gt_atTop 0] with T ht hp
    have e (a b : ℝ) : T / exp T * a - b = T / exp T * (a - exp T / T * b) := by
      field_simp
    rw [M, e, abs_mul, abs_of_pos (by positivity : 0 < T / exp T)]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by field_simp)
  let Q := C meisselMertensConstant + C second * X
  have hQ : ErrorAt 2 fun T => remainder T - Q.eval T⁻¹ := by
    refine (hM.sub (mul_log_error 2)).congr_left fun T => ?_
    simp [Q, eval_mainPoly, remainder, Finset.sum_range_succ]
    ring
  have h₀ := (approx_limit hQ).limUnder_eq
  have h₁ := (approx_limit (approx_step hQ)).limUnder_eq
  unfold d
  rw [show rest 1 = nextTerm remainder by rfl, show rest 0 = remainder by rfl, h₀, h₁]
  simp [Q, coeff_divX]

private noncomputable def c (i : ℕ) := d i / (i.factorial : ℝ)

private lemma expansion (n : ℕ) : ErrorAt n fun T => M T -
    ∑ i ∈ Finset.range n, (i.factorial : ℝ) * (log T + c i) / T ^ i := by
  refine ((series_bound n).add (mul_log_error n)).congr_left fun T => ?_
  rw [remainder, eval_mainPoly, mul_sub, sub_add_sub_comm,
    sub_add_cancel, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i.factorial : ℝ) ≠ 0 := by positivity
  rw [c]
  field_simp
  ring

end SemiprimeExpansion

open SemiprimeExpansion

/-- **Crişan–Erban expansion of the semiprime counting function.** A semiprime is a product of
exactly two primes counted with multiplicity; for real $x$ let $N_2(x)$ be the number of semiprimes
at most $x$. Let $\beta$ be the Meissel–Mertens constant, $\gamma$ the Euler–Mascheroni constant
and $\log$ the natural logarithm. There are real constants $c_0, c_1, c_2, \dots$ with
$c_0 = \beta$ and
$$
c_1 = \beta - 1 - \gamma - \sum_{p} \frac{\log p}{p (p - 1)},
$$
the sum running over all primes $p$, such that for every natural number $N$, as $x \to \infty$,
$$
N_2(x) = \frac{x}{\log x} \sum_{n=0}^{N-1} \frac{n! \, (\log \log x + c_n)}{\log^n x} +
O_N\left( \frac{x \log \log x}{\log^{N+1} x} \right).
$$

The paper calls the $c_n$ explicit but displays only $c_0$ and $c_1$; the remaining constants are
only asserted to exist.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Lemma 1 (quoting Crişan and Erban) (`integers-2024-A99-lem-1`). -/
public theorem semiprime_count_asymptotic_expansion :
    ∃ c : ℕ → ℝ, c 0 = meisselMertensConstant ∧
      c 1 = meisselMertensConstant - 1 - Real.eulerMascheroniConstant -
        ∑' p : Nat.Primes, Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) ∧
      ∀ N : ℕ, (fun x : ℝ => (almostPrimeCounting 2 ⌊x⌋₊ : ℝ) -
          x / Real.log x * ∑ n ∈ Finset.range N,
            (n.factorial : ℝ) * (Real.log (Real.log x) + c n) / Real.log x ^ n) =O[atTop]
        fun x => x * Real.log (Real.log x) / Real.log x ^ (N + 1) := by
  refine ⟨c, by simpa [c] using first_terms.1, by simpa [c] using first_terms.2, fun N => ?_⟩
  have h := ((expansion N).mul (isBigO_refl (fun T : ℝ => exp T / T) atTop)).comp_tendsto
    tendsto_log_atTop
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have h₀ := zero_lt_one.trans hx
    have hp := log_pos hx
    simp only [Function.comp_apply, M, exp_log h₀]
    field_simp
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp only [Function.comp_apply, exp_log (zero_lt_one.trans hx), pow_succ]
    ring

end MetaMathlibExt
