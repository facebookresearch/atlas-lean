/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sums of heavy-tailed variables: many small terms or one big jump

Bernstein's inequality bounds the upper tail of a sum of independent variables of mean zero that
are bounded. If the variables have only a finite variance, how large can the tail of their sum be?
It is at most the probability that one term is large plus a Bernstein term for many small terms.

**Setting.** $X_i$, for $i$ in a finite set, are independent real random variables on a
probability space, with $E X_i \le 0$ and finite second moments, and $V \ge \sum_i E X_i^2$; the
variables need not be bounded below, nor measurable beyond being almost everywhere equal to
measurable ones. The tail of $S = \sum_i X_i$ is taken at a level $t > 0$, and $y > 0$ is the
level above which a term counts as large.

* `measureReal_sum_ge_le_of_le`: if moreover every $X_i \le y$ almost surely, then for every
  $t > 0$, $P(S \ge t) \le \exp(-t^2 / (2 (V + y t / 3)))$: Bernstein's inequality with an upper
  bound only.
* `measureReal_sum_ge_le_add`: with no bound on the variables, for every $y > 0$ and $t > 0$,
  $P(S \ge t) \le \sum_i P(X_i > y) + \exp(-t^2 / (2 (V + y t / 3)))$.
* `measureReal_sum_ge_le_of_rpow`: if moreover $M_p = \sum_i E (X_i)_+^p$ is finite for some
  $p \ge 0$, then for every $t > 0$ and $u > 0$,
  $P(S \ge t) \le M_p u^p / t^p + \max(e^{-t^2/(4V)}, e^{-3u/4})$, with $e^{-t^2/(4V)}$ read as $1$
  for $V = 0$.

**Reading.** For independent variables with mean at most $0$ and finite variances, a large sum comes
from many terms that are a little too large, which costs $\exp(-t^2/(2(V + yt/3)))$, or from one
term above $y$, which costs at most $\sum_i P(X_i > y)$. For $1000$ independent variables with mean
$0$ and variance at most $1$, so that $V = 1000$, $t = 200$ and $y = 50$, the second term is
$\exp(-60/13) < 0.01$ and the first is the sum of the probabilities that a term exceeds $50$. The
theorems apply, for instance, to rewards that are averages over few successes, to latencies or to
token counts, centred at their means, when these are independent with finite variance. For $V > 0$
and moments of order $p$, the bound is $M_p u^p/t^p + e^{-t^2/(4V)}$ when $V \ge t^2/(3u)$, a
Gaussian regime, and $M_p u^p/t^p + e^{-3u/4}$ otherwise.

**Not claimed:** best constants, a lower bound for variables that are not symmetric, and dependent
variables.

## References

* D. Kh. Fuk and S. V. Nagaev, *Probability inequalities for sums of independent random variables*,
  Theory of Probability and its Applications 16 (1971) (not read; unverified).
* Tropp, *An Introduction to Matrix Concentration Inequalities*, arXiv:1501.01571, Theorem 6.6.1,
  display (6.6.3) (not read; unverified).
* Tropp, *User-friendly tail bounds for sums of random matrices*, Found. Comput. Math. 12 (2012),
  Theorem 1.4 (not read; unverified).
* S. Bernstein (1924) (not read; unverified); see Boucheron, Lugosi and Massart, Concentration
  Inequalities (2013), Section 2.7 (not read; unverified).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Concentration.OneBigJump

open MeasureTheory ProbabilityTheory Finset

section Scalar

-- `e^v ≤ 1 + v + v² / 2` for `v ≤ 0` (repeated from the matrix concentration module).
private theorem exp_le_quadratic_of_nonpos {v : ℝ} (hv : v ≤ 0) :
    Real.exp v ≤ 1 + v + v ^ 2 / 2 := by
  let f : ℝ → ℝ := fun z => Real.exp z * (1 - z + z ^ 2 / 2)
  have hf : ∀ z, HasDerivAt f (Real.exp z * (z ^ 2 / 2)) z := fun z => by
    have := (Real.hasDerivAt_exp z).mul (((hasDerivAt_id' (x := z)).const_sub (1 : ℝ)).add
      ((hasDerivAt_pow 2 z).div_const 2))
    convert this using 1
    norm_num
    ring
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun z => (hf z).differentiableAt)
    fun z => by rw [(hf z).deriv]; positivity
  have h := hmono (neg_nonneg.2 hv)
  simp only [f, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, mul_one, sub_neg_eq_add, even_two, Even.neg_pow] at h
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos v).le
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2

-- `2 · 3^k ≤ (k + 2)!` (repeated from the matrix concentration module).
private theorem two_mul_three_pow_le_factorial (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ]
    calc 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 2 + 1) * (k + 2).factorial := Nat.mul_le_mul (by omega) ih

-- `e^v ≤ 1 + v + (v² / 2) / (1 - v / 3)` for `0 ≤ v < 3` (repeated from the matrix
-- concentration module).
private theorem exp_le_bernstein_series {v : ℝ} (hv0 : 0 ≤ v) (hv3 : v < 3) :
    Real.exp v ≤ 1 + v + v ^ 2 / 2 / (1 - v / 3) := by
  have hs := Real.summable_pow_div_factorial v
  have hq0 : 0 ≤ v / 3 := by positivity
  have hq1 : v / 3 < 1 := by linarith
  have hg : Summable fun k : ℕ => v ^ 2 / 2 * (v / 3) ^ k :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hs2 : Summable fun k : ℕ => v ^ (k + 2) / (k + 2).factorial :=
    (summable_nat_add_iff 2).2 hs
  have he : Real.exp v = ∑' k : ℕ, v ^ k / k.factorial := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [he, ← Summable.sum_add_tsum_nat_add 2 hs]
  have hle : ∑' k : ℕ, v ^ (k + 2) / (k + 2).factorial ≤ ∑' k : ℕ, v ^ 2 / 2 * (v / 3) ^ k := by
    refine Summable.tsum_le_tsum (fun k => ?_) hs2 hg
    rw [div_pow, pow_add, mul_comm (v ^ k), mul_div_assoc]
    have hf : (2 * 3 ^ k : ℝ) ≤ (k + 2).factorial := by
      exact_mod_cast two_mul_three_pow_le_factorial k
    calc v ^ 2 * (v ^ k / (k + 2).factorial) ≤ v ^ 2 * (v ^ k / (2 * 3 ^ k)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hf)
            (by positivity)
      _ = v ^ 2 / 2 * (v ^ k / 3 ^ k) := by ring
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at hle
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one]
  rw [div_eq_mul_inv (v ^ 2 / 2)]
  linarith

-- `e^{θx} ≤ 1 + θx + (θ² / 2) / (1 - θL / 3) x²` for `x ≤ L` (repeated from the matrix
-- concentration module).
private theorem exp_mul_le_bernstein {θ L x : ℝ} (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hθL : θ * L < 3)
    (hx : x ≤ L) :
    Real.exp (θ * x) ≤ 1 + θ * x + θ ^ 2 / 2 / (1 - θ * L / 3) * x ^ 2 := by
  have hD : 0 < 1 - θ * L / 3 := by linarith
  have hD1 : 1 - θ * L / 3 ≤ 1 := by nlinarith
  rcases le_or_gt (θ * x) 0 with hy | hy
  · refine (exp_le_quadratic_of_nonpos hy).trans ?_
    have : θ ^ 2 / 2 * x ^ 2 ≤ θ ^ 2 / 2 / (1 - θ * L / 3) * x ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
      rw [le_div_iff₀ hD]
      nlinarith [sq_nonneg θ]
    nlinarith
  · have hθx : θ * x ≤ θ * L := mul_le_mul_of_nonneg_left hx hθ
    refine (exp_le_bernstein_series hy.le (by linarith)).trans ?_
    have hD' : 1 - θ * L / 3 ≤ 1 - θ * x / 3 := by linarith
    have : (θ * x) ^ 2 / 2 / (1 - θ * x / 3) ≤ θ ^ 2 / 2 / (1 - θ * L / 3) * x ^ 2 := by
      rw [div_mul_eq_mul_div, mul_pow]
      rw [show θ ^ 2 * x ^ 2 / 2 = θ ^ 2 / 2 * x ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) hD hD'
    linarith

end Scalar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

-- The moment generating function of a variable with mean at most `0`, bounded above by `L`.
private theorem mgf_le_of_le {Z : Ω → ℝ} (hZ2 : MemLp Z 2 P) (hmean : ∫ ω, Z ω ∂P ≤ 0) {L θ : ℝ}
    (hL : 0 ≤ L) (hle : ∀ᵐ ω ∂P, Z ω ≤ L) (hθ : 0 ≤ θ) (hθL : θ * L < 3) :
    Integrable (fun ω => Real.exp (θ * Z ω)) P ∧
      mgf Z P θ ≤ Real.exp (θ ^ 2 / 2 / (1 - θ * L / 3) * ∫ ω, Z ω ^ 2 ∂P) := by
  set g := θ ^ 2 / 2 / (1 - θ * L / 3)
  have hD : 0 < 1 - θ * L / 3 := by linarith
  have hg : 0 ≤ g := by positivity
  have hZm : AEMeasurable Z P := hZ2.aestronglyMeasurable.aemeasurable
  have hZ1 : Integrable Z P := hZ2.integrable one_le_two
  have hZsq : Integrable (fun ω => Z ω ^ 2) P := hZ2.integrable_sq
  have hexp : Integrable (fun ω => Real.exp (θ * Z ω)) P := by
    refine Integrable.of_bound ((hZm.const_mul θ).exp.aestronglyMeasurable) (Real.exp (θ * L)) ?_
    filter_upwards [hle] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hθ)
  refine ⟨hexp, ?_⟩
  have hrhs : Integrable (fun ω => 1 + θ * Z ω + g * Z ω ^ 2) P :=
    ((integrable_const 1).add (hZ1.const_mul θ)).add (hZsq.const_mul g)
  have hpt : ∀ᵐ ω ∂P, Real.exp (θ * Z ω) ≤ 1 + θ * Z ω + g * Z ω ^ 2 := by
    filter_upwards [hle] with ω hω
    exact exp_mul_le_bernstein hθ hL hθL hω
  calc mgf Z P θ = ∫ ω, Real.exp (θ * Z ω) ∂P := rfl
    _ ≤ ∫ ω, (1 + θ * Z ω + g * Z ω ^ 2) ∂P := integral_mono_ae hexp hrhs hpt
    _ = 1 + θ * ∫ ω, Z ω ∂P + g * ∫ ω, Z ω ^ 2 ∂P := by
        have hA : Integrable (fun ω => 1 + θ * Z ω) P := (integrable_const 1).add (hZ1.const_mul θ)
        have hB : Integrable (fun ω => g * Z ω ^ 2) P := hZsq.const_mul g
        have hC : Integrable (fun ω => θ * Z ω) P := hZ1.const_mul θ
        rw [integral_add hA hB, integral_add (integrable_const 1) hC, integral_const_mul,
          integral_const_mul]
        simp
    _ ≤ 1 + g * ∫ ω, Z ω ^ 2 ∂P := by nlinarith
    _ ≤ Real.exp (g * ∫ ω, Z ω ^ 2 ∂P) := by
        linarith [Real.add_one_le_exp (g * ∫ ω, Z ω ^ 2 ∂P)]

variable {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}

-- The Chernoff bound for an admissible `θ`.
private theorem measureReal_sum_ge_le_exp (hX : iIndepFun X P) (hX2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P ≤ 0) {V y t θ : ℝ} (hV : ∑ i, ∫ ω, X i ω ^ 2 ∂P ≤ V)
    (hy : 0 ≤ y) (hle : ∀ i, ∀ᵐ ω ∂P, X i ω ≤ y) (hθ : 0 ≤ θ) (hθy : θ * y < 3) :
    P.real {ω | t ≤ ∑ i, X i ω} ≤
      Real.exp (-θ * t + θ ^ 2 / 2 / (1 - θ * y / 3) * V) := by
  set g := θ ^ 2 / 2 / (1 - θ * y / 3)
  have hD : 0 < 1 - θ * y / 3 := by linarith
  have hg : 0 ≤ g := by positivity
  have hXm : ∀ i, AEMeasurable (X i) P := fun i => (hX2 i).aestronglyMeasurable.aemeasurable
  have hone := fun i => mgf_le_of_le (hX2 i) (hmean i) hy (hle i) hθ hθy
  have hsum_m : AEMeasurable (fun ω => ∑ i, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ => hXm i
  have hint : Integrable (fun ω => Real.exp (θ * (∑ i, X i) ω)) P := by
    refine Integrable.of_bound ?_ (Real.exp (θ * (Fintype.card ι * y))) ?_
    · have : (fun ω => Real.exp (θ * (∑ i, X i) ω)) = fun ω => Real.exp (θ * ∑ i, X i ω) := by
        funext ω
        rw [Finset.sum_apply]
      rw [this]
      exact ((hsum_m.const_mul θ).exp).aestronglyMeasurable
    · have hall : ∀ᵐ ω ∂P, ∀ i, X i ω ≤ y := ae_all_iff.2 hle
      filter_upwards [hall] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Finset.sum_apply]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hθ)
      calc ∑ i, X i ω ≤ ∑ _i : ι, y := Finset.sum_le_sum fun i _ => hω i
        _ = Fintype.card ι * y := by simp
  have hset : {ω | t ≤ ∑ i, X i ω} = {ω | t ≤ (∑ i, X i) ω} := by
    ext ω
    simp [Finset.sum_apply]
  rw [hset]
  refine (measure_ge_le_exp_mul_mgf t hθ hint).trans ?_
  rw [hX.mgf_sum₀ hXm]
  have hprod : ∏ i ∈ (univ : Finset ι), mgf (X i) P θ ≤
      ∏ i ∈ (univ : Finset ι), Real.exp (g * ∫ ω, X i ω ^ 2 ∂P) :=
    Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => (hone i).2
  rw [← Real.exp_sum, ← Finset.mul_sum] at hprod
  calc Real.exp (-θ * t) * ∏ i ∈ (univ : Finset ι), mgf (X i) P θ
      ≤ Real.exp (-θ * t) * Real.exp (g * ∑ i, ∫ ω, X i ω ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ ≤ Real.exp (-θ * t) * Real.exp (g * V) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hV hg))
          (Real.exp_pos _).le
    _ = Real.exp (-θ * t + g * V) := by rw [← Real.exp_add]

/-- **For finitely many independent real random variables $X_i$ with $E X_i \le 0$, finite second
moments and $\sum_i E X_i^2 \le V$, if every $X_i \le y$ almost surely for some $y > 0$, then every
$t > 0$ has $P(\sum_i X_i \ge t) \le \exp\bigl(-t^2 / (2 (V + y t / 3))\bigr)$.**

Only an upper bound on each $X_i$ is assumed: the variables may be unbounded below. The number $V$
is at least $\sum_i E X_i^2 \ge 0$, and $V = 0$ is allowed, where the bound is $e^{-3t/(2y)}$.

Source: Bernstein's inequality with only an upper bound on the variables is a known form: see S.
Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press, 2013
(not read; unverified). The proof is derived here. Two cases:

1. for centred variables that are measurable and at most $y$ everywhere, it also follows, applied to
   $1 \times 1$ matrices with $v = \sum_i E X_i^2 \le V$ (not formalized), from Tropp, *An
   Introduction to Matrix Concentration Inequalities*, arXiv:1501.01571, Theorem 6.6.1, display
   (6.6.3) (not read; unverified); Tropp, *User-friendly tail bounds for sums of random
   matrices*, Found. Comput. Math. 12 (2012), Theorem 1.4 (not read; unverified);
2. for centred measurable variables with $|X_i| \le y$ almost surely and $V > 0$, the statement is:
   S. Bernstein (1924) (not read; unverified); see Boucheron, Lugosi and Massart, Concentration
   Inequalities (2013), Section 2.7 (not read; unverified). -/
theorem measureReal_sum_ge_le_of_le (hX : iIndepFun X P) (hX2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P ≤ 0) {V y t : ℝ} (hV : ∑ i, ∫ ω, X i ω ^ 2 ∂P ≤ V)
    (hy : 0 < y) (ht : 0 < t) (hle : ∀ i, ∀ᵐ ω ∂P, X i ω ≤ y) :
    P.real {ω | t ≤ ∑ i, X i ω} ≤ Real.exp (-(t ^ 2 / (2 * (V + y * t / 3)))) := by
  have hV0 : 0 ≤ V :=
    (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg (X i ω)).trans hV
  have hD : 0 < V + y * t / 3 := by positivity
  rcases hV0.eq_or_lt with hV0' | hVpos
  · -- `V = 0`: take `θ = 3 / (2 y)`.
    have h := measureReal_sum_ge_le_exp hX hX2 hmean hV hy.le hle (t := t) (θ := 3 / (2 * y))
      (by positivity) (by field_simp; norm_num)
    refine h.trans (le_of_eq ?_)
    rw [← hV0']
    congr 1
    field_simp
    ring
  · -- `V > 0`: take `θ = t / (V + y t / 3)`.
    have hθy : t / (V + y * t / 3) * y < 3 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
      nlinarith
    have h := measureReal_sum_ge_le_exp hX hX2 hmean hV hy.le hle (t := t)
      (θ := t / (V + y * t / 3))
      (by positivity) hθy
    refine h.trans (le_of_eq ?_)
    congr 1
    have hden : 1 - t / (V + y * t / 3) * y / 3 = V / (V + y * t / 3) := by
      field_simp
      ring
    rw [hden]
    field_simp
    ring

-- The truncation at `y`: a value above `y` is replaced by `0`.
private noncomputable def cut (y x : ℝ) : ℝ := if x ≤ y then x else 0

private theorem measurable_cut (y : ℝ) : Measurable (cut y) :=
  Measurable.ite measurableSet_Iic measurable_id measurable_const

private theorem cut_le {y : ℝ} (hy : 0 ≤ y) (x : ℝ) : cut y x ≤ y := by
  unfold cut
  split_ifs with h
  · exact h
  · exact hy

private theorem cut_le_self {y : ℝ} (hy : 0 ≤ y) (x : ℝ) : cut y x ≤ x := by
  unfold cut
  split_ifs with h
  · exact le_rfl
  · push Not at h
    linarith

private theorem abs_cut_le (y x : ℝ) : |cut y x| ≤ |x| := by
  unfold cut
  split_ifs
  · exact le_rfl
  · simp

/-- **For finitely many independent real random variables $X_i$ with $E X_i \le 0$, finite second
moments and $\sum_i E X_i^2 \le V$, every $y > 0$ and every $t > 0$ have
$P(\sum_i X_i \ge t) \le \sum_i P(X_i > y) + \exp\bigl(-t^2 / (2 (V + y t / 3))\bigr)$.**

No bound on the variables is assumed. The first term bounds the probability of at least one
exceedance by a union bound; the second bounds the truncated tail.

Source: D. Kh. Fuk and S. V. Nagaev, *Probability inequalities for sums of independent random
variables*, Theory of Probability and its Applications 16 (1971) (not read; unverified), for
inequalities of this type, which add the probabilities of single large terms to an exponential bound
for the truncated variables. The proof is derived here. For variables that are at most $y$, where
every $P(X_i > y)$ is $0$:

1. for centred variables that are measurable and at most $y$ everywhere, it also follows, applied to
   $1 \times 1$ matrices with $v = \sum_i E X_i^2 \le V$ (not formalized), from Tropp, *An
   Introduction to Matrix Concentration Inequalities*, arXiv:1501.01571, Theorem 6.6.1, display
   (6.6.3) (not read; unverified); Tropp, *User-friendly tail bounds for sums of random
   matrices*, Found. Comput. Math. 12 (2012), Theorem 1.4 (not read; unverified);
2. for centred measurable variables with $|X_i| \le y$ almost surely and $V > 0$, the statement is:
   S. Bernstein (1924) (not read; unverified); see Boucheron, Lugosi and Massart, Concentration
   Inequalities (2013), Section 2.7 (not read; unverified). -/
theorem measureReal_sum_ge_le_add (hX : iIndepFun X P) (hX2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P ≤ 0) {V y t : ℝ} (hV : ∑ i, ∫ ω, X i ω ^ 2 ∂P ≤ V)
    (hy : 0 < y) (ht : 0 < t) :
    P.real {ω | t ≤ ∑ i, X i ω} ≤
      ∑ i, P.real {ω | y < X i ω} + Real.exp (-(t ^ 2 / (2 * (V + y * t / 3)))) := by
  set Z : ι → Ω → ℝ := fun i => cut y ∘ X i with hZdef
  have hZind : iIndepFun Z P := hX.comp (fun _ => cut y) fun _ => measurable_cut y
  have hZ2 : ∀ i, MemLp (Z i) 2 P := fun i =>
    (hX2 i).of_le ((measurable_cut y).comp_aemeasurable
      (hX2 i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        simp only [hZdef, Function.comp_apply, Real.norm_eq_abs]
        exact abs_cut_le y (X i ω))
  have hZmean : ∀ i, ∫ ω, Z i ω ∂P ≤ 0 := fun i =>
    (integral_mono ((hZ2 i).integrable one_le_two) ((hX2 i).integrable one_le_two)
      fun ω => cut_le_self hy.le (X i ω)).trans (hmean i)
  have hZV : ∑ i, ∫ ω, Z i ω ^ 2 ∂P ≤ V := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hV
    refine integral_mono (hZ2 i).integrable_sq (hX2 i).integrable_sq fun ω => ?_
    simp only [hZdef, Function.comp_apply]
    rw [← sq_abs, ← sq_abs (X i ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le y (X i ω)) 2
  have hZle : ∀ i, ∀ᵐ ω ∂P, Z i ω ≤ y := fun i => ae_of_all _ fun ω => cut_le hy.le _
  have hmain := measureReal_sum_ge_le_of_le hZind hZ2 hZmean hZV hy ht hZle
  have hsub : {ω | t ≤ ∑ i, X i ω} ⊆ (⋃ i, {ω | y < X i ω}) ∪ {ω | t ≤ ∑ i, Z i ω} := by
    intro ω hω
    by_cases h : ∃ i, y < X i ω
    · obtain ⟨i, hi⟩ := h
      exact Or.inl (Set.mem_iUnion.2 ⟨i, hi⟩)
    · push Not at h
      refine Or.inr ?_
      have : ∑ i, Z i ω = ∑ i, X i ω := Finset.sum_congr rfl fun i _ => by
        simp [hZdef, cut, h i]
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [this]
      exact hω
  calc P.real {ω | t ≤ ∑ i, X i ω}
      ≤ P.real ((⋃ i, {ω | y < X i ω}) ∪ {ω | t ≤ ∑ i, Z i ω}) := measureReal_mono hsub
    _ ≤ P.real (⋃ i, {ω | y < X i ω}) + P.real {ω | t ≤ ∑ i, Z i ω} := measureReal_union_le _ _
    _ ≤ ∑ i, P.real {ω | y < X i ω} + Real.exp (-(t ^ 2 / (2 * (V + y * t / 3)))) :=
        add_le_add (measureReal_iUnion_fintype_le _) hmain

-- Markov's inequality for the positive part raised to the power `p ≥ 0`.
private theorem measureReal_lt_le {Y : Ω → ℝ} {p y : ℝ} (hp : 0 ≤ p) (hy : 0 < y)
    (hint : Integrable (fun ω => max (Y ω) 0 ^ p) P) :
    P.real {ω | y < Y ω} ≤ (∫ ω, max (Y ω) 0 ^ p ∂P) / y ^ p := by
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  have hM := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => Real.rpow_nonneg (le_max_right (Y ω) 0) p) hint (y ^ p)
  rw [le_div_iff₀ hyp, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : y < Y ω) => ?_)
    hyp.le) hM
  exact Real.rpow_le_rpow hy.le (hω.le.trans (le_max_left _ _)) hp

-- The exponent of the second term for `y = t / u`.
private theorem exp_le_max {V t u : ℝ} (hV0 : 0 ≤ V) (ht : 0 < t) (hu : 0 < u) :
    Real.exp (-(t ^ 2 / (2 * (V + t / u * t / 3)))) ≤
      max (Real.exp (-(t ^ 2 / (4 * V)))) (Real.exp (-(3 * u / 4))) := by
  have hc : 0 < t ^ 2 / (3 * u) := by positivity
  have he : t / u * t / 3 = t ^ 2 / (3 * u) := by field_simp
  rw [he]
  rcases le_or_gt (t ^ 2 / (3 * u)) V with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have hV : 0 < V := lt_of_lt_of_le hc h
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  · refine le_trans ?_ (le_max_right _ _)
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hD : 0 < V + t ^ 2 / (3 * u) := by positivity
    rw [le_div_iff₀ (by positivity)]
    have : 2 * (V + t ^ 2 / (3 * u)) < 4 * (t ^ 2 / (3 * u)) := by linarith
    calc 3 * u / 4 * (2 * (V + t ^ 2 / (3 * u))) ≤ 3 * u / 4 * (4 * (t ^ 2 / (3 * u))) :=
          mul_le_mul_of_nonneg_left this.le (by positivity)
      _ = t ^ 2 := by field_simp

/-- **For finitely many independent real random variables $X_i$ with $E X_i \le 0$, finite second
moments, $\sum_i E X_i^2 \le V$ and finite $M_p = \sum_i E (X_i)_+^p$ for some $p \ge 0$, every
$t > 0$ and every $u > 0$ have
$P(\sum_i X_i \ge t) \le M_p u^p / t^p + \max\bigl(e^{-t^2/(4V)}, e^{-3u/4}\bigr)$, where
$e^{-t^2/(4V)}$ is read as $1$ for $V = 0$.**

Here $(x)_+ = \max(x, 0)$ and $0^0 = 1$.

Source: D. Kh. Fuk and S. V. Nagaev, *Probability inequalities for sums of independent random
variables*, Theory of Probability and its Applications 16 (1971) (not read; unverified), for
inequalities of this type. The proof is derived here. -/
theorem measureReal_sum_ge_le_of_rpow (hX : iIndepFun X P) (hX2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P ≤ 0) {V t p u : ℝ} (hV : ∑ i, ∫ ω, X i ω ^ 2 ∂P ≤ V)
    (ht : 0 < t) (hp : 0 ≤ p) (hu : 0 < u)
    (hint : ∀ i, Integrable (fun ω => max (X i ω) 0 ^ p) P) :
    P.real {ω | t ≤ ∑ i, X i ω} ≤
      (∑ i, ∫ ω, max (X i ω) 0 ^ p ∂P) * u ^ p / t ^ p +
        max (Real.exp (-(t ^ 2 / (4 * V)))) (Real.exp (-(3 * u / 4))) := by
  have hy : 0 < t / u := div_pos ht hu
  have h1 := measureReal_sum_ge_le_add hX hX2 hmean hV hy ht
  have htu : (t / u) ^ p = t ^ p / u ^ p := Real.div_rpow ht.le hu.le p
  have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu p
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hmk : ∑ i, P.real {ω | t / u < X i ω} ≤
      (∑ i, ∫ ω, max (X i ω) 0 ^ p ∂P) * u ^ p / t ^ p := by
    calc ∑ i, P.real {ω | t / u < X i ω}
        ≤ ∑ i, (∫ ω, max (X i ω) 0 ^ p ∂P) / (t / u) ^ p :=
          Finset.sum_le_sum fun i _ => measureReal_lt_le hp hy (hint i)
      _ = (∑ i, ∫ ω, max (X i ω) 0 ^ p ∂P) * u ^ p / t ^ p := by
          rw [← Finset.sum_div, htu]
          field_simp
  have hV0 : 0 ≤ V :=
    (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg (X i ω)).trans hV
  linarith [exp_le_max hV0 ht hu]

end MathlibExt.Probability.Concentration.OneBigJump
