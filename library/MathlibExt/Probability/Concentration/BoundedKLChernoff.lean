/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import MathlibExt.InformationTheory.BinaryRelativeEntropy
import Mathlib.Probability.Moments.Basic
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import MathlibExt.InformationTheory.Pinsker
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Averages of independent variables in [0, 1]: the relative-entropy Chernoff bound

The average of $n \ge 1$ independent coin tosses of mean $p \in (0, 1)$ reaches $q$, $p < q \le 1$,
with probability at most $e^{-n d(q \,\|\, p)}$, where $d$ is the relative entropy between coins of
parameters $q$ and $p$. Does the same hold when the variables are not coins but take any values in
$[0, 1]$, with means that may differ? Yes: on $[0, 1]$ the exponential lies below its chord, so each
variable has an exponential moment at most that of a coin with the same mean, and the arithmetic and
geometric means compare the product of these moments with that of $n$ coins of the average mean.

**Setting.** $X_1, \dots, X_n$, $n \ge 1$, are independent measurable real random variables on a
probability space, with values in $[0, 1]$ almost surely, and $p \in (0, 1)$ is the average
$\frac1n \sum_i \mathbb{E} X_i$ of their means. For $q \in [0, 1]$,
$d(q \,\|\, p) = q \log(q/p) + (1 - q) \log((1 - q)/(1 - p))$, with $0 \log 0 = 0$.

* `measureReal_avg_ge_le_exp`: for $p \le q \le 1$,
  $P\bigl(\frac1n \sum_i X_i \ge q\bigr) \le e^{-n d(q \,\|\, p)}$.
* `measureReal_avg_le_le_exp`: for $0 \le q \le p$,
  $P\bigl(\frac1n \sum_i X_i \le q\bigr) \le e^{-n d(q \,\|\, p)}$.

**Reading.** For $10$ independent variables with values in $[0, 1]$ and average mean $1/2$, the
average is $1$ with probability at most $2^{-10}$, and $0$ with probability at most $2^{-10}$
(tests).

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963), 13–30, Theorem 1.
-/

@[expose] public section

namespace MathlibExt.Probability.Concentration.BoundedKLChernoff

open MeasureTheory ProbabilityTheory MathlibExt.InformationTheory
open scoped unitInterval

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The relative entropy as a real number -/

-- For `p ∈ (0, 1)` the relative entropy `d(q ‖ p)` is the two-term formula.
private lemma toReal_binaryRelativeEntropy (q : I) {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    (binaryRelativeEntropy q p).toReal =
      q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  have h0 : p = 0 → q = 0 := fun h => by simp [h] at hp0
  have h1 : p = 1 → q = 1 := fun h => by simp [h] at hp1
  rw [binaryRelativeEntropy_eq_ofReal _ _ h0 h1]
  -- the two-term formula is nonnegative by Pinsker's inequality for two coins
  exact ENNReal.toReal_ofReal (le_trans (by positivity)
    (Pinsker.binary_pinsker_of_mem_Icc q.2.1 q.2.2 hp0 hp1))

/-! ### The Chernoff bound at a fixed tilt -/

-- On `[0, 1]` the exponential lies below its chord: `e^{λx} ≤ 1 - x + x e^λ`.
private lemma exp_mul_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (l : ℝ) :
    Real.exp (l * x) ≤ 1 - x + x * Real.exp l := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ l) (sub_nonneg.2 hx.2) hx.1
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm l x]
  exact h

-- AM–GM: a product of `n ≥ 1` nonnegative numbers is at most the `n`-th power of their mean.
private lemma prod_le_pow_mean {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / n) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / n) z
    (fun _ _ => by positivity) (by simp [Finset.card_univ]; field_simp) (fun i _ => hz i)
  have h2 : ∑ i, (1 : ℝ) / n * z i = (∑ i, z i) / n := by rw [← Finset.mul_sum]; ring
  rw [h2] at h
  calc ∏ i, z i = (∏ i, z i ^ ((1 : ℝ) / n)) ^ n := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i), one_div_mul_cancel hn'.ne',
          Real.rpow_one]
    _ ≤ _ := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _) h n

-- The Chernoff bound at a tilt `l ≥ 0`.
private lemma measureReal_avg_ge_le_pow {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {p : ℝ}
    (hmean : (∑ i, ∫ ω, X i ω ∂P) / n = p) (q : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    P.real {ω | q ≤ (∑ i, X i ω) / n} ≤
      (Real.exp (-l * q) * (1 - p + p * Real.exp l)) ^ n := by
  have := hind.isProbabilityMeasure
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hint : ∀ i, Integrable (X i) P := fun i =>
    Integrable.of_mem_Icc 0 1 (hX i).aemeasurable (h01 i)
  have hall : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.2 h01
  -- the event, for the sum
  have hset : {ω | q ≤ (∑ i, X i ω) / n} = {ω | n * q ≤ (∑ i, X i) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_apply, le_div_iff₀ hn']
    rw [mul_comm]
  -- the exponential moment of the sum is finite
  have hexp : Integrable (fun ω => Real.exp (l * (∑ i, X i) ω)) P := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (l * n)) ?_
    filter_upwards [hall] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, Finset.sum_apply]
    refine mul_le_mul_of_nonneg_left ?_ hl
    calc ∑ i, X i ω ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hω i).2
      _ = n := by simp
  -- each factor of the moment-generating function lies below its chord
  have hmgf : ∀ i, mgf (X i) P l ≤ 1 - ∫ ω, X i ω ∂P + (∫ ω, X i ω ∂P) * Real.exp l := by
    intro i
    have hb : Integrable (fun ω => 1 - X i ω + X i ω * Real.exp l) P :=
      ((integrable_const 1).sub (hint i)).add ((hint i).mul_const _)
    have he : Integrable (fun ω => Real.exp (l * X i ω)) P := by
      refine Integrable.of_bound (by fun_prop) (Real.exp l) ?_
      filter_upwards [h01 i] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      nlinarith [hω.2]
    calc mgf (X i) P l = ∫ ω, Real.exp (l * X i ω) ∂P := rfl
      _ ≤ ∫ ω, (1 - X i ω + X i ω * Real.exp l) ∂P := by
        refine integral_mono_ae he hb ?_
        filter_upwards [h01 i] with ω hω
        exact exp_mul_le hω l
      _ = _ := by
        have h1 : Integrable (fun ω => 1 - X i ω) P := (integrable_const 1).sub (hint i)
        rw [integral_add h1 ((hint i).mul_const _), integral_sub (integrable_const 1) (hint i),
          integral_mul_const, integral_const, probReal_univ, one_smul]
  have hprod : mgf (∑ i, X i) P l ≤ (1 - p + p * Real.exp l) ^ n := by
    rw [hind.mgf_sum hX]
    refine (Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) (fun i _ => hmgf i)).trans ?_
    refine (prod_le_pow_mean hn _ fun i => ?_).trans_eq ?_
    · have h0 := mgf_nonneg (X := X i) (μ := P) (t := l)
      exact h0.trans (hmgf i)
    · congr 1
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, add_div, sub_div,
        div_self hn'.ne', mul_div_right_comm, hmean]
  rw [hset]
  refine (measure_ge_le_exp_mul_mgf _ hl hexp).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  have he : Real.exp (-l * (n * q)) = Real.exp (n * (-l * q)) := by ring_nf
  rw [he]
  exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le

/-! ### The two tails -/

/-- **For n ≥ 1 independent variables with values in [0, 1] almost surely, whose means have the
average p, 0 < p < 1, and p ≤ q ≤ 1, the average reaches q with probability at most
e^(−n d(q‖p)).** Let
$X_1, \dots, X_n$ be independent measurable real random variables on a probability space, with
values in $[0, 1]$ almost surely, let $p = \frac1n \sum_i \mathbb{E} X_i$ with $0 < p < 1$, and let
$p \le q \le 1$. Then $P\bigl(\frac1n \sum_i X_i \ge q\bigr) \le e^{-n d(q \,\|\, p)}$, where
$d(q \,\|\, p) = q \log(q/p) + (1 - q) \log((1 - q)/(1 - p))$ is the binary relative entropy, with
$0 \log 0 = 0$. For $q = 1$ this convention gives $d(1 \,\|\, p) = \log(1/p)$, and the bound is
$p^n$.

Source: in substance, W. Hoeffding, *Probability inequalities for sums of bounded random
variables*, Journal of the American Statistical Association 58 (1963), 13–30, Theorem 1. -/
theorem measureReal_avg_ge_le_exp {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {p q : I}
    (hmean : (∑ i, ∫ ω, X i ω ∂P) / n = p) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hpq : p ≤ q) :
    P.real {ω | (q : ℝ) ≤ (∑ i, X i ω) / n} ≤
      Real.exp (-(n * (binaryRelativeEntropy q p).toReal)) := by
  rw [toReal_binaryRelativeEntropy q hp0 hp1]
  have hpq' : (p : ℝ) ≤ q := hpq
  have hq0 : (0 : ℝ) < q := hp0.trans_le hpq'
  rcases (q.2.2).lt_or_eq with hq1 | hq1
  · -- the tilt `λ = log (q (1 - p) / (p (1 - q)))`
    have hp' : (0 : ℝ) < 1 - p := by linarith
    have hq' : (0 : ℝ) < 1 - q := by linarith
    set l := Real.log (q * (1 - p) / (p * (1 - q))) with hl
    have hl0 : 0 ≤ l := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith)
    have h := measureReal_avg_ge_le_pow hn hX hind h01 hmean (q : ℝ) hl0
    refine h.trans_eq ?_
    have hel : Real.exp l = q * (1 - p) / (p * (1 - q)) := Real.exp_log (by positivity)
    have hbase : 1 - (p : ℝ) + p * Real.exp l = (1 - p) / (1 - q) := by
      rw [hel]
      field_simp
      ring
    rw [hbase, ← Real.exp_log (show (0 : ℝ) < (1 - p) / (1 - q) by positivity), ← Real.exp_add,
      ← Real.exp_nat_mul]
    congr 1
    rw [hl, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div hq0.ne' hp0.ne', Real.log_div hq'.ne' hp'.ne',
      Real.log_div hp'.ne' hq'.ne']
    ring
  · -- `q = 1`: let the tilt tend to infinity
    have hq1' : (q : ℝ) = 1 := hq1
    rw [hq1', sub_self, zero_mul, add_zero]
    have hlim : Filter.Tendsto (fun l : ℝ => (Real.exp (-l * 1) * (1 - p + p * Real.exp l)) ^ n)
        Filter.atTop (nhds ((p : ℝ) ^ n)) := by
      have he : ∀ l : ℝ, Real.exp (-l * 1) * (1 - p + p * Real.exp l) =
          (1 - p) * Real.exp (-l) + p := by
        intro l
        rw [mul_one, mul_add, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one, mul_comm]
      simp_rw [he]
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - (p : ℝ))).add_const
        (p : ℝ)).pow n
      simpa using this
    have hpn : Real.exp (-(n * (1 * Real.log (1 / (p : ℝ))))) = (p : ℝ) ^ n := by
      rw [one_mul, one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hp0]
    rw [hpn]
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with l hl
    have h := measureReal_avg_ge_le_pow hn hX hind h01 hmean (1 : ℝ) hl
    rw [← hq1'] at h ⊢
    exact h

/-- **For n ≥ 1 independent variables with values in [0, 1] almost surely, whose means have the
average p, 0 < p < 1, and 0 ≤ q ≤ p, the average falls to q with probability at most
e^(−n d(q‖p)).** Let
$X_1, \dots, X_n$ be independent measurable real random variables on a probability space, with
values in $[0, 1]$ almost surely, let $p = \frac1n \sum_i \mathbb{E} X_i$ with $0 < p < 1$, and let
$0 \le q \le p$. Then $P\bigl(\frac1n \sum_i X_i \le q\bigr) \le e^{-n d(q \,\|\, p)}$, where $d$
is the binary relative entropy, with $0 \log 0 = 0$. For $q = 0$ this convention gives
$d(0 \,\|\, p) = \log(1/(1 - p))$, and the bound is $(1 - p)^n$.

Source: in substance, W. Hoeffding, *Probability inequalities for sums of bounded random
variables*, Journal of the American Statistical Association 58 (1963), 13–30, Theorem 1. -/
theorem measureReal_avg_le_le_exp {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {p q : I}
    (hmean : (∑ i, ∫ ω, X i ω ∂P) / n = p) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hqp : q ≤ p) :
    P.real {ω | (∑ i, X i ω) / n ≤ q} ≤
      Real.exp (-(n * (binaryRelativeEntropy q p).toReal)) := by
  have := hind.isProbabilityMeasure
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the complements `1 - X i`
  set Y : Fin n → Ω → ℝ := fun i ω => 1 - X i ω
  have hY : ∀ i, Measurable (Y i) := fun i => measurable_const.sub (hX i)
  have hindY : iIndepFun Y P := hind.comp (fun _ x => 1 - x) fun _ => measurable_const.sub
    measurable_id
  have h01Y : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    filter_upwards [h01 i] with ω hω
    exact ⟨by simp [Y]; linarith [hω.2], by simp [Y]; linarith [hω.1]⟩
  have hint : ∀ i, Integrable (X i) P := fun i =>
    Integrable.of_mem_Icc 0 1 (hX i).aemeasurable (h01 i)
  have hmeanY : (∑ i, ∫ ω, Y i ω ∂P) / n = σ p := by
    simp only [Y, unitInterval.coe_symm_eq]
    rw [Finset.sum_congr rfl fun i _ => integral_sub (integrable_const 1) (hint i),
      Finset.sum_sub_distrib]
    simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [sub_div, div_self hn'.ne', hmean]
  have h := measureReal_avg_ge_le_exp hn hY hindY h01Y hmeanY (q := σ q)
    (by simp only [unitInterval.coe_symm_eq]; linarith [hp1])
    (by simp only [unitInterval.coe_symm_eq]; linarith [hp0])
    (by simp only [← Subtype.coe_le_coe, unitInterval.coe_symm_eq]
        have : (q : ℝ) ≤ p := hqp
        linarith)
  rw [binaryRelativeEntropy_symm_symm] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Y, unitInterval.coe_symm_eq, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div,
    div_self hn'.ne']
  constructor <;> intro h <;> linarith

end MathlibExt.Probability.Concentration.BoundedKLChernoff
