/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.SimpleRing.Principal
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting zeros of sign polynomials in the open unit disc

For each $\varepsilon,\delta>0$ and all sufficiently large $n$, fewer than $\varepsilon 2^n$
choices of signs $s_1,\ldots,s_n\in\{-1,1\}$ give a polynomial $\sum_{j=1}^n s_j z^j$ whose
number of zeros in $|z|<1$, counted with multiplicity, differs from $n/2$ by at least $\delta n$.
This is `conjecture_holds`.
-/

noncomputable section

namespace MathlibExt.Analysis.AMR22Problem4015Wanted

open Polynomial Finset BooleanCube Real Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology RealInnerProductSpace ComplexConjugate

variable {n : ℕ}

private def signed (a : Fin n → ℂ) (s : BoolCube n) : ℂ :=
  ∑ i, (if s i then (1 : ℂ) else -1) * a i

private lemma signed_diff (a : Fin n → ℂ) (s : BoolCube n) (i : Fin n) :
    signed a s - signed a (flipCoord s i) = (2 : ℂ) * ((if s i then 1 else -1) * a i) := by
  unfold signed
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [flipCoord_apply_self]
    cases s i <;> simp <;> ring
  · intro j _ hji
    simp [flipCoord_apply_of_ne s hji]
  · simp

private lemma signed_dist (a : Fin n → ℂ) (s : BoolCube n) (i : Fin n) :
    ‖signed a s - signed a (flipCoord s i)‖ = 2 * ‖a i‖ := by
  rw [signed_diff]
  cases s i <;> simp

-- On each edge the signed sum changes by twice one summand. Summing by parts on the
-- cube pairs this change with the corresponding increment of any test function.
private lemma cube_energy (a : Fin n → ℂ) (f : ℂ → ℂ) :
    (𝔼 s, ∑ i, ⟪signed a s - signed a (flipCoord s i),
        f (signed a s) - f (signed a (flipCoord s i))⟫) =
      4 * 𝔼 s, ⟪signed a s, f (signed a s)⟫ := by
  let d (s : BoolCube n) (i : Fin n) := signed a s - signed a (flipCoord s i)
  have hd (s : BoolCube n) : ∑ i, d s i = (2 : ℝ) • signed a s := by
    simp only [d, signed_diff, ← mul_sum, Complex.real_smul, Complex.ofReal_ofNat]
    rfl
  have h (i : Fin n) : (𝔼 s, ⟪d s i, f (signed a (flipCoord s i))⟫) =
      -(𝔼 s, ⟪d s i, f (signed a s)⟫) := by
    rw [← expect_comp_flipCoord (fun s => ⟪d s i, f (signed a (flipCoord s i))⟫) i]
    simp only [d, flipCoord_flipCoord, ← neg_sub (signed a _) (signed a (flipCoord _ _)),
      inner_neg_left, expect_neg_distrib]
  change (𝔼 s, ∑ i, ⟪d s i, f (signed a s) - f (signed a (flipCoord s i))⟫) = _
  simp only [inner_sub_right, expect_sum_comm, expect_sub_distrib, h, sum_sub_distrib,
    sum_neg_distrib]
  rw [← expect_sum_comm]
  simp only [← sum_inner, hd, real_inner_smul_left, ← mul_expect]
  ring

private lemma signed_second (a : Fin n → ℂ) (ha : ∑ i, ‖a i‖ ^ 2 = 2) :
    (𝔼 s, ‖signed a s‖ ^ 2) = 2 := by
  have h := cube_energy a id
  simp only [id, real_inner_self_eq_norm_sq, signed_dist, mul_pow, ← mul_sum,
    ha, expect_const univ_nonempty] at h
  linarith

private def shrink (x : ℂ) := (√‖x‖)⁻¹ • x

private lemma shrink_norm (x : ℂ) : ‖shrink x‖ = √‖x‖ := by
  by_cases h : x = 0
  · simp [shrink, h]
  rw [shrink, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_eq_div, div_eq_iff (by positivity), ← sq, sq_sqrt (norm_nonneg _)]

private lemma shrink_id (x : ℂ) : ‖shrink x‖ • shrink x = x := by
  by_cases h : x = 0
  · simp [shrink, h]
  rw [shrink_norm, shrink, smul_inv_smul₀ (by positivity)]

private lemma shrink_ineq (x y : ℂ) :
    ‖x - y‖ ^ 2 ≤ (√‖x‖ + √‖y‖) * ⟪x - y, shrink x - shrink y⟫ := by
  have aux (u v : ℂ) : ‖‖u‖ • u - ‖v‖ • v‖ ^ 2 ≤
      (‖u‖ + ‖v‖) * ⟪‖u‖ • u - ‖v‖ • v, u - v⟫ := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_norm,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v u]
    linarith only [mul_le_mul_of_nonneg_left (real_inner_le_norm v u)
      (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖))]
  have h := aux (shrink x) (shrink y)
  rw [shrink_id, shrink_id, shrink_norm, shrink_norm] at h
  exact h

private def weight (b : ℝ) (x : ℂ) := (√(‖x‖ + b))⁻¹

private lemma shrink_step {b : ℝ} (hb : 0 < b) {x y : ℂ} (hxy : ‖x - y‖ ≤ b) :
    ‖x - y‖ ^ 2 * weight b x ≤ 2 * ⟪x - y, shrink x - shrink y⟫ := by
  by_cases h : x = y
  · simp [h]
  have hp : 0 < ⟪x - y, shrink x - shrink y⟫ :=
    pos_of_mul_pos_right ((sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))).trans_le
      (shrink_ineq _ _)) (by positivity)
  have hy : ‖y‖ ≤ ‖x‖ + b := by linarith [norm_sub_norm_le y x, norm_sub_rev y x]
  rw [weight, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  apply (shrink_ineq _ _).trans
  rw [mul_right_comm, two_mul]
  nlinarith [sqrt_le_sqrt (show ‖x‖ ≤ ‖x‖ + b by linarith), sqrt_le_sqrt hy]

-- Testing the edge identity with `shrink` controls an inverse half-moment, regularised
-- at the scale `b` of one flip. This works in every direction, including the real axis.
private lemma weight_bound {a : Fin n → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 2)
    {b : ℝ} (hb : 0 < b) (h : ∀ i, 2 * ‖a i‖ ≤ b) :
    (𝔼 s, weight b (signed a s)) ≤ 3 := by
  have h₁ : (𝔼 s, ∑ i, ‖signed a s - signed a (flipCoord s i)‖ ^ 2 * weight b (signed a s)) ≤
      𝔼 s, ∑ i, 2 * ⟪signed a s - signed a (flipCoord s i),
      shrink (signed a s) - shrink (signed a (flipCoord s i))⟫ := by
    refine expect_le_expect fun s _ => sum_le_sum fun i _ => shrink_step hb ?_
    rw [signed_dist]
    exact h i
  simp only [signed_dist, mul_pow, ← sum_mul, ← mul_sum, ha, ← mul_expect, cube_energy] at h₁
  have h₂ : (𝔼 s, ⟪signed a s, shrink (signed a s)⟫) ≤ 𝔼 s, (1 + ‖signed a s‖ ^ 2) := by
    refine expect_le_expect fun s _ => (real_inner_le_norm _ _).trans ?_
    rw [shrink_norm]
    nlinarith [sq_sqrt (norm_nonneg (signed a s)), sq_nonneg (√‖signed a s‖ - ‖signed a s‖),
      sq_nonneg (‖signed a s‖ - 1)]
  rw [expect_add_distrib, expect_const univ_nonempty, signed_second a ha] at h₂
  linarith

-- A sign vector can neighbour at most one of the very small sums: a flip changes the
-- sum by twice the corresponding weight, and the lengths of these changes are separated.
private def tiny (d : ℝ) (x : ℂ) : ℝ := if ‖x‖ < d then 1 else 0

private lemma neighbours {a : Fin n → ℂ} {d b : ℝ} (hd : 0 < d) (hdb : d ≤ b)
    (h : ∀ i, 2 * ‖a i‖ ≤ b) (hs : ∀ i j, i < j → d ≤ |‖a i‖ - ‖a j‖|)
    (s : BoolCube n) :
    ∑ i, tiny d (signed a (flipCoord s i)) ≤ √(3 * b) * weight b (signed a s) := by
  have hb := hd.trans_le hdb
  have near (i : Fin n) (hi : ‖signed a (flipCoord s i)‖ < d) :
      |‖signed a s‖ - 2 * ‖a i‖| < d := by
    rw [← signed_dist a s i]
    apply lt_of_le_of_lt (abs_norm_sub_norm_le _ _) _
    rwa [sub_sub_cancel]
  have one (i j : Fin n) (hij : i < j) (hi : ‖signed a (flipCoord s i)‖ < d)
      (hj : ‖signed a (flipCoord s j)‖ < d) : False := by
    rcases le_abs.mp (hs i j hij) with h' | h' <;>
      linarith [(abs_lt.mp (near i hi)).1, (abs_lt.mp (near i hi)).2,
        (abs_lt.mp (near j hj)).1, (abs_lt.mp (near j hj)).2]
  by_cases hex : ∃ i, ‖signed a (flipCoord s i)‖ < d
  · obtain ⟨i, hi⟩ := hex
    rw [sum_eq_single_of_mem i (mem_univ _), tiny, ite_eq_left hi, weight, ← div_eq_mul_inv,
      one_le_div (by positivity)]
    · exact sqrt_le_sqrt (by linarith [(abs_lt.mp (near i hi)).2, h i])
    · intro j _ hji
      refine ite_eq_right fun hj => ?_
      rcases hji.lt_or_gt with hlt | hlt
      · exact one j i hlt hj hi
      · exact one i j hlt hi hj
  · push Not at hex
    simp only [tiny, ite_eq_right (not_lt.mpr (hex _)), sum_const_zero, weight]
    positivity

private lemma tiny_bound {a : Fin n → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 2)
    {d b : ℝ} (hd : 0 < d) (hdb : d ≤ b) (h : ∀ i, 2 * ‖a i‖ ≤ b)
    (hs : ∀ i j, i < j → d ≤ |‖a i‖ - ‖a j‖|) :
    n * (𝔼 s, tiny d (signed a s)) ≤ √(3 * b) * 3 := by
  have he := expect_le_expect (s := univ) fun s _ => neighbours hd hdb h hs s
  simp only [expect_sum_comm, expect_comp_flipCoord (fun s => tiny d (signed a s)),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_expect] at he
  exact he.trans (by gcongr; exact weight_bound ha (hd.trans_le hdb) h)

-- At the lower end, clip the logarithm first at a polynomially small value (in each
-- factor) and then at a fixed positive constant. Only the first cut depends on `n`.
private def cut (d : ℝ) (x : ℂ) := log (max d ‖x‖)

private def boundedLog (k : ℝ) (x : ℂ) := min k (cut (exp (-k)) x)

private lemma boundedLog_cont (k : ℝ) : Continuous (boundedLog k) := by
  unfold boundedLog cut
  fun_prop (disch := intro; positivity)

private lemma boundedLog_abs {k : ℝ} (hk : 0 ≤ k) (x : ℂ) : |boundedLog k x| ≤ k := by
  refine abs_le.mpr ⟨le_min (by linarith) ?_, min_le_left _ _⟩
  exact (log_exp (-k)).symm.le.trans (log_le_log (exp_pos _) (le_max_left _ _))

private lemma clip_upper {k : ℝ} (hk : 0 ≤ k) (x : ℂ) :
    cut (exp (-k)) x - boundedLog k x ≤ exp (-k) * (1 + ‖x‖ ^ 2) := by
  unfold boundedLog cut
  by_cases h : ‖x‖ ≤ exp k
  · have hmax : max (exp (-k)) ‖x‖ ≤ exp k := max_le (exp_le_exp.mpr (by linarith)) h
    rw [min_eq_right ((log_le_log (by positivity) hmax).trans (log_exp k).le), sub_self]
    positivity
  · push Not at h
    have hx := (exp_pos k).trans h
    rw [max_eq_right ((exp_le_exp.mpr (by linarith : -k ≤ k)).trans h.le),
      min_eq_left ((log_exp k).symm.le.trans (log_le_log (exp_pos k) h.le))]
    have hl := log_le_sub_one_of_pos (show 0 < exp (-k) * ‖x‖ by positivity)
    rw [log_mul (by positivity) hx.ne', log_exp] at hl
    nlinarith [mul_nonneg (exp_pos (-k)).le (sq_nonneg (‖x‖ - 1)),
      mul_nonneg (exp_pos (-k)).le (norm_nonneg x)]

private lemma clip_lower {k b d c L : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hc : 0 < c) (hck : c ≤ exp (-k)) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hdL : -log d ≤ 2 * L) (hcL : -log c ≤ 4 * n * L) (x : ℂ) :
    cut (exp (-k)) x - cut c x ≤
      (4 * √(exp (-k)) + 2 * L * √(3 * b)) * weight b x + 4 * L * (n * tiny d x) := by
  have hw : 0 < weight b x := by unfold weight; positivity
  have ht : 0 ≤ 4 * L * (n * tiny d x) := by unfold tiny; split <;> positivity
  unfold cut
  by_cases h : exp (-k) ≤ ‖x‖
  · rw [max_eq_right h, max_eq_right (hck.trans h), sub_self]
    positivity
  rw [max_eq_left (le_of_not_ge h), log_exp]
  by_cases hx : ‖x‖ < d
  · have hl := log_le_log hc (le_max_left c ‖x‖)
    rw [tiny, ite_eq_left hx]
    linarith [mul_nonneg (show 0 ≤ 4 * √(exp (-k)) + 2 * L * √(3 * b) by positivity) hw.le]
  have hxd := le_of_not_gt hx
  have hxp := hd.trans_le hxd
  have hl := log_le_log hxp (le_max_right c ‖x‖)
  apply le_add_of_le_of_nonneg _ ht
  rw [weight, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hxb : ‖x‖ < b
  · calc
      _ ≤ (2 * L) * √(3 * b) := by
        apply mul_le_mul _ (sqrt_le_sqrt (by linarith)) (by positivity) (by positivity)
        linarith [log_le_log hd hxd]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hh : √(‖x‖ + b) ≤ 2 * √‖x‖ := by
      rw [sqrt_le_left (by positivity)]
      nlinarith [sq_sqrt hxp.le, le_of_not_gt hxb]
    have hh' := log_le_sub_one_of_pos (show 0 < √(exp (-k)) / √‖x‖ by positivity)
    rw [log_div (by positivity) (by positivity), log_sqrt (by positivity), log_sqrt hxp.le,
      log_exp] at hh'
    calc
      _ ≤ (2 * (√(exp (-k)) / √‖x‖)) * (2 * √‖x‖) :=
        mul_le_mul (by linarith) hh (by positivity) (by positivity)
      _ = _ := by field_simp; ring

private def tailCost (k b L : ℝ) :=
  exp (-k) * 3 + (4 * √(exp (-k)) + 2 * L * √(3 * b)) * 3 + 4 * L * (√(3 * b) * 3)

private lemma tail_bound {a : Fin n → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 2)
    {d b : ℝ} (hd : 0 < d) (hdb : d ≤ b) (h : ∀ i, 2 * ‖a i‖ ≤ b)
    (hs : ∀ i j, i < j → d ≤ |‖a i‖ - ‖a j‖|)
    {c k L : ℝ} (hc : 0 < c) (hck : c ≤ exp (-k)) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hdL : -log d ≤ 2 * L) (hcL : -log c ≤ 4 * n * L) :
    (𝔼 s, |cut c (signed a s) - boundedLog k (signed a s)|) ≤ tailCost k b L := by
  have hb := hd.trans_le hdb
  have p (x : ℂ) : |cut c x - boundedLog k x| ≤ exp (-k) * (1 + ‖x‖ ^ 2) +
      ((4 * √(exp (-k)) + 2 * L * √(3 * b)) * weight b x + 4 * L * (n * tiny d x)) := by
    have h₁ : cut c x ≤ cut (exp (-k)) x :=
      log_le_log (by positivity) (max_le_max hck le_rfl)
    have h₂ : boundedLog k x ≤ cut (exp (-k)) x := min_le_right _ _
    have h₃ := clip_upper hk x
    have h₄ := clip_lower hb hd hc hck hk hL hdL hcL x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (expect_le_expect fun s _ => p (signed a s)).trans ?_
  simp only [expect_add_distrib, ← mul_expect, expect_const univ_nonempty, signed_second a ha,
    tailCost]
  rw [← add_assoc, show (1 : ℝ) + 2 = 3 by norm_num]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (weight_bound ha hb h) (by positivity)))
    (mul_le_mul_of_nonneg_left (tiny_bound ha hd hdb h hs) (by positivity))

/-! ## The Gaussian limit for bounded tests -/

private lemma cos_exp_bound {x : ℝ} (hx : |x| ≤ 1) :
    |cos x - exp (-(x ^ 2) / 2)| ≤ (x ^ 2) ^ 2 := by
  have h := cos_bound hx
  have hx' : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have he := Real.norm_exp_sub_one_sub_id_le (x := -(x ^ 2) / 2) (by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _)]
    norm_num; linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at he
  rw [show |x| ^ 4 = (x ^ 2) ^ 2 by rw [show 4 = 2 * 2 by decide, pow_mul, sq_abs]] at h
  exact abs_le.mpr ⟨by linarith [(abs_le.mp he).2, (abs_le.mp h).1, sq_nonneg (x ^ 2)],
    by linarith [(abs_le.mp he).1, (abs_le.mp h).2, sq_nonneg (x ^ 2)]⟩

private lemma cos_prod_bound {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {b : ℝ} (hb : b ≤ 1) (hx : ∀ i, |x i| ≤ b) :
    |(∏ i ∈ s, cos (x i)) - exp (-(∑ i ∈ s, x i ^ 2) / 2)| ≤
      b ^ 2 * ∑ i ∈ s, x i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let w := exp (-(∑ i ∈ s, x i ^ 2) / 2)
    let v := exp (-(x i ^ 2) / 2)
    have hw : |w| ≤ 1 := by
      rw [abs_of_pos (exp_pos _), exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
    have he : |cos (x i) - v| ≤ b ^ 2 * (x i ^ 2) := by
      apply (cos_exp_bound ((hx i).trans hb)).trans
      rw [sq (x i ^ 2)]
      exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2)
        (sq_nonneg _)
    rw [prod_insert hi, sum_insert hi, neg_add, add_div, exp_add, mul_add]
    change |cos (x i) * _ - v * w| ≤ _
    rw [show cos (x i) * (∏ j ∈ s, cos (x j)) - v * w =
      (cos (x i) - v) * w + cos (x i) * ((∏ j ∈ s, cos (x j)) - w) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hw).trans he)
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ih)

private lemma cos_prod_limit (x : ∀ n, Fin n → ℝ) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (hx : ∀ᶠ n in atTop, ∀ i, |x n i| ≤ b n)
    {v : ℝ} (hv : Tendsto (fun n => ∑ i, (x n i) ^ 2) atTop (𝓝 v)) :
    Tendsto (fun n => ∏ i, cos (x n i)) atTop (𝓝 (exp (-v / 2))) := by
  have hz : Tendsto (fun n => (∏ i, cos (x n i)) - exp (-(∑ i, x n i ^ 2) / 2)) atTop
      (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => b n ^ 2 * ∑ i, x n i ^ 2)
      atTop (𝓝 0) by simpa using (hb.pow 2).mul hv)
    filter_upwards [hx, hb.eventually (ge_mem_nhds zero_lt_one)] with n hn h1
    rw [Real.norm_eq_abs]
    exact cos_prod_bound _ _ h1 hn
  simpa only [sub_add_cancel, zero_add] using hz.add (hv.neg.div_const 2).rexp

private abbrev PlanePair := WithLp 2 (ℂ × ℂ)

open scoped ENNReal in
private def law (f : BoolCube n → PlanePair) : ProbabilityMeasure PlanePair :=
  ⟨((Fintype.card (BoolCube n) : ℝ≥0∞)⁻¹ • ∑ s, Measure.dirac (f s)), ⟨by
    rw [smul_apply, sum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), sum_const, card_univ,
      nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)⟩⟩

private lemma law_integral {E : Type*} [RCLike E] (f : BoolCube n → PlanePair)
    (g : PlanePair → E) : (∫ z, g z ∂(law f : Measure PlanePair)) = 𝔼 s, g (f s) := by
  have h (s : BoolCube n) (_ : s ∈ univ) : Integrable g (Measure.dirac (f s)) :=
    integrable_dirac (by finiteness)
  simp only [law, ProbabilityMeasure.coe_mk, integral_smul_measure,
    integral_finsetSum_measure h, integral_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, expect_eq_sum_div_card, card_univ,
    RCLike.real_smul_eq_coe_mul, map_inv₀, map_natCast, inv_mul_eq_div]

private lemma char_signs (x : Fin n → ℝ) :
    (𝔼 s : BoolCube n, Complex.exp
      ((↑(∑ i, if s i then x i else -x i) : ℂ) * Complex.I)) =
      ↑(∏ i, cos (x i)) := by
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  simp only [Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i b => Complex.exp ((↑(if b then x i else -x i) : ℂ) * Complex.I)),
    Complex.ofReal_prod, show (2 : ℂ) ^ n = ∏ _ : Fin n, (2 : ℂ) by simp]
  simp only [← prod_div_distrib, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true, Complex.ofReal_neg, neg_mul, Complex.ofReal_cos, Complex.cos]

private def pairSample (a b : Fin n → ℂ) (s : BoolCube n) : PlanePair :=
  WithLp.toLp 2 (signed a s, signed b s)

private def projection (a b : Fin n → ℂ) (p : PlanePair) (i : Fin n) :=
  ⟪a i, p.fst⟫ + ⟪b i, p.snd⟫

private lemma char_pair (a b : Fin n → ℂ) (p : PlanePair) :
    charFun (law (pairSample a b) : Measure PlanePair) p =
      ↑(∏ i, cos (projection a b p i)) := by
  rw [charFun_apply, law_integral, ← char_signs]
  refine expect_congr rfl fun s _ => ?_
  have h : ⟪pairSample a b s, p⟫ = ∑ i, if s i then projection a b p i
      else -projection a b p i := by
    rw [WithLp.prod_inner_apply]
    change ⟪signed a s, p.fst⟫ + ⟪signed b s, p.snd⟫ = _
    simp only [signed, sum_inner, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases s i <;> simp [projection, inner_neg_left]
    ring
  rw [h]

private lemma pairs_tendsto (a b : ∀ n, Fin n → ℂ) (B : ℕ → ℝ)
    (hB : Tendsto B atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, ∀ i, ‖a n i‖ ≤ B n)
    (hb : ∀ᶠ n in atTop, ∀ i, ‖b n i‖ ≤ B n)
    (hv : ∀ p, Tendsto (fun n => ∑ i, projection (a n) (b n) p i ^ 2) atTop (𝓝 (‖p‖ ^ 2)))
    (g : BoundedContinuousFunction PlanePair ℝ) :
    Tendsto (fun n => 𝔼 s, g (pairSample (a n) (b n) s)) atTop
      (𝓝 (∫ z, g z ∂stdGaussian PlanePair)) := by
  let G : ProbabilityMeasure PlanePair := ⟨stdGaussian PlanePair, inferInstance⟩
  have h : Tendsto (fun n => law (pairSample (a n) (b n))) atTop (𝓝 G) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro p
    have hproj : ∀ᶠ n in atTop, ∀ i, |projection (a n) (b n) p i| ≤
        B n * (‖p.fst‖ + ‖p.snd‖) := by
      filter_upwards [ha, hb] with n hn hm i
      rw [projection, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hn i) (norm_nonneg _))
      · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _))
    have ht := cos_prod_limit (fun n => projection (a n) (b n) p)
      (fun n => B n * (‖p.fst‖ + ‖p.snd‖)) (by simpa using hB.mul_const (‖p.fst‖ + ‖p.snd‖))
      hproj (hv p)
    simp only [char_pair, G, ProbabilityMeasure.coe_mk, charFun_stdGaussian]
    simpa using ht.ofReal
  simpa only [law_integral, G, ProbabilityMeasure.coe_mk] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g)

private lemma complex_inner (x p : ℂ) : ⟪x, p⟫ = (x * conj p).re := by
  rw [real_inner_comm]
  rfl

/-! ## Scales and oscillatory sums -/

private def rad (t : ℝ) (n : ℕ) := exp (t / n)

private def scale (t : ℝ) (n : ℕ) :=
  √((∑ i : Fin n, (rad t n ^ (i.val + 1)) ^ 2) / 2)

private def wave (t : ℝ) (z : ℂ) (n : ℕ) (i : Fin n) :=
  ((rad t n : ℂ) * z) ^ (i.val + 1) / (scale t n : ℂ)

private def stepSize (n : ℕ) : ℝ := 16 / √n

private lemma rad_pos (t : ℝ) (n : ℕ) : 0 < rad t n := exp_pos _

private lemma power_bounds {t : ℝ} (ht : |t| ≤ 1 / 4) {j : ℕ} (hj : j ≤ n) :
    1 / 2 ≤ rad t n ^ j ∧ rad t n ^ j ≤ 2 := by
  have h : |(j : ℝ) * (t / n)| ≤ 1 / 4 := by
    by_cases hn : n = 0
    · simp [hn]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [show (j : ℝ) ≤ n by exact_mod_cast hj]
  unfold rad
  rw [← exp_nat_mul]
  constructor
  · linarith [add_one_le_exp ((j : ℝ) * (t / n)), (abs_le.mp h).1]
  · exact (exp_le_exp.mpr (abs_le.mp h).2).trans
      ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

private lemma scale_bounds {t : ℝ} (ht : |t| ≤ 1 / 4) (n : ℕ) :
    √n / 4 ≤ scale t n ∧ scale t n ≤ 2 * √n := by
  have h₁ : ∑ _ : Fin n, (1 / 4 : ℝ) ≤ ∑ i : Fin n, (rad t n ^ (i.val + 1)) ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [(power_bounds ht (show i.val + 1 ≤ n from i.isLt)).1]
  have h₂ : ∑ i : Fin n, (rad t n ^ (i.val + 1)) ^ 2 ≤ ∑ _ : Fin n, (4 : ℝ) := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨hl, hu⟩ := power_bounds ht (show i.val + 1 ≤ n from i.isLt)
    nlinarith
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁ h₂
  unfold scale
  constructor
  · rw [le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  · rw [sqrt_le_left (by positivity)]
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

private lemma scale_pos {t : ℝ} (ht : |t| ≤ 1 / 4) (hn : 0 < n) : 0 < scale t n :=
  lt_of_lt_of_le (by positivity) (scale_bounds ht n).1

private lemma wave_norm {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) (i : Fin n) :
    ‖wave t z n i‖ = rad t n ^ (i.val + 1) / scale t n := by
  simp only [wave, norm_div, norm_pow, Complex.norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (rad_pos _ _), hz, mul_one, abs_of_nonneg
      (show 0 ≤ scale t n by unfold scale; positivity)]

private lemma wave_energy {t : ℝ} (ht : |t| ≤ 1 / 4) {z : ℂ} (hz : ‖z‖ = 1)
    (hn : 0 < n) : ∑ i, ‖wave t z n i‖ ^ 2 = 2 := by
  simp only [wave_norm hz, div_pow, ← sum_div]
  have hp := scale_pos ht hn
  rw [div_eq_iff (by positivity)]
  unfold scale
  rw [sq_sqrt (by positivity)]
  ring

private lemma wave_bound {t : ℝ} (ht : |t| ≤ 1 / 4) {z : ℂ} (hz : ‖z‖ = 1)
    (i : Fin n) : 2 * ‖wave t z n i‖ ≤ stepSize n := by
  have hn := i.pos
  have hp := scale_pos ht hn
  rw [stepSize, wave_norm hz, ← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
  nlinarith [(scale_bounds ht n).1, mul_le_mul_of_nonneg_right
    (power_bounds ht (show i.val + 1 ≤ n from i.isLt)).2 (sqrt_nonneg (n : ℝ))]

private lemma step_limit : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma wave_ortho {t u : ℝ} (ht : |t| ≤ 1 / 4) (hu : |u| ≤ 1 / 4)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hzw : z * w ≠ 1) :
    Tendsto (fun n => ∑ i, wave t z n i * wave u w n i) atTop (𝓝 0) := by
  let q (n : ℕ) : ℂ := (rad t n * z) * (rad u n * w)
  have lim (v : ℝ) : Tendsto (fun n : ℕ => (rad v n : ℂ)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => v / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [rad] using h.rexp.ofReal
  have hq : Tendsto q atTop (𝓝 (z * w)) := by
    simpa [q] using ((lim t).mul_const z).mul ((lim u).mul_const w)
  have hq' := (hq.sub_const 1).norm
  have hd : 0 < ‖z * w - 1‖ / 2 := by have := sub_ne_zero.mpr hzw; positivity
  have hden : Tendsto (fun n => scale t n * scale u n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_div_const
      (by norm_num : (0 : ℝ) < 16))
    filter_upwards with n
    have he := mul_le_mul (scale_bounds ht n).1 (scale_bounds hu n).1 (by positivity)
      (by unfold scale; positivity)
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  apply squeeze_zero_norm' _ (show Tendsto (fun n => (20 / (‖z * w - 1‖ / 2)) /
      (scale t n * scale u n)) atTop (𝓝 0) from tendsto_const_nhds.div_atTop hden)
  filter_upwards [hq'.eventually (le_mem_nhds (by linarith : ‖z * w - 1‖ / 2 < ‖z * w - 1‖)),
    eventually_gt_atTop 0] with n hq1 hn
  have hne : q n ≠ 1 := fun h => by simp [h] at hq1; linarith
  have hsum : ∑ i, wave t z n i * wave u w n i =
      q n * ((q n ^ n - 1) / (q n - 1)) / (↑(scale t n) * ↑(scale u n) : ℂ) := by
    simp only [wave, div_mul_div_comm, ← mul_pow, ← sum_div, ← geom_sum_eq hne,
      ← Fin.sum_univ_eq_sum_range (fun i => q n ^ i), mul_sum]
    simp only [q, pow_succ', mul_assoc]
  rw [hsum, norm_div, norm_mul, norm_div, Complex.norm_mul (scale t n) (scale u n),
    Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (scale_pos ht hn),
    abs_of_pos (scale_pos hu hn), ← mul_div_assoc]
  have hpow (j : ℕ) (hj : j ≤ n) : ‖q n ^ j‖ ≤ 4 := by
    rw [norm_pow]
    simp only [q, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (rad_pos _ _), hz, hw, mul_one]
    rw [mul_pow]
    exact (mul_le_mul (power_bounds ht hj).2 (power_bounds hu hj).2
      (pow_nonneg (rad_pos _ _).le _) (by norm_num)).trans (by norm_num : (2:ℝ) * 2 ≤ 4)
  have hp := hpow 1 hn
  rw [pow_one] at hp
  have hh : ‖q n ^ n - 1‖ ≤ 5 := by
    linarith [norm_sub_le (q n ^ n) 1, norm_one (α := ℂ), hpow n le_rfl]
  have hp' := scale_pos ht hn
  have hp'' := scale_pos hu hn
  rw [div_le_div_iff_of_pos_right (by positivity), div_le_div_iff₀ (hd.trans_le hq1) hd]
  have hhh : ‖q n‖ * ‖q n ^ n - 1‖ ≤ 20 := by
    nlinarith [mul_le_mul hp hh (norm_nonneg _) (by norm_num)]
  nlinarith

private lemma proj_var {t : ℝ} (ht : |t| ≤ 1 / 4) {z : ℂ} (hz : ‖z‖ = 1) (hzz : z * z ≠ 1)
    (p : ℂ) : Tendsto (fun n => ∑ i, ⟪wave t z n i, p⟫ ^ 2) atTop (𝓝 (‖p‖ ^ 2)) := by
  have idn (a : ℂ) : 2 * ⟪a, p⟫ ^ 2 =
      ‖a‖ ^ 2 * ‖p‖ ^ 2 + (a * a * (conj p * conj p)).re := by
    rw [complex_inner, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have lim := Complex.continuous_re.continuousAt.tendsto.comp
    ((wave_ortho ht ht hz hz hzz).mul_const (conj p * conj p))
  have lim' := ((tendsto_const_nhds (x := 2 * ‖p‖ ^ 2)).add lim).div_const 2
  rw [zero_mul, Complex.zero_re, add_zero, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    at lim'
  apply lim'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_eq_iff (by norm_num), mul_comm _ (2:ℝ), mul_sum]
  simp only [Function.comp_apply, idn, sum_add_distrib, ← sum_mul, ← Complex.re_sum,
    wave_energy ht hz hn]

private lemma proj_cross {t u : ℝ} (ht : |t| ≤ 1 / 4) (hu : |u| ≤ 1 / 4)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hzw : z * w ≠ 1) (hzv : z * conj w ≠ 1)
    (p q : ℂ) : Tendsto (fun n => ∑ i, 2 * ⟪wave t z n i, p⟫ * ⟪wave u w n i, q⟫)
      atTop (𝓝 0) := by
  have idn (a b : ℂ) : 2 * ⟪a, p⟫ * ⟪b, q⟫ =
      (a * b * (conj p * conj q)).re + (a * conj b * (conj p * q)).re := by
    rw [complex_inner, complex_inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h₁ := Complex.continuous_re.continuousAt.tendsto.comp
    ((wave_ortho ht hu hz hw hzw).mul_const (conj p * conj q))
  have h₂ := Complex.continuous_re.continuousAt.tendsto.comp
    ((wave_ortho ht hu hz (by simpa using hw : ‖conj w‖ = 1) hzv).mul_const (conj p * q))
  have h := h₁.add h₂
  simp only [zero_mul, Complex.zero_re, add_zero] at h
  apply h.congr
  intro n
  have hc (i : Fin n) : conj (wave u w n i) = wave u (conj w) n i := by simp [wave]
  simp only [Function.comp_apply, idn, hc, sum_add_distrib, ← Complex.re_sum, ← sum_mul]

private lemma wave_joint {t u : ℝ} (ht : |t| ≤ 1 / 4) (hu : |u| ≤ 1 / 4)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hzz : z * z ≠ 1) (hww : w * w ≠ 1)
    (hzw : z * w ≠ 1) (hzv : z * conj w ≠ 1) (g : BoundedContinuousFunction PlanePair ℝ) :
    Tendsto (fun n => 𝔼 s, g (pairSample (wave t z n) (wave u w n) s)) atTop
      (𝓝 (∫ z, g z ∂stdGaussian PlanePair)) := by
  refine pairs_tendsto _ _ _ step_limit (.of_forall fun n i => ?_)
    (.of_forall fun n i => ?_) ?_ g
  · linarith [wave_bound ht hz i, norm_nonneg (wave t z n i)]
  · linarith [wave_bound hu hw i, norm_nonneg (wave u w n i)]
  intro p
  have h := ((proj_var ht hz hzz p.fst).add (proj_cross ht hu hz hw hzw hzv p.fst p.snd)).add
    (proj_var hu hw hww p.snd)
  simpa only [projection, add_sq, sum_add_distrib, add_zero, WithLp.prod_norm_sq_eq_of_L2] using h

/-! ## Concentration of angular averages -/

private abbrev angles : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * π))

private def phase := circleMap 0 1

private lemma phase_unit (x : ℝ) : ‖phase x‖ = 1 := by simp [phase]

private lemma phase_ae (a : ℂ) : ∀ᵐ x ∂angles, phase x ≠ a := by
  rw [angles, ae_restrict_iff' measurableSet_Ioc, ae_iff]
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  simp only [Set.mem_ofPred_eq, not_imp, not_not] at hx hy
  have hi : Set.InjOn phase (Set.Ioc 0 (2 * π)) := by
    simpa only [Set.uIoc_of_le two_pi_pos.le, phase] using
      (injOn_circleMap_of_abs_sub_le (c := 0) (a := 0) (b := 2 * π) one_ne_zero (by simp))
  exact hi hx.1 hy.1 (hx.2.trans hy.2.symm)

private lemma phase_square : ∀ᵐ x ∂angles, phase x * phase x ≠ 1 := by
  filter_upwards [phase_ae 1, phase_ae (-1)] with x hx hx'
  simp [mul_self_eq_one_iff, hx, hx']

private lemma expect_integral (f : BoolCube n → ℝ → ℝ) (hf : ∀ s, Continuous (f s)) :
    (∫ x, 𝔼 s, f s x ∂angles) = 𝔼 s, ∫ x, f s x ∂angles := by
  simp only [expect_eq_sum_div_card, integral_div,
    integral_finsetSum univ (show ∀ s ∈ univ, Integrable (f s) angles from
      fun s _ => (hf s).integrableOn_Ioc)]

private lemma bounded_dct (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n))
    (C : ℝ) (hb : ∀ n x, |f n x| ≤ C)
    (h : ∀ᵐ x ∂angles, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂angles) atTop (𝓝 0) := by
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ := angles) (F := f) (f := fun _ => 0) (fun _ => C)
    (fun n => (hf n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb n x) h

private lemma mean_square_limit (f : ∀ n, BoolCube n → ℝ → ℝ)
    (hf : ∀ n s, Continuous (f n s)) (C : ℝ) (hb : ∀ n s x, |f n s x| ≤ C)
    (hc : ∀ᵐ x ∂angles, ∀ᵐ y ∂angles,
      Tendsto (fun n => 𝔼 s, f n s x * f n s y) atTop (𝓝 0)) :
    Tendsto (fun n => 𝔼 s, (∫ x, f n s x ∂angles) ^ 2) atTop (𝓝 0) := by
  let g (n : ℕ) (x y : ℝ) := 𝔼 s, f n s x * f n s y
  have hc' (n : ℕ) (x : ℝ) : Continuous (g n x) := by
    simp only [g, expect_eq_sum_div_card]
    fun_prop
  have hb' (n : ℕ) (x y : ℝ) : |g n x y| ≤ C ^ 2 := by
    have h₀ : 0 ≤ C := (abs_nonneg _).trans (hb n (fun _ => true) x)
    have hh (s : BoolCube n) : |f n s x * f n s y| ≤ C ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hb _ _ _) (hb _ _ _) (abs_nonneg _) h₀
    exact abs_le.mpr ⟨le_expect univ_nonempty fun s _ => (abs_le.mp (hh s)).1,
      expect_le univ_nonempty fun s _ => (abs_le.mp (hh s)).2⟩
  have hh (n : ℕ) (x : ℝ) : (∫ y, g n x y ∂angles) =
      𝔼 s, f n s x * ∫ y, f n s y ∂angles := by
    unfold g
    rw [expect_integral (fun s y => f n s x * f n s y) (fun s => continuous_const.mul (hf n s))]
    simp only [integral_const_mul]
  have cont (n : ℕ) : Continuous (fun x => ∫ y, g n x y ∂angles) := by
    simp only [hh, expect_eq_sum_div_card]
    fun_prop
  have lim : Tendsto (fun n => ∫ x, ∫ y, g n x y ∂angles ∂angles) atTop (𝓝 0) := by
    refine bounded_dct _ cont (C ^ 2 * angles.real Set.univ) ?_ ?_
    · intro n x
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb' _ _ _)
    · filter_upwards [hc] with x hx
      exact bounded_dct (fun n => g n x) (fun n => hc' n x) _ (fun n => hb' n x) hx
  apply lim.congr
  intro n
  simp only [hh]
  rw [expect_integral (fun s x => f n s x * ∫ y, f n s y ∂angles)
    (fun s => (hf n s).mul continuous_const)]
  simp only [integral_mul_const, sq]

private def sample (t : ℝ) (s : BoolCube n) (x : ℝ) := signed (wave t (phase x) n) s

private lemma sample_cont (t : ℝ) (s : BoolCube n) : Continuous (sample t s) := by
  unfold sample signed wave phase
  apply continuous_finsetSum
  intro i _
  have : Continuous (circleMap 0 1) := continuous_circleMap _ _
  fun_prop

private def testValue (t k : ℝ) (s : BoolCube n) (x : ℝ) := boundedLog k (sample t s x)

private lemma test_cont (t k : ℝ) (s : BoolCube n) : Continuous (testValue t k s) :=
  (boundedLog_cont _).comp (sample_cont _ _)

-- Only the common limit matters. In the product of two differences all four limiting
-- expectations cancel; in particular, we never have to compute the Gaussian log moment.
private lemma test_cov {t u k : ℝ} (ht : |t| ≤ 1 / 4) (hu : |u| ≤ 1 / 4) (hk : 0 ≤ k) :
    ∀ᵐ x ∂angles, ∀ᵐ y ∂angles,
      Tendsto (fun n => 𝔼 s : BoolCube n,
        (testValue t k s x - testValue u k s x) * (testValue t k s y - testValue u k s y))
        atTop (𝓝 0) := by
  let f (p : PlanePair) := boundedLog k p.fst * boundedLog k p.snd
  have hf (p : PlanePair) : |f p| ≤ k ^ 2 := by
    unfold f
    rw [abs_mul, sq]
    exact mul_le_mul (boundedLog_abs hk _) (boundedLog_abs hk _) (abs_nonneg _) hk
  let g : BoundedContinuousFunction PlanePair ℝ := BoundedContinuousFunction.mkOfBound
    ⟨f, ((boundedLog_cont k).comp (WithLp.continuous_fst _ _ _)).mul
      ((boundedLog_cont k).comp (WithLp.continuous_snd _ _ _))⟩ (k ^ 2 + k ^ 2) (fun p q => by
      change dist (f p) (f q) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (hf p) (hf q)))
  filter_upwards [phase_square] with x hx
  filter_upwards [phase_square, phase_ae (phase x)⁻¹, phase_ae (conj ((phase x)⁻¹))]
    with y hy h₁ h₂
  have hx0 : phase x ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_unit]; norm_num)
  have hxy : phase x * phase y ≠ 1 := mt (mul_eq_one_iff_inv_eq₀ hx0).mp (Ne.symm h₁)
  have hxy' : phase x * conj (phase y) ≠ 1 := by
    intro he
    apply h₂
    rw [(mul_eq_one_iff_inv_eq₀ hx0).mp he, starRingEnd_self_apply]
  have h (v w : ℝ) (hv : |v| ≤ 1 / 4) (hw : |w| ≤ 1 / 4) :
      Tendsto (fun n => 𝔼 s : BoolCube n, testValue v k s x * testValue w k s y) atTop
        (𝓝 (∫ p, g p ∂stdGaussian PlanePair)) :=
    wave_joint hv hw (phase_unit x) (phase_unit y) hx hy hxy hxy' g
  simp only [sub_mul, mul_sub, expect_sub_distrib]
  simpa only [sub_self] using ((h t t ht ht).sub (h u t hu ht)).sub
    ((h t u ht hu).sub (h u u hu hu))

private def angular (f : ℝ → ℝ) : ℝ := (2 * π)⁻¹ * ∫ x, f x ∂angles

private lemma angular_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angular (fun x => f x - g x) = angular f - angular g := by
  unfold angular
  rw [integral_sub hf.integrableOn_Ioc hg.integrableOn_Ioc, mul_sub]

private lemma test_limit {t u k : ℝ} (ht : |t| ≤ 1 / 4) (hu : |u| ≤ 1 / 4) (hk : 0 ≤ k) :
    Tendsto (fun n => 𝔼 s : BoolCube n, |angular (testValue t k s) - angular (testValue u k s)|)
      atTop (𝓝 0) := by
  let f (n : ℕ) (s : BoolCube n) (x : ℝ) := testValue t k s x - testValue u k s x
  have h := mean_square_limit f (fun n s => (test_cont _ _ _).sub (test_cont _ _ _)) (k + k)
    (fun n s x => (abs_sub _ _).trans (add_le_add (boundedLog_abs hk _) (boundedLog_abs hk _)))
    (test_cov ht hu hk)
  have hl : Tendsto (fun n => 𝔼 s, |∫ x, f n s x ∂angles|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => expect_nonneg fun s _ => abs_nonneg _) (fun n => ?_)
      (by simpa only [sqrt_zero] using h.sqrt)
    have hc := expect_mul_sq_le_sq_mul_sq univ (fun s => |∫ x, f n s x ∂angles|) (fun _ => 1)
    simp only [mul_one, one_pow, expect_const univ_nonempty, sq_abs] at hc
    exact le_sqrt_of_sq_le hc
  simp_rw [← angular_sub (test_cont t k _) (test_cont u k _), angular, abs_mul,
    ← mul_expect]
  simpa only [mul_zero] using hl.const_mul |(2 * π)⁻¹|

/-! ## Removing the cutoffs -/

private def gap (n : ℕ) : ℝ := ((n : ℝ) ^ 2)⁻¹

private def floorValue (t : ℝ) (n : ℕ) := gap n ^ n / scale t n

private lemma wave_sep_aux {x y d : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |log x - log y| * d ≤ |x - y| :=
  (le_div_iff₀ hd).mp (Real.abs_log_sub_log_le hd hx hy)

private lemma wave_sep {t : ℝ} (ht : |t| ≤ 1 / 4) (ht0 : t ≠ 0) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ = 1 → ∀ i j : Fin n, i < j →
      gap n ≤ |‖wave t z n i‖ - ‖wave t z n j‖| := by
  have ht' := abs_pos.mpr ht0
  filter_upwards [eventually_gt_atTop 0, (tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 / |t|))]
    with n hn hn' z hz i j hij
  have hns : 0 < √(n : ℝ) := by positivity
  have hsc := scale_pos ht hn
  have hl (i : Fin n) : 1 / (4 * √n) ≤ ‖wave t z n i‖ := by
    rw [wave_norm hz, div_le_div_iff₀ (by positivity) hsc]
    have h := (power_bounds ht (show i.val + 1 ≤ n from i.isLt)).1
    nlinarith [(scale_bounds ht n).2]
  apply le_trans _ (wave_sep_aux (by positivity) (hl i) (hl j))
  have he (i : Fin n) : log ‖wave t z n i‖ =
      (i.val + 1 : ℝ) * (t / n) - log (scale t n) := by
    rw [wave_norm hz, log_div (pow_ne_zero _ (rad_pos _ _).ne') hsc.ne', log_pow,
      rad, log_exp, Nat.cast_add, Nat.cast_one]
  rw [he, he, sub_sub_sub_cancel_right, ← sub_mul, add_sub_add_right_eq_sub,
    abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij.le))]
  have hji : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  change 4 / |t| ≤ √(n : ℝ) at hn'
  have h₁ := (div_le_iff₀ ht').mp hn'
  have h₂ : 4 * √(n : ℝ) ≤ |t| * n := by
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hns.le,
      congrArg (fun r => |t| * r) (sq_sqrt (Nat.cast_nonneg (α := ℝ) n))]
  unfold gap
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hji (by positivity : 0 ≤ |t| * n)]

private lemma tail_limit (k : ℝ) :
    Tendsto (fun n : ℕ => tailCost k (stepSize n) (log n)) atTop
      (𝓝 (exp (-k) * 3 + 4 * √(exp (-k)) * 3)) := by
  have h₁ := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ : Tendsto (fun n : ℕ => log n * √(3 * stepSize n)) atTop (𝓝 0) := by
    have h := h₁.const_mul (√(3 * 16))
    rw [mul_zero] at h
    apply h.congr
    intro n
    change √(3 * 16) * (log n / (n : ℝ) ^ (1 / 4 : ℝ)) = _
    have he : (n : ℝ) ^ (1 / 4 : ℝ) = √(√(n : ℝ)) := by
      rw [sqrt_eq_rpow, sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [he, stepSize, ← mul_div_assoc (3:ℝ) 16, sqrt_div (by norm_num : (0:ℝ) ≤ 3 * 16)]
    ring
  simp only [tailCost, mul_assoc (2:ℝ), ← mul_assoc (log _ : ℝ) _ (3:ℝ), mul_assoc (4:ℝ) (log _)]
  simpa only [mul_zero, zero_mul, add_zero] using
    (tendsto_const_nhds (x := exp (-k) * 3) |>.add
      (((tendsto_const_nhds (x := 4 * √(exp (-k)))).add (h₂.const_mul 2)).mul_const 3)).add
        ((h₂.mul_const 3).const_mul 4)

private def truncMean (t : ℝ) (s : BoolCube n) :=
  angular fun x => cut (floorValue t n) (sample t s x)

private lemma trunc_estimate {t k : ℝ} (ht : |t| ≤ 1 / 4) (ht0 : t ≠ 0) (hk : 0 ≤ k) :
    ∀ᶠ n in atTop, (𝔼 s : BoolCube n, |truncMean t s - angular (testValue t k s)|) ≤
      tailCost k (stepSize n) (log n) := by
  filter_upwards [wave_sep ht ht0, eventually_ge_atTop 16,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop k)]
    with n hs hn hk'
  change k ≤ log n at hk'
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < n := by omega
  have hg : 0 < gap n := by unfold gap; positivity
  have hn1 : 1 ≤ √(n : ℝ) := by rw [le_sqrt (by norm_num) (by positivity)]; linarith
  have hn2 := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hsc := scale_pos ht hpos
  have hsc' : 1 ≤ scale t n := by
    have h4 : 4 ≤ √(n : ℝ) := by rw [le_sqrt (by norm_num) (by positivity)]; linarith
    linarith [(scale_bounds ht n).1]
  have hsc'' : scale t n ≤ n := by nlinarith [(scale_bounds ht n).2]
  have hgb : gap n ≤ stepSize n := by
    rw [gap, stepSize, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hc : 0 < floorValue t n := by unfold floorValue; positivity
  have hlog : log (floorValue t n) = -(2 * n * log n) - log (scale t n) := by
    rw [floorValue, log_div (by positivity) hsc.ne', log_pow, gap, log_inv, log_pow]
    push_cast; ring
  have hck : floorValue t n ≤ exp (-k) := by
    rw [← log_le_log_iff hc (exp_pos _), hlog, log_exp]
    nlinarith [log_nonneg hsc']
  have hcl : -log (floorValue t n) ≤ 4 * n * log n := by
    rw [hlog]
    nlinarith [log_le_log hsc hsc'']
  have hgl : -log (gap n) ≤ 2 * log n := by rw [gap, log_inv, log_pow]; simp
  let f (s : BoolCube n) (x : ℝ) := cut (floorValue t n) (sample t s x) - testValue t k s x
  have cont (s : BoolCube n) : Continuous (fun x => cut (floorValue t n) (sample t s x)) := by
    have := sample_cont t s
    unfold cut
    fun_prop (disch := intro; positivity)
  have cf (s : BoolCube n) : Continuous (f s) := (cont s).sub (test_cont _ _ _)
  have h₁ (s : BoolCube n) : |truncMean t s - angular (testValue t k s)| ≤
      (2 * π)⁻¹ * ∫ x, |f s x| ∂angles := by
    rw [truncMean, ← angular_sub (cont s) (test_cont _ _ _), angular, abs_mul,
      abs_of_pos (inv_pos.mpr two_pi_pos)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := angles) (f s))
  refine (expect_le_expect (fun s _ => h₁ s)).trans ?_
  rw [← mul_expect, ← expect_integral (fun s x => |f s x|) (fun s => (cf s).abs)]
  have h₂ (x : ℝ) : (𝔼 s, |f s x|) ≤ tailCost k (stepSize n) (log n) :=
    tail_bound (wave_energy ht (phase_unit x) hpos) hg hgb (wave_bound ht (phase_unit x))
      (hs _ (phase_unit x)) hc hck hk (hk.trans hk') hgl hcl
  have hcont : Continuous (fun x => 𝔼 s, |f s x|) := by
    simp only [expect_eq_sum_div_card]
    fun_prop
  have h₃ := integral_mono (μ := angles) hcont.integrableOn_Ioc (integrable_const _) h₂
  refine (mul_le_mul_of_nonneg_left h₃ (inv_pos.mpr two_pi_pos).le).trans ?_
  rw [integral_const, angles, measureReal_restrict_apply_univ, volume_real_Ioc,
    sub_zero, max_eq_left two_pi_pos.le, smul_eq_mul, inv_mul_cancel_left₀ two_pi_pos.ne']

private lemma trunc_limit {t u : ℝ} (ht : |t| ≤ 1 / 4) (hu : |u| ≤ 1 / 4)
    (ht0 : t ≠ 0) (hu0 : u ≠ 0) :
    Tendsto (fun n => 𝔼 s : BoolCube n, |truncMean t s - truncMean u s|) atTop (𝓝 0) := by
  have hcost : Tendsto (fun k => 2 * (exp (-k) * 3 + 4 * √(exp (-k)) * 3) + 0)
      atTop (𝓝 0) := by
    have h := tendsto_exp_neg_atTop_nhds_zero
    simpa using (((h.mul_const 3).add ((h.sqrt.const_mul 4).mul_const 3)).const_mul 2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop (0:ℝ)).and (hcost.eventually
    (gt_mem_nhds hε))).exists
  filter_upwards [trunc_estimate ht ht0 hk, trunc_estimate hu hu0 hk,
    (((tail_limit k).const_mul 2).add (test_limit ht hu hk)).eventually (gt_mem_nhds hk')]
    with n he he' he''
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (expect_nonneg fun _ _ => abs_nonneg _)]
  refine lt_of_le_of_lt ?_ he''
  have h (s : BoolCube n) : |truncMean t s - truncMean u s| ≤
      |truncMean t s - angular (testValue t k s)| + |truncMean u s - angular (testValue u k s)| +
      |angular (testValue t k s) - angular (testValue u k s)| := by
    have h₁ := abs_sub_le (truncMean t s) (angular (testValue t k s)) (truncMean u s)
    have h₂ := abs_sub_le (angular (testValue t k s)) (angular (testValue u k s)) (truncMean u s)
    rw [abs_sub_comm (angular (testValue u k s)) (truncMean u s)] at h₂
    linarith
  refine (expect_le_expect fun s _ => h s).trans ?_
  rw [expect_add_distrib, expect_add_distrib, two_mul]
  exact add_le_add (add_le_add he he') le_rfl

/-! ## Jensen sums with a cutoff -/

private def jensen (r : ℝ) (m : Multiset ℂ) := (m.map fun a => log (max r ‖a‖)).sum

private def distProd (r : ℝ) (m : Multiset ℂ) (x : ℝ) :=
  ‖(m.map fun a => circleMap 0 r x - a).prod‖

private lemma distProd_cons (r : ℝ) (m : Multiset ℂ) (a : ℂ) (x : ℝ) :
    distProd r (a ::ₘ m) x = ‖circleMap 0 r x - a‖ * distProd r m x := by
  simp [distProd]

private lemma distProd_cont (r : ℝ) (m : Multiset ℂ) : Continuous (distProd r m) := by
  induction m using Multiset.induction_on with
  | empty =>
    unfold distProd
    simp only [Multiset.map_zero, Multiset.prod_zero]
    exact continuous_const
  | cons a s ih =>
    simp only [show distProd r (a ::ₘ s) = fun x => ‖circleMap 0 r x - a‖ * distProd r s x
      from funext (distProd_cons r s a)]
    exact ((continuous_circleMap _ _).sub continuous_const).norm.mul ih

private lemma point_ae {r : ℝ} (hr : 0 < r) (a : ℂ) :
    ∀ᵐ x ∂angles, ‖circleMap 0 r x - a‖ ≠ 0 := by
  filter_upwards [phase_ae (a / r)] with x hx
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [norm_ne_zero_iff, sub_ne_zero]
  intro h
  apply hx
  rw [eq_div_iff hr', ← h]
  simp [phase, circleMap, mul_comm]

private lemma distProd_ae {r : ℝ} (hr : 0 < r) (m : Multiset ℂ) :
    ∀ᵐ x ∂angles, distProd r m x ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp [distProd]
  | cons a s ih =>
    filter_upwards [point_ae hr a, ih] with x hx hy
    rw [distProd_cons]
    exact mul_ne_zero hx hy

private lemma factor_log {r : ℝ} (hr : 0 < r) (a : ℂ) :
    Integrable (fun x => log ‖circleMap 0 r x - a‖) angles ∧
    angular (fun x => log ‖circleMap 0 r x - a‖) = log (max r ‖a‖) := by
  constructor
  · have h : CircleIntegrable (fun z => log ‖z - a‖) 0 r :=
      (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
    rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le] at h
    exact h
  · have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
      (a := a) (c := 0) hr.ne'
    rw [circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le, smul_eq_mul,
      zero_sub, norm_neg, inv_mul_eq_div r ‖a‖] at h
    unfold angular angles
    rw [h]
    rcases le_total ‖a‖ r with hle | hle
    · rw [max_eq_left hle, (posLog_eq_zero_iff _).mpr (by
        rw [abs_of_nonneg (by positivity), div_le_one hr]; exact hle), add_zero]
    · rw [max_eq_right hle, posLog_eq_log (by
        rw [abs_of_nonneg (by positivity), one_le_div hr]; exact hle),
        log_div (hr.trans_le hle).ne' hr.ne']
      ring

private lemma distProd_log {r : ℝ} (hr : 0 < r) (m : Multiset ℂ) :
    Integrable (fun x => log (distProd r m x)) angles ∧
      angular (fun x => log (distProd r m x)) = jensen r m := by
  induction m using Multiset.induction_on with
  | empty => simp [angular, distProd, jensen]
  | cons a s ih =>
    have he : (fun x => log (distProd r (a ::ₘ s) x)) =ᵐ[angles]
        (fun x => log ‖circleMap 0 r x - a‖ + log (distProd r s x)) := by
      filter_upwards [point_ae hr a, distProd_ae hr s] with x hx hy
      rw [distProd_cons, log_mul hx hy]
    obtain ⟨hint, hav⟩ := factor_log hr a
    refine ⟨(hint.add ih.1).congr he.symm, ?_⟩
    have hh : jensen r (a ::ₘ s) = log (max r ‖a‖) + jensen r s := by simp [jensen]
    rw [hh, ← hav, ← ih.2]
    unfold angular
    rw [integral_congr_ae he, integral_add hint ih.1, mul_add]

-- Moving a point near the circle a little way outwards majorises its distance, even
-- after the distance is clipped from below. The resulting change of mean is at most d/r.
private lemma outward {r d : ℝ} (hd : 0 < d) (hdr : d < r) (a : ℂ) :
    ∃ b : ℂ, log (max r ‖b‖) ≤ log (max r ‖a‖) + d / r ∧
      ∀ z : ℂ, ‖z‖ = r → max d ‖z - a‖ ≤ ‖z - b‖ := by
  have hr := hd.trans hdr
  by_cases hfar : d ≤ |r - ‖a‖|
  · refine ⟨a, le_add_of_nonneg_right (by positivity), fun z hz => max_le ?_ le_rfl⟩
    rw [← hz] at hfar
    exact hfar.trans (abs_norm_sub_norm_le _ _)
  have h₁ := (abs_lt.mp (lt_of_not_ge hfar)).1
  have h₂ := (abs_lt.mp (lt_of_not_ge hfar)).2
  have ha : 0 < ‖a‖ := by linarith
  let t := (r + d) / ‖a‖
  have ht : 1 ≤ t := (one_le_div ha).mpr (by linarith)
  have he : t * ‖a‖ = r + d := div_mul_cancel₀ _ ha.ne'
  have hb : ‖t • a‖ = r + d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t), he]
  refine ⟨t • a, ?_, fun z hz => max_le ?_ ?_⟩
  · rw [hb, max_eq_right (by linarith : r ≤ r + d)]
    have h := log_le_sub_one_of_pos (div_pos (add_pos hr hd) hr)
    rw [log_div (by positivity) hr.ne', add_div, div_self hr.ne'] at h
    linarith [log_le_log hr (le_max_left r ‖a‖)]
  · linarith [norm_sub_norm_le (t • a) z, norm_sub_rev (t • a) z]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, hb]
    have hi := real_inner_le_norm z a
    rw [hz] at hi
    have hineq := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ht)
    have hsq : 0 ≤ (r + d - ‖a‖) * (‖a‖ + d - r) :=
      mul_nonneg (by linarith) (by linarith)
    linarith only [hineq, hsq, congrArg (fun x => r * x) he]

private def clippedProd (r d : ℝ) (m : Multiset ℂ) (x : ℝ) :=
  log (max (d ^ m.card) (distProd r m x))

private lemma clipped_cont {r d : ℝ} (hd : 0 < d) (m : Multiset ℂ) :
    Continuous (clippedProd r d m) := by
  have := distProd_cont r m
  unfold clippedProd
  fun_prop (disch := intro; positivity)

private lemma angular_le {f g : ℝ → ℝ} (hf : Integrable f angles) (hg : Integrable g angles)
    (h : f ≤ᵐ[angles] g) : angular f ≤ angular g :=
  mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h) (inv_pos.mpr two_pi_pos).le

private lemma clipped_bounds {r d : ℝ} (hd : 0 < d) (hdr : d < r) (m : Multiset ℂ) :
    jensen r m ≤ angular (clippedProd r d m) ∧
      angular (clippedProd r d m) ≤ jensen r m + m.card * (d / r) := by
  have hr := hd.trans hdr
  have hcont (s : Multiset ℂ) : Integrable (clippedProd r d s) angles :=
    (clipped_cont hd s).integrableOn_Ioc
  constructor
  · rw [← (distProd_log hr m).2]
    refine angular_le (distProd_log hr m).1 (hcont _) ?_
    filter_upwards [distProd_ae hr m] with x hx
    exact log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)) (le_max_right _ _)
  induction m using Multiset.induction_on with
  | empty => simp [clippedProd, distProd, jensen, angular]
  | cons a s ih =>
    obtain ⟨b, hb, hdist⟩ := outward hd hdr a
    obtain ⟨hint, he⟩ := factor_log hr b
    have h := angular_le (hcont (a ::ₘ s)) (hint.add (hcont s)) (ae_of_all _ fun x => by
      have h₁ := hdist (circleMap 0 r x) (by rw [norm_circleMap_zero, abs_of_pos hr])
      have hb' := (le_max_left _ _).trans h₁
      change clippedProd _ _ _ x ≤ log ‖circleMap 0 r x - b‖ + clippedProd r d s x
      unfold clippedProd
      rw [← log_mul (hd.trans_le hb').ne' (by positivity), distProd_cons, Multiset.card_cons,
        pow_succ']
      apply log_le_log (by positivity)
      apply max_le
      · exact mul_le_mul hb' (le_max_left _ _) (by positivity) (norm_nonneg _)
      · exact mul_le_mul ((le_max_right _ _).trans h₁) (le_max_right _ _)
          (norm_nonneg _) (norm_nonneg _))
    have hadd : angular ((fun x => log ‖circleMap 0 r x - b‖) + clippedProd r d s) =
        log (max r ‖b‖) + angular (clippedProd r d s) := by
      rw [← he]
      unfold angular
      rw [integral_add' hint (hcont s), mul_add]
    rw [hadd] at h
    have hj : jensen r (a ::ₘ s) = log (max r ‖a‖) + jensen r s := by simp [jensen]
    rw [hj, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-! ## The sign polynomials

Problem statement adapted under CC BY 4.0 from the dataset `ulamai/UnsolvedMath`.
Moved from `OpenConjectures/Analysis/AMR22Problem4015`.

## References

* [UnsolvedMath Contributors, *UnsolvedMath: A Curated Collection of Open Mathematics Problems*
  (v1.8.0, record AMR-022-4015)][unsolvedMath180] (not read; unverified).
-/

public section

/-- `P(z) = ∑_{k=1}^n ε_k z^k` with `ε_k ∈ {-1, 1}`, encoded via `Bool` (true = 1, false = -1);
the exponents are `i.val + 1` for `i : Fin n`, i.e. `1, ..., n`. -/
@[expose]
noncomputable def signPoly (n : ℕ) (sgn : Fin n → Bool) : Polynomial ℂ :=
  ∑ i : Fin n, Polynomial.C (if sgn i then (1 : ℂ) else (-1 : ℂ)) * Polynomial.X ^ (i.val + 1)

/-- The number of zeros in the open unit disc `D = {z : ℂ | ‖z‖ < 1}`, counted with multiplicity:
the multiset of complex roots, filtered by `‖z‖ < 1`. -/
@[expose]
noncomputable def discRootCount (p : Polynomial ℂ) : ℕ :=
  (p.roots.filter (fun z : ℂ => ‖z‖ < 1)).card

/-- For large `n`, all but `o(2^n)` of the `2^n` sign polynomials `P(z) = ∑_{k=1}^{n} ε_k z^k`
(`ε_k = ±1`) have `n/2 + o(n)` zeros, counted with multiplicity, in the open unit disc
`D = {z : |z| < 1}`: for all `ε, δ > 0`, eventually fewer than `ε·2^n` sign patterns have
`|count - n/2| ≥ δ·n`. "For large `n`" is `∃ N, ∀ n ≥ N`, and `N` may depend on both `ε` and `δ`
(the `o(2^n)` and `o(n)` bounds). -/
@[expose]
def conjecture : Prop :=
  ∀ (epsOuter : ℝ), epsOuter > 0 → ∀ (delta : ℝ), delta > 0 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((Finset.univ.filter (fun sgn : Fin n → Bool =>
        |(discRootCount (signPoly n sgn) : ℝ) - (n : ℝ) / 2| ≥ delta * (n : ℝ))).card : ℝ)
        < epsOuter * ((2 : ℝ) ^ n)

end

-- Carried source audit `UM-02304015-Q001` (see the Moved/ record).

private lemma signPoly_info (s : BoolCube n) (hn : 0 < n) :
    (signPoly n s).roots.card = n ∧ ‖(signPoly n s).leadingCoeff‖ = 1 := by
  let k : Fin n := ⟨n-1, by omega⟩
  have hk : k.val + 1 = n := Nat.sub_add_cancel hn
  have hc : ‖(signPoly n s).coeff n‖ = 1 := by
    rw [signPoly, finsetSum_coeff, sum_eq_single_of_mem k (mem_univ _)]
    · rw [coeff_C_mul_X_pow, hk, ite_eq_left rfl]
      cases s k <;> simp
    · intro i _ hi
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have hd : (signPoly n s).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (norm_ne_zero_iff.mp (by rw [hc]; norm_num))
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [signPoly, finsetSum_coeff]
    exact sum_eq_zero fun i _ => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  rw [← (IsAlgClosed.splits (signPoly n s)).natDegree_eq_card_roots, leadingCoeff, hd]
  exact ⟨rfl, hc⟩

private lemma sample_norm (s : BoolCube n) (t : ℝ) (hn : 0 < n) (x : ℝ) :
    ‖sample t s x‖ = distProd (rad t n) (signPoly n s).roots x / scale t n := by
  have he : sample t s x = (signPoly n s).eval (circleMap 0 (rad t n) x) / (scale t n : ℂ) := by
    simp only [sample, signed, wave, signPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      ← mul_div_assoc, ← sum_div]
    simp [phase, circleMap]
  rw [he, norm_div, (IsAlgClosed.splits (signPoly n s)).eval_eq_prod_roots, Complex.norm_mul,
    (signPoly_info s hn).2, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ scale t n by unfold scale; positivity)]
  rfl

private def radialSum (t : ℝ) (s : BoolCube n) := jensen (rad t n) (signPoly n s).roots

private lemma radial_estimate {t : ℝ} (ht : |t| ≤ 1 / 4) (s : BoolCube n) (hn : 2 ≤ n) :
    radialSum t s ≤ truncMean t s + log (scale t n) ∧
      truncMean t s + log (scale t n) ≤ radialSum t s + 2 / n := by
  have hn' : 0 < n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hg : 0 < gap n := by unfold gap; positivity
  have hsc := scale_pos ht hn'
  have hr : 1 / 2 ≤ rad t n := by simpa using (power_bounds ht (show 1 ≤ n by omega)).1
  have hgr : gap n < rad t n := by
    apply lt_of_lt_of_le _ hr
    rw [gap, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let m := (signPoly n s).roots
  have hm : m.card = n := (signPoly_info s hn').1
  have he (x : ℝ) : cut (floorValue t n) (sample t s x) =
      clippedProd (rad t n) (gap n) m x - log (scale t n) := by
    rw [cut, sample_norm s t hn', floorValue, max_div_div_right hsc.le, clippedProd, hm,
      log_div (by positivity) hsc.ne']
  have hev : truncMean t s + log (scale t n) = angular (clippedProd (rad t n) (gap n) m) := by
    unfold truncMean
    simp only [he]
    have hconst (c : ℝ) : angular (fun _ => c) = c := by
      rw [angular, integral_const, angles, measureReal_restrict_apply_univ,
        volume_real_Ioc, sub_zero, max_eq_left two_pi_pos.le, smul_eq_mul,
        inv_mul_cancel_left₀ two_pi_pos.ne']
    rw [angular_sub (clipped_cont hg m) continuous_const, hconst, sub_add_cancel]
  rw [hev]
  obtain ⟨hl, hu⟩ := clipped_bounds hg hgr m
  refine ⟨hl, hu.trans (add_le_add le_rfl ?_)⟩
  rw [hm, gap]
  have hp := rad_pos t n
  field_simp
  nlinarith

/-! ## Radial slopes -/

-- Centre the exponents first: the linear term of the resulting exponential sum vanishes.
private lemma scale_log {t : ℝ} (ht : |t| ≤ 1 / 4) (hn : 0 < n) :
    let l := log ((n : ℝ) / 2) / 2 + (n + 1 : ℝ) * (t / n) / 2
    l ≤ log (scale t n) ∧ log (scale t n) ≤ l + t ^ 2 := by
  let c := (n + 1 : ℝ) * (t / n)
  let x (i : Fin n) := (2 * ((i.val : ℝ) + 1) - (n + 1 : ℝ)) * (t / n)
  have hsum : ∑ i, x i = 0 := by
    have hnat := sum_range_id_mul_two n
    have hreal := congrArg Nat.cast (α := ℕ) (β := ℝ) hnat
    push_cast [Nat.cast_sub hn] at hreal
    simp only [x, ← sum_mul, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ))]
    exact mul_eq_zero.mpr (Or.inl (by linarith))
  have hx (i : Fin n) : |x i| ≤ |t| := by
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
    unfold x
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← mul_div_assoc,
      div_le_iff₀ (by positivity), mul_comm |t|]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val], by linarith⟩
  have hex (i : Fin n) : exp (x i) ≤ x i + 1 + t ^ 2 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x := x i) (by
      rw [Real.norm_eq_abs]; linarith [hx i])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    rw [sq_abs, sq_abs] at hsq
    linarith [(abs_le.mp h).2]
  have hl : (n : ℝ) ≤ ∑ i, exp (x i) := by
    have h := sum_le_sum (s := univ) fun i _ => add_one_le_exp (x i)
    simpa [sum_add_distrib, hsum] using h
  have hu : ∑ i, exp (x i) ≤ (n : ℝ) + n * t ^ 2 := by
    have h := sum_le_sum (s := univ) fun i _ => hex i
    simpa [sum_add_distrib, hsum] using h
  have hn' : 0 < (n : ℝ) := by positivity
  have hpos := hn'.trans_le hl
  have hlog := log_le_sub_one_of_pos (div_pos hpos hn')
  rw [log_div hpos.ne' hn'.ne'] at hlog
  have hdiv : (∑ i, exp (x i)) / n ≤ 1 + t ^ 2 := by
    rw [div_le_iff₀ hn']
    linarith
  have he (i : Fin n) : (rad t n ^ (i.val + 1)) ^ 2 = exp c * exp (x i) := by
    rw [rad, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    push_cast
    congr 1
    unfold c x
    ring
  have hsc : log (scale t n) = (c + log (∑ i, exp (x i)) - log 2) / 2 := by
    simp only [scale, he, ← mul_sum]
    rw [log_sqrt (by positivity), log_div (by positivity) (by norm_num),
      log_mul (exp_pos _).ne' hpos.ne', log_exp]
  dsimp only
  rw [hsc, log_div hn'.ne' (by norm_num)]
  unfold c
  constructor <;> linarith [log_le_log hn' hl, sq_nonneg t]

-- Secants strictly to the left and right of log-radius zero give the two inequalities.
-- No estimate for the number of roots *on* the circle is needed.
private lemma jensen_sandwich {a : ℝ} (ha : 0 ≤ a) (m : Multiset ℂ) :
    let k := ((m.filter fun z => ‖z‖ < 1).card : ℝ)
    jensen (exp (-a)) m - jensen (exp (-(2*a))) m ≤ k * a ∧
    k * a ≤ jensen (exp (2*a)) m - jensen (exp a) m := by
  induction m using Multiset.induction_on with
  | empty => simp [jensen]
  | cons z m ih =>
    have hj (r : ℝ) : jensen r (z ::ₘ m) = log (max r ‖z‖) + jensen r m := by simp [jensen]
    dsimp only at ih ⊢
    simp only [hj]
    by_cases hz : ‖z‖ < 1
    · have h₁ : log (max (exp (-a)) ‖z‖) - log (max (exp (-(2*a))) ‖z‖) ≤ a := by
        rcases le_total (exp (-a)) ‖z‖ with h | h
        · rw [max_eq_right h]
          linarith [log_le_log ((exp_pos _).trans_le h) (le_max_right (exp (-(2*a))) ‖z‖)]
        · rw [max_eq_left h, log_exp]
          have hh := log_le_log (exp_pos _) (le_max_left (exp (-(2*a))) ‖z‖)
          rw [log_exp] at hh
          linarith
      have h₂ : ‖z‖ ≤ exp a := hz.le.trans (one_le_exp_iff.mpr ha)
      have h₃ : ‖z‖ ≤ exp (2*a) := h₂.trans (exp_le_exp.mpr (by linarith))
      rw [Multiset.filter_cons_of_pos m hz, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
        max_eq_left h₂, max_eq_left h₃, log_exp, log_exp]
      constructor <;> linarith [ih.1, ih.2]
    · have h₁ : exp (-a) ≤ ‖z‖ := (exp_le_one_iff.mpr (by linarith)).trans (le_of_not_gt hz)
      have h₂ : exp (-(2*a)) ≤ ‖z‖ := (exp_le_exp.mpr (by linarith)).trans h₁
      have h₃ : log (max (exp a) ‖z‖) ≤ log (max (exp (2*a)) ‖z‖) :=
        log_le_log (by positivity) (max_le_max (exp_le_exp.mpr (by linarith)) le_rfl)
      rw [Multiset.filter_cons_of_neg m hz, max_eq_right h₁, max_eq_right h₂]
      constructor <;> linarith [ih.1, ih.2]

private def errorSum (h : ℝ) (s : BoolCube n) :=
  |truncMean (-h) s - truncMean (-(2*h)) s| + |truncMean (2*h) s - truncMean h s|

private lemma slope_estimate {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 8)
    (hn : 2 ≤ n) (s : BoolCube n) :
    |(discRootCount (signPoly n s) : ℝ) - n / 2| * (h / n) ≤
      errorSum h s + 4 * h ^ 2 + (2 + h / 2) / n := by
  have hn' : 0 < n := by omega
  have hp : 0 < (n : ℝ) := by positivity
  have hb₁ : |-h| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb₂ : |-(2*h)| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb₃ : |h| ≤ 1 / 4 := by rwa [abs_neg] at hb₁
  have hb₄ : |2*h| ≤ 1 / 4 := by rwa [abs_neg] at hb₂
  have hj : radialSum (-h) s - radialSum (-(2*h)) s ≤ discRootCount (signPoly n s) * (h / n) ∧
      discRootCount (signPoly n s) * (h / n) ≤ radialSum (2*h) s - radialSum h s := by
    simpa only [radialSum, rad, discRootCount, neg_div, mul_div_assoc] using
      jensen_sandwich (a := h / n) (by positivity) (signPoly n s).roots
  have he : (n : ℝ) * (h / n) = h := by field_simp
  have hf : (2 + h / 2) / n = 2 / n + h / n / 2 := by ring
  rw [← abs_of_pos (div_pos hh hp), ← abs_mul, errorSum, hf]
  apply abs_le.mpr
  constructor
  · have h₁ := (radial_estimate hb₁ s hn).2
    have h₂ := (radial_estimate hb₂ s hn).1
    have h₃ := (scale_log hb₁ hn').1
    have h₄ := (scale_log hb₂ hn').2
    simp only [neg_div, mul_div_assoc] at h₃ h₄
    linarith only [hj.1, h₁, h₂, h₃, h₄, he, div_pos hh hp, sq_nonneg h,
      neg_abs_le (truncMean (-h) s - truncMean (-(2*h)) s),
      abs_nonneg (truncMean (2*h) s - truncMean h s)]
  · have h₁ := (radial_estimate hb₃ s hn).2
    have h₂ := (radial_estimate hb₄ s hn).1
    have h₃ := (scale_log hb₃ hn').1
    have h₄ := (scale_log hb₄ hn').2
    simp only [mul_div_assoc] at h₃ h₄
    linarith only [hj.2, h₁, h₂, h₃, h₄, he, div_pos hh hp, sq_nonneg h,
      abs_nonneg (truncMean (-h) s - truncMean (-(2*h)) s),
      le_abs_self (truncMean (2*h) s - truncMean h s)]

private lemma error_limit {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 8) :
    Tendsto (fun n => 𝔼 s : BoolCube n, errorSum h s) atTop (𝓝 0) := by
  have h₁ : |-h| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |-(2*h)| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |h| ≤ 1 / 4 := by rwa [abs_neg] at h₁
  have h₄ : |2*h| ≤ 1 / 4 := by rwa [abs_neg] at h₂
  simp only [errorSum, expect_add_distrib]
  simpa only [add_zero] using (trunc_limit h₁ h₂ (by linarith) (by linarith)).add
    (trunc_limit h₄ h₃ (by linarith) (by linarith))

private lemma exceptional_count {h δ ε : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 8)
    (hd : 0 < δ) (hn : 2 ≤ n)
    (he : (𝔼 s : BoolCube n, errorSum h s) + 4 * h ^ 2 + (2 + h / 2) / n < ε * (δ * h)) :
    ((univ.filter (fun s : Fin n → Bool =>
      |(discRootCount (signPoly n s) : ℝ) - (n : ℝ) / 2| ≥ δ * n)).card : ℝ) < ε * 2 ^ n := by
  let D (s : BoolCube n) := |(discRootCount (signPoly n s) : ℝ) - (n : ℝ) / 2|
  have hn' : 0 < n := by omega
  have hle (s : BoolCube n) : (if D s ≥ δ * n then δ * h else 0) ≤
      errorSum h s + 4 * h ^ 2 + (2 + h / 2) / n := by
    apply le_trans _ (slope_estimate hh hh' hn s)
    change _ ≤ D s * (h / n)
    split_ifs with hs
    · have h' := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ h / n)
      rwa [show δ * n * (h / n) = δ * h by field_simp] at h'
    · unfold D; positivity
  have hmean := expect_le_expect (s := univ) fun s _ => hle s
  rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty,
    expect_const univ_nonempty, expect_eq_sum_div_card, ← sum_filter, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at hmean
  have hlt := (div_lt_iff₀ (by positivity)).mp (hmean.trans_lt he)
  rw [mul_right_comm ε] at hlt
  exact lt_of_mul_lt_mul_right hlt (by positivity)

/-- Given $\varepsilon,\delta>0$, for all sufficiently large integers $n$, fewer than
$\varepsilon 2^n$ sign vectors $(s_1,\ldots,s_n)\in\{-1,1\}^n$ satisfy
$|N-n/2|\geq\delta n$, where $N$ counts the zeros of $\sum_{j=1}^n s_j z^j$ in the open unit
disc $|z|<1$, with multiplicity.

Source: Oren Yakir, *Approximately half of the roots of a random Littlewood polynomial are
inside the disk*, Studia Mathematica 261 (2021), pp. 227–240 (not read; unverified). -/
public theorem conjecture_holds : conjecture := by
  intro ε hε δ hδ
  let h := min (1 / 8 : ℝ) (ε * δ / 8)
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 / 8 := min_le_left _ _
  have hsmall : 0 + 4 * h ^ 2 + 0 < ε * (δ * h) := by
    have hle : h ≤ ε * δ / 8 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hle hh.le, mul_pos (mul_pos hε hδ) hh]
  have hdiv : Tendsto (fun n : ℕ => (2 + h / 2) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((error_limit hh hh').add_const (4 * h ^ 2)).add hdiv
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds hsmall)] with n hn he
  exact exceptional_count hh hh' hδ hn he

end MathlibExt.Analysis.AMR22Problem4015Wanted
