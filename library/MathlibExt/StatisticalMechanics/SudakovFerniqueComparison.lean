/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import MathlibExt.StatisticalMechanics.KahaneGaussianInterpolation
import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Sudakov–Fernique Gaussian comparison -/

open MeasureTheory Filter WithLp Set
open scoped Topology

namespace ProbabilityTheory

noncomputable section

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def coordMax {n : ℕ} (x : V n) : ℝ := ⨆ i : Fin n, x i

private def smoothMax {n : ℕ} (b : ℝ) (x : V n) : ℝ :=
  Real.logSumExp (fun i : Fin n => b * x i)

private abbrev weights {n : ℕ} (b : ℝ) (x : V n) : Fin n → ℝ :=
  Real.softmax (fun i : Fin n => b * x i)

private def hessian {n : ℕ} (b : ℝ) (i j : Fin n) (x : V n) : ℝ :=
  b ^ 2 * ((if i = j then weights b x i else 0) - weights b x i * weights b x j)

variable {n : ℕ}

private lemma increment_eq (S : Mat n) (hS : S.PosSemidef) (i j : Fin n) :
    (∫ x, (x i - x j) ^ 2 ∂(multivariateGaussian 0 S)) =
      S i i + S j j - S i j - S j i := by
  let μ := multivariateGaussian 0 S
  let X := fun x : V n => x i
  let Y := fun x : V n => x j
  have hLp (k : Fin n) : MemLp (fun x : V n => x k) 2 μ := by
    exact (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp
      (EuclideanSpace.proj k : V n →L[ℝ] ℝ)
  have hzero (k : Fin n) : (∫ x : V n, x k ∂μ) = 0 := by
    simpa [μ] using (EuclideanSpace.proj k : V n →L[ℝ] ℝ).integral_comp_id_comm
      (μ := μ) IsGaussian.integrable_id
  have hmean : (∫ x, (X x - Y x) ∂μ) = 0 := by
    rw [integral_sub ((hLp i).integrable (by simp)) ((hLp j).integrable (by simp))]
    simp [hzero]
  calc
    _ = cov[fun x => X x - Y x, fun x => X x - Y x; μ] := by
      simp only [covariance, hmean, sub_zero, pow_two]
      rfl
    _ = _ := by
      rw [covariance_fun_sub_fun_sub (hLp i) (hLp j) (hLp i) (hLp j)]
      simp only [μ, covariance_eval_multivariateGaussian hS]
      ring

private lemma norm_coordMax_le [Nonempty (Fin n)] (x : V n) : |coordMax x| ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n => x i)
  rw [coordMax, ← hi]
  exact PiLp.norm_apply_le x i

private lemma integrable_coordMax [Nonempty (Fin n)] (S : Mat n) :
    Integrable (coordMax (n := n)) (multivariateGaussian 0 S) := by
  have h : Integrable (fun x : V n => ‖x‖) (multivariateGaussian 0 S) :=
    (IsGaussian.integrable_id (μ := multivariateGaussian 0 S)).norm
  exact h.mono' (Measurable.iSup fun i =>
    (EuclideanSpace.proj i : V n →L[ℝ] ℝ).continuous.measurable).aestronglyMeasurable
    (ae_of_all _ norm_coordMax_le)

private lemma smoothMax_bounds [Nonempty (Fin n)] {b : ℝ} (hb : 0 < b) (x : V n) :
    b * coordMax x ≤ smoothMax b x ∧ smoothMax b x ≤ b * coordMax x + Real.log n := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n => x i)
  have hlow : Real.exp (b * coordMax x) ≤ ∑ j : Fin n, Real.exp (b * x j) := by
    rw [coordMax, ← hi]
    exact Finset.single_le_sum (fun j _ => (Real.exp_pos (b * x j)).le) (Finset.mem_univ i)
  have hupp : (∑ j : Fin n, Real.exp (b * x j)) ≤ n * Real.exp (b * coordMax x) := by
    calc
      _ ≤ ∑ _ : Fin n, Real.exp (b * coordMax x) := by
        refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range _).bddAbove j) hb.le
      _ = _ := by simp
  unfold smoothMax Real.logSumExp
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlow
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos_iff_nonempty.mpr ‹_›).ne'
    simpa only [Real.log_mul hn (Real.exp_pos _).ne', Real.log_exp, add_comm] using
      Real.log_le_log (Real.sum_exp_pos _) hupp

private lemma norm_smoothMax_le [Nonempty (Fin n)] {b : ℝ} (hb : 0 < b) (x : V n) :
    |smoothMax b x| ≤ b * ‖x‖ + Real.log n := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Fin.pos_iff_nonempty.mpr ‹_›
  have hlog := Real.log_nonneg hn
  have hm := abs_le.mp (norm_coordMax_le x)
  obtain ⟨lo, hi⟩ := smoothMax_bounds hb x
  rw [abs_le]
  constructor
  · have h := (mul_le_mul_of_nonneg_left hm.1 hb.le).trans lo
    linarith
  · exact hi.trans (add_le_add_left (mul_le_mul_of_nonneg_left hm.2 hb.le) _)

private lemma contDiff_smoothMax [Nonempty (Fin n)] (b : ℝ) :
    ContDiff ℝ 2 (smoothMax (n := n) b) := by
  have h (i : Fin n) : ContDiff ℝ 2 (fun x : V n => x i) :=
    (EuclideanSpace.proj i : V n →L[ℝ] ℝ).contDiff
  unfold smoothMax Real.logSumExp
  have hsum : ContDiff ℝ 2 (fun x : V n => ∑ i : Fin n, Real.exp (b * x i)) :=
    ContDiff.sum fun i _ => (ContDiff.const_smul b (h i)).exp
  exact hsum.log (fun x => (Real.sum_exp_pos fun i : Fin n => b * x i).ne')

private lemma hasDerivAt_slice_coord (x : V n) (i j : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update (ofLp x) i s j) (if i = j then 1 else 0) t := by
  by_cases h : i = j
  · subst j
    simpa using hasDerivAt_id' t
  · simpa [h, Ne.symm h, Function.update_of_ne] using hasDerivAt_const t (x j)

private lemma hasDerivAt_smoothMax_slice [Nonempty (Fin n)] (b : ℝ) (i : Fin n) (x : V n)
    (t : ℝ) :
    HasDerivAt (fun s => smoothMax b (toLp 2 (Function.update (ofLp x) i s)))
      (b * weights b (toLp 2 (Function.update (ofLp x) i t)) i) t := by
  let z := fun s j => b * Function.update (ofLp x) i s j
  have hz : HasDerivAt z (fun j => b * (if i = j then 1 else 0)) t :=
    hasDerivAt_pi.mpr fun j => (hasDerivAt_slice_coord x i j t).const_mul b
  change HasDerivAt (Real.logSumExp ∘ z) (b * Real.softmax (z t) i) t
  convert (Real.hasFDerivAt_logSumExp (z t)).comp_hasDerivAt t hz using 1
  simp [Real.dotL_apply, dotProduct, mul_ite, ite_mul]

private lemma hasDerivAt_weight_slice [Nonempty (Fin n)] (b : ℝ) (i j : Fin n) (x : V n)
    (t : ℝ) :
    HasDerivAt (fun s => b * weights b (toLp 2 (Function.update (ofLp x) i s)) j)
      (hessian b i j (toLp 2 (Function.update (ofLp x) i t))) t := by
  let z := fun s k => b * Function.update (ofLp x) i s k
  let e := fun s k => Real.exp (z s k)
  let Z := fun s => ∑ k, e s k
  have he (k : Fin n) : HasDerivAt (fun s => e s k)
      (e t k * (b * (if i = k then 1 else 0))) t :=
    ((hasDerivAt_slice_coord x i k t).const_mul b).exp
  have hZ : HasDerivAt Z (e t i * b) t := by
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => he k) using 1
    simp [mul_ite]
  have hne : Z t ≠ 0 := (Real.sum_exp_pos (z t)).ne'
  change HasDerivAt (fun s => b * (e s j / Z s)) _ t
  apply (((he j).div hZ hne).const_mul b).congr_deriv
  change b * ((e t j * (b * (if i = j then 1 else 0)) * Z t - e t j * (e t i * b)) /
      Z t ^ 2) = b ^ 2 * ((if i = j then e t i / Z t else 0) - e t i / Z t * (e t j / Z t))
  split_ifs with h
  · subst j
    field_simp
  · field_simp
    ring

private lemma weight_le_one [Nonempty (Fin n)] (b : ℝ) (x : V n) (i : Fin n) :
    weights b x i ≤ 1 := by
  rw [← Real.sum_softmax (fun j : Fin n => b * x j)]
  exact Finset.single_le_sum (fun j _ => (Real.softmax_pos _ j).le) (Finset.mem_univ i)

private lemma abs_hessian_le [Nonempty (Fin n)] (b : ℝ) (i j : Fin n) (x : V n) :
    |hessian b i j x| ≤ b ^ 2 := by
  have hpi := (Real.softmax_pos (fun k : Fin n => b * x k) i).le
  have hpj := (Real.softmax_pos (fun k : Fin n => b * x k) j).le
  have hprod : 0 ≤ weights b x i * weights b x j := mul_nonneg hpi hpj
  have hprod' : weights b x i * weights b x j ≤ 1 :=
    (mul_le_mul_of_nonneg_right (weight_le_one b x i) hpj).trans (by
      simpa only [one_mul] using weight_le_one b x j)
  rw [hessian, abs_mul, abs_of_nonneg (sq_nonneg b)]
  apply mul_le_of_le_one_right (sq_nonneg b)
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [weight_le_one b x i]

private lemma continuous_hessian [Nonempty (Fin n)] (b : ℝ) (i j : Fin n) :
    Continuous (hessian b i j : V n → ℝ) := by
  have hd (k : Fin n) : Continuous (fun x : V n => weights b x k) := by
    unfold weights Real.softmax
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun x => (Real.sum_exp_pos fun l : Fin n => b * x l).ne'
  unfold hessian
  split_ifs <;> fun_prop (disch := assumption)

private lemma integrable_hessian [Nonempty (Fin n)] (S : Mat n) (b : ℝ) (i j : Fin n) :
    Integrable (hessian b i j) (multivariateGaussian 0 S) := by
  refine (integrable_const (b ^ 2)).mono' (continuous_hessian b i j).aestronglyMeasurable ?_
  exact ae_of_all _ (abs_hessian_le b i j)

private lemma growth_of_linear_bound (f : V n → ℝ) (c d : ℝ)
    (hc : 0 ≤ c) (h : ∀ x, |f x| ≤ c * ‖x‖ + d) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x => |f x| * Real.exp (-a * ∑ j, x j ^ 2)) (cocompact _) (𝓝 0) := by
  have hn := tendsto_norm_cocompact_atTop (E := V n)
  have hs : Tendsto (fun x : V n => ‖x‖ ^ 2) (cocompact _) atTop := by
    simpa only [sq] using hn.atTop_mul_atTop₀ hn
  have he : Tendsto (fun r : ℝ => (c * r + d) * Real.exp (-a * r)) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun r : ℝ => Real.exp (-a * r)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
    have h₁ : Tendsto (fun r : ℝ => r * Real.exp (-a * r)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
    simpa only [← mul_assoc, ← add_mul, mul_zero, add_zero] using
      (h₁.const_mul c).add (h₀.const_mul d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (he.comp hs)
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hn.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact mul_le_mul_of_nonneg_right ((h x).trans (by gcongr; nlinarith)) (Real.exp_pos _).le

private lemma hessian_contraction [Nonempty (Fin n)] (D : Mat n) (b : ℝ) (x : V n) :
    (∑ i, ∑ j, D i j * hessian b i j x) =
      (b ^ 2 / 2) * ∑ i, ∑ j,
        (D i i + D j j - D i j - D j i) * (weights b x i * weights b x j) := by
  let p := weights b x
  have hp : ∑ j, p j = 1 := Real.sum_softmax _
  have hd (i : Fin n) : (∑ j, D i i * (p i * p j)) = D i i * p i := by
    simp_rw [← mul_assoc, ← Finset.mul_sum, hp, mul_one]
  have hd' : (∑ i, ∑ j, D j j * (p i * p j)) = ∑ i, D i i * p i := by
    rw [Finset.sum_comm]
    simp_rw [mul_comm (p _) (p _), hd]
  have hsym : (∑ i, ∑ j, D j i * (p i * p j)) = ∑ i, ∑ j, D i j * (p i * p j) := by
    rw [Finset.sum_comm]
    simp_rw [mul_comm (p _) (p _)]
  have hrow (i : Fin n) : (∑ j, D i j * hessian b i j x) =
      b ^ 2 * (D i i * p i - ∑ j, D i j * (p i * p j)) := by
    simp only [hessian, show weights b x = p from rfl]
    simp_rw [mul_left_comm (D _ _) (b ^ 2) _, ← Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hexpand : (∑ i, ∑ j, (D i i + D j j - D i j - D j i) * (p i * p j)) =
      (∑ i, D i i * p i) + (∑ i, D i i * p i) -
        (∑ i, ∑ j, D i j * (p i * p j)) - ∑ i, ∑ j, D i j * (p i * p j) := by
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hd, hd', hsym]
  change _ = (b ^ 2 / 2) * ∑ i, ∑ j, (D i i + D j j - D i j - D j i) * (p i * p j)
  rw [hexpand]
  simp only [hrow, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

private lemma integral_smoothMax_le [Nonempty (Fin n)] (hn : 1 ≤ n)
    (SX SY : Mat n) (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hinc : ∀ i j : Fin n, SX i i + SX j j - SX i j - SX j i ≤
      SY i i + SY j j - SY i j - SY j i) {b : ℝ} (hb : 0 < b) :
    (∫ x, smoothMax b x ∂(multivariateGaussian 0 SX)) ≤
      ∫ y, smoothMax b y ∂(multivariateGaussian 0 SY) := by
  let μ := fun t : ℝ => multivariateGaussian 0 (t • SX + (1 - t) • SY)
  let E := fun t : ℝ => ∫ x, smoothMax b x ∂μ t
  obtain ⟨hc, _, hderiv, _⟩ := kahane_gaussian_interpolation n hn SX SY hSX hSY
    (smoothMax b) (contDiff_smoothMax b) (fun i x => b * weights b x i)
    (hasDerivAt_smoothMax_slice b) (hessian b) (hasDerivAt_weight_slice b)
    (growth_of_linear_bound _ b _ hb.le (norm_smoothMax_le hb))
    (fun i => growth_of_linear_bound _ 0 b (by simp) (fun x => by
      have hp := (Real.softmax_pos (fun k : Fin n => b * x k) i).le
      rw [zero_mul, zero_add, abs_of_nonneg (mul_nonneg hb.le hp)]
      exact mul_le_of_le_one_right hb.le (weight_le_one b x i)))
    (fun i j => growth_of_linear_bound _ 0 (b ^ 2) (by simp) (fun x => by
      simpa only [zero_mul, zero_add] using abs_hessian_le b i j x))
  have hsign (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : deriv E t ≤ 0 := by
    let D : Mat n := SX - SY
    have hD (i j : Fin n) : D i i + D j j - D i j - D j i ≤ 0 := by
      simp only [D, Matrix.sub_apply]
      linarith [hinc i j]
    rw [hderiv t ht]
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    change (∑ i, ∑ j, D i j * ∫ x, hessian b i j x ∂μ t) ≤ 0
    let S := t • SX + (1 - t) • SY
    have hsum (i : Fin n) :
        (∑ j, D i j * ∫ x, hessian b i j x ∂μ t) =
          ∫ x, (∑ j, D i j * hessian b i j x) ∂μ t := by
      rw [integral_finsetSum _ (fun j _ => (integrable_hessian S b i j).const_mul (D i j))]
      simp only [integral_const_mul]
      rfl
    simp only [hsum]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (integrable_hessian S b i j).const_mul (D i j)))]
    apply integral_nonpos
    intro x
    change (∑ i, ∑ j, D i j * hessian b i j x) ≤ 0
    rw [hessian_contraction]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonpos_of_nonneg (hD i j) (mul_nonneg
          (Real.softmax_pos _ i).le (Real.softmax_pos _ j).le))
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hc
    (by rwa [interior_Icc]) (by rwa [interior_Icc])
  simpa [E, μ] using hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

private lemma integrable_smoothMax [Nonempty (Fin n)] (S : Mat n) {b : ℝ} (hb : 0 < b) :
    Integrable (smoothMax b) (multivariateGaussian 0 S) := by
  have hn : Integrable (fun x : V n => ‖x‖) (multivariateGaussian 0 S) :=
    (IsGaussian.integrable_id (μ := multivariateGaussian 0 S)).norm
  exact ((hn.const_mul b).add (integrable_const (Real.log n))).mono'
    (contDiff_smoothMax b).continuous.aestronglyMeasurable (ae_of_all _ (norm_smoothMax_le hb))

/-- **Sudakov–Fernique Gaussian comparison inequality.** For $n \ge 1$, let $X$ and $Y$ be
centered Gaussian vectors in $\mathbb{R}^n$ with positive semidefinite covariance matrices `SX`
and `SY` respectively. If $\mathbb{E}[(X_i - X_j)^2] \le \mathbb{E}[(Y_i - Y_j)^2]$ for every
pair of coordinates $i, j$, then $\mathbb{E}[\max_i X_i] \le \mathbb{E}[\max_i Y_i]$.

Source: [R. Vershynin, *High-Dimensional Probability*
(Theorem 7.2.11)][vershynin2018highdimensional] (not read; unverified). -/
public theorem sudakov_fernique_comparison (n : ℕ) (hn : 1 ≤ n)
    (SX SY : Matrix (Fin n) (Fin n) ℝ) (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hincrement : ∀ i j : Fin n,
      (∫ x, (x i - x j) ^ 2 ∂(multivariateGaussian 0 SX)) ≤
        ∫ y, (y i - y j) ^ 2 ∂(multivariateGaussian 0 SY)) :
    (∫ x, (⨆ i : Fin n, x i) ∂(multivariateGaussian 0 SX)) ≤
      ∫ y, (⨆ i : Fin n, y i) ∂(multivariateGaussian 0 SY) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hinc (i j : Fin n) : SX i i + SX j j - SX i j - SX j i ≤
      SY i i + SY j j - SY i j - SY j i := by
    simpa only [increment_eq SX hSX, increment_eq SY hSY] using hincrement i j
  let A := ∫ x, coordMax x ∂(multivariateGaussian 0 SX)
  let B := ∫ y, coordMax y ∂(multivariateGaussian 0 SY)
  change A ≤ B
  by_contra! hbad
  have hgap : 0 < A - B := sub_pos.mpr hbad
  have hc : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  let b := (Real.log (n : ℝ) + 1) / (A - B)
  have hb : 0 < b := div_pos (by linarith) hgap
  have hlo := integral_mono ((integrable_coordMax SX).const_mul b)
    (integrable_smoothMax SX hb) fun x => (smoothMax_bounds hb x).1
  have hhi := integral_mono (integrable_smoothMax SY hb)
    (((integrable_coordMax SY).const_mul b).add (integrable_const (Real.log (n : ℝ))))
    fun x => (smoothMax_bounds hb x).2
  have hle : b * A ≤ b * B + Real.log (n : ℝ) := by
    calc
      _ ≤ ∫ x, smoothMax b x ∂(multivariateGaussian 0 SX) := by
        simpa only [A, integral_const_mul] using hlo
      _ ≤ ∫ y, smoothMax b y ∂(multivariateGaussian 0 SY) :=
        integral_smoothMax_le hn SX SY hSX hSY hinc hb
      _ ≤ b * B + Real.log (n : ℝ) := by
        simp only [Pi.add_apply] at hhi
        rw [integral_add ((integrable_coordMax SY).const_mul b) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul] at hhi
        exact hhi
  have heq : b * (A - B) = Real.log (n : ℝ) + 1 := div_mul_cancel₀ _ hgap.ne'
  rw [mul_sub] at heq
  linarith

end

end ProbabilityTheory
