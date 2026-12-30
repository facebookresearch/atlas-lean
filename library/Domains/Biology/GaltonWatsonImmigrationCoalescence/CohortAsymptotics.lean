/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.CohortExtinction
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.FounderLaplace
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.CountTransforms
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.NatFloor
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Laplace transform of the rescaled population with immigration

For critical offspring of positive finite variance `σ²` and immigration of finite mean `β`,
put `r = 2 / σ²`. At `t > 0`, the product of the cohort generating functions tends to
`((r + t) / r)^(-rβ)`, and the sum of the normalized, tilted squared-size contributions tends
to `β r / (r + t)²`.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal ProbabilityTheory

private noncomputable abbrev arg (t : ℝ) (n : ℕ) := exp (-t / n)
private noncomputable abbrev F (p : Measure ℕ) (t : ℝ) (n j : ℕ) := (pgf id p)^[j] (arg t n)
private noncomputable abbrev beta (b : Measure ℕ) := ∫ i : ℕ, (i : ℝ) ∂b

private theorem arg_bounds {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : arg t n ∈ Icc (0 : ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (Nat.cast_nonneg n))⟩

private theorem founder_deficit (p : Measure ℕ) [IsProbabilityMeasure p] {t : ℝ} (ht : 0 ≤ t)
    (n j : ℕ) : 1 - F p t n j = ∫ k : ℕ, 1 - exp (-(t * ((k : ℝ) / n))) ∂law p j := by
  have he (k : ℕ) : exp (-(t * ((k : ℝ) / n))) = arg t n ^ k := by
    rw [arg, ← exp_nat_mul]; congr 1; ring
  simp_rw [he]
  have hI : Integrable (fun k : ℕ => arg t n ^ k) (law p j) := integrable_pow_of_abs_le_one
    (X := id) measurable_id (by rw [abs_of_pos (exp_pos _)]; exact (arg_bounds ht n).2)
  rw [integral_sub (integrable_const _) hI, integral_const, probReal_univ, one_smul]
  exact congrArg (1 - ·) (pgf_law p j (arg_bounds ht n)).symm

/-- The mean of each single-founder generation is one under criticality. -/
public theorem critical_founder_mean (p : Measure ℕ) [IsProbabilityMeasure p]
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) (j : ℕ) :
    Integrable (fun i : ℕ => (i : ℝ)) (law p j) ∧ (∫ i : ℕ, (i : ℝ) ∂law p j) = 1 := by
  have hip : Integrable (fun i : ℕ => (i : ℝ)) p := by
    by_contra hn; linarith [integral_undef hn]
  have he := ofReal_integral_eq_lintegral_ofReal hip (ae_of_all _ fun i => Nat.cast_nonneg i)
  rw [hc, ENNReal.ofReal_one] at he
  have hμ : mean p = 1 := by simpa only [mean, ENNReal.ofReal_natCast] using he.symm
  have hl := lintegral_law p j
  rw [hμ, one_pow] at hl
  have hfin := integrable_toReal_of_lintegral_ne_top (μ := law p j)
    (f := fun i : ℕ => (i : ℝ≥0∞)) measurable_from_nat.aemeasurable (hl ▸ ENNReal.one_ne_top)
  refine ⟨by simpa only [ENNReal.toReal_natCast] using hfin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun i => Nat.cast_nonneg i)
    measurable_from_nat.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast, hl, ENNReal.toReal_one]

private theorem pgf_deficit_le (b : Measure ℕ) [IsProbabilityMeasure b]
    (hb : Integrable (fun i : ℕ => (i : ℝ)) b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - pgf id b s ≤ beta b * (1 - s) := by
  have hi := integrable_pow_of_abs_le_one (μ := b) (X := id) measurable_id
    (by rw [abs_of_nonneg hs.1]; exact hs.2)
  change Integrable (fun k : ℕ => s ^ k) b at hi
  have h (k : ℕ) : 1 - s ^ k ≤ (k : ℝ) * (1 - s) := by
    rw [← geom_sum_mul_neg s k]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hs.2)
    simpa using Finset.sum_le_sum (s := Finset.range k) fun i _ => pow_le_one₀ hs.1 hs.2 (n := i)
  have h' := integral_mono ((integrable_const (μ := b) 1).sub hi) (hb.mul_const (1 - s)) h
  change (∫ k : ℕ, 1 - s ^ k ∂b) ≤ ∫ k : ℕ, (k : ℝ) * (1 - s) ∂b at h'
  simpa only [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_mul_const, beta, pgf, id_eq] using h'

private theorem founder_bound (p : Measure ℕ) [IsProbabilityMeasure p]
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) {t : ℝ} (ht : 0 ≤ t) (n j : ℕ) :
    1 - F p t n j ≤ t / n := by
  have hz := arg_bounds ht n
  have hmean := critical_founder_mean p hc j
  have h := pgf_deficit_le (law p j) hmean.1 hz
  rw [pgf_law p j hz, beta, hmean.2, one_mul] at h
  apply h.trans
  unfold arg
  rw [neg_div]
  linarith [add_one_le_exp (-(t / n))]

private noncomputable abbrev mesh (n : ℕ) (x : ℝ) := ⌊x * n⌋₊
private noncomputable abbrev unitVol : Measure ℝ := volume.restrict (Ioc 0 1)

private theorem mesh_sum {n : ℕ} (hn : n ≠ 0) (g : ℕ → ℝ) :
    (∫ x, g (mesh n x) ∂unitVol) = (∑ j ∈ Finset.range n, g j) / n := by
  change (∫ x in Ioc (0 : ℝ) 1, g ⌊x * n⌋₊) = _
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right (fun x : ℝ => g ⌊x⌋₊) (Nat.cast_ne_zero.mpr hn),
    zero_mul, one_mul, intervalIntegral.integral_comp_natFloor_eq_sum]
  simp [div_eq_inv_mul]

private noncomputable abbrev G (p b : Measure ℕ) (t : ℝ) (n j : ℕ) := pgf id b (F p t n j)

private theorem log_bound {x : ℝ} (hx : 1 / 2 ≤ x) (h1 : x ≤ 1) : |log x| ≤ 2 * (1 - x) := by
  have hp : 0 < x := by linarith
  rw [abs_of_nonpos (log_nonpos hp.le h1), ← log_inv]
  apply (log_le_sub_one_of_pos (inv_pos.mpr hp)).trans
  rw [show x⁻¹ - 1 = (1 - x) / x by field_simp]
  apply (div_le_iff₀ hp).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx)]

private theorem uniform_cohort (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) (hb : Integrable (fun i : ℕ => (i : ℝ)) b)
    {t : ℝ} (ht : 0 ≤ t) : ∀ᶠ n : ℕ in atTop, ∀ j,
      0 < G p b t n j ∧ |n * log (G p b t n j)| ≤ 2 * beta b * t := by
  have hβ : 0 ≤ beta b := integral_nonneg (fun i => Nat.cast_nonneg i)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 * beta b * t),
    eventually_gt_atTop 0] with n hn hn'
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn'
  intro j
  have hF := iterate_pgf_mem_Icc p j (arg_bounds ht n)
  have hG := iterate_pgf_mem_Icc b 1 hF
  have h1 : G p b t n j ≤ 1 := by simpa only [Function.iterate_one] using hG.2
  have hle := (pgf_deficit_le b hb hF).trans
    (mul_le_mul_of_nonneg_left (founder_bound p hc ht n j) hβ)
  change 1 - G p b t n j ≤ beta b * (t / n) at hle
  rw [← mul_div_assoc, le_div_iff₀ hnp] at hle
  have hhalf : 1 / 2 ≤ G p b t n j := by nlinarith only [hle, hn]
  refine ⟨by linarith, ?_⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left (log_bound hhalf h1) hnp.le).trans (by nlinarith only [hle])

private theorem log_limit (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) (hv : 0 < Var[fun i : ℕ => (i : ℝ); p])
    (hb : Integrable (fun i : ℕ => (i : ℝ)) b) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {m : ℕ → ℕ} (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 u)) :
    let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
    Tendsto (fun n : ℕ => n * log (G p b t n (m n))) atTop (𝓝 (-(r * t / (r + t *
      u) * beta b))) := by
  apply tendsto_scaled_log_cohort b hb (by positivity)
    (fun n => (iterate_pgf_mem_Icc p (m n) (arg_bounds ht.le n)).1)
  simp_rw [founder_deficit p ht.le]
  exact (tendsto_founder_laplace_factors p hc hv hu ht hm).1

private theorem age_integral {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (∫ u, r * t / (r + t * u) ∂unitVol) = r * log ((r + t) / r) := by
  change (∫ u in Ioc (0 : ℝ) 1, r * t / (r + t * u)) = _
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul (fun v : ℝ => v⁻¹) ht.ne' r]
  rw [mul_zero, add_zero, mul_one, integral_inv_of_pos hr (add_pos hr ht), smul_eq_mul]
  field_simp

private theorem factor_eq (p : Measure ℕ) [IsProbabilityMeasure p] {t : ℝ} (ht : 0 ≤ t) (n j : ℕ) :
    founderFactor p n t j = F p t n j := by
  unfold F
  rw [← pgf_law p j (arg_bounds ht n)]
  unfold founderFactor pgf
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  change exp (-(t * ((k : ℝ) / n))) = exp (-t / n) ^ k
  rw [← exp_nat_mul]; congr 1; ring

/-- Product of the later immigration factors, indexed by all ages strictly less than `n`. -/
public theorem tendsto_cohort_laplace_product (p b : Measure ℕ)
    [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) (hv : 0 < Var[fun i : ℕ => (i : ℝ); p])
    (hb : Integrable (fun i : ℕ => (i : ℝ)) b) {t : ℝ} (ht : 0 < t) :
    let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
    Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, pgf id b (founderFactor p n t j)) atTop
      (𝓝 (((r + t) / r) ^ (-(r * ∫ i : ℕ, (i : ℝ) ∂b)))) := by
  let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
  have hr : 0 < r := div_pos (by norm_num) hv
  let H (n j : ℕ) := log (G p b t n j)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := unitVol)
    (F := fun (n : ℕ) u => (n : ℝ) * H n (mesh n u)) (f := fun u => -(r * t / (r + t * u) * beta b))
    (fun _ => 2 * beta b * t) (.of_forall (fun n => (measurable_const.mul
      ((measurable_from_nat (f := H n)).comp (by unfold mesh; fun_prop))).aestronglyMeasurable))
    ((uniform_cohort p b hc hb ht.le).mono fun n hn => ae_of_all _ fun x => (hn _).2)
    (integrableOn_const (hs := by simp [Real.volume_Ioc]))
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      log_limit p b hc hv hb ht hu.1
        ((tendsto_nat_floor_mul_div_atTop hu.1.le).comp tendsto_natCast_atTop_atTop))
  have hmean : (∫ u, -(r * t / (r + t * u) * beta b) ∂unitVol) = -(r * log
    ((r + t) / r) * beta b) := by
    rw [integral_neg, integral_mul_const, age_integral hr ht]
  rw [hmean] at h
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.range n, H n j) atTop
      (𝓝 (-(r * log ((r + t) / r) * beta b))) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [integral_const_mul, mesh_sum hn.ne']
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hall := hsum.rexp
  rw [show -(r * log ((r + t) / r) * beta b) = log ((r + t) / r) * -(r * beta b) by ring,
    ← rpow_def_of_pos (div_pos (add_pos hr ht) hr)] at hall
  apply hall.congr'
  filter_upwards [uniform_cohort p b hc hb ht.le] with n hn
  rw [exp_sum]
  exact Finset.prod_congr rfl fun j _ => (exp_log (hn j).1).trans (congrArg _
    (factor_eq p ht.le n j).symm)

private theorem factor_bounds (p : Measure ℕ) [IsProbabilityMeasure p]
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) {t : ℝ} (ht : 0 < t) (n j : ℕ) (hn : 0 < n) :
    1 - founderFactor p n t j ≤ t / n ∧
      0 ≤ founderSquare p n t j ∧ (n : ℝ) * founderSquare p n t j ≤ 1 / t := by
  refine ⟨by rw [factor_eq p ht.le]; exact founder_bound p hc ht.le n j,
    integral_nonneg (fun k => mul_nonneg (exp_pos _).le (sq_nonneg _)), ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm := critical_founder_mean p hc j
  rw [founderSquare, ← integral_const_mul]
  have hb (k : ℕ) : n * (exp (-(t * ((k : ℝ) / n))) * ((k : ℝ) / n) ^ 2) ≤ (k : ℝ) / t := by
    let y := (k : ℝ) / n
    have hy : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hn'.le
    have hle : t * y / exp (t * y) ≤ 1 :=
      (div_le_one (exp_pos _)).2 (by linarith [add_one_le_exp (t * y)])
    have he := mul_le_mul_of_nonneg_right hle (mul_nonneg hn'.le hy)
    change n * (exp (-(t * y)) * y ^ 2) ≤ (k : ℝ) / t
    rw [exp_neg, le_div_iff₀ ht]
    rw [show (k : ℝ) = (n : ℝ) * y by dsimp [y]; field_simp]
    rw [one_mul, div_eq_mul_inv] at he
    linarith only [he]
  have hi := (hm.1.div_const t).mono' measurable_from_nat.aestronglyMeasurable (ae_of_all _ fun k =>
    (Real.norm_of_nonneg (mul_nonneg hn'.le (mul_nonneg (exp_pos _).le
      (sq_nonneg _)))).trans_le (hb k))
  exact (integral_mono hi (hm.1.div_const t) hb).trans_eq (by rw [integral_div, hm.2])

/-- Limits of the unmarked and size-weighted count transforms at one. -/
public theorem count_limits (b : Measure ℕ) [IsProbabilityMeasure b]
    (hb : Integrable (fun i : ℕ => (i : ℝ)) b) {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Icc (0 : ℝ) 1)
    (h : Tendsto q atTop (𝓝 1)) : Tendsto (fun n => pgf id b (q n)) atTop (𝓝 1) ∧
      Tendsto (fun n => markedCount b (q n)) atTop (𝓝 (∫ i : ℕ, (i : ℝ) ∂b)) := by
  constructor
  · have hh := tendsto_integral_of_dominated_convergence (μ := b) (F := fun n (i : ℕ) => q n ^ i)
      (f := fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => measurable_from_nat.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun i => (Real.norm_of_nonneg
        (pow_nonneg (hq n).1 i)).trans_le
        (pow_le_one₀ (hq n).1 (hq n).2)) (ae_of_all _ fun i => by simpa using h.pow i)
    simpa only [integral_const, probReal_univ, one_smul, pgf, id_eq] using hh
  · unfold markedCount
    apply tendsto_integral_of_dominated_convergence (fun i : ℕ => (i : ℝ))
    · exact fun _ => measurable_from_nat.aestronglyMeasurable
    · exact hb
    · exact fun n => ae_of_all _ fun i =>
        (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hq n).1 i) (Nat.cast_nonneg i))).trans_le
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (hq n).1 (hq n).2))
    · exact ae_of_all _ fun i => by simpa using (h.pow i).mul_const (i : ℝ)

private theorem age_sq_integral {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (∫ u, 2 * r ^ 2 * u / (r + t * u) ^ 3 ∂unitVol) = r / (r + t) ^ 2 := by
  let f (u : ℝ) := r * u ^ 2 / (r + t * u) ^ 2
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : HasDerivAt f (2 * r ^ 2 * u / (r + t * u) ^ 3) u := by
    have hn : r + t * u ≠ 0 := (add_pos_of_pos_of_nonneg hr (mul_nonneg ht.le hu.1)).ne'
    have hh := (((hasDerivAt_id u).pow 2).const_mul r).div
      ((((hasDerivAt_id u).const_mul t).const_add r).pow 2) (pow_ne_zero 2 hn)
    convert hh using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      field_simp [hn]; ring
  change (∫ u in Ioc (0 : ℝ) 1, _) = _
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa only [uIcc_of_le zero_le_one] using
      hd) ?_]
  · simp [f]
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun u hu => pow_ne_zero _ (add_pos_of_pos_of_nonneg hr (mul_nonneg ht.le hu.1)).ne'

/-- Sum over the post-cut immigration cohorts of the single marked moment divided by the
cohort's normalizer. The age-zero endpoint requires no asymptotic survival estimate. -/
public theorem tendsto_immigrant_squared_sum (p b : Measure ℕ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure b] (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1)
    (hv : 0 < Var[fun i : ℕ => (i : ℝ); p]) (hb : Integrable (fun i : ℕ => (i : ℝ)) b)
    {t : ℝ} (ht : 0 < t) :
    let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      let q := founderFactor p n t j
      (markedCount b q / pgf id b q) * (founderSquare p n t j / q)) atTop
      (𝓝 ((∫ i : ℕ, (i : ℝ) ∂b) * (r / (r + t) ^ 2))) := by
  let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
  have hr : 0 < r := div_pos (by norm_num) hv
  let q (n j : ℕ) := founderFactor p n t j
  let g (n j : ℕ) := pgf id b (q n j)
  let a (n j : ℕ) := markedCount b (q n j) / g n j * (founderSquare p n t j / q n j)
  have hq (n j) : q n j ∈ Icc (0 : ℝ) 1 := by
    simpa only [q, factor_eq p ht.le] using iterate_pgf_mem_Icc p j (arg_bounds ht.le n)
  have hβ : 0 ≤ beta b := integral_nonneg (fun i => Nat.cast_nonneg i)
  have hp (n j) : 0 ≤ markedCount b (q n j) := integral_nonneg (μ :=
    b) fun i => mul_nonneg (pow_nonneg (hq n j).1 i) (Nat.cast_nonneg i)
  have hbound (n j) : markedCount b (q n j) ≤ beta b :=
    integral_mono_of_nonneg (ae_of_all _ fun i => mul_nonneg (pow_nonneg (hq n j).1 i)
      (Nat.cast_nonneg i)) hb
      (ae_of_all _ fun i => mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀
        (hq n j).1 (hq n j).2))
  have hB : ∀ᶠ n : ℕ in atTop, ∀ j, |n * a n j| ≤ 4 * beta b / t := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 * t),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 * beta b * t),
      eventually_gt_atTop 0] with n hn1 hn2 hn j
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨hdf, hsq, hsqle⟩ := factor_bounds p hc ht n j hn
    have hqle : t / n < 1 / 2 := (div_lt_iff₀ hn').2 (by linarith)
    have hq' : 1 / 2 ≤ q n j := by change 1 - q n j ≤ _ at hdf; linarith
    have hg := (pgf_deficit_le b hb (hq n j)).trans (mul_le_mul_of_nonneg_left hdf hβ)
    rw [← mul_div_assoc, le_div_iff₀ hn'] at hg
    have hg' : 1 / 2 ≤ g n j := by change (1 - g n j) * n ≤ _ at hg; nlinarith only [hg, hn2]
    have h1 : (markedCount b (q n j)) / g n j ≤ 2 * beta b := (div_le_iff₀ (by linarith)).2
      ((hbound n j).trans (by nlinarith [mul_nonneg hβ (sub_nonneg.mpr hg')]))
    have h2 : ((n : ℝ) * founderSquare p n t j) / q n j ≤ 2 / t := (div_le_iff₀ (by linarith)).2
      (hsqle.trans (by apply (div_le_iff₀ ht).2; field_simp; linarith))
    rw [show (n : ℝ) * a n j = (markedCount b (q n j) / g n j) *
      ((n * founderSquare p n t j) / q n j) by dsimp [a]; ring,
      abs_of_nonneg (mul_nonneg (div_nonneg (hp ..) (by linarith)) (div_nonneg
        (mul_nonneg hn'.le hsq) (hq ..).1))]
    exact (mul_le_mul h1 h2 (div_nonneg (mul_nonneg hn'.le hsq) (hq ..).1)
      (by positivity)).trans_eq (by ring)
  have hlim (u : ℝ) (hu : 0 < u) : Tendsto (fun n : ℕ => n * a n (mesh n u)) atTop
      (𝓝 (beta b * (2 * r ^ 2 * u / (r + t * u) ^ 3))) := by
    let j (n : ℕ) := mesh n u
    have hm : Tendsto (fun n : ℕ => (j n : ℝ) / n) atTop (𝓝 u) :=
      (tendsto_nat_floor_mul_div_atTop hu.le).comp tendsto_natCast_atTop_atTop
    obtain ⟨h0, h2⟩ := tendsto_founder_laplace_factors p hc hv hu ht hm
    have hz : Tendsto (fun n => q n (j n)) atTop (𝓝 1) := by
      have h' := h0.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      have H := h'.const_sub 1
      rw [sub_zero] at H
      apply H.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'), ← founder_deficit p ht.le,
        sub_sub_cancel, ← factor_eq p ht.le]
    obtain ⟨hg, hc'⟩ := count_limits b hb (fun n => hq n (j n)) hz
    have H := (hc'.div hg one_ne_zero).mul (h2.div hz one_ne_zero)
    simp only [div_one] at H
    apply H.congr
    intro n
    change markedCount b (q n (j n)) / g n (j n) * (n * founderSquare p n t (j n) / q n
      (j n)) = n * a n (j n)
    unfold a; ring
  have hT := tendsto_integral_filter_of_dominated_convergence (μ := unitVol)
    (F := fun (n : ℕ) u => (n : ℝ) * a n (mesh n u)) (f :=
      fun u => beta b * (2 * r ^ 2 * u / (r + t * u) ^ 3))
    (fun _ => 4 * beta b / t) (.of_forall (fun n => (measurable_const.mul
      ((measurable_from_nat (f := a n)).comp (by unfold mesh; fun_prop))).aestronglyMeasurable))
    (hB.mono fun n hn => ae_of_all _ fun x => hn _) (integrableOn_const (hs := by
      simp [Real.volume_Ioc]))
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hlim u hu.1)
  rw [integral_const_mul, age_sq_integral hr ht] at hT
  apply hT.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [integral_const_mul, mesh_sum hn.ne', ← mul_div_assoc,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Product including the oldest possible founder cohort as well as the `n` younger ones. -/
public theorem tendsto_all_cohort_laplace_product (p b : Measure ℕ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure b] (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1)
    (hv : 0 < Var[fun i : ℕ => (i : ℝ); p]) (hb : Integrable (fun i : ℕ => (i : ℝ)) b)
    {t : ℝ} (ht : 0 < t) :
    let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
    Tendsto (fun n : ℕ => ∏ j ∈ Finset.range (n + 1), pgf id b ((pgf id p)^[j] (exp
      (-t / n)))) atTop
      (𝓝 (((r + t) / r) ^ (-(r * ∫ i : ℕ, (i : ℝ) ∂b)))) := by
  let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
  have hprod := tendsto_cohort_laplace_product p b hc hv hb ht
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun n hn => (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm)
  have hL := (log_limit p b hc hv hb ht zero_lt_one (m := id) h1).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlast : Tendsto (fun n => log (G p b t n n)) atTop (𝓝 0) := by
    apply hL.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hh := hprod.mul hlast.rexp
  rw [exp_zero, mul_one] at hh
  apply hh.congr'
  filter_upwards [uniform_cohort p b hc hb ht.le] with n hn
  simp only [factor_eq p ht.le, exp_log (hn n).1, Finset.prod_range_succ]

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
