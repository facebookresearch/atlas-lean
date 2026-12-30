/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.CriticalYaglom
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Extinction of a block of immigrant cohorts

Suppose offspring have mean one, finite second moment, and `p₀ + p₁ < 1`, and immigration has
finite mean `β`. If `k(n) / n → u < 1`, the product of cohort extinction probabilities over ages
`n - k(n)` through `n` tends to `(1 - u)^(2β / σ²)`, where `σ²` is the offspring variance.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped ProbabilityTheory

private theorem pgf_sub_one_quotient (b : Measure ℕ) [IsProbabilityMeasure b]
    (hb : Integrable (fun j : ℕ => (j : ℝ)) b) {s : ℕ → ℝ}
    (hs : ∀ n, s n ∈ Ico (0 : ℝ) 1) (ht : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun n => (1 - pgf id b (s n)) / (1 - s n)) atTop (𝓝 (∫ j : ℕ, (j : ℝ) ∂b)) := by
  let S (n j : ℕ) := ∑ i ∈ Finset.range j, s n ^ i
  have hbnd (n j : ℕ) : ‖S n j‖ ≤ (j : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hs n).1 i)]
    exact (Finset.sum_le_sum fun i (_ : i ∈ Finset.range j) =>
      pow_le_one₀ (hs n).1 (hs n).2.le).trans_eq
      (by simp)
  have hlim (j : ℕ) : Tendsto (fun n => S n j) atTop (𝓝 (j : ℝ)) := by
    simpa [S] using tendsto_finsetSum (Finset.range j) (fun i _ => ht.pow i)
  have h := tendsto_integral_of_dominated_convergence (μ := b) (F := S) (fun j : ℕ => (j : ℝ))
    (fun _ => measurable_from_nat.aestronglyMeasurable) hb
    (fun n => ae_of_all _ (hbnd n)) (ae_of_all _ hlim)
  apply h.congr
  intro n
  apply (eq_div_iff (sub_pos.mpr (hs n).2).ne').2
  rw [← integral_mul_const]
  simp_rw [show ∀ j, S n j * (1 - s n) = 1 - s n ^ j from geom_sum_mul_neg (s n)]
  have hi : Integrable (fun j : ℕ => s n ^ j) b :=
    integrable_pow_of_abs_le_one (X := id) measurable_id
      (by rw [abs_of_nonneg (hs n).1]; exact (hs n).2.le)
  rw [integral_sub (integrable_const _) hi]
  simp [pgf]

private theorem tendsto_of_scaled_sub_one {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => n * (f n - 1)) atTop (𝓝 a)) : Tendsto f atTop (𝓝 1) := by
  have h' := (h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add_const 1
  simp only [zero_add] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change n * (f n - 1) / (n : ℝ) + 1 = f n
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_add_cancel]

/-- First-order logarithmic asymptotics for factors approaching one. -/
public theorem scaled_log {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => n * (f n - 1)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => n * log (f n)) atTop (𝓝 a) := by
  have hd := Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
  have ht := (continuousAt_dslope_same.2 hd.differentiableAt).tendsto.comp
    (tendsto_of_scaled_sub_one h)
  rw [dslope_same, hd.deriv, inv_one] at ht
  simpa only [Function.comp_def, mul_assoc, ← smul_eq_mul (f _ - 1), sub_smul_dslope,
    log_one, sub_zero, mul_one] using h.mul ht

/-- The immigration PGF maps a small positive survival deficit to a log cohort factor whose
first-order coefficient is minus the immigration mean. -/
public theorem tendsto_scaled_log_cohort (b : Measure ℕ) [IsProbabilityMeasure b]
    (hb : Integrable (fun j : ℕ => (j : ℝ)) b) {z : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hz : ∀ n, 0 ≤ z n) (h : Tendsto (fun n : ℕ => n * (1 - z n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => n * log (pgf id b (z n))) atTop (𝓝 (-(c * ∫ j : ℕ, (j : ℝ) ∂b))) := by
  have he : ∀ᶠ n in atTop, z n ∈ Ico 0 1 := (h.eventually_const_lt hc).mono fun n hn =>
    ⟨hz n, sub_pos.mp (pos_of_mul_pos_right hn (Nat.cast_nonneg n))⟩
  have ht := tendsto_of_scaled_sub_one (f := z) (a := -c) (by
    simpa only [mul_sub, mul_one, neg_sub] using h.neg)
  let z' (n : ℕ) := if z n ∈ Ico 0 1 then z n else 0
  have hze : z' =ᶠ[atTop] z := he.mono fun n hn => ite_eq_left hn
  have hzm (n : ℕ) : z' n ∈ Ico 0 1 := by
    unfold z'
    split
    · assumption
    · norm_num
  have hq := pgf_sub_one_quotient b hb hzm (ht.congr' hze.symm)
  apply scaled_log
  apply (h.mul hq).neg.congr'
  filter_upwards [he, hze] with n hn hzn
  rw [hzn]
  field_simp [(sub_pos.mpr hn.2).ne']
  ring

private theorem scaled_log_step :
    Tendsto (fun n : ℕ => n * (log ((n : ℝ) + 1) - log n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (((n : ℝ) + 1) / n - 1)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
    ring
  apply (scaled_log h).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [log_div (by positivity) (Nat.cast_ne_zero.mpr hn.ne')]

private theorem block_start_tendsto {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 c)) : Tendsto m atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (hm.pos_mul_atTop hc tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

private theorem block_error {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 c)) {e : ℕ → ℝ}
    (he : Tendsto (fun j : ℕ => j * e j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j ∈ Finset.Icc (m n) n, e j) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hd : 0 < ε * (c / 2) := mul_pos hε (half_pos hc)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 he _ hd)
  have hmt := block_start_tendsto hc hm
  filter_upwards [hmt.eventually_ge_atTop J, hmt.eventually_ge_atTop 1,
    hm.eventually_const_lt (half_lt_self hc), eventually_gt_atTop 0] with n hn hm1 hratio hnp
  rw [Real.dist_eq, sub_zero]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hnp
  have hm' : 0 < (m n : ℝ) := by exact_mod_cast (show 0 < m n from hm1)
  have hbound (j : ℕ) (hj : j ∈ Finset.Icc (m n) n) : |e j| ≤ ε * (c / 2) / m n := by
    have hj' := (Finset.mem_Icc.mp hj).1
    have hz := hJ j (hn.trans hj')
    rw [Real.dist_eq, sub_zero, abs_mul, Nat.abs_cast] at hz
    exact (le_div_iff₀ hm').2 <| (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj')
      (abs_nonneg (e j))).trans (by linarith only [hz.le, mul_comm (j : ℝ) |e j|])
  refine (Finset.abs_sum_le_sum_abs ..).trans_lt ?_
  apply (Finset.sum_le_card_nsmul _ _ _ hbound).trans_lt
  rw [nsmul_eq_mul]
  have hcard : (Finset.Icc (m n) n).card ≤ n := by rw [Nat.card_Icc]; omega
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (div_nonneg hd.le hm'.le)).trans_lt
  rw [← mul_div_assoc, div_lt_iff₀ hm']
  have hsmall := (lt_div_iff₀ hn').1 hratio
  nlinarith [mul_lt_mul_of_pos_left hsmall hε]

private theorem block_product {m : ℕ → ℕ} {c γ : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 c)) (hle : ∀ᶠ n in atTop, m n ≤ n)
    {f : ℕ → ℝ} (hf : Tendsto (fun j : ℕ => j * (1 - f j)) atTop (𝓝 γ)) :
    Tendsto (fun n => ∏ j ∈ Finset.Icc (m n) n, f j) atTop (𝓝 (c ^ γ)) := by
  have hf' : Tendsto (fun j : ℕ => j * (f j - 1)) atTop (𝓝 (-γ)) := by
    simpa only [mul_sub, mul_one, neg_sub] using hf.neg
  let D (j : ℕ) := log ((j : ℝ) + 1) - log j
  have herr := block_error hc hm (e := fun j => log (f j) + γ * D j) (by
    have hh := (scaled_log hf').add (scaled_log_step.const_mul γ)
    simpa only [D, mul_one, neg_add_cancel, mul_add, mul_left_comm γ] using hh)
  have hn1 : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    rw [sub_zero] at h
    apply h.congr
    intro n
    field_simp
    ring
  have hr : Tendsto (fun n : ℕ => (m n : ℝ) / (n + 1)) atTop (𝓝 c) := by
    simpa only [mul_one] using (hm.mul hn1).congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'))
  have hlog := (hr.log hc.ne').const_mul γ
  have hmt := block_start_tendsto hc hm
  have hl : Tendsto (fun n => ∑ j ∈ Finset.Icc (m n) n, log (f j)) atTop (𝓝 (γ * log c)) := by
    rw [← zero_add (γ * log c)]
    apply (herr.add hlog).congr'
    filter_upwards [hle, hmt.eventually_gt_atTop 0] with n hn hmp
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, D]
    have htel := Finset.sum_Icc_sub hn (fun j : ℕ => log (j : ℝ))
    simp only [Nat.cast_add_one] at htel
    rw [htel, log_div (Nat.cast_ne_zero.mpr hmp.ne') (by positivity)]
    ring
  rw [Real.rpow_def_of_pos hc, mul_comm (log c)]
  apply hl.rexp.congr'
  have hpos := (tendsto_of_scaled_sub_one hf').eventually_const_lt zero_lt_one
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hpos
  filter_upwards [hmt.eventually_ge_atTop J] with n hn
  rw [exp_sum]
  exact Finset.prod_congr rfl fun j hj => exp_log (hJ j (hn.trans (Finset.mem_Icc.mp hj).1))

/-- Under criticality, the upper mass bound at zero and one forces strictly positive
finite variance. -/
public theorem critical_offspring_variance_pos (p : Measure ℕ) [IsProbabilityMeasure p]
    (hcritical : (∫ j : ℕ, (j : ℝ) ∂p) = 1) (hsecond : Integrable (fun j : ℕ => (j : ℝ) ^ 2) p)
    (h01 : p.real {0} + p.real {1} < 1) : 0 < Var[fun j : ℕ => (j : ℝ); p] := by
  have h2 := (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).2 hsecond
  by_contra! h
  have hz := ae_eq_integral_of_variance_eq_zero h2 (le_antisymm h (variance_nonneg _ _))
  rw [hcritical] at hz
  have hall : ∀ᵐ j ∂p, j ∈ ({1} : Set ℕ) := hz.mono fun j hj => by
    change j = 1
    exact_mod_cast hj
  have hmass := (ae_iff_measure_eq (measurableSet_singleton (1 : ℕ)).nullMeasurableSet).1 hall
  change p {1} = p univ at hmass
  have hone : p.real {1} = 1 := by simp [measureReal_def, hmass]
  linarith [measureReal_nonneg (μ := p) (s := {0})]

/-- The product of cohort extinction probabilities for all immigration dates `0` through `k n`
converges to the power law for a macroscopic cut. A factor at age `j` is the immigration PGF
at the extinction probability of one founder at that age. -/
public theorem tendsto_cohort_extinction_product (p b : Measure ℕ)
    [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (hcritical : (∫ j : ℕ, (j : ℝ) ∂p) = 1) (hsecond : Integrable (fun j : ℕ => (j : ℝ) ^ 2) p)
    (h01 : p.real {0} + p.real {1} < 1) (hb : Integrable (fun j : ℕ => (j : ℝ)) b)
    {k : ℕ → ℕ} {u : ℝ} (hu : u < 1) (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 u)) :
    Tendsto (fun n => ∏ j ∈ Finset.Icc (n - k n) n, pgf id b ((law p j).real {0})) atTop
      (𝓝 ((1 - u) ^ (2 * (∫ j : ℕ, (j : ℝ) ∂b) / ((∫ j : ℕ, (j : ℝ) ^ 2 ∂p) - 1)))) := by
  let a (j : ℕ) := (law p j).real {0}
  have hvar := critical_offspring_variance_pos p hcritical hsecond h01
  obtain ⟨hpos, hsurv⟩ := critical_survival_asymptotic p hcritical hvar
  have hq (j : ℕ) : (law p j).real (Ioi 0) = 1 - a j := by
    have hset : Ioi (0 : ℕ) = ({0} : Set ℕ)ᶜ := by ext i; simp [Nat.pos_iff_ne_zero]
    rw [hset, probReal_compl_eq_one_sub (measurableSet_singleton _)]
  simp_rw [hq] at hpos hsurv
  have ht : Tendsto a atTop (𝓝 1) := tendsto_of_scaled_sub_one (a := -(2 / _)) (by
    simpa only [mul_sub, mul_one, neg_sub] using hsurv.neg)
  have ham (j) : a j ∈ Ico (0 : ℝ) 1 := ⟨measureReal_nonneg, by linarith [hpos j]⟩
  have hmean := pgf_sub_one_quotient b hb ham ht
  have h2 := (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).2 hsecond
  have he : (2 / Var[fun j : ℕ => (j : ℝ); p]) * (∫ j : ℕ, (j : ℝ) ∂b) =
      2 * (∫ j : ℕ, (j : ℝ) ∂b) / ((∫ j : ℕ, (j : ℝ) ^ 2 ∂p) - 1) := by
    rw [variance_eq_sub h2, hcritical, one_pow]
    simp only [Pi.pow_apply]
    ring
  have hm : Tendsto (fun n : ℕ => ((n - k n : ℕ) : ℝ) / n) atTop (𝓝 (1 - u)) := by
    apply (hk.const_sub 1).congr'
    filter_upwards [hk.eventually_lt_const hu, eventually_gt_atTop 0] with n hlt hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hkn : k n ≤ n := by
      exact_mod_cast (show (k n : ℝ) ≤ n by linarith [(div_lt_iff₀ hn').1 hlt])
    rw [Nat.cast_sub hkn, sub_div, div_self hn'.ne']
  apply block_product (sub_pos.mpr hu) hm (.of_forall fun n => Nat.sub_le ..)
  rw [← he]
  apply (hsurv.mul hmean).congr
  intro j
  field_simp [(hpos j).ne']
  rfl

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
