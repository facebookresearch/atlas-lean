/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannTail
public import MathlibExt.Analysis.PDE.NeumannGraph

/-!
# Estimates on final intervals

Bound the squared norm of a later integral by the time mass times the
integral of the squared norm. A nonnegative integrable energy whose later
integral is bounded by a fixed multiple of its twice integrated value
vanishes in integral by induction on short intervals.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ν : Measure ℝ} [IsFiniteMeasure ν]

private theorem square_bound {f : ℝ → H} (hf : MemLp f 2 ν) :
    ‖∫ s, f s ∂ν‖ ^ 2 ≤ ν.real univ * ∫ s, ‖f s‖ ^ 2 ∂ν := by
  have hg : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ν := memLp_const 1
  have he := abs_real_inner_le_norm (hg.toLp _) (hf.norm.toLp _)
  have hb := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    pairing hg.coeFn_toLp hg.coeFn_toLp, pairing hf.norm.coeFn_toLp hf.norm.coeFn_toLp,
    pairing hg.coeFn_toLp hf.norm.coeFn_toLp] at hb
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans ?_
  simpa only [one_mul, integral_const, smul_eq_mul, mul_one, sq_abs, ← sq, one_pow] using hb

/-- For a finite time measure and a square-integrable field in a real inner
product space, the squared norm of the later integral is at most the total
time mass times the later integral of the squared norm. -/
public theorem later_norm_sq {f : ℝ → H} (hf : MemLp f 2 ν) (a : ℝ) :
    ‖later ν f a‖ ^ 2 ≤ ν.real univ * later ν (fun s => ‖f s‖ ^ 2) a := by
  refine (square_bound (hf.restrict (s := Ioi a))).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
  rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter]
  exact measureReal_mono (subset_univ _)

variable {T : ℝ}

local notation "I" => Ioo (0 : ℝ) T
local notation "μ" => Measure.restrict volume I

/-- A real integrable function has an integrable later integral for a finite
time measure, by `inner_later_integrable` with the constant unit field. -/
public theorem later_integrable {f : ℝ → ℝ} (hf : Integrable f ν) :
    Integrable (later ν f) ν := by
  simpa using inner_later_integrable (integrable_const (1 : ℝ)) hf

private theorem short {f : ℝ → ℝ} (hf : Integrable f μ) (hp : ∀ t, 0 ≤ f t)
    {a δ : ℝ} (hδ : 0 < δ) (hz : later μ f (a + δ) = 0) :
    later μ (later μ f) a ≤ δ * later μ f a := by
  have hn : ∀ t, 0 ≤ later μ f t := fun _ => integral_nonneg hp
  have hm : Antitone (later μ f) := fun _ _ h =>
    setIntegral_mono_set hf.integrableOn (.of_forall hp) (.of_forall (Ioi_subset_Ioi h))
  have he : later μ (later μ f) a = ∫ t in Ioc a (a + δ), later μ f t ∂μ := by
    unfold later
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic (a + δ)),
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    intro t ht
    exact le_antisymm ((hm (le_of_not_ge ht)).trans_eq hz) (hn t)
  rw [he]
  refine (setIntegral_mono_on (later_integrable hf).integrableOn
    (integrable_const (later μ f a)) measurableSet_Ioc (fun t ht => hm ht.1.le)).trans ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_restrict_apply measurableSet_Ioc]
  refine mul_le_mul_of_nonneg_right ?_ (hn a)
  refine (measureReal_mono inter_subset_left measure_Ioc_lt_top.ne).trans ?_
  rw [Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left hδ.le]

/-- If the energy on every final interval is bounded by a common nonnegative
multiple of the integral there of the remaining energy, then the whole integral
of the nonnegative integrable energy is zero. -/
public theorem integral_eq_zero_of_later_le {f : ℝ → ℝ} (hf : Integrable f μ)
    (hp : ∀ t, 0 ≤ f t) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ a, later μ f a ≤ K * later μ (later μ f) a) :
    (∫ t in I, f t) = 0 := by
  let δ := (K + 1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hk : K * δ < 1 := by
    have h' : (K + 1) * δ = 1 := mul_inv_cancel₀ (by positivity)
    linarith
  have hz (n : ℕ) : later μ f (T - n * δ) = 0 := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, sub_zero]
      apply setIntegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact fun h => (lt_asymm ht.2 h).elim
    | succ n ih =>
      let a := T - (↑(n + 1) : ℝ) * δ
      have ha : a + δ = T - n * δ := by unfold a; push_cast; ring
      have hh := (h a).trans (mul_le_mul_of_nonneg_left
        (short hf hp hδ (ha ▸ ih : later μ f (a + δ) = 0)) hK)
      rw [← mul_assoc] at hh
      change later μ f a = 0
      refine le_antisymm (le_of_not_gt fun hpos => ?_) (integral_nonneg hp)
      exact (lt_irrefl _ (hh.trans_lt (mul_lt_of_lt_one_left hpos hk)))
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hn' := (div_lt_iff₀ hδ).mp hn
  refine Eq.trans ?_ (hz n)
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact fun h => (h (show T - n * δ < t by linarith [ht.1])).elim

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
