/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Algebra.AffineRecurrence

/-!
# Periodic CTL orbit under impulsive immunostimulant dosing

Without infection the CTL level `C` of the receptor-dependent within-host model decays at rate
`d_c > 0`, and an immunostimulant dose at each time `t_k = kτ`, `k ≥ 1` (period `τ > 0`), raises
it by `ω > 0`:

  `C'(t) = -d_c C(t)` for `t ≠ t_k`,   `C(t_k⁺) = C(t_k⁻) + ω`.

Below `d_c`, `τ` and `ω` are positive unless another range is given; each theorem states the
hypotheses it uses.

The module's solution notion (`IsSolution`) reads this system on `t > 0`: `C` solves the decay
equation on every open interval `(kτ, (k + 1) τ)`, is left-continuous at each dose time, so that
`C(t_k) = C(t_k⁻)`, and has right limit `C(t_k) + ω` there. The initial value is the right limit
`C(0⁺)`, which every solution has. With `q = e^{-d_c τ}`, the function (`periodicSolution`)

  `C̃(t) = ω e^{-d_c (t - t_k)} / (1 - q)` for `t_k < t ≤ t_{k+1}`

is a positive `τ`-periodic solution (`isSolution_periodicSolution`,
`periodicSolution_add_period`, `periodicSolution_pos`), and the only `τ`-periodic one
(`eq_periodicSolution_of_periodic`). It oscillates between `C_min = ω q / (1 - q)`, its value at
each dose time, and `C_max = ω / (1 - q)`, its right limit there
(`periodicSolution_mem_Ico`, `periodicSolution_dose`, `tendsto_periodicSolution_nhdsGT`), and its
average over a period is `ω / (d_c τ)` (`average_periodicSolution`). Every solution satisfies
`C(t) - C̃(t) = (C(0⁺) - C̃(0⁺)) e^{-d_c t}` for `t > 0` (`sub_periodicSolution_eq`), and from
`C(0⁺) = 0` the level after the dose at `t_k` is `ω (1 - e^{-k d_c τ}) / (1 - q)`
(`tendsto_nhdsGT_dose_of_zero`).

## Main definitions

* `IsSolution`: solutions of the impulsive CTL equation on `t > 0`.
* `periodicSolution`: the periodic solution `C̃`.

## Main results

* `isSolution_periodicSolution`, `periodicSolution_add_period`, `periodicSolution_pos`.
* `eq_periodicSolution_of_periodic`: uniqueness among `τ`-periodic solutions.
* `periodicSolution_mem_Ico`, `periodicSolution_dose`, `tendsto_periodicSolution_nhdsGT`,
  `average_periodicSolution`: range, values at and after the doses, and period average.
* `sub_periodicSolution_eq`: convergence of every solution.
* `tendsto_nhdsGT_dose_of_zero`: the post-dose levels starting from no CTLs.

## Proof

On `(kτ, (k + 1) τ)` the derivative of `C(t) e^{d_c (t - kτ)}` vanishes, so `C(t) = p_k
e^{-d_c (t - kτ)}` there and, by left continuity, at `(k + 1) τ`, where `p_k` is the right limit at
`kτ`. The jump gives `p_{k+1} = q p_k + ω`, an affine recurrence
(`MathlibExt.AffineRecurrence.IsAffineRecurrence.eq_fixedPoint_add`), so
`p_k = ω / (1 - q) + q^k (p_0 - ω / (1 - q))`. The periodic solution has `p_k = ω / (1 - q)` for all
`k`, which gives the difference formula, and a periodic difference `c e^{-d_c t}` must vanish.

## References

* [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
  (Section 4, impulsive model (3), Eqs. (18)–(23), Lemma 4 and Eq. (27))][chatterjee2020model]
  (not read; unverified).
-/

namespace Domains.Biology.Epidemiology.ImpulsiveCTLDosing

open Filter Set Topology MeasureTheory

@[expose] public section

/-- **Solutions of the impulsive CTL equation.** With decay rate `d`, dose `ω` and period `τ`,
`C` is a solution on `t > 0` when it solves `C'(t) = -d C(t)` on every open interval
`(kτ, (k + 1) τ)`, `k ∈ ℕ`, between consecutive dose times, and at each dose time `(k + 1) τ` is
left-continuous (`C((k + 1) τ) = C((k + 1) τ⁻)`) with right limit `C((k + 1) τ) + ω`. There is no
dose at `t = 0`; the initial value is the right limit `C(0⁺)`.

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, impulsive model (3) with no infection)][chatterjee2020model] (not read; unverified). -/
structure IsSolution (d ω τ : ℝ) (C : ℝ → ℝ) : Prop where
  /-- Left continuity at the dose times `(k + 1) τ`. -/
  left : ∀ k : ℕ, ContinuousWithinAt C (Iic ((k + 1) * τ)) ((k + 1) * τ)
  /-- Each dose raises the level by `ω`. -/
  jump : ∀ k : ℕ, Tendsto C (𝓝[>] ((k + 1) * τ)) (𝓝 (C ((k + 1) * τ) + ω))
  /-- The decay equation between the doses. -/
  hasDerivAt : ∀ k : ℕ, ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), HasDerivAt C (-(d * C t)) t

/-- **The periodic CTL orbit.** `C̃(t) = ω e^{-d (t - kτ)} / (1 - e^{-d τ})` for
`kτ < t ≤ (k + 1) τ`, where `k = ⌈t / τ⌉ - 1`.

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, Lemma 4 and Eq. (27))][chatterjee2020model] (not read; unverified). -/
noncomputable def periodicSolution (d ω τ t : ℝ) : ℝ :=
  ω * Real.exp (-(d * (t - (⌈t / τ⌉ - 1) * τ))) / (1 - Real.exp (-(d * τ)))

end

variable {d ω τ : ℝ}

private theorem ceil_eq_of_mem_Ioc (hτ : 0 < τ) {k : ℤ} {t : ℝ}
    (ht : t ∈ Ioc (k * τ) ((k + 1) * τ)) : ⌈t / τ⌉ = k + 1 := by
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rw [lt_div_iff₀ hτ]
    linarith [ht.1]
  · rw [div_le_iff₀ hτ]
    exact ht.2

/-- The periodic solution on one period. -/
private theorem periodicSolution_eq (hτ : 0 < τ) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ioc ((k : ℝ) * τ) ((k + 1) * τ)) :
    periodicSolution d ω τ t = ω * Real.exp (-(d * (t - k * τ))) / (1 - Real.exp (-(d * τ))) := by
  have ht' : t ∈ Ioc (((k : ℤ) : ℝ) * τ) ((((k : ℤ) : ℝ) + 1) * τ) := by exact_mod_cast ht
  rw [periodicSolution, ceil_eq_of_mem_Ioc hτ ht']
  push_cast
  ring_nf

/-- Every `t > 0` lies in some `(kτ, (k + 1) τ]`. -/
private theorem exists_nat_mem_Ioc (hτ : 0 < τ) {t : ℝ} (ht : 0 < t) :
    ∃ k : ℕ, t ∈ Ioc ((k : ℝ) * τ) ((k + 1) * τ) := by
  have hx : 0 < t / τ := div_pos ht hτ
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌈t / τ⌉₊ = k + 1 :=
    ⟨⌈t / τ⌉₊ - 1, by have := Nat.ceil_pos.2 hx; omega⟩
  have h1 : t / τ ≤ ((k : ℝ) + 1) := by
    have := Nat.le_ceil (t / τ)
    rw [hk] at this
    exact_mod_cast this
  have h2 : ((k : ℝ) + 1) < t / τ + 1 := by
    have := Nat.ceil_lt_add_one hx.le
    rw [hk] at this
    exact_mod_cast this
  refine ⟨k, ?_, ?_⟩
  · have : (k : ℝ) < t / τ := by linarith
    rwa [lt_div_iff₀ hτ] at this
  · rwa [div_le_iff₀ hτ] at h1

private theorem exp_dose_pos (hd : 0 < d) (hτ : 0 < τ) : 0 < 1 - Real.exp (-(d * τ)) := by
  have : Real.exp (-(d * τ)) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hd hτ))
  linarith

/-- `(e^{-dτ})^k e^{-d (t - kτ)} = e^{-dt}`. -/
private theorem exp_pow_mul_exp (d τ t : ℝ) (k : ℕ) :
    Real.exp (-(d * τ)) ^ k * Real.exp (-(d * (t - k * τ))) = Real.exp (-(d * t)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  ring_nf

/-- **Periodicity.** `C̃(t + τ) = C̃(t)` for every real `t`, when `τ > 0`.

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, Lemma 4)][chatterjee2020model] (not read; unverified). -/
public theorem periodicSolution_add_period (hτ : 0 < τ) (t : ℝ) :
    periodicSolution d ω τ (t + τ) = periodicSolution d ω τ t := by
  have h : (t + τ) / τ = t / τ + 1 := by field_simp
  rw [periodicSolution, periodicSolution, h, Int.ceil_add_one]
  push_cast
  ring_nf

/-- **Positivity.** For `d, ω, τ > 0`, `C̃(t) > 0` for every real `t`.

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, Lemma 4)][chatterjee2020model] (not read; unverified). -/
public theorem periodicSolution_pos (hd : 0 < d) (hω : 0 < ω) (hτ : 0 < τ) (t : ℝ) :
    0 < periodicSolution d ω τ t := by
  rw [periodicSolution]
  have := exp_dose_pos hd hτ
  positivity

/-- **Right limit after a dose.** For `τ > 0` and every `k ∈ ℕ`, `C̃(t) → ω / (1 - e^{-dτ})`
as `t → kτ⁺`: the level `C_max` just after each dose (and `C̃(0⁺)` for `k = 0`).

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, Lemma 4 and Eq. (27))][chatterjee2020model] (not read; unverified). -/
public theorem tendsto_periodicSolution_nhdsGT (hτ : 0 < τ) (k : ℕ) :
    Tendsto (periodicSolution d ω τ) (𝓝[>] ((k : ℝ) * τ))
      (𝓝 (ω / (1 - Real.exp (-(d * τ))))) := by
  set f : ℝ → ℝ := fun s ↦ ω * Real.exp (-(d * (s - k * τ))) / (1 - Real.exp (-(d * τ))) with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hlt : (k : ℝ) * τ < (k + 1) * τ := by nlinarith
  have hlim : Tendsto f (𝓝[>] ((k : ℝ) * τ)) (𝓝 (f (k * τ))) :=
    hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hval : f (k * τ) = ω / (1 - Real.exp (-(d * τ))) := by simp [hf]
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
  exact (periodicSolution_eq hτ (Ioo_subset_Ioc_self hs)).symm

/-- **Value at the dose times.** For `τ > 0` and `k ∈ ℕ`,
`C̃((k + 1) τ) = ω e^{-dτ} / (1 - e^{-dτ})`: the level `C_min` just before each dose.

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, Lemma 4)][chatterjee2020model] (not read; unverified). -/
public theorem periodicSolution_dose (hτ : 0 < τ) (k : ℕ) :
    periodicSolution d ω τ ((k + 1) * τ) =
      ω * Real.exp (-(d * τ)) / (1 - Real.exp (-(d * τ))) := by
  have hlt : (k : ℝ) * τ < (k + 1) * τ := by nlinarith
  rw [periodicSolution_eq hτ ⟨hlt, le_rfl⟩, show ((k : ℝ) + 1) * τ - k * τ = τ by ring]

/-- **Range of the periodic orbit.** For `d, ω, τ > 0` and `t > 0`,
`ω e^{-dτ} / (1 - e^{-dτ}) ≤ C̃(t) < ω / (1 - e^{-dτ})`: `C̃` oscillates between `C_min` and
`C_max`.

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, Lemma 4)][chatterjee2020model] (not read; unverified). -/
public theorem periodicSolution_mem_Ico (hd : 0 < d) (hω : 0 < ω) (hτ : 0 < τ) {t : ℝ}
    (ht : 0 < t) :
    periodicSolution d ω τ t ∈
      Ico (ω * Real.exp (-(d * τ)) / (1 - Real.exp (-(d * τ))))
        (ω / (1 - Real.exp (-(d * τ)))) := by
  obtain ⟨k, hk⟩ := exists_nat_mem_Ioc hτ ht
  rw [periodicSolution_eq hτ hk]
  have h1 := exp_dose_pos hd hτ
  have hs : 0 < t - k * τ := by linarith [hk.1]
  have hs' : t - k * τ ≤ τ := by linarith [hk.2]
  have he1 : Real.exp (-(d * (t - k * τ))) < 1 :=
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hd hs))
  have he2 : Real.exp (-(d * τ)) ≤ Real.exp (-(d * (t - k * τ))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hs' hd.le))
  constructor
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he2 hω.le) h1.le
  · exact div_lt_div_of_pos_right (by nlinarith) h1

/-- **The periodic orbit solves the impulsive equation.** For `d, τ > 0` and every real `ω`,
`C̃` is a solution (`IsSolution`).

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, Lemma 4)][chatterjee2020model] (not read; unverified). -/
public theorem isSolution_periodicSolution (hd : 0 < d) (hτ : 0 < τ) :
    IsSolution d ω τ (periodicSolution d ω τ) := by
  have h1 := (exp_dose_pos hd hτ).ne'
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k t ht ↦ ?_⟩
  · set f : ℝ → ℝ := fun s ↦ ω * Real.exp (-(d * (s - k * τ))) / (1 - Real.exp (-(d * τ)))
      with hf
    have hfc : Continuous f := by rw [hf]; fun_prop
    have hlt : (k : ℝ) * τ < (k + 1) * τ := by nlinarith
    refine hfc.continuousWithinAt.congr_of_eventuallyEq ?_
      (periodicSolution_eq hτ ⟨hlt, le_rfl⟩)
    filter_upwards [Ioc_mem_nhdsLE hlt] with s hs
    exact periodicSolution_eq hτ hs
  · have h := tendsto_periodicSolution_nhdsGT (d := d) (ω := ω) hτ (k + 1)
    rw [periodicSolution_dose hτ k]
    have hval : ω / (1 - Real.exp (-(d * τ))) =
        ω * Real.exp (-(d * τ)) / (1 - Real.exp (-(d * τ))) + ω := by
      field_simp
      ring
    rw [← hval]
    push_cast at h
    exact h
  · set f : ℝ → ℝ := fun s ↦ ω * Real.exp (-(d * (s - k * τ))) / (1 - Real.exp (-(d * τ)))
      with hf
    have hfd : HasDerivAt f (-(d * f t)) t := by
      have h := ((((hasDerivAt_id t).sub_const ((k : ℝ) * τ)).const_mul d).neg.exp.const_mul
        ω).div_const (1 - Real.exp (-(d * τ)))
      have hv : -(d * f t) =
          ω * (Real.exp (-(d * (t - k * τ))) * -(d * 1)) / (1 - Real.exp (-(d * τ))) := by
        simp only [hf]
        ring
      rw [hv]
      exact h
    have hev : periodicSolution d ω τ =ᶠ[𝓝 t] f := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact periodicSolution_eq hτ (Ioo_subset_Ioc_self hs)
    rw [hev.eq_of_nhds]
    exact hfd.congr_of_eventuallyEq hev

/-- On each period a solution is a decaying exponential, starting from its right limit. -/
private theorem exists_eq_on_Ioc (hτ : 0 < τ) {C : ℝ → ℝ} (hC : IsSolution d ω τ C)
    (k : ℕ) :
    ∃ p : ℝ, Tendsto C (𝓝[>] ((k : ℝ) * τ)) (𝓝 p) ∧
      ∀ t ∈ Ioc ((k : ℝ) * τ) ((k + 1) * τ), C t = p * Real.exp (-(d * (t - k * τ))) := by
  set a : ℝ := k * τ with ha
  set b : ℝ := (k + 1) * τ with hb
  have hab : a < b := by rw [ha, hb]; nlinarith
  set g : ℝ → ℝ := fun t ↦ C t * Real.exp (d * (t - a)) with hg
  have hgd : ∀ t ∈ Ioo a b, HasDerivAt g 0 t := by
    intro t ht
    have h1 := hC.hasDerivAt k t ht
    have h2 := (((hasDerivAt_id t).sub_const a).const_mul d).exp
    have hv : (0 : ℝ) = -(d * C t) * Real.exp (d * (t - a)) +
        C t * (Real.exp (d * (t - a)) * (d * 1)) := by ring
    rw [hv]
    exact h1.mul h2
  set m : ℝ := (a + b) / 2 with hm
  have hmI : m ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hconst : ∀ t ∈ Ioo a b, g t = g m := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hgd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hgd y hy).deriv) ht hmI
  set p := g m with hp
  set f : ℝ → ℝ := fun t ↦ p * Real.exp (-(d * (t - a))) with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hIoo : ∀ t ∈ Ioo a b, C t = f t := by
    intro t ht
    have h := hconst t ht
    simp only [hg] at h
    simp only [hf]
    rw [← h, mul_assoc, ← Real.exp_add, show d * (t - a) + -(d * (t - a)) = 0 by ring,
      Real.exp_zero, mul_one]
  refine ⟨p, ?_, fun t ht ↦ ?_⟩
  · have hlim : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
      hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hfa : f a = p := by simp [hf]
    rw [← hfa]
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with s hs
    exact (hIoo s hs).symm
  · rcases ht.2.lt_or_eq with hlt | heq
    · exact hIoo t ⟨ht.1, hlt⟩
    · rw [heq]
      have hleft := hC.left k
      have h1 : Tendsto C (𝓝[<] b) (𝓝 (C b)) := (hleft.mono Iio_subset_Iic_self).tendsto
      have h2 : Tendsto C (𝓝[<] b) (𝓝 (f b)) := by
        refine (hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hab] with s hs
        exact (hIoo s hs).symm
      exact tendsto_nhds_unique h1 h2

/-- **Every solution differs from the periodic orbit by a decaying exponential.** For `d, τ > 0`
and every solution `C`, the right limit `C(0⁺) = c₀` exists, and for every `t > 0`,
`C(t) - C̃(t) = (c₀ - ω / (1 - e^{-dτ})) e^{-dt}`, where `ω / (1 - e^{-dτ}) = C̃(0⁺)`
(`tendsto_periodicSolution_nhdsGT`).

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, Lemma 4)][chatterjee2020model] (not read; unverified). -/
public theorem sub_periodicSolution_eq (hd : 0 < d) (hτ : 0 < τ) {C : ℝ → ℝ}
    (hC : IsSolution d ω τ C) :
    ∃ c₀ : ℝ, Tendsto C (𝓝[>] 0) (𝓝 c₀) ∧ ∀ t, 0 < t →
      C t - periodicSolution d ω τ t =
        (c₀ - ω / (1 - Real.exp (-(d * τ)))) * Real.exp (-(d * t)) := by
  choose p hp_lim hp_eq using exists_eq_on_Ioc hτ hC
  set q := Real.exp (-(d * τ)) with hq
  have hq1 : q ≠ 1 := (Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hd hτ))).ne
  have h1 := (exp_dose_pos hd hτ).ne'
  have hrec : MathlibExt.AffineRecurrence.IsAffineRecurrence q ω p := by
    intro k
    have hlt : (k : ℝ) * τ < (k + 1) * τ := by nlinarith
    have hend := hp_eq k ((k + 1) * τ) ⟨hlt, le_rfl⟩
    rw [show ((k : ℝ) + 1) * τ - k * τ = τ by ring] at hend
    have hj := hC.jump k
    have hl := hp_lim (k + 1)
    push_cast at hl
    have := tendsto_nhds_unique hl hj
    rw [this, hend]
    ring
  refine ⟨p 0, by simpa using hp_lim 0, fun t ht ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_mem_Ioc hτ ht
  rw [hp_eq k t hk, periodicSolution_eq hτ hk, hrec.eq_fixedPoint_add hq1 k, ← hq,
    ← exp_pow_mul_exp d τ t k, ← hq]
  field_simp
  ring

/-- **Uniqueness of the periodic orbit.** For `d, τ > 0`, every solution `P` that is `τ`-periodic on
`t > 0` (`P(t + τ) = P(t)` for every `t > 0`) equals `C̃` on `t > 0`.

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, Lemma 4)][chatterjee2020model] (not read; unverified). -/
public theorem eq_periodicSolution_of_periodic (hd : 0 < d) (hτ : 0 < τ) {P : ℝ → ℝ}
    (hP : IsSolution d ω τ P) (hper : ∀ t, 0 < t → P (t + τ) = P t) {t : ℝ} (ht : 0 < t) :
    P t = periodicSolution d ω τ t := by
  obtain ⟨c₀, -, hdiff⟩ := sub_periodicSolution_eq hd hτ hP
  set c := c₀ - ω / (1 - Real.exp (-(d * τ))) with hc
  have hc0 : c = 0 := by
    have e1 := hdiff τ hτ
    have e2 := hdiff (τ + τ) (by linarith)
    rw [hper τ hτ, periodicSolution_add_period hτ] at e2
    have hne : Real.exp (-(d * τ)) ≠ Real.exp (-(d * (τ + τ))) := by
      rw [Ne, Real.exp_eq_exp]
      intro h
      nlinarith [mul_pos hd hτ]
    have : c * (Real.exp (-(d * τ)) - Real.exp (-(d * (τ + τ)))) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hne
  have := hdiff t ht
  rw [hc0, zero_mul] at this
  linarith

/-- **Average over a period.** For `d, τ > 0` and every `k ∈ ℕ`,
`(1 / τ) ∫_{kτ}^{(k + 1) τ} C̃ = ω / (d τ)`.

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4)][chatterjee2020model] (not read; unverified). -/
public theorem average_periodicSolution (hd : 0 < d) (hτ : 0 < τ) (k : ℕ) :
    (1 / τ) * ∫ t in ((k : ℝ) * τ)..((k + 1) * τ), periodicSolution d ω τ t = ω / (d * τ) := by
  have h1 := (exp_dose_pos hd hτ).ne'
  have hτ0 := hτ.ne'
  have hlt : (k : ℝ) * τ < (k + 1) * τ := by nlinarith
  set f : ℝ → ℝ := fun s ↦ ω * Real.exp (-(d * (s - k * τ))) / (1 - Real.exp (-(d * τ)))
    with hf
  have hcongr : ∫ t in ((k : ℝ) * τ)..((k + 1) * τ), periodicSolution d ω τ t =
      ∫ t in ((k : ℝ) * τ)..((k + 1) * τ), f t := by
    refine intervalIntegral.integral_congr_Ioo_of_le hlt.le fun t ht ↦ ?_
    exact periodicSolution_eq hτ (Ioo_subset_Ioc_self ht)
  set F : ℝ → ℝ := fun s ↦ -(ω * Real.exp (-(d * (s - k * τ))) / (d * (1 - Real.exp (-(d * τ)))))
    with hF
  have hd0 := hd.ne'
  have hFd : ∀ x ∈ uIcc ((k : ℝ) * τ) ((k + 1) * τ), HasDerivAt F (f x) x := by
    intro x _
    have h := (((((hasDerivAt_id x).sub_const ((k : ℝ) * τ)).const_mul d).neg.exp.const_mul
      ω).div_const (d * (1 - Real.exp (-(d * τ))))).neg
    simp only [id] at h
    have hfx : f x = -(ω * (Real.exp (-(d * (x - k * τ))) * -(d * 1)) /
        (d * (1 - Real.exp (-(d * τ))))) := by
      simp only [hf]
      field_simp
    rw [hfx]
    exact h
  have hfc : Continuous f := by rw [hf]; fun_prop
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hfc.intervalIntegrable _ _)]
  have hF1 : F (((k : ℝ) + 1) * τ) =
      -(ω * Real.exp (-(d * τ)) / (d * (1 - Real.exp (-(d * τ))))) := by
    simp only [hF]
    rw [show ((k : ℝ) + 1) * τ - k * τ = τ by ring]
  have hF0 : F ((k : ℝ) * τ) = -(ω / (d * (1 - Real.exp (-(d * τ))))) := by
    simp only [hF, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  rw [hF1, hF0]
  set q := Real.exp (-(d * τ)) with hq
  field_simp
  ring

/-- **Post-dose levels from no CTLs.** For `d, τ > 0`, if a solution `C` has `C(0⁺) = 0`, then for
every `k ≥ 1` its level just after the dose at `kτ` is
`C(kτ⁺) = ω (1 - e^{-k d τ}) / (1 - e^{-dτ})`. Doses are at `kτ` for `k ≥ 1`, so the dose at `kτ`
is the `k`-th; this is the indexing under which the page's formula for the `k`-th post-dose level
holds, since that formula gives `0`, not `ω`, at `k = 0`.

Source: [A. N. Chatterjee and F. Al Basir, *A model for SARS-CoV-2 infection with treatment*
(Section 4, Lemma 4)][chatterjee2020model] (not read; unverified). -/
public theorem tendsto_nhdsGT_dose_of_zero (hd : 0 < d) (hτ : 0 < τ) {C : ℝ → ℝ}
    (hC : IsSolution d ω τ C) (h0 : Tendsto C (𝓝[>] 0) (𝓝 0)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto C (𝓝[>] ((k : ℝ) * τ))
      (𝓝 (ω * (1 - Real.exp (-(k * d * τ))) / (1 - Real.exp (-(d * τ))))) := by
  obtain ⟨c₀, hc₀, hdiff⟩ := sub_periodicSolution_eq hd hτ hC
  have hc : c₀ = 0 := tendsto_nhds_unique hc₀ h0
  have h1 := (exp_dose_pos hd hτ).ne'
  have hp := tendsto_periodicSolution_nhdsGT (d := d) (ω := ω) hτ k
  have he : Tendsto (fun t ↦ Real.exp (-(d * t))) (𝓝[>] ((k : ℝ) * τ))
      (𝓝 (Real.exp (-(d * (k * τ))))) := by
    have : Continuous fun t : ℝ ↦ Real.exp (-(d * t)) := by fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := hp.add (he.const_mul (c₀ - ω / (1 - Real.exp (-(d * τ)))))
  have hkpos : (0 : ℝ) < k * τ := mul_pos (by exact_mod_cast hk) hτ
  have heq : ∀ᶠ t in 𝓝[>] ((k : ℝ) * τ), periodicSolution d ω τ t +
      (c₀ - ω / (1 - Real.exp (-(d * τ)))) * Real.exp (-(d * t)) = C t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have := hdiff t (hkpos.trans ht)
    linarith
  have hlim := hsum.congr' heq
  convert hlim using 2
  rw [hc, show -((k : ℝ) * d * τ) = -(d * (k * τ)) by ring]
  field_simp
  ring

end Domains.Biology.Epidemiology.ImpulsiveCTLDosing
