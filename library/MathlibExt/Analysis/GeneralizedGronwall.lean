/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Generalized Gronwall inequality

* `WantedExt.Analysis.GeneralizedGronwallWanted.generalized_gronwall`
-/

@[expose] public section

namespace WantedExt.Analysis.GeneralizedGronwallWanted

open MeasureTheory Set

section Helpers

private lemma absolutelyContinuous_exp {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (f x)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  have hLip : LipschitzOnWith ⟨Real.exp C, (Real.exp_pos C).le⟩ Real.exp (Iic C) := by
    refine (convex_Iic C).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) ?_
    intro x hx
    change ‖Real.exp x‖ ≤ Real.exp C
    rw [Real.norm_of_nonneg (Real.exp_pos x).le]
    exact Real.exp_le_exp.mpr hx
  exact hLip.comp_absolutelyContinuousOnInterval (fun x hx => le_trans (le_abs_self _) (hC x hx)) hf

private lemma gronwall_at {t : ℝ} (ht : 0 ≤ t) {ψ α β : ℝ → ℝ}
    (hβ : ∀ s ∈ Icc 0 t, 0 ≤ β s)
    (hiβ : IntervalIntegrable β volume 0 t)
    (hiβψ : IntervalIntegrable (fun s => β s * ψ s) volume 0 t)
    (hiα : IntervalIntegrable
      (fun s => α s * β s * Real.exp (∫ r in s..t, β r)) volume 0 t)
    (hψ : ∀ s ∈ Icc 0 t, ψ s ≤ α s + ∫ r in (0 : ℝ)..s, β r * ψ r) :
    (ψ t ≤ α t + ∫ s in (0 : ℝ)..t, α s * β s * Real.exp (∫ r in s..t, β r)) ∧
    ((∀ s ∈ Icc 0 t, α s ≤ α t) → ψ t ≤ α t * Real.exp (∫ s in (0 : ℝ)..t, β s)) := by
  let F (s : ℝ) := ∫ r in (0 : ℝ)..s, β r * ψ r
  let E (s : ℝ) := Real.exp (∫ r in s..t, β r)
  have h0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have ht' : t ∈ uIcc 0 t := right_mem_uIcc
  have hFac : AbsolutelyContinuousOnInterval F 0 t :=
    hiβψ.absolutelyContinuousOnInterval_intervalIntegral h0
  have hEac : AbsolutelyContinuousOnInterval E 0 t := by
    have h := absolutelyContinuous_exp
      (hiβ.absolutelyContinuousOnInterval_intervalIntegral ht').fun_neg
    simpa only [E, ← intervalIntegral.integral_symm t] using h
  have hEd : ∀ᵐ s ∂volume, s ∈ uIcc 0 t →
      HasDerivAt E (-(β s * E s)) s := by
    filter_upwards [hiβ.ae_hasDerivAt_integral] with s hs hs'
    simpa only [E, intervalIntegral.integral_symm t, Pi.neg_apply, mul_neg, mul_comm,
      neg_mul] using
      (hs hs' t ht').neg.exp
  have hEpos (s : ℝ) : 0 < E s := Real.exp_pos _
  have hEt : E t = 1 := by simp [E]
  have hFt : F t ≤ ∫ s in (0 : ℝ)..t, α s * β s * E s := by
    have hEF := (hEac.mul hFac).integral_deriv_eq_sub
    have hle : ∀ᵐ s ∂volume.restrict (Icc 0 t),
        deriv (E * F) s ≤ α s * β s * E s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hEd, hiβψ.ae_hasDerivAt_integral] with s hsE hsF hs
      have hs' : s ∈ uIcc 0 t := by simpa only [uIcc_of_le ht] using hs
      have hsF' : HasDerivAt F (β s * ψ s) s := hsF hs' 0 h0
      rw [((hsE hs').mul hsF').deriv]
      have hdiff : ψ s - F s ≤ α s := sub_le_iff_le_add.mpr (hψ s hs)
      calc
        _ = (ψ s - F s) * (β s * E s) := by ring
        _ ≤ α s * (β s * E s) :=
          mul_le_mul_of_nonneg_right hdiff (mul_nonneg (hβ s hs) (hEpos s).le)
        _ = _ := by ring
    have h := intervalIntegral.integral_mono_ae_restrict ht
      (hEac.mul hFac).intervalIntegrable_deriv hiα hle
    rw [hEF] at h
    simpa only [Pi.mul_apply, hEt, one_mul, F, intervalIntegral.integral_same, mul_zero,
      sub_zero] using h
  have hbound : ψ t ≤ α t + ∫ s in (0 : ℝ)..t, α s * β s * E s :=
    (hψ t ⟨ht, le_rfl⟩).trans (add_le_add_right hFt _)
  refine ⟨hbound, fun hα => ?_⟩
  have hiE : IntervalIntegrable (fun s => β s * E s) volume 0 t :=
    hiβ.mul_continuousOn hEac.continuousOn
  have hmass : (∫ s in (0 : ℝ)..t, β s * E s) = E 0 - 1 := by
    have heq : (∫ s in (0 : ℝ)..t, deriv E s) =
        ∫ s in (0 : ℝ)..t, -(β s * E s) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hEd] with s hs hs'
      exact (hs (uIoc_subset_uIcc hs')).deriv
    rw [hEac.integral_deriv_eq_sub, intervalIntegral.integral_neg, hEt] at heq
    linarith
  calc
    ψ t ≤ α t + ∫ s in (0 : ℝ)..t, α s * β s * E s := hbound
    _ ≤ α t + ∫ s in (0 : ℝ)..t, α t * (β s * E s) := by
      apply add_le_add_right
      apply intervalIntegral.integral_mono_on ht hiα (hiE.const_mul (α t))
      intro s hs
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hα s hs) (mul_nonneg (hβ s hs) (hEpos s).le)
    _ = α t * E 0 := by rw [intervalIntegral.integral_const_mul, hmass]; ring

end Helpers

/-- **Generalized Gronwall inequality.** Let `T` be real and let `ψ`, `α`, and `β` be
real-valued functions on `[0, T]`, with `β ≥ 0`. If
`ψ(t) ≤ α(t) + ∫₀ᵗ β(s) ψ(s) ds`, then
`ψ(t) ≤ α(t) + ∫₀ᵗ α(s) β(s) exp (∫ₛᵗ β(r) dr) ds` for every `t ∈ [0, T]`.
If moreover `α` is nondecreasing on `[0, T]`, then
`ψ(t) ≤ α(t) exp (∫₀ᵗ β(s) ds)` throughout that interval.

The functions are represented by maps `ℝ → ℝ` restricted to `Set.Icc 0 T`.
All integrals are oriented Lebesgue integrals. Finiteness is expressed by
interval integrability of `β` and `β * ψ` on `0..T` and of the weighted outer
integrand on `0..t` for every `t ∈ [0, T]`.

No sign condition on `T` is needed: for `T < 0` the interval `[0, T]` is empty and the
statement is vacuous. The cited lemma assumes `T ≥ 0` and is the special case `0 ≤ T`.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*,
AMS Graduate Studies in Mathematics 140, author's preliminary version,
§2.4, Lemma 2.7, equations (2.34)–(2.36), p. 42; proof on p. 43 and
Problem 2.11, p. 48 (https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf). -/
public theorem generalized_gronwall
    (T : ℝ) (ψ α β : ℝ → ℝ)
    (hβ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ β t)
    (hβ_integrable : IntervalIntegrable β volume 0 T)
    (hβψ_integrable : IntervalIntegrable (fun s => β s * ψ s) volume 0 T)
    (hweighted_integrable : ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable
        (fun s => α s * β s * Real.exp (∫ r in s..t, β r)) volume 0 t)
    (hψ : ∀ t ∈ Set.Icc 0 T, ψ t ≤ α t + ∫ s in (0 : ℝ)..t, β s * ψ s) :
    (∀ t ∈ Set.Icc 0 T,
      ψ t ≤ α t + ∫ s in (0 : ℝ)..t,
        α s * β s * Real.exp (∫ r in s..t, β r)) ∧
    (MonotoneOn α (Set.Icc 0 T) →
      ∀ t ∈ Set.Icc 0 T, ψ t ≤ α t * Real.exp (∫ s in (0 : ℝ)..t, β s))
    := by
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hsub' : uIcc 0 t ⊆ uIcc 0 T := by
      simpa only [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)] using hsub
    exact gronwall_at ht.1 (fun s hs => hβ_nonneg s (hsub hs))
      (hβ_integrable.mono_set hsub') (hβψ_integrable.mono_set hsub')
      (hweighted_integrable t ht) (fun s hs => hψ s (hsub hs))
  exact ⟨fun t ht => (hbound t ht).1, fun hα t ht =>
    (hbound t ht).2 fun s hs => hα ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2⟩

end WantedExt.Analysis.GeneralizedGronwallWanted
