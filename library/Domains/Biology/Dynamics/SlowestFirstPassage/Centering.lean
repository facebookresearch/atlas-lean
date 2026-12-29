/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LambertWFunction
public import MathlibExt.Analysis.SpecialFunctions.LambertWPrincipalBranch
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Lambert-W centering of the slowest first-passage times

The lower real Lambert branch, the reference centering `referenceCenter A p N`, its logarithmic
asymptotics, and the consequences of an admissible centering for the survival function.
-/

@[expose] public section

namespace WantedExt.Biology.SlowestFirstPassageWanted

open Filter Topology Real

/-- The lower real Lambert branch `W₋₁`: for `-exp (-1) ≤ x < 0`, the unique `y ≤ -1` with
`y * exp y = x`; `0` elsewhere. -/
noncomputable def lowerLambertW (x : ℝ) : ℝ :=
  if hx : -exp (-1) ≤ x ∧ x < 0 then
    (Classical.choose
      (MetaMathlibExt.existsUnique_lambertMap_lower_preimage hx.1 hx.2).exists).val
  else 0

/-- The reference centering: `log (AN)` for `p = 0`, and
`p W₀ ((AN)^(1/p)/p)` or `p W₋₁ ((AN)^(1/p)/p)` for positive or negative `p`, with `W₀` the
principal branch `MetaMathlibExt.lambertW`. -/
noncomputable def referenceCenter (A p : ℝ) (N : ℕ) : ℝ :=
  if p = 0 then log (A * N)
  else if 0 < p then p * MetaMathlibExt.lambertW ((A * N) ^ (1 / p) / p)
  else p * lowerLambertW ((A * N) ^ (1 / p) / p)

-- Real-variable asymptotics behind the six theorems below.

private theorem tendsto_log_sub_log_of_div {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hg : ∀ᶠ a in l, 0 < g a) (h : Tendsto (fun a => f a / g a) l (𝓝 1)) :
    Tendsto (fun a => log (f a) - log (g a)) l (𝓝 0) := by
  have h1 : Tendsto (fun a => log (f a / g a)) l (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp h
    rwa [log_one] at this
  refine h1.congr' ?_
  filter_upwards [hg, h.eventually (lt_mem_nhds one_pos)] with a hga hfg
  have hf : 0 < f a := by
    have := mul_pos hfg hga
    rwa [div_mul_cancel₀ _ hga.ne'] at this
  exact log_div hf.ne' hga.ne'

private theorem tendsto_log_div_self : Tendsto (fun v => log v / v) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  refine h.congr fun v => ?_
  rw [pow_one, one_mul, add_zero]

private theorem tendsto_log_add_mul_log_sub_log (k : ℝ) :
    Tendsto (fun v => log (v + k * log v) - log v) atTop (𝓝 0) := by
  apply tendsto_log_sub_log_of_div (eventually_gt_atTop 0)
  have h1 : Tendsto (fun v => 1 + k * (log v / v)) atTop (𝓝 1) := by
    have := (tendsto_log_div_self.const_mul k).const_add 1
    rwa [mul_zero, add_zero] at this
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  field_simp

private theorem tendsto_log_add_const_sub_log (c : ℝ) :
    Tendsto (fun t => log (t + c) - log t) atTop (𝓝 0) := by
  apply tendsto_log_sub_log_of_div (eventually_gt_atTop 0)
  have h1 : Tendsto (fun t : ℝ => 1 + c / t) atTop (𝓝 1) := by
    have := (tendsto_id.const_div_atTop c).const_add 1
    rwa [add_zero] at this
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp

private theorem lambertW_pos {x : ℝ} (hx : 0 < x) : 0 < MetaMathlibExt.lambertW x := by
  have h := MetaMathlibExt.lambertW_mul_exp (x := x) (by linarith [exp_pos (-1)])
  by_contra hw
  nlinarith [exp_pos (MetaMathlibExt.lambertW x), not_lt.1 hw]

private theorem log_eq_lambertW {x : ℝ} (hx : 0 < x) :
    log x = log (MetaMathlibExt.lambertW x) + MetaMathlibExt.lambertW x := by
  have h := MetaMathlibExt.lambertW_mul_exp (x := x) (by linarith [exp_pos (-1)])
  have hw := lambertW_pos hx
  have h' : log (MetaMathlibExt.lambertW x * exp (MetaMathlibExt.lambertW x)) = log x := by
    rw [h]
  rw [log_mul hw.ne' (exp_pos _).ne', log_exp] at h'
  exact h'.symm

private theorem tendsto_lambertW_atTop : Tendsto MetaMathlibExt.lambertW atTop atTop := by
  have h2 : Tendsto (fun x => log x / 2) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const two_pos
  refine tendsto_atTop_mono' atTop ?_ h2
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hw := lambertW_pos hx
  have hmul := MetaMathlibExt.lambertW_mul_exp (x := x) (by linarith [exp_pos (-1)])
  have hle : MetaMathlibExt.lambertW x ≤ exp (MetaMathlibExt.lambertW x) := by
    linarith [add_one_le_exp (MetaMathlibExt.lambertW x)]
  have hx2 : x ≤ exp (2 * MetaMathlibExt.lambertW x) := by
    calc x = MetaMathlibExt.lambertW x * exp (MetaMathlibExt.lambertW x) := hmul.symm
      _ ≤ exp (MetaMathlibExt.lambertW x) * exp (MetaMathlibExt.lambertW x) :=
        mul_le_mul_of_nonneg_right hle (exp_pos _).le
      _ = exp (2 * MetaMathlibExt.lambertW x) := by rw [two_mul, exp_add]
  have := log_le_log hx hx2
  rw [log_exp] at this
  linarith

private theorem tendsto_lambertW_sub :
    Tendsto (fun x => MetaMathlibExt.lambertW x - (log x - log (log x))) atTop (𝓝 0) := by
  refine ((tendsto_log_add_mul_log_sub_log 1).comp tendsto_lambertW_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply, log_eq_lambertW hx]
  ring_nf

private theorem lowerLambertW_spec {x : ℝ} (h1 : -exp (-1) ≤ x) (h0 : x < 0) :
    lowerLambertW x ≤ -1 ∧ lowerLambertW x * exp (lowerLambertW x) = x := by
  have hx : -exp (-1) ≤ x ∧ x < 0 := ⟨h1, h0⟩
  have he := (MetaMathlibExt.existsUnique_lambertMap_lower_preimage hx.1 hx.2).exists
  have hval : lowerLambertW x = (Classical.choose he).val := by
    simp only [lowerLambertW, hx, and_self, dite_true]
  rw [hval, ← MetaMathlibExt.lambertMap_apply]
  exact ⟨(Classical.choose he).2, Classical.choose_spec he⟩

private theorem lowerArg_mem : Set.Ioo (-exp (-1)) 0 ∈ 𝓝[<] (0 : ℝ) :=
  Ioo_mem_nhdsLT (by linarith [exp_pos (-1)])

private theorem tendsto_neg_lowerLambertW :
    Tendsto (fun x => -lowerLambertW x) (𝓝[<] 0) atTop := by
  have hlog : Tendsto (fun x => -log x) (𝓝[<] 0) atTop :=
    tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx))
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [lowerArg_mem] with x hx
  obtain ⟨hw1, hmul⟩ := lowerLambertW_spec hx.1.le hx.2
  have hle : exp (lowerLambertW x) ≤ -x := by nlinarith [exp_pos (lowerLambertW x)]
  have := log_le_log (exp_pos _) hle
  rw [log_exp, log_neg_eq_log] at this
  linarith

private theorem tendsto_lowerLambertW_sub :
    Tendsto (fun x => lowerLambertW x - (log x - log (log x))) (𝓝[<] 0) (𝓝 0) := by
  refine ((tendsto_log_add_mul_log_sub_log (-1)).comp tendsto_neg_lowerLambertW).congr' ?_
  filter_upwards [lowerArg_mem] with x hx
  obtain ⟨hw1, hmul⟩ := lowerLambertW_spec hx.1.le hx.2
  have hw0 : lowerLambertW x ≠ 0 := by linarith
  have hlog : log x = log (lowerLambertW x) + lowerLambertW x := by
    have h' : log (lowerLambertW x * exp (lowerLambertW x)) = log x := by rw [hmul]
    rw [log_mul hw0 (exp_pos _).ne', log_exp] at h'
    exact h'.symm
  have hneg : -lowerLambertW x + -1 * log (-lowerLambertW x) =
      -(log (lowerLambertW x) + lowerLambertW x) := by
    rw [log_neg_eq_log]; ring
  rw [Function.comp_apply, hneg, log_neg_eq_log, log_neg_eq_log, hlog]
  ring

private theorem tendsto_arg_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun u : ℝ => u ^ (1 / p) / p) atTop atTop :=
  (tendsto_rpow_atTop (one_div_pos.2 hp)).atTop_div_const hp

private theorem tendsto_arg_neg {p : ℝ} (hp : p < 0) :
    Tendsto (fun u : ℝ => u ^ (1 / p) / p) atTop (𝓝[<] 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ (1 / p)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := -(1 / p)) (by linarith [one_div_neg.2 hp])
    rwa [neg_neg] at this
  have h2 := h1.div_const p
  rw [zero_div] at h2
  refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with u hu
  exact div_neg_of_pos_of_neg (rpow_pos_of_pos hu _) hp

private theorem log_arg {p u : ℝ} (hp : p ≠ 0) (hu : 0 < u) :
    log (u ^ (1 / p) / p) = log u / p - log p := by
  rw [log_div (rpow_pos_of_pos hu _).ne' hp, log_rpow hu]
  ring

private theorem assemble_abs {p : ℝ} (hp : p ≠ 0) (Λ : ℝ → ℝ)
    (hΛ : Tendsto (fun u : ℝ => Λ (u ^ (1 / p) / p) -
      (log (u ^ (1 / p) / p) - log (log (u ^ (1 / p) / p)))) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ => log u - p * log (log (u ^ (1 / p) / p)) - p * log p -
      p * Λ (u ^ (1 / p) / p)) atTop (𝓝 0) := by
  have h := hΛ.const_mul (-p)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [log_arg hp hu]
  field_simp
  ring

private theorem assemble_log {p : ℝ} (hp : p ≠ 0) (Λ : ℝ → ℝ)
    (hΛ : Tendsto (fun u : ℝ => Λ (u ^ (1 / p) / p) -
      (log (u ^ (1 / p) / p) - log (log (u ^ (1 / p) / p)))) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ => log u - p * log (log u) - p * Λ (u ^ (1 / p) / p)) atTop
      (𝓝 0) := by
  have h2 := ((tendsto_log_add_const_sub_log (-(p * log p))).comp
    Real.tendsto_log_atTop).const_mul p
  rw [mul_zero] at h2
  have h3 := (assemble_abs hp Λ hΛ).add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_gt_atTop (p * log p)] with u hu hlu
  have hmul' : p * (log u / p - log p) = log u + -(p * log p) := by
    field_simp
    ring
  have hne : log u / p - log p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul'
    linarith
  have hmul : log p + log (log u / p - log p) = log (log u + -(p * log p)) := by
    rw [← log_mul hp hne, hmul']
  rw [Function.comp_apply, log_arg hp hu]
  linear_combination -p * hmul

private theorem lam_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun u : ℝ => MetaMathlibExt.lambertW (u ^ (1 / p) / p) -
      (log (u ^ (1 / p) / p) - log (log (u ^ (1 / p) / p)))) atTop (𝓝 0) :=
  tendsto_lambertW_sub.comp (tendsto_arg_pos hp)

private theorem lam_neg {p : ℝ} (hp : p < 0) :
    Tendsto (fun u : ℝ => lowerLambertW (u ^ (1 / p) / p) -
      (log (u ^ (1 / p) / p) - log (log (u ^ (1 / p) / p)))) atTop (𝓝 0) :=
  tendsto_lowerLambertW_sub.comp (tendsto_arg_neg hp)

private theorem tendsto_mul_natCast {A : ℝ} (hA : 0 < A) :
    Tendsto (fun N : ℕ => A * (N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop hA

theorem lowerArg_eventually (A p : ℝ) (hA : 0 < A) (hp : p < 0) :
    ∀ᶠ N : ℕ in atTop, -exp (-1) < (A * N) ^ (1 / p) / p ∧ (A * N) ^ (1 / p) / p < 0 := by
  exact ((tendsto_arg_neg hp).comp (tendsto_mul_natCast hA)).eventually lowerArg_mem

theorem exp_one_lt_eventually (A : ℝ) (hA : 0 < A) : ∀ᶠ N : ℕ in atTop, exp 1 < A * N := by
  exact (tendsto_mul_natCast hA).eventually_gt_atTop (exp 1)

theorem tendsto_logCenter_sub_referenceCenter (A p : ℝ) (hA : 0 < A) :
    Tendsto (fun N : ℕ => log (A * N) - p * log (log (A * N)) - referenceCenter A p N) atTop
      (𝓝 0) := by
  have hu := tendsto_mul_natCast hA
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · refine ((assemble_log hp.ne lowerLambertW (lam_neg hp)).comp hu).congr fun N => ?_
    simp [referenceCenter, hp.ne, not_lt.2 hp.le]
  · refine tendsto_const_nhds.congr fun N => ?_
    simp [referenceCenter]
  · refine ((assemble_log hp.ne' _ (lam_pos hp)).comp hu).congr fun N => ?_
    simp [referenceCenter, hp.ne', hp]

theorem tendsto_absCenter_sub_referenceCenter (A p : ℝ) (hA : 0 < A) (hp : p ≠ 0) :
    Tendsto (fun N : ℕ => log (A * N) -
      p * log (abs (log (abs ((A * N) ^ (1 / p) / p)))) - p * log (abs p) -
        referenceCenter A p N) atTop (𝓝 0) := by
  have hu := tendsto_mul_natCast hA
  simp only [log_abs]
  rcases hp.lt_or_gt with hp' | hp'
  · refine ((assemble_abs hp lowerLambertW (lam_neg hp')).comp hu).congr fun N => ?_
    simp [referenceCenter, hp, not_lt.2 hp'.le]
  · refine ((assemble_abs hp _ (lam_pos hp')).comp hu).congr fun N => ?_
    simp [referenceCenter, hp, hp']

private theorem admissible_aux (A p : ℝ) (hA : 0 < A) (b : ℕ → ℝ)
    (hb : Tendsto (fun N => b N - referenceCenter A p N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => b N / log (A * N)) atTop (𝓝 1) ∧
      Tendsto (fun N : ℕ => log (A * N) - p * log (b N) - b N) atTop (𝓝 0) := by
  have hL : Tendsto (fun N : ℕ => log (A * N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_mul_natCast hA)
  have hd : Tendsto (fun N : ℕ => b N - (log (A * N) - p * log (log (A * N)))) atTop
      (𝓝 0) := by
    have h := hb.sub (tendsto_logCenter_sub_referenceCenter A p hA)
    rw [sub_zero] at h
    refine h.congr fun N => ?_
    ring
  have hlL : Tendsto (fun N : ℕ => log (log (A * N)) / log (A * N)) atTop (𝓝 0) :=
    tendsto_log_div_self.comp hL
  have hratio : Tendsto (fun N : ℕ => b N / log (A * N)) atTop (𝓝 1) := by
    have h := ((hd.div_atTop hL).sub (hlL.const_mul p)).const_add 1
    rw [mul_zero, sub_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with N hN
    field_simp
    ring
  refine ⟨hratio, ?_⟩
  have hlog := tendsto_log_sub_log_of_div (hL.eventually_gt_atTop 0) hratio
  have h := hd.neg.add (hlog.const_mul (-p))
  rw [neg_zero, mul_zero, add_zero] at h
  refine h.congr fun N => ?_
  ring

theorem tendsto_admissible (A p : ℝ) (hA : 0 < A) (b : ℕ → ℝ)
    (hb : Tendsto (fun N => b N - referenceCenter A p N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => A * N * (b N) ^ (-p) * exp (-b N)) atTop (𝓝 1) := by
  obtain ⟨hratio, hexp⟩ := admissible_aux A p hA b hb
  have hu := tendsto_mul_natCast hA
  have hL : Tendsto (fun N : ℕ => log (A * N)) atTop atTop :=
    Real.tendsto_log_atTop.comp hu
  have h := (continuous_exp.tendsto 0).comp hexp
  rw [exp_zero] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0, hratio.eventually (lt_mem_nhds one_pos),
    hL.eventually_gt_atTop 0] with N hAN hbL hL
  have hbpos : 0 < b N := by
    have := mul_pos hbL hL
    rwa [div_mul_cancel₀ _ hL.ne'] at this
  have heq : A * N * b N ^ (-p) * exp (-b N) =
      exp (log (A * N) + log (b N) * (-p) + -b N) := by
    rw [exp_add, exp_add, exp_log hAN, rpow_def_of_pos hbpos]
  rw [Function.comp_apply, heq]
  congr 1
  ring

theorem tendsto_mul_survival (A rate p : ℝ) (hA : 0 < A) (hRate : 0 < rate) (S : ℝ → ℝ)
    (htail : Asymptotics.IsEquivalent atTop S
      (fun t : ℝ => A * (rate * t) ^ (-p) * exp (-rate * t)))
    (b : ℕ → ℝ) (hb : Tendsto (fun N => b N - referenceCenter A p N) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * S ((y + b N) / rate)) atTop (𝓝 (exp (-y))) := by
  obtain ⟨hratio, -⟩ := admissible_aux A p hA b hb
  have hadm := tendsto_admissible A p hA b hb
  have hL : Tendsto (fun N : ℕ => log (A * N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_mul_natCast hA)
  have hbt : Tendsto b atTop atTop := by
    refine (hL.atTop_mul_pos one_pos hratio).congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with N hN
    field_simp
  have ht : Tendsto (fun N => (y + b N) / rate) atTop atTop :=
    (tendsto_atTop_add_const_left _ y hbt).atTop_div_const hRate
  have hequiv : Asymptotics.IsEquivalent atTop
      (fun N : ℕ => (N : ℝ) * S ((y + b N) / rate))
      (fun N : ℕ => (N : ℝ) * (A * (rate * ((y + b N) / rate)) ^ (-p) *
        exp (-rate * ((y + b N) / rate)))) :=
    Asymptotics.IsEquivalent.refl.mul (htail.comp_tendsto ht)
  refine hequiv.symm.tendsto_nhds ?_
  have hq : Tendsto (fun N => ((y + b N) / b N) ^ (-p)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N => (y + b N) / b N) atTop (𝓝 1) := by
      have h := (hbt.const_div_atTop y).const_add 1
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [hbt.eventually_gt_atTop 0] with N hN
      field_simp
      ring
    have h2 := h1.rpow_const (p := -p) (Or.inl one_ne_zero)
    rwa [one_rpow] at h2
  have hlim := (hadm.const_mul (exp (-y))).mul hq
  rw [mul_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hbt.eventually_gt_atTop (max 0 (-y))] with N hN
  have hb0 : 0 < b N := lt_of_le_of_lt (le_max_left _ _) hN
  have hyb : 0 < y + b N := by linarith [le_max_right 0 (-y)]
  have h1 : rate * ((y + b N) / rate) = y + b N := by field_simp
  have h2 : -rate * ((y + b N) / rate) = -y + -b N := by field_simp; ring
  have hbp : b N ^ (-p) ≠ 0 := (rpow_pos_of_pos hb0 _).ne'
  rw [h1, h2, exp_add, div_rpow hyb.le hb0.le]
  field_simp

end WantedExt.Biology.SlowestFirstPassageWanted
