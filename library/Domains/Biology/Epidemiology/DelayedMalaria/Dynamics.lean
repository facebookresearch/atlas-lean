/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.DelayedMalaria.Equilibrium
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total populations and the two infection coordinates -/

@[expose] public section

noncomputable section

open Filter Real Set Topology

namespace Domains.Biology.Epidemiology.DelayedMalaria.Parameters

variable {p : Parameters} {h x : ℝ → State}

/-- The shifted host total, using the susceptible count one lag before the infected count. -/
def shifted (p : Parameters) (x : ℝ → State) (t : ℝ) : ℝ := x (t - p.τ) 0 + x t 1

/-- Along an admissible trajectory the infected vector fraction lies between zero and one. -/
theorem Solution.fraction_mem (hx : p.Solution h x) {t : ℝ} (ht : -p.τ ≤ t) :
    fraction (x t) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hz, hn⟩ := hx.admissible t ht
  exact ⟨div_nonneg (hz 3) hn.le, (div_le_one hn).mpr (le_add_of_nonneg_left (hz 2))⟩

/-- The vector prevalence is continuous on the whole history and its continuation. -/
theorem Solution.fraction_continuous (hx : p.Solution h x) :
    ContinuousOn (fun t => fraction (x t)) (Ici (-p.τ)) :=
  (hx.coord 3 Subset.rfl).div ((hx.coord 2 Subset.rfl).add (hx.coord 3 Subset.rfl))
    fun t ht => (hx.admissible t ht).2.ne'

/-- Right derivative of the total vector count. -/
theorem Solution.total_rate (hx : p.Solution h x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => total (x s)) (p.a - p.n * total (x t)) (Ici t) t := by
  convert! (hx.rate 2 ht).add (hx.rate 3 ht) using 1
  simp [total, field]
  ring

/-- From time `τ` the shifted host total loses the delayed incidence term. -/
theorem Solution.shifted_rate (hx : p.Solution h x) {t : ℝ} (ht : p.τ ≤ t) :
    HasDerivWithinAt (p.shifted x) (p.b - p.m * p.shifted x t) (Ici t) t := by
  have hd := (hx.rate 0 (sub_nonneg.mpr ht)).comp (s := Ici t) (h := fun s => s - p.τ) t
    ((hasDerivAt_id' t).sub_const p.τ).hasDerivWithinAt
    (fun s hs => show t - p.τ ≤ s - p.τ from sub_le_sub (show t ≤ s from hs) le_rfl)
  convert! hd.add (hx.rate 1 (p.hτ.trans ht)) using 1
  simp [shifted, field]
  ring

/-- Right derivative of the infected fraction of vectors. -/
theorem Solution.fraction_rate (hx : p.Solution h x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => fraction (x s))
      (p.k * x t 1 * (1 - fraction (x t)) - p.a / total (x t) * fraction (x t)) (Ici t) t := by
  have hn := (hx.admissible t ((neg_nonpos.mpr p.hτ).trans ht)).2.ne'
  convert! (hx.rate 3 ht).div (hx.total_rate ht) hn using 1
  simp only [fraction, field, Matrix.cons_val, vectorFlow]
  field_simp
  unfold total
  ring

private lemma decay {f : ℝ → ℝ} {a D r : ℝ} (hc : ContinuousOn f (Ici a))
    (hd : ∀ s ≥ a, HasDerivWithinAt f (r * D - r * f s) (Ici s) s) {t : ℝ} (ht : a ≤ t) :
    f t = D + (f a - D) * exp (-(r * (t - a))) := by
  let g (s : ℝ) := (f s - D) * exp (r * (s - a))
  have hg : ContinuousOn g (Icc a t) :=
    ((hc.mono Icc_subset_Ici_self).sub continuousOn_const).mul (by fun_prop)
  have hgd (s) (hs : s ∈ Ico a t) : HasDerivWithinAt g 0 (Ici s) s := by
    convert! ((hd s hs.1).sub_const D).mul
      ((((hasDerivAt_id' s).sub_const a).const_mul r).exp.hasDerivWithinAt) using 1
    ring
  have he := constant_of_has_deriv_right_zero hg hgd t (right_mem_Icc.mpr ht)
  simp only [g, sub_self, mul_zero, exp_zero, mul_one] at he
  rw [exp_neg, ← div_eq_mul_inv, ← sub_eq_iff_eq_add', eq_div_iff (exp_pos _).ne']
  exact he

/-- Exact relaxation of the two totals from times `0` and `τ`, respectively. -/
theorem Solution.totals (hx : p.Solution h x) :
    (∀ t ≥ 0, total (x t) = p.K + (total (x 0) - p.K) * exp (-(p.n * t))) ∧
    ∀ t ≥ p.τ, p.shifted x t = p.H + (p.shifted x p.τ - p.H) * exp (-(p.m * (t - p.τ))) := by
  have sub : Ici 0 ⊆ Ici (-p.τ) := Ici_subset_Ici.mpr (neg_nonpos.mpr p.hτ)
  constructor
  · intro t ht
    have hd (s : ℝ) (hs : 0 ≤ s) := hx.total_rate hs
    simp_rw [← p.recruitment.2] at hd
    simpa only [sub_zero] using decay (f := fun s => total (x s))
      ((hx.coord 2 sub).add (hx.coord 3 sub)) hd ht
  · intro t ht
    have hd (s : ℝ) (hs : p.τ ≤ s) := hx.shifted_rate hs
    simp_rw [← p.recruitment.1] at hd
    refine decay ?_ hd ht
    exact ((hx.coord 0 sub).comp (continuousOn_id.sub continuousOn_const)
      (fun _ hs => sub_nonneg.mpr hs)).add (hx.coord 1 ((Ici_subset_Ici.mpr p.hτ).trans sub))

/-- Both totals converge, hence vector recruitment divided by total count tends to `n`. -/
theorem Solution.limits (hx : p.Solution h x) :
    Tendsto (fun t => total (x t)) atTop (𝓝 p.K) ∧ Tendsto (p.shifted x) atTop (𝓝 p.H) ∧
      Tendsto (fun t => p.a / total (x t)) atTop (𝓝 p.n) := by
  have e := tendsto_exp_neg_atTop_nhds_zero
  have hl : Tendsto (fun t => total (x t)) atTop (𝓝 p.K) := by
    have h₁ := ((e.comp (tendsto_id.const_mul_atTop p.hn)).const_mul
      (total (x 0) - p.K)).const_add p.K
    rw [mul_zero, add_zero] at h₁
    exact h₁.congr' ((eventually_ge_atTop 0).mono fun t ht => (hx.totals.1 t ht).symm)
  refine ⟨hl, ?_, ?_⟩
  · have hs : Tendsto (fun t => t - p.τ) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have h₁ := ((e.comp (hs.const_mul_atTop p.hm)).const_mul
      (p.shifted x p.τ - p.H)).const_add p.H
    rw [mul_zero, add_zero] at h₁
    exact h₁.congr' ((eventually_ge_atTop p.τ).mono fun t ht => (hx.totals.2 t ht).symm)
  · have h₁ := (tendsto_const_nhds (x := p.a)).div hl p.K_pos.ne'
    rwa [show p.a / p.K = p.n from (div_eq_iff p.K_pos.ne').mpr p.recruitment.2.symm] at h₁

end Domains.Biology.Epidemiology.DelayedMalaria.Parameters
