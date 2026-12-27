/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinMiettinen
public import Mathlib.Topology.Algebra.Ring.Real
import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinNoConfounding
import Mathlib.Tactic.Ring

/-!
# Population attributable fraction in one stratum

For a binary exposure, `causalPAF_singleStratum` gives the population and case formulas,
the sharp upper bound by case prevalence for a harmful exposure, and the limiting ratio.
-/

namespace Domains.Biology.StatisticalGenetics.PopulationAttributableFraction

open WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
open Filter
open scoped Topology

private theorem singleStratum_formulas {p r₀ R : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : 0 < r₀) (hR : 0 < R) :
    let paf := causalPAF (fun _ : Unit ↦ 1) (fun _ ↦ p) (fun _ ↦ r₀) (fun _ ↦ R * r₀)
    let pc := casePrevalence (fun _ : Unit ↦ 1) (fun _ ↦ p) (fun _ ↦ r₀) (fun _ ↦ R * r₀)
    paf = levin p R ∧ pc = p * R / (1 + p * (R - 1)) ∧ paf = miettinen pc R := by
  -- The crude risk ratio is not defined by two observed groups at the endpoints.
  rcases hp₀.eq_or_lt with h | hp₀
  · subst p
    simp [causalPAF, observedRisk, casePrevalence, levin, miettinen, hr.ne']
  rcases hp₁.eq_or_lt with h | hp₁
  · subst p
    simp [causalPAF, observedRisk, casePrevalence, levin, miettinen, hR.ne', hr.ne',
      one_sub_div (mul_pos hR hr).ne', ← sub_one_mul, mul_div_mul_right _ _ hr.ne']
  -- Rescale both risks by their sum to apply the probability model, even for arbitrary
  -- positive inputs. This scale cancels in the crude ratio, the PAF and case prevalence.
  let q := r₀ + R * r₀
  have hq : 0 < q := add_pos hr (mul_pos hR hr)
  let w := fun _ : Unit ↦ (1 : ℝ)
  let e := fun _ : Unit ↦ p
  let a := fun _ : Unit ↦ r₀ / q
  let b := fun _ : Unit ↦ R * r₀ / q
  have ha : 0 < r₀ / q := div_pos hr hq
  have hb : 0 < R * r₀ / q := div_pos (mul_pos hR hr) hq
  have ha' : r₀ / q ≤ 1 := (div_le_one hq).2 (le_add_of_nonneg_right (mul_pos hR hr).le)
  have hb' : R * r₀ / q ≤ 1 := (div_le_one hq).2 (le_add_of_nonneg_left hr.le)
  have he : exposurePrevalence w e = p := by simp [exposurePrevalence, w, e]
  have hu : riskUnexposed w e a = r₀ / q := by
    simp only [riskUnexposed, he, w, e, a, Fintype.sum_unique, one_mul]
    exact mul_div_cancel_left₀ _ (sub_pos.mpr hp₁).ne'
  have hx : riskExposed w e b = R * r₀ / q := by
    simp only [riskExposed, he, w, e, b, Fintype.sum_unique, one_mul]
    exact mul_div_cancel_left₀ _ hp₀.ne'
  have hcrude : crudeRR w e a b = R := by
    rw [crudeRR, hu, hx, div_div_div_cancel_right₀ hq.ne', mul_div_cancel_right₀ _ hr.ne']
  have hL := levin_crudeRR_eq_causalPAF w e a b (fun _ ↦ one_pos) (by simp [w])
    (fun _ ↦ hp₀) (fun _ ↦ hp₁) (fun _ ↦ ha.le) (fun _ ↦ ha') (fun _ ↦ hb.le)
    (fun _ ↦ hb') (hu.symm ▸ ha) (by
      simp only [hu, he, w, e, a, Fintype.sum_unique, one_mul]
      exact mul_div_cancel_left₀ _ hp₀.ne')
  have hPc := (levin_eq_miettinen (𝒵 := Unit)).2 w e a b (fun _ ↦ one_pos) (by simp [w])
    (fun _ ↦ hp₀) (fun _ ↦ hp₁) (fun _ ↦ ha.le) (fun _ ↦ ha') (fun _ ↦ hb.le)
    (fun _ ↦ hb') (hx.symm ▸ hb) (hu.symm ▸ ha)
  rw [he, hcrude] at hL hPc
  have hM := (levin_eq_miettinen (𝒵 := Unit)).1 p R hp₀ hp₁ hR
  rw [← hPc] at hM
  rw [show p * R + 1 - p = 1 + p * (R - 1) by ring] at hPc
  have formulas := And.intro hL.symm (And.intro hPc (hL.symm.trans hM))
  simpa only [causalPAF, casePrevalence, observedRisk, w, e, a, b, Fintype.sum_unique, one_mul,
    ← mul_div_assoc, ← add_div, div_div_div_cancel_right₀ hq.ne'] using formulas

/-- **Population attributable fraction.** In a single stratum, let $0 \le p \le 1$ be the
exposure prevalence and let $r_0>0$ and $Rr_0$ be the unexposed and exposed risks, with causal
relative risk $R>0$. Write $r=(1-p)r_0+pRr_0$ for the population risk. The causal fraction
$F=(r-r_0)/r$ is $p(R-1)/(1+p(R-1))$ and also $p_c(R-1)/R$, where the exposure prevalence
among cases is $p_c=pR/(1+p(R-1))$. Both formulas include $p=0$ and $p=1$.

For $R\ge1$, $0\le F\le p_c$, with equality on the right exactly when $p_c=0$.
The quotient $F/p_c$ is asserted only for $p_c>0$ (equivalently $p>0$). It equals $(R-1)/R$,
is strictly below one and tends to one as $R$ tends to infinity. The limit varies $R$ in
the real-valued formulas with fixed $p$ and $r_0$, without an upper bound on $Rr_0$.

Source: derived here from the one-stratum model. -/
public theorem causalPAF_singleStratum {p r₀ R : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : 0 < r₀) (hR : 0 < R) :
    let r := (1 - p) * r₀ + p * R * r₀
    let paf := fun x : ℝ ↦ causalPAF (fun _ : Unit ↦ 1) (fun _ ↦ p) (fun _ ↦ r₀) (fun _ ↦ x * r₀)
    let pc := fun x : ℝ ↦ casePrevalence (fun _ : Unit ↦ 1) (fun _ ↦ p) (fun _ ↦ r₀)
      (fun _ ↦ x * r₀)
    paf R = (r - r₀) / r ∧ paf R = levin p R ∧ pc R = p * R / (1 + p * (R - 1)) ∧
      paf R = miettinen (pc R) R ∧ (0 < pc R ↔ 0 < p) ∧
      (1 ≤ R → 0 ≤ paf R ∧ paf R ≤ pc R ∧ (paf R = pc R ↔ pc R = 0)) ∧
      (0 < pc R → paf R / pc R = (R - 1) / R ∧ paf R / pc R < 1 ∧
        Tendsto (fun x ↦ paf x / pc x) atTop (𝓝 1)) := by
  intro r paf pc
  have hden (x : ℝ) (hx : 0 < x) : 0 < 1 + p * (x - 1) := by
    rw [show 1 + p * (x - 1) = (1 - p) + p * x by ring]
    rcases hp₁.eq_or_lt with h | h
    · simp [h, hx]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hp₀ hx.le)
  have hform (x : ℝ) (hx : 0 < x) :
      paf x = levin p x ∧ pc x = p * x / (1 + p * (x - 1)) ∧ paf x = miettinen (pc x) x :=
    singleStratum_formulas hp₀ hp₁ hr hx
  have hpos (x : ℝ) (hx : 0 < x) : 0 < pc x ↔ 0 < p := by
    rw [(hform x hx).2.1, div_pos_iff_of_pos_right (hden x hx), mul_pos_iff_of_pos_right hx]
  have hratio (x : ℝ) (hx : 0 < x) (hc : 0 < pc x) : paf x / pc x = (x - 1) / x := by
    rw [(hform x hx).2.2, miettinen, mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
  obtain ⟨hL, hc, hM⟩ := hform R hR
  have hlt : (R - 1) / R < 1 := (div_lt_one hR).2 (sub_lt_self R one_pos)
  refine ⟨?_, hL, hc, hM, hpos R hR, ?_, ?_⟩
  · have hr' : 0 < r := by
      rw [show r = (1 + p * (R - 1)) * r₀ by dsimp [r]; ring]
      exact mul_pos (hden R hR) hr
    simp only [paf, causalPAF, observedRisk, Fintype.sum_unique, one_mul, ← mul_assoc,
      add_comm (p * R * r₀), ← one_sub_div hr'.ne', r]
  · intro h
    have hc₀ : 0 ≤ pc R := by rw [hc]; exact div_nonneg (mul_nonneg hp₀ hR.le) (hden R hR).le
    have heq : paf R = pc R * ((R - 1) / R) := hM.trans (mul_div_assoc _ _ _)
    rw [heq]
    refine ⟨mul_nonneg hc₀ (div_nonneg (sub_nonneg.mpr h) hR.le),
      mul_le_of_le_one_right hc₀ hlt.le, ?_⟩
    rcases hc₀.eq_or_lt with hzero | hpos'
    · simp [← hzero]
    simp [(mul_lt_of_lt_one_right hpos' hlt).ne, hpos'.ne']
  · intro h
    refine ⟨hratio R hR h, (hratio R hR h).trans_lt hlt, ?_⟩
    have hlim : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hratio x hx ((hpos x hx).2 ((hpos R hR).1 h)), sub_div, div_self hx.ne', one_div]

end Domains.Biology.StatisticalGenetics.PopulationAttributableFraction
