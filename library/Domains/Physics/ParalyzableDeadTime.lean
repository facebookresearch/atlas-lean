/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Maximum recorded rate of a paralyzable counter -/

open Filter Set Topology

namespace WantedExt.Physics

/-- For dead time `τ > 0` and true rate `n ≥ 0`, let `m n = n * exp (-(n * τ))` be the
recorded rate of a paralyzable counter. Then:

1. `m` increases strictly on `[0, 1 / τ]`, decreases strictly on `[1 / τ, ∞)`, and tends to zero
   as `n → ∞`. Its value at `1 / τ` is `1 / (exp 1 * τ)`.
2. Every positive recorded rate below that value has exactly two nonnegative preimages, one in
   `(0, 1 / τ)` and one in `(1 / τ, ∞)`. No larger rate is attained, and only `1 / τ` attains the
   maximum.
3. For every `n ≥ 0`, `m n ≤ n / (1 + n * τ)`, with equality if and only if `n = 0`.

Source: B. Almutairi, S. Alam, T. Akyurek, C. S. Goodwin and S. Usman, *Experimental evaluation
of the deadtime phenomenon for GM detector: deadtime dependence on operating voltages*,
Scientific Reports 10, 19955 (2020), doi:10.1038/s41598-020-75310-3, Eqs. (1)–(2)
(not read; unverified); Y. Chen and M. Mecklenburg, *An Improved Paralyzable Detector Model*,
arXiv:2603.23540v2 (2026), Eq. (2) and the discussion of the maximum of the output rate
(not read; unverified). -/
public theorem paralyzable_deadTime {τ : ℝ} (hτ : 0 < τ) :
    let m : ℝ → ℝ := fun n => n * Real.exp (-(n * τ))
    (StrictMonoOn m (Icc 0 (1 / τ)) ∧ StrictAntiOn m (Ici (1 / τ)) ∧
      m (1 / τ) = 1 / (Real.exp 1 * τ) ∧ Tendsto m atTop (𝓝 0)) ∧
    ((∀ r : ℝ, 0 < r → r < 1 / (Real.exp 1 * τ) →
        ∃ a ∈ Ioo 0 (1 / τ), ∃ b ∈ Ioi (1 / τ),
          ∀ n ∈ Ici (0 : ℝ), m n = r ↔ n = a ∨ n = b) ∧
      ∀ n ∈ Ici (0 : ℝ), m n ≤ 1 / (Real.exp 1 * τ) ∧
        (m n = 1 / (Real.exp 1 * τ) ↔ n = 1 / τ)) ∧
    ∀ n ∈ Ici (0 : ℝ), m n ≤ n / (1 + n * τ) ∧ (m n = n / (1 + n * τ) ↔ n = 0) := by
  intro m
  let p : ℝ := 1 / τ
  have hp : 0 < p := one_div_pos.mpr hτ
  have hm (n : ℝ) : HasDerivAt m ((1 - n * τ) * Real.exp (-(n * τ))) n := by
    have h := (hasDerivAt_id n).mul
      ((Real.hasDerivAt_exp (-(n * τ))).comp n ((hasDerivAt_id n).mul_const τ).neg)
    convert h using 1
    · rfl
    · simp [id]
      ring
  have hc : Continuous m := continuous_iff_continuousAt.mpr fun n => (hm n).continuousAt
  have hinc : StrictMonoOn m (Icc 0 p) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn ?_
    rw [interior_Icc]
    intro n hn
    rw [(hm n).deriv]
    exact mul_pos (sub_pos.mpr ((lt_div_iff₀ hτ).mp hn.2)) (Real.exp_pos _)
  have hdec : StrictAntiOn m (Ici p) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn ?_
    rw [interior_Ici]
    intro n hn
    rw [(hm n).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ((div_lt_iff₀ hτ).mp hn)) (Real.exp_pos _)
  have hzero : m 0 = 0 := by simp [m]
  have hpeak : m p = 1 / (Real.exp 1 * τ) := by
    have hpτ : p * τ = 1 := (div_mul_cancel₀ 1 hτ.ne')
    simp only [m, hpτ, Real.exp_neg, p]
    field_simp [hτ.ne', (Real.exp_pos 1).ne']
  have hlim : Tendsto m atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_mul_const hτ)).div_const τ
    rw [zero_div] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, pow_one, id_eq, m]
    rw [mul_div_right_comm, mul_div_cancel_right₀ _ hτ.ne']
  have hlt (n : ℝ) (hn : 0 ≤ n) (hnp : n ≠ p) : m n < m p := by
    rcases lt_or_gt_of_ne hnp with hl | hr
    · exact hinc ⟨hn, hl.le⟩ ⟨hp.le, le_rfl⟩ hl
    · exact hdec (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr
  refine ⟨⟨hinc, hdec, hpeak, hlim⟩, ⟨?_, ?_⟩, ?_⟩
  · intro r hr hmax
    rw [← hpeak] at hmax
    obtain ⟨a, ha, har⟩ := intermediate_value_Icc hp.le hc.continuousOn
      (show r ∈ Icc (m 0) (m p) from ⟨by simpa only [hzero] using hr.le, hmax.le⟩)
    have ha' : a ∈ Ioo 0 p := by
      refine ⟨lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_⟩
      · rintro rfl
        exact hr.ne (hzero.symm.trans har)
      · rintro rfl
        exact hmax.ne' har
    have hbelow : ∀ᶠ n in atTop, m n < r := hlim.eventually (gt_mem_nhds hr)
    obtain ⟨c, hpc, hcr⟩ := ((eventually_gt_atTop p).and hbelow).exists
    obtain ⟨b, hb, hbr⟩ := intermediate_value_Icc' hpc.le hc.continuousOn
      (show r ∈ Icc (m c) (m p) from ⟨hcr.le, hmax.le⟩)
    have hb' : b ∈ Ioi p := by
      refine lt_of_le_of_ne hb.1 ?_
      rintro rfl
      exact hmax.ne' hbr
    refine ⟨a, ha', b, hb', fun n hn => ⟨?_, ?_⟩⟩
    · intro hnr
      rcases le_total n p with hl | hr'
      · exact Or.inl (hinc.injOn ⟨hn, hl⟩ ha (hnr.trans har.symm))
      · exact Or.inr (hdec.injOn hr' hb.1 (hnr.trans hbr.symm))
    · rintro (rfl | rfl)
      · exact har
      · exact hbr
  · intro n hn
    rw [← hpeak]
    change m n ≤ m p ∧ (m n = m p ↔ n = p)
    by_cases hnp : n = p
    · subst n
      exact ⟨le_rfl, iff_of_true rfl rfl⟩
    · have h := hlt n hn hnp
      exact ⟨h.le, iff_of_false h.ne hnp⟩
  · intro n hn
    rcases eq_or_lt_of_le hn with rfl | hn'
    · simp [m]
    · have ht : 0 < n * τ := mul_pos hn' hτ
      have hden : 0 < 1 + n * τ := add_pos zero_lt_one ht
      have he : 1 + n * τ < Real.exp (n * τ) := by
        simpa only [add_comm] using Real.add_one_lt_exp ht.ne'
      have hstrict : m n < n / (1 + n * τ) := by
        simp only [m, Real.exp_neg, div_eq_mul_inv]
        exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ (Real.exp_pos _) hden).mpr he) hn'
      exact ⟨hstrict.le, by simp [hstrict.ne, hn'.ne']⟩

end WantedExt.Physics
