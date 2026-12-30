/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Global attraction to extinction in the leukaemic stem cell model

For every nonnegative solution with ℛ ≤ 1, the quiescent population and the total proliferating
population both tend to zero.

## References

* [M. Doumic-Jauffret, P. S. Kim and B. Perthame, *Stability Analysis of a Simplified Yet Complete
  Model for Chronic Myelegenous Leukemia* (§3.3, (3.10)–(3.12);
  Prop. 5.5)][doumicKimPerthame2009leukemia].
-/

open Set Filter Topology MeasureTheory intervalIntegral
open Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

namespace Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

variable {M : Model} {A : ℝ → ℝ} {Ω : ℝ → ℝ → ℝ}

private noncomputable def mass (Ω : ℝ → ℝ → ℝ) (t : ℝ) := ∫ x in (0 : ℝ)..1, Ω x t

private theorem mass_nonneg (sol : M.IsSolution A Ω) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ mass Ω t :=
  integral_nonneg zero_le_one (sol.proliferating_nonneg t ht)

-- Follow the cells entering at time t, with maturity as the independent variable.
private noncomputable def cohortRate (M : Model) (A : ℝ → ℝ) (t x : ℝ) := M.α x (A (t + x / M.ρd))

private theorem cohortTime_nonneg {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) : 0 ≤ t + x / M.ρd :=
  add_nonneg ht (div_nonneg hx M.ρd_pos.le)

private theorem cohortRate_cont (sol : M.IsSolution A Ω) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (cohortRate M A t) (Icc 0 1) := by
  refine M.α_continuousOn.comp (continuousOn_id.prodMk (sol.continuousOn_quiescent.comp
    (continuousOn_const.add (continuousOn_id.div_const _)) ?_)) ?_
  · exact fun x hx => cohortTime_nonneg ht hx.1
  · exact fun x hx => ⟨hx, sol.quiescent_nonneg _ (cohortTime_nonneg ht hx.1)⟩

private theorem cohort_formula (sol : M.IsSolution A Ω) {t : ℝ} (ht : 0 < t) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Ω x (t + x / M.ρd) = Ω 0 t * Real.exp ((1 / M.ρd) *
      ∫ s in (0 : ℝ)..x, (M.b - cohortRate M A t s)) := by
  apply (eq_mul_exp_of_hasDerivAt (g := fun s => M.b - cohortRate M A t s)
    (Ω := fun y => Ω y (t + y / M.ρd)) M.ρd_pos.ne'
    (continuousOn_const.sub (cohortRate_cont sol ht.le)) ?_ ?_ x hx).trans
  · simp
  · exact sol.continuousOn_proliferating.comp
      (continuousOn_id.prodMk (continuousOn_const.add (continuousOn_id.div_const _)))
      fun y hy => ⟨hy, cohortTime_nonneg ht.le hy.1⟩
  · intro y hy
    have hd := sol.transport (t + y / M.ρd) (lt_add_of_lt_of_nonneg ht
      (div_nonneg hy.1.le M.ρd_pos.le)) y hy
    have he : (y - y) / M.ρd = 0 := by simp
    rw [← he] at hd
    have hd' := hd.comp y (((hasDerivAt_id y).sub_const y).div_const M.ρd)
    convert hd' using 1
    · ext z
      simp only [Function.comp_apply, id_eq]
      congr 1 <;> field_simp [M.ρd_pos.ne'] <;> ring
    · simp [cohortRate, div_eq_mul_inv]

-- The quiescent population cannot decrease faster than at the maximal activation rate.
private theorem quiescent_persistence (sol : M.IsSolution A Ω) {u v L : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) (hL : v ≤ u + L) :
    A u * Real.exp (-(M.ω 0 * L)) ≤ A v := by
  let w := M.ω 0
  have hd t (ht : 0 < t) := (sol.hasDerivAt_quiescent t ht).mul
    (((hasDerivAt_id t).const_mul w).exp)
  have hm : MonotoneOn (fun t => A t * Real.exp (w * t)) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (sol.continuousOn_quiescent.mul (by fun_prop))
      (fun t ht => (hd t (by simpa using ht)).hasDerivWithinAt)
    intro t ht
    have ht' : 0 < t := by simpa using ht
    have hω := M.ω_strictAntiOn.antitoneOn (le_rfl : (0 : ℝ) ≤ 0)
      (mass_nonneg sol ht'.le) (mass_nonneg sol ht'.le)
    have hr : 0 ≤ ∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t :=
      integral_nonneg zero_le_one fun x hx => mul_nonneg
        (M.α_pos x hx _ (sol.quiescent_nonneg t ht'.le)).le (sol.proliferating_nonneg t ht'.le x hx)
    change 0 ≤ _ * Real.exp (w * t) + A t * (Real.exp (w * t) * (w * 1))
    have h := mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hω)
      (sol.quiescent_nonneg t ht'.le)) hr) (Real.exp_pos (w * t)).le
    dsimp only [w, mass] at h ⊢
    linarith only [h]
  have h := hm hu (hu.trans huv) huv
  have hexp : Real.exp (-(w * L)) ≤ Real.exp (w * u - w * v) := by
    apply Real.exp_le_exp.mpr
    have hw : 0 ≤ w := (M.ω_pos 0 le_rfl).le
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hL)]
  calc A u * Real.exp (-(w * L)) ≤ A u * Real.exp (w * u - w * v) :=
        mul_le_mul_of_nonneg_left hexp (sol.quiescent_nonneg u hu)
    _ ≤ A v := by rw [Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]; exact h

private theorem cohort_upper (sol : M.IsSolution A Ω) {t : ℝ} (ht : 0 < t) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Ω x (t + x / M.ρd) ≤ (M.ω 0 / M.ρd * Real.exp (M.b / M.ρd)) * A t := by
  have hc := cohortRate_cont sol ht.le
  have hg : ContinuousOn (fun s => M.b - cohortRate M A t s) (Icc 0 1) := continuousOn_const.sub hc
  have hI : (∫ s in (0 : ℝ)..x, (M.b - cohortRate M A t s)) ≤ M.b := calc
    _ ≤ ∫ _ in (0 : ℝ)..x, M.b := by
      refine integral_mono_on hx.1
        ((hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
        intervalIntegrable_const fun y hy => ?_
      have hα := M.α_pos y ⟨hy.1, hy.2.trans hx.2⟩ _
        (sol.quiescent_nonneg _ (cohortTime_nonneg (M := M) ht.le hy.1))
      exact sub_le_self _ hα.le
    _ = x * M.b := by simp
    _ ≤ M.b := mul_le_of_le_one_left M.b_pos.le hx.2
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI (one_div_pos.mpr M.ρd_pos).le)
  simp only [one_div_mul_eq_div] at he
  have hω := M.ω_strictAntiOn.antitoneOn (le_rfl : (0 : ℝ) ≤ 0)
    (mass_nonneg sol ht.le) (mass_nonneg sol ht.le)
  have h0 : Ω 0 t ≤ M.ω 0 / M.ρd * A t := by
    rw [sol.boundary t ht]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hω M.ρd_pos.le)
      (sol.quiescent_nonneg t ht.le)
  rw [cohort_formula sol ht hx, mul_right_comm (M.ω 0 / M.ρd)]
  exact mul_le_mul h0 (by simpa only [one_div_mul_eq_div] using he) (Real.exp_pos _).le
    (mul_nonneg (div_pos (M.ω_pos 0 le_rfl) M.ρd_pos).le (sol.quiescent_nonneg t ht.le))

-- After one transit time, all cells come from the inlet. Bound their mass by A at the same time.
private theorem mass_control (sol : M.IsSolution A Ω) :
    ∃ K > 0, ∀ t > 1 / M.ρd, mass Ω t ≤ K * A t := by
  let C := M.ω 0 / M.ρd * Real.exp (M.b / M.ρd)
  let d := Real.exp (-(M.ω 0 * (1 / M.ρd)))
  have hC : 0 < C := mul_pos (div_pos (M.ω_pos _ le_rfl) M.ρd_pos) (Real.exp_pos _)
  have hd : 0 < d := Real.exp_pos _
  refine ⟨C / d, div_pos hC hd, fun t ht => ?_⟩
  have ht0 := (one_div_pos.mpr M.ρd_pos).trans ht
  have hc : ContinuousOn (fun x => Ω x t) (Icc 0 1) := sol.continuousOn_proliferating.comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, ht0.le⟩
  calc mass Ω t ≤ ∫ _ in (0 : ℝ)..1, C / d * A t := by
        refine integral_mono_on zero_le_one (hc.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const fun x hx => ?_
        let u := t - x / M.ρd
        have hl := div_le_div_of_nonneg_right hx.2 M.ρd_pos.le
        have hu : 0 < u := sub_pos.mpr (hl.trans_lt ht)
        have hxt : u + x / M.ρd = t := sub_add_cancel _ _
        have hc' := cohort_upper sol hu hx
        rw [hxt] at hc'
        have hp : A u * d ≤ A t := quiescent_persistence sol hu.le
          (sub_le_self _ (div_nonneg hx.1 M.ρd_pos.le)) (by dsimp [u]; linarith)
        calc Ω x t ≤ C * A u := hc'
          _ ≤ C * (A t / d) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mpr hp) hC.le
          _ = C / d * A t := by ring
    _ = C / d * A t := by simp

-- The reproduction integral itself need not be monotone in the rate. Its defect from the
-- threshold factors through the ordered auxiliary integral hInt. This gives a uniform gap.
private theorem reproduction_gap (h : M.reproductionNumber ≤ 1) {a : ℝ} (ha : 0 < a) :
    ∃ d > 0, ∀ r : ℝ → ℝ, ContinuousOn r (Icc 0 1) → (∀ x ∈ Icc (0 : ℝ) 1, r x < M.α x a) →
      kInt M.ρd M.b r ≤ M.ρd - d := by
  let E := Real.exp ((1 / M.ρd) * ∫ x in (0 : ℝ)..1, (M.b - M.α x 0))
  let H := hInt M.ρd M.b (fun x => M.α x a)
  have h₀ : M.b * hInt M.ρd M.b (fun x => M.α x 0) ≤ M.ρd := by
    apply le_of_not_gt
    intro hn
    apply h.not_gt
    exact (M.one_lt_reproductionIntegral_iff 0).2
      ((kInt_sub_pos_iff M.ρd_pos (M.continuousOn_rateAt le_rfl)).2 hn)
  have hH : M.b * H < M.ρd := (mul_lt_mul_of_pos_left
    (M.strictAntiOn_hInt (le_refl (0 : ℝ)) ha.le ha) M.b_pos).trans_le h₀
  refine ⟨E * (M.ρd - M.b * H), mul_pos (Real.exp_pos _) (sub_pos.mpr hH), fun r hr hlt => ?_⟩
  have hI := hInt_lt_hInt (b := M.b) M.ρd_pos hr (M.continuousOn_rateAt ha.le) hlt
  have hg : (∫ x in (0 : ℝ)..1, (M.b - M.α x 0)) ≤ ∫ x in (0 : ℝ)..1, (M.b - r x) := by
    have hα := M.continuousOn_rateAt (le_refl (0 : ℝ))
    refine integral_mono_on zero_le_one
      ((continuousOn_const.sub hα).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.sub hr).intervalIntegrable_of_Icc zero_le_one)
      fun x hx => sub_le_sub_left ?_ _
    exact ((hlt x hx).trans (M.α_strictAntiOn x hx (le_refl (0 : ℝ)) ha.le ha)).le
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg (one_div_pos.mpr M.ρd_pos).le)
  have hg' : M.ρd - M.b * H ≤ M.ρd - M.b * hInt M.ρd M.b r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hI.le M.b_pos.le) _
  have := mul_le_mul he hg' (sub_pos.mpr hH).le (Real.exp_pos _).le
  dsimp only [E] at this ⊢
  linarith only [this, kInt_sub (b := M.b) M.ρd_pos.ne' hr]

-- Extend the return flux continuously so parameter integrals can be taken on arbitrary rectangles.
private noncomputable def flux (M : Model) (A : ℝ → ℝ) (Ω : ℝ → ℝ → ℝ) (x t : ℝ) :=
  let y := Set.projIcc 0 1 zero_le_one x
  M.α y (A (max 0 t)) * Ω y (max 0 t)

private theorem flux_eq {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    flux M A Ω x t = M.α x (A t) * Ω x t := by
  simp only [flux, Set.projIcc_of_mem zero_le_one hx, max_eq_right ht]

private theorem flux_cont (sol : M.IsSolution A Ω) :
    Continuous (Function.uncurry (flux M A Ω)) := by
  let project := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hx : Continuous fun p : ℝ × ℝ => (project p.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have ht : Continuous fun p : ℝ × ℝ => max 0 p.2 := continuous_const.max continuous_snd
  have hA := sol.continuousOn_quiescent.comp_continuous ht fun p => le_max_left 0 p.2
  exact (M.α_continuousOn.comp_continuous (hx.prodMk hA) fun p => ⟨(project p.1).property,
    sol.quiescent_nonneg _ (le_max_left _ _)⟩).mul (sol.continuousOn_proliferating.comp_continuous
      (hx.prodMk ht) fun p => ⟨(project p.1).property, le_max_left _ _⟩)

private noncomputable def cohortReturn (M : Model) (A : ℝ → ℝ) (Ω : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ x in (0 : ℝ)..1, flux M A Ω x (t + x / M.ρd)

private theorem cohortReturn_eq (sol : M.IsSolution A Ω) {t : ℝ} (ht : 0 < t) :
    cohortReturn M A Ω t = Ω 0 t * kInt M.ρd M.b (cohortRate M A t) := by
  rw [cohortReturn, kInt, ← intervalIntegral.integral_const_mul]
  refine integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [flux_eq hx (cohortTime_nonneg ht.le hx.1), cohort_formula sol ht hx]
  dsimp only [cohortRate]
  ring

-- If A at entry exceeds ε, the rate stays uniformly below the zero-population rate
-- throughout this cohort's transit time, even at the critical reproduction number.
private theorem cohort_deficit (sol : M.IsSolution A Ω) (h : M.reproductionNumber ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ d > 0, ∀ t > 0, ε ≤ A t →
      cohortReturn M A Ω t ≤ Ω 0 t * (M.ρd - d) := by
  let e := Real.exp (-(M.ω 0 * (1 / M.ρd)))
  have he : 0 < e := Real.exp_pos _
  have ha : 0 < ε * e / 2 := by positivity
  obtain ⟨d, hd, hg⟩ := reproduction_gap h ha
  refine ⟨d, hd, fun t ht hA => ?_⟩
  rw [cohortReturn_eq sol ht]
  apply mul_le_mul_of_nonneg_left _
    (sol.proliferating_nonneg t ht.le 0 (left_mem_Icc.mpr zero_le_one))
  apply hg _ (cohortRate_cont sol ht.le)
  intro x hx
  have ht' := cohortTime_nonneg (M := M) ht.le hx.1
  apply M.α_strictAntiOn x hx ha.le (sol.quiescent_nonneg _ ht')
  have hp : A t * e ≤ A (t + x / M.ρd) :=
    quiescent_persistence sol ht.le (le_add_of_nonneg_right (div_nonneg hx.1 M.ρd_pos.le))
      (add_le_add_right (div_le_div_of_nonneg_right hx.2 M.ρd_pos.le) _)
  linarith [mul_le_mul_of_nonneg_right hA he.le]

private theorem cohort_le_inlet (sol : M.IsSolution A Ω) (h : M.reproductionNumber ≤ 1)
    {t : ℝ} (ht : 0 < t) : cohortReturn M A Ω t ≤ Ω 0 t * M.ρd := by
  rcases (sol.quiescent_nonneg t ht.le).eq_or_lt with h0 | hp
  · rw [cohortReturn_eq sol ht, sol.boundary t ht, ← h0]
    simp
  · obtain ⟨d, hd, hg⟩ := cohort_deficit sol h hp
    exact (hg t ht le_rfl).trans (mul_le_mul_of_nonneg_left (sub_le_self _ hd.le)
      (sol.proliferating_nonneg t ht.le 0 (left_mem_Icc.mpr zero_le_one)))

-- Returns still due to cohorts already admitted by time t. The upper limit depends on maturity.
private noncomputable def pending (f : ℝ × ℝ → ℝ) (ρ t : ℝ) :=
  ∫ x in (0 : ℝ)..1, ∫ s in t..(t + x / ρ), f (x, s)

private theorem rectangle_swap {f : ℝ × ℝ → ℝ} (hf : Continuous f) (u v : ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ s in u..v, f (x, s)) = ∫ s in u..v, ∫ x in (0 : ℝ)..1, f (x, s) :=
  intervalIntegral_intervalIntegral_swap ((hf.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

private theorem pending_sub {f : ℝ × ℝ → ℝ} (hf : Continuous f) (ρ u v : ℝ) :
    pending f ρ v - pending f ρ u = (∫ s in u..v, ∫ x in (0 : ℝ)..1, f (x, s + x / ρ)) -
      ∫ s in u..v, ∫ x in (0 : ℝ)..1, f (x, s) := by
  let g (p : ℝ × ℝ) := f (p.1, p.2 + p.1 / ρ)
  have hg : Continuous g := hf.comp (continuous_fst.prodMk (continuous_snd.add
    (continuous_fst.div_const _)))
  have hfixed (a b : ℝ) : IntervalIntegrable (fun x => ∫ t in a..b, f (x, t)) volume 0 1 :=
    (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := Function.curry f)
      hf a b).intervalIntegrable 0 1
  have hshift (a b : ℝ) : IntervalIntegrable (fun x => ∫ t in a..b, g (x, t)) volume 0 1 :=
    (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg a b).intervalIntegrable
      0 1
  have hvary (a : ℝ) : IntervalIntegrable (fun x => ∫ t in a..(a + x / ρ), f (x, t)) volume 0 1 :=
    (continuous_parametric_intervalIntegral_of_continuous (μ := volume) (f := Function.curry f) hf
      (continuous_const.add (continuous_id.div_const ρ))).intervalIntegrable 0 1
  change _ = (∫ s in u..v, ∫ x in (0 : ℝ)..1, g (x, s)) - _
  rw [← rectangle_swap hg, ← rectangle_swap hf, pending, pending,
    ← integral_sub (hvary v) (hvary u), ← integral_sub (hshift u v) (hfixed u v)]
  refine integral_congr fun x _ => ?_
  have hi := (hf.comp (continuous_const.prodMk continuous_id) : Continuous fun s => f (x, s))
  change _ = (∫ s in u..v, f (x, s + x / ρ)) - _
  rw [integral_comp_add_right (fun s => f (x, s))]
  exact integral_interval_sub_interval_comm' (hi.intervalIntegrable _ _)
    (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)

private noncomputable def reserve (M : Model) (A : ℝ → ℝ) (Ω : ℝ → ℝ → ℝ) (t : ℝ) :=
  A t + pending (Function.uncurry (flux M A Ω)) M.ρd t

private theorem le_reserve (sol : M.IsSolution A Ω) {t : ℝ} (ht : 0 ≤ t) :
    A t ≤ reserve M A Ω t := by
  apply le_add_of_nonneg_right
  refine integral_nonneg zero_le_one fun x hx => integral_nonneg
    (le_add_of_nonneg_right (div_nonneg hx.1 M.ρd_pos.le)) fun s hs => ?_
  have hs' := ht.trans hs.1
  change 0 ≤ flux M A Ω x s
  rw [flux_eq hx hs']
  exact mul_nonneg (M.α_pos _ hx _ (sol.quiescent_nonneg _ hs')).le
    (sol.proliferating_nonneg _ hs' _ hx)

private theorem cohortReturn_cont (sol : M.IsSolution A Ω) : Continuous (cohortReturn M A Ω) :=
  continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun t x => flux M A Ω x (t + x / M.ρd))
    ((flux_cont sol).comp (continuous_snd.prodMk
      (continuous_fst.add (continuous_snd.div_const _)))) 0 1

private theorem inlet_cont (sol : M.IsSolution A Ω) {u v : ℝ} (hu : 0 ≤ u) :
    ContinuousOn (fun t => Ω 0 t * M.ρd) (Icc u v) :=
  (sol.continuousOn_proliferating.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ ht => ⟨left_mem_Icc.mpr zero_le_one, hu.trans ht.1⟩) :
      ContinuousOn (fun t => Ω 0 t) (Icc u v)).mul continuousOn_const

private theorem reserve_sub (sol : M.IsSolution A Ω) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    reserve M A Ω v - reserve M A Ω u =
      ∫ t in u..v, (cohortReturn M A Ω t - Ω 0 t * M.ρd) := by
  let f := flux M A Ω
  let now t := ∫ x in (0 : ℝ)..1, f x t
  let inlet t := Ω 0 t * M.ρd
  have hf := flux_cont sol
  have hn : Continuous now := continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun t x => f x t) (hf.comp continuous_swap) 0 1
  have hc := cohortReturn_cont sol
  have hi : ContinuousOn inlet (Icc u v) := inlet_cont sol hu.le
  have hA : (∫ t in u..v, (now t - inlet t)) = A v - A u := by
    refine integral_eq_sub_of_hasDerivAt_of_le huv
      (sol.continuousOn_quiescent.mono (fun _ ht => hu.le.trans ht.1)) (fun t ht => ?_)
      ((hn.continuousOn.sub hi).intervalIntegrable_of_Icc huv)
    have ht' := hu.trans ht.1
    apply (sol.hasDerivAt_quiescent t ht').congr_deriv
    have hn' : now t = ∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t := by
      refine integral_congr fun x hx => flux_eq ?_ ht'.le
      simpa using hx
    rw [hn', show inlet t = M.ω (mass Ω t) * A t by
      dsimp [inlet, mass]; rw [sol.boundary _ ht']; field_simp [M.ρd_pos.ne']]
    dsimp only [mass]
    ring
  have hp := pending_sub hf M.ρd u v
  change pending _ _ v - pending _ _ u =
    (∫ t in u..v, cohortReturn M A Ω t) - ∫ t in u..v, now t at hp
  have hii := hi.intervalIntegrable_of_Icc (μ := volume) huv
  rw [integral_sub (hn.intervalIntegrable _ _) hii] at hA
  change _ = ∫ t in u..v, (cohortReturn M A Ω t - inlet t)
  rw [integral_sub (hc.intervalIntegrable _ _) hii]
  dsimp only [reserve]
  linarith only [hA, hp]

private theorem reserve_sub_le (sol : M.IsSolution A Ω) {u v c : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hc : ∀ s ∈ Icc u v, cohortReturn M A Ω s - Ω 0 s * M.ρd ≤ c) :
    reserve M A Ω v - reserve M A Ω u ≤ (v - u) * c := by
  rw [reserve_sub sol hu huv]
  have hi := (cohortReturn_cont sol).continuousOn.sub (inlet_cont sol (v := v) hu.le)
  have hii := hi.intervalIntegrable_of_Icc (μ := volume) huv
  simpa using integral_mono_on huv hii (intervalIntegrable_const (c := c)) hc

private theorem reserve_antitone (sol : M.IsSolution A Ω) (h : M.reproductionNumber ≤ 1) :
    AntitoneOn (reserve M A Ω) (Ioi 0) := by
  intro u hu v _ huv
  have := reserve_sub_le sol hu huv fun _ ht =>
    sub_nonpos.mpr (cohort_le_inlet sol h (hu.trans_le ht.1))
  simpa using this

-- A late excursion of A above ε lasts long enough to cost a fixed amount of reserve.
-- Once the reserve is within that amount of its infimum, no such excursion can occur.
private theorem quiescent_tendsto (sol : M.IsSolution A Ω) (h : M.reproductionNumber ≤ 1) :
    Tendsto A atTop (𝓝 0) := by
  let V := reserve M A Ω
  let T := 1 / M.ρd + 1
  have hT : 1 / M.ρd < T := lt_add_one _
  have hT₀ := (one_div_pos.mpr M.ρd_pos).trans hT
  have hm := reserve_antitone sol h
  obtain ⟨K, hK, hmass⟩ := mass_control sol
  let B := K * V T
  have hB : 0 ≤ B :=
    mul_nonneg hK.le ((sol.quiescent_nonneg T hT₀.le).trans (le_reserve sol hT₀.le))
  have hω {s : ℝ} (hs : T ≤ s) : M.ω B ≤ M.ω (mass Ω s) := by
    have hs₀ := hT₀.trans_le hs
    have hb := (hmass s (hT.trans_le hs)).trans (mul_le_mul_of_nonneg_left
      ((le_reserve sol hs₀.le).trans (hm hT₀ hs₀ hs)) hK.le)
    exact M.ω_strictAntiOn.antitoneOn (mass_nonneg sol hs₀.le) hB hb
  let S := V '' Ici T
  have hn : S.Nonempty := ⟨V T, T, le_rfl, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (sol.quiescent_nonneg t (hT₀.le.trans ht)).trans (le_reserve sol (hT₀.le.trans ht))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let a := ε * Real.exp (-(M.ω 0 * 1))
  have ha : 0 < a := mul_pos hε (Real.exp_pos _)
  obtain ⟨d, hd, hgap⟩ := cohort_deficit sol h ha
  let c := M.ω B / M.ρd * a
  have hc : 0 < c := mul_pos (div_pos (M.ω_pos B hB) M.ρd_pos) ha
  obtain ⟨_, ⟨N, hN, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt hn
    (lt_add_of_pos_right (sInf S) (mul_pos hc hd))
  refine ⟨N, fun t ht => ?_⟩
  have htT : T ≤ t := le_trans hN ht
  have ht₀ := hT₀.trans_le htT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sol.quiescent_nonneg t ht₀.le)]
  by_contra! hlarge
  have hdrop := reserve_sub_le (c := -(c * d)) sol ht₀ (le_add_of_nonneg_right zero_le_one) (by
    intro s hs
    have hs₀ := ht₀.trans_le hs.1
    have hAs : a ≤ A s := (mul_le_mul_of_nonneg_right hlarge (Real.exp_pos _).le).trans
      (quiescent_persistence sol ht₀.le hs.1 hs.2)
    have hbound : c ≤ Ω 0 s := by
      rw [sol.boundary _ hs₀]
      exact mul_le_mul (div_le_div_of_nonneg_right (hω (htT.trans hs.1)) M.ρd_pos.le) hAs ha.le
        (div_pos (M.ω_pos _ (mass_nonneg sol hs₀.le)) M.ρd_pos).le
    linarith only [hgap s hs₀ hAs, mul_le_mul_of_nonneg_right hbound hd.le])
  have hlow := csInf_le hb (show V (t + 1) ∈ S from
    ⟨t + 1, htT.trans (le_add_of_nonneg_right zero_le_one), rfl⟩)
  have hle : V t ≤ V N := hm (hT₀.trans_le hN) ht₀ ht
  change V (t + 1) - V t ≤ _ at hdrop
  linarith only [hlow, hle, hnear, hdrop]

end Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

public section

namespace WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted

/-- **Extinction below the threshold** (Doumic-Jauffret, Kim and Perthame, Proposition 5.5). In the
leukaemic stem cell model (`Model`: maturation speed `ρd > 0`, net division rate `b > 0`, return
rate `α(x, A)` continuous, positive, strictly decreasing in `A` and tending to `0`, and activation
rate `ω(y)` continuous, positive, strictly decreasing in `y` and tending to `0`, on `x ∈ [0, 1]` and
`A, y ≥ 0`), if `ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx ≤ 1`, then the zero
steady state is globally attractive: every nonnegative solution has `A(t) → 0` and
`∫₀¹ Ω(x, t) dx → 0` as `t → ∞`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.5. -/
theorem zeroGloballyAttractive_of_reproductionNumber_le_one (M : Model)
    (h : M.reproductionNumber ≤ 1) : M.ZeroGloballyAttractive := by
  intro A Ω sol
  have hA := quiescent_tendsto sol h
  obtain ⟨K, _, hK⟩ := mass_control sol
  refine ⟨hA, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hA.const_mul K) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using mass_nonneg sol ht
  · filter_upwards [eventually_gt_atTop (1 / M.ρd)] with t ht using hK t ht

end WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted
