/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Calculus.IntervalMinimizer
import MathlibExt.Analysis.LocallyConvex.SchauderTychonoff

/-!
# Instability above the leukaemic stem cell extinction threshold

When the reproduction number exceeds one, the zero steady state is Lyapunov unstable.
A fixed point of the characteristic integral equations gives nonnegative global solutions
from arbitrarily small initial data. Comparison along characteristics rules out stability.

Source: M. Doumic-Jauffret, P. S. Kim and B. Perthame, "Stability Analysis of a Simplified Yet
Complete Model for Chronic Myelegenous Leukemia", arXiv:0909.0637 (2009), Proposition 5.5.
-/

open Set Filter Topology MeasureTheory intervalIntegral Real
open Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted

private theorem continuous_primitive_param {X : Type*} [TopologicalSpace X]
    {f : X × ℝ → ℝ} (hf : Continuous f) {l r : X → ℝ}
    (hl : Continuous l) (hr : Continuous r) :
    Continuous (fun x => ∫ s in l x..r x, f (x, s)) := by
  have h (g : X → ℝ) (hg : Continuous g) :
      Continuous (fun x => ∫ s in (0 : ℝ)..g x, f (x, s)) :=
    continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun x s => f (x, s)) hf hg
  convert (h r hr).sub (h l hl) using 1
  ext x
  exact (integral_interval_sub_left
    ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (r x))
    ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (l x))).symm

private theorem deriv_primitive {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun t => ∫ s in a..t, f s) (f t) t :=
  integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem abs_primitive_le {f : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, |f x| ≤ K) :
    |∫ x in a..b, f x| ≤ K * (b - a) := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
    (norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b) (C := K) fun x hx =>
      by simpa only [Real.norm_eq_abs] using h x (uIcc_of_le hab ▸ (uIoc_subset_uIcc hx)))

private def pathSet (z : ℝ × ℝ) (B : ℝ → ℝ × ℝ) (K : ℕ → ℝ) :
    Set (ℝ → ℝ × ℝ) :=
  {p | p 0 = z ∧ (∀ t, p t ∈ Icc 0 (B t).1 ×ˢ Icc 0 (B t).2) ∧
    ∀ n : ℕ, ∀ s ∈ Icc (-(n : ℝ)) n, ∀ t ∈ Icc (-(n : ℝ)) n,
      dist (p s) (p t) ≤ K n * dist s t}

private theorem isCompact_pathSet (z : ℝ × ℝ) (B : ℝ → ℝ × ℝ) (K : ℕ → ℝ) :
    IsCompact (pathSet z B K) := by
  have hclosed : IsClosed (pathSet z B K) := by
    have heq : IsClosed {p : ℝ → ℝ × ℝ | p 0 = z} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have hb (t : ℝ) : IsClosed {p : ℝ → ℝ × ℝ | p t ∈ Icc 0 (B t).1 ×ˢ Icc 0 (B t).2} :=
      (isClosed_Icc.prod isClosed_Icc).preimage (continuous_apply t)
    have hk (n : ℕ) (s t : ℝ) :
        IsClosed {p : ℝ → ℝ × ℝ | dist (p s) (p t) ≤ K n * dist s t} :=
      isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const
    convert heq.inter ((isClosed_iInter hb).inter
      (isClosed_iInter fun (n : ℕ) => isClosed_iInter fun (s : ℝ) =>
        isClosed_iInter fun (_ : s ∈ Icc (-(n : ℝ)) n) =>
          isClosed_iInter fun (t : ℝ) => isClosed_iInter fun (_ : t ∈ Icc (-(n : ℝ)) n) =>
            hk n s t)) using 1
    ext p
    simp only [pathSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  have hc (t : ℝ) : IsCompact (Icc 0 (B t).1 ×ˢ Icc 0 (B t).2) :=
    isCompact_Icc.prod isCompact_Icc
  exact (isCompact_univ_pi hc).of_isClosed_subset hclosed fun p hp t _ => hp.2.1 t

private theorem convex_pathSet (z : ℝ × ℝ) (B : ℝ → ℝ × ℝ) (K : ℕ → ℝ) :
    Convex ℝ (pathSet z B K) := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, fun t =>
    ((convex_Icc 0 (B t).1).prod (convex_Icc 0 (B t).2)) (hp.2.1 t) (hq.2.1 t) ha hb hab, ?_⟩
  · change a • p 0 + b • q 0 = z
    rw [hp.1, hq.1, ← add_smul, hab, one_smul]
  · intro n s hs t ht
    change dist (a • p s + b • q s) (a • p t + b • q t) ≤ _
    rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
    calc
      ‖a • (p s - p t) + b • (q s - q t)‖ ≤
          a * dist (p s) (p t) + b * dist (q s) (q t) := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
          dist_eq_norm] using norm_add_le (a • (p s - p t)) (b • (q s - q t))
      _ ≤ a * (K n * dist s t) + b * (K n * dist s t) :=
        add_le_add (mul_le_mul_of_nonneg_left (hp.2.2 n s hs t ht) ha)
          (mul_le_mul_of_nonneg_left (hq.2.2 n s hs t ht) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

private theorem continuous_pathEval (z : ℝ × ℝ) (B : ℝ → ℝ × ℝ) (K : ℕ → ℝ) :
    Continuous (fun v : pathSet z B K × ℝ => v.1.val v.2) := by
  rw [continuous_iff_continuousAt]
  intro v
  obtain ⟨n, hn⟩ := exists_nat_gt |v.2|
  have hv : v.2 ∈ Ioo (-(n : ℝ)) n := by
    have := abs_lt.mp hn
    exact ⟨this.1, this.2⟩
  have ht : ∀ᶠ w : pathSet z B K × ℝ in 𝓝 v, w.2 ∈ Icc (-(n : ℝ)) n :=
    continuous_snd.continuousAt (Icc_mem_nhds hv.1 hv.2)
  have hc : ContinuousAt (fun w : pathSet z B K × ℝ => w.1.val v.2) v :=
    ((continuous_apply v.2).comp (continuous_subtype_val.comp continuous_fst)).continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds] at hc ⊢
  intro ε hε
  have hdist : Continuous (fun w : pathSet z B K × ℝ => K n * dist w.2 v.2) :=
    (continuous_snd.dist continuous_const).const_mul _
  have hd : ∀ᶠ w : pathSet z B K × ℝ in 𝓝 v, K n * dist w.2 v.2 < ε / 2 :=
    hdist.continuousAt (Iio_mem_nhds (by simpa using half_pos hε))
  filter_upwards [ht, hc (ε / 2) (by positivity), hd] with w hw hc' hd'
  have htri := dist_triangle (w.1.val w.2) (w.1.val v.2) (v.1.val v.2)
  have hlip := w.1.property.2.2 n w.2 hw v.2 ⟨hv.1.le, hv.2.le⟩
  linarith

private theorem window_lipschitz {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {d T H L : ℝ} (hd : 0 ≤ d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hbound : ∀ c ∈ Icc (-d) T, |f c t| ≤ H)
    (hchange : ∀ c ∈ Icc (-d) T, |f c t - f c s| ≤ L * (t - s)) :
    |(∫ c in t-d..t, f c t) - (∫ c in s-d..s, f c s)| ≤
      (L * d + 2 * H) * (t - s) := by
  have hc (u : ℝ) : Continuous (fun c => f c u) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hi (u a b : ℝ) := (hc u).intervalIntegrable (μ := volume) a b
  have h₁ := integral_add_adjacent_intervals (hi t (s-d) s) (hi t s t)
  have h₂ := integral_add_adjacent_intervals (hi t (s-d) (t-d)) (hi t (t-d) t)
  have heq : (∫ c in t-d..t, f c t) - (∫ c in s-d..s, f c s) =
      (∫ c in s-d..s, (f c t - f c s)) +
      (∫ c in s..t, f c t) - (∫ c in s-d..t-d, f c t) := by
    rw [integral_sub (hi t (s-d) s) (hi s (s-d) s)]
    linarith
  have hb₁ := abs_primitive_le (a := s-d) (b := s) (sub_le_self s hd)
    fun c hc => hchange c ⟨by linarith [hc.1], hc.2.trans (hst.trans ht)⟩
  have hb₂ := abs_primitive_le hst (f := fun c => f c t)
    fun c hc => hbound c ⟨by linarith [hc.1], hc.2.trans ht⟩
  have hb₃ := abs_primitive_le (sub_le_sub_right hst d) (f := fun c => f c t)
    fun c hc => hbound c ⟨by linarith [hc.1], by linarith [hc.2]⟩
  rw [heq]
  calc
    _ ≤ |∫ c in s-d..s, (f c t - f c s)| + |∫ c in s..t, f c t| +
        |∫ c in s-d..t-d, f c t| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      have hh := add_le_add (add_le_add hb₁ hb₂) hb₃
      convert hh using 1
      ring

private noncomputable def maturity (x : ℝ) : ℝ := min 1 (max 0 x)

private theorem maturity_mem (x : ℝ) : maturity x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem maturity_eq {x : ℝ} (hx : x ∈ Icc 0 1) : maturity x = x := by
  rw [maturity, max_eq_right hx.1, min_eq_right hx.2]

private noncomputable def returnRate (M : Model) (x a : ℝ) : ℝ :=
  M.α (maturity x) (max 0 a)

private theorem continuous_returnRate (M : Model) :
    Continuous (Function.uncurry (returnRate M)) :=
  M.α_continuousOn.comp_continuous
    ((continuous_const.min (continuous_const.max continuous_fst)).prodMk
      (continuous_const.max continuous_snd))
    (fun p => ⟨maturity_mem p.1, le_max_left _ _⟩)

private theorem returnRate_eq (M : Model) {x a : ℝ} (hx : x ∈ Icc 0 1) (ha : 0 ≤ a) :
    returnRate M x a = M.α x a := by
  rw [returnRate, maturity_eq hx, max_eq_right ha]

private theorem returnRate_pos (M : Model) (x a : ℝ) : 0 < returnRate M x a :=
  M.α_pos _ (maturity_mem x) _ (le_max_left _ _)

private theorem exists_returnRate_bound (M : Model) :
    ∃ C > 0, ∀ x a, returnRate M x a ≤ C := by
  have hc : Continuous (fun x => returnRate M x 0) :=
    (continuous_returnRate M).comp (continuous_id.prodMk continuous_const)
  obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.continuousOn
  refine ⟨returnRate M y 0, returnRate_pos M y 0, fun x a => ?_⟩
  calc
    returnRate M x a ≤ M.α (maturity x) 0 :=
      (M.α_strictAntiOn _ (maturity_mem x)).antitoneOn
        (le_refl 0) (le_max_left _ _) (le_max_left _ _)
    _ = returnRate M (maturity x) 0 := (returnRate_eq M (maturity_mem x) le_rfl).symm
    _ ≤ _ := hy (maturity_mem x)

private noncomputable def activeRate (M : Model) (u : ℝ) : ℝ := M.ω (max 0 u)

private theorem continuous_activeRate (M : Model) : Continuous (activeRate M) :=
  M.ω_continuousOn.comp_continuous (continuous_const.max continuous_id)
    (fun _ => le_max_left _ _)

private theorem activeRate_pos (M : Model) (u : ℝ) : 0 < activeRate M u :=
  M.ω_pos _ (le_max_left _ _)

private theorem activeRate_le (M : Model) (u : ℝ) : activeRate M u ≤ M.ω 0 :=
  M.ω_strictAntiOn.antitoneOn le_rfl (le_max_left _ _) (le_max_left _ _)

private noncomputable def elapsed (t : ℝ) : ℝ := max 0 t

private theorem elapsed_eq {t : ℝ} (ht : 0 ≤ t) : elapsed t = t :=
  max_eq_right ht

private theorem elapsed_mono : Monotone elapsed := fun _ _ h => max_le_max le_rfl h

private noncomputable def quiescent (M : Model) (p : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  exp (-M.ω 0 * elapsed t) * (p t).1

private noncomputable def growth (M : Model) (p : ℝ → ℝ × ℝ) (c s : ℝ) : ℝ :=
  M.b - returnRate M (M.ρd * (s - c)) (quiescent M p s)

private noncomputable def cohort (M : Model) (p : ℝ → ℝ × ℝ) (c t : ℝ) : ℝ :=
  activeRate M (p (elapsed c)).2 / M.ρd * quiescent M p (elapsed c) *
    exp (∫ s in elapsed c..t, growth M p c s)

private noncomputable def density (M : Model) (p : ℝ → ℝ × ℝ) (x t : ℝ) : ℝ :=
  cohort M p (t - x / M.ρd) t

private noncomputable def forcing (M : Model) (p : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  (M.ω 0 - activeRate M (p t).2) * (p t).1 +
    exp (M.ω 0 * t) * ∫ x in (0 : ℝ)..1,
      returnRate M x (quiescent M p t) * density M p x t

private noncomputable def update (M : Model) (a : ℝ) (p : ℝ → ℝ × ℝ) (t : ℝ) :
    ℝ × ℝ :=
  (a + ∫ s in (0 : ℝ)..elapsed t, forcing M p s,
    ∫ x in (0 : ℝ)..1, density M p x (elapsed t))

private theorem continuous_family {X : Type*} [TopologicalSpace X]
    {P : X → ℝ → ℝ × ℝ} (hP : Continuous (Function.uncurry P)) (M : Model) :
    Continuous (fun v : X × ℝ => quiescent M (P v.1) v.2) ∧
    Continuous (fun v : (X × ℝ) × ℝ => growth M (P v.1.1) v.1.2 v.2) ∧
    Continuous (fun v : (X × ℝ) × ℝ => cohort M (P v.1.1) v.1.2 v.2) ∧
    Continuous (fun v : (X × ℝ) × ℝ => density M (P v.1.1) v.2 v.1.2) ∧
    Continuous (fun v : X × ℝ => forcing M (P v.1) v.2) ∧
    ∀ a, Continuous (fun v : X × ℝ => update M a (P v.1) v.2) := by
  have hel : Continuous elapsed := continuous_const.max continuous_id
  have hA : Continuous (fun v : X × ℝ => quiescent M (P v.1) v.2) :=
    ((hel.comp continuous_snd).const_mul _).rexp.mul hP.fst
  have hG : Continuous (fun v : (X × ℝ) × ℝ => growth M (P v.1.1) v.1.2 v.2) := by
    unfold growth
    exact continuous_const.sub ((continuous_returnRate M).comp
      (((continuous_snd.sub continuous_fst.snd).const_mul M.ρd).prodMk
        (hA.comp (continuous_fst.fst.prodMk continuous_snd))))
  have hC : Continuous (fun v : (X × ℝ) × ℝ => cohort M (P v.1.1) v.1.2 v.2) := by
    unfold cohort
    have hs : Continuous (fun v : (X × ℝ) × ℝ => (v.1.1, elapsed v.1.2)) :=
      continuous_fst.fst.prodMk (hel.comp continuous_fst.snd)
    have hi : Continuous (fun v : (X × ℝ) × ℝ =>
        ∫ s in elapsed v.1.2..v.2, growth M (P v.1.1) v.1.2 s) :=
      continuous_primitive_param
        (hG.comp (continuous_fst.fst.prodMk continuous_snd))
        (hel.comp continuous_fst.snd) continuous_snd
    exact ((((continuous_activeRate M).comp (hP.comp hs).snd).div_const M.ρd).mul
      (hA.comp hs)).mul hi.rexp
  have hD : Continuous (fun v : (X × ℝ) × ℝ => density M (P v.1.1) v.2 v.1.2) :=
    hC.comp ((continuous_fst.fst.prodMk
      (continuous_fst.snd.sub (continuous_snd.div_const M.ρd))).prodMk continuous_fst.snd)
  have hF : Continuous (fun v : X × ℝ => forcing M (P v.1) v.2) := by
    unfold forcing
    exact ((continuous_const.sub ((continuous_activeRate M).comp hP.snd)).mul hP.fst).add
      ((continuous_snd.const_mul (M.ω 0)).rexp.mul
        (continuous_parametric_intervalIntegral_of_continuous'
          (((continuous_returnRate M).comp (continuous_snd.prodMk
            (hA.comp continuous_fst))).mul hD) 0 1))
  refine ⟨hA, hG, hC, hD, hF, fun a => ?_⟩
  exact (continuous_const.add (continuous_primitive_param
    (hF.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_const
    (hel.comp continuous_snd))).prodMk
    (continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v : X × ℝ => fun x => density M (P v.1) x (elapsed v.2))
      (hD.comp ((continuous_fst.fst.prodMk (hel.comp continuous_fst.snd)).prodMk continuous_snd))
      0 1)

private theorem family_of_path {p : ℝ → ℝ × ℝ} (hp : Continuous p) :
    Continuous (Function.uncurry (fun (_ : Unit) => p)) :=
  hp.comp continuous_snd

private theorem continuous_cohort (M : Model) {p : ℝ → ℝ × ℝ} (hp : Continuous p) :
    Continuous (Function.uncurry (cohort M p)) :=
  ((continuous_family (family_of_path hp) M).2.2.1).comp
    (((continuous_const (y := ())).prodMk continuous_fst).prodMk continuous_snd)

private theorem continuous_growth (M : Model) {p : ℝ → ℝ × ℝ} (hp : Continuous p) (c : ℝ) :
    Continuous (growth M p c) :=
  ((continuous_family (family_of_path hp) M).2.1).comp
    ((continuous_const (y := ((), c))).prodMk continuous_id)

private theorem continuous_density (M : Model) {p : ℝ → ℝ × ℝ} (hp : Continuous p) :
    Continuous (Function.uncurry (density M p)) :=
  ((continuous_family (family_of_path hp) M).2.2.2.1).comp
    (((continuous_const (y := ())).prodMk continuous_snd).prodMk continuous_fst)

private theorem continuous_forcing (M : Model) {p : ℝ → ℝ × ℝ} (hp : Continuous p) :
    Continuous (forcing M p) :=
  ((continuous_family (family_of_path hp) M).2.2.2.2.1).comp
    ((continuous_const (y := ())).prodMk continuous_id)

private theorem deriv_cohort (M : Model) {p : ℝ → ℝ × ℝ} (hp : Continuous p) (c t : ℝ) :
    HasDerivAt (cohort M p c) (growth M p c t * cohort M p c t) t := by
  have h := ((deriv_primitive (continuous_growth M hp c) (elapsed c) t).exp).const_mul
    (activeRate M (p (elapsed c)).2 / M.ρd * quiescent M p (elapsed c))
  exact h.congr_deriv (by unfold cohort; ring)

private theorem integral_density (M : Model) (p : ℝ → ℝ × ℝ) (t : ℝ) :
    (∫ x in (0 : ℝ)..1, density M p x t) =
      M.ρd * ∫ c in t - 1 / M.ρd..t, cohort M p c t := by
  unfold density
  rw [integral_comp_div (fun x => cohort M p (t - x) t) M.ρd_pos.ne', zero_div,
    integral_comp_sub_left (fun c => cohort M p c t) t, sub_zero, smul_eq_mul]

set_option maxHeartbeats 1200000 in
-- The fixed-point construction checks growth bounds and equicontinuity on every compact interval.
private theorem exists_global_path (M : Model) {m : ℝ} (hm : 0 < m) :
    ∃ p : ℝ → ℝ × ℝ, Continuous p ∧
      (∀ t, 0 ≤ (p t).1 ∧ 0 ≤ (p t).2) ∧
      p 0 = (M.ρd * m / M.ω m, m) ∧
      (∀ t, update M (M.ρd * m / M.ω m) p t = p t) ∧
      ∀ t, 0 < quiescent M p t := by
  obtain ⟨C, hC, hr⟩ := exists_returnRate_bound M
  let k := M.ω 0
  let d := 1 / M.ρd
  let a := M.ρd * m / M.ω m
  let D := k / M.ρd * exp (M.b * d)
  let K := k + C * D
  have hb := M.b_pos
  have hρ := M.ρd_pos
  have hk : 0 < k := M.ω_pos 0 le_rfl
  have hd : 0 < d := one_div_pos.mpr M.ρd_pos
  have ha : 0 < a := div_pos (mul_pos M.ρd_pos hm) (M.ω_pos m hm.le)
  have hD : 0 < D := mul_pos (div_pos hk M.ρd_pos) (exp_pos _)
  have hK : 0 < K := add_pos hk (mul_pos hC hD)
  have hinit : activeRate M m / M.ρd * a = m := by
    have hω := (M.ω_pos m hm.le).ne'
    simp only [activeRate, max_eq_right hm.le, a]
    field_simp [M.ρd_pos.ne', hω]
  have hmD : m ≤ D * a := by
    rw [← hinit]
    dsimp [D]
    gcongr
    calc
      activeRate M m / M.ρd ≤ k / M.ρd :=
        div_le_div_of_nonneg_right (activeRate_le M m) M.ρd_pos.le
      _ ≤ k / M.ρd * exp (M.b * d) :=
        le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))
  -- Bound the quiescent population after multiplication by the integrating factor and
  -- bound the total proliferating population separately.
  let B (t : ℝ) := (a * exp ((K + k) * elapsed t), D * (a * exp (K * elapsed t)))
  let H (T : ℝ) := k / M.ρd * (a * exp (K * T)) * exp ((M.b + C) * T)
  let L (n : ℕ) := (K + k) * (a * exp ((K + k) * n)) +
    M.ρd * (((M.b + C) * H n) * d + 2 * H n)
  let S := pathSet (a, m) B L
  have hL (n : ℕ) : 0 ≤ L n := by dsimp [L, H]; positivity
  have hz : (fun _ : ℝ => (a, m)) ∈ S := by
    refine ⟨rfl, fun t => ⟨⟨ha.le, ?_⟩, ⟨hm.le, ?_⟩⟩, fun n s hs t ht => ?_⟩
    · exact le_mul_of_one_le_right ha.le
        (one_le_exp_iff.mpr (mul_nonneg (add_nonneg hK.le hk.le) (le_max_left _ _)))
    · exact hmD.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right ha.le
          (one_le_exp_iff.mpr (mul_nonneg hK.le (le_max_left _ _)) )) hD.le)
    · simpa only [dist_self] using mul_nonneg (hL n) (dist_nonneg (x := s) (y := t))
  have hEval := continuous_pathEval (a, m) B L
  have hp (p : S) : Continuous p.val :=
    hEval.comp (continuous_const.prodMk continuous_id)
  have hA0 (p : S) (t : ℝ) : 0 ≤ quiescent M p.val t :=
    mul_nonneg (exp_pos _).le (p.2.2.1 t).1.1
  have hA (p : S) (t : ℝ) : quiescent M p.val t ≤ a * exp (K * elapsed t) := by
    unfold quiescent
    calc
      _ ≤ exp (-k * elapsed t) * (a * exp ((K + k) * elapsed t)) :=
        mul_le_mul_of_nonneg_left (p.2.2.1 t).1.2 (exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← exp_add]
        congr 2
        ring
  have hcohort0 (p : S) (c t : ℝ) : 0 ≤ cohort M p.val c t :=
    mul_nonneg (mul_nonneg (div_nonneg (activeRate_pos M _).le M.ρd_pos.le)
      (hA0 p _)) (exp_pos _).le
  have hestimate (p : S) {c t T E : ℝ} (he : elapsed c ≤ T)
      (hi : (∫ s in elapsed c..t, growth M p.val c s) ≤ E) :
      cohort M p.val c t ≤ k / M.ρd * (a * exp (K * T)) * exp E := by
    have hA' := hA p (elapsed c)
    have he0 : 0 ≤ elapsed c := le_max_left _ _
    rw [elapsed_eq he0] at hA'
    have hle := hA'.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hK.le)) ha.le)
    exact mul_le_mul
      (mul_le_mul (div_le_div_of_nonneg_right (activeRate_le M _) M.ρd_pos.le)
        hle (hA0 p _) (div_pos hk M.ρd_pos).le)
      (exp_le_exp.mpr hi) (exp_pos _).le (by positivity)
  have hcohort (p : S) {c t : ℝ} (ht : 0 ≤ t) (hc : t - d ≤ c) (hct : c ≤ t) :
      cohort M p.val c t ≤ D * (a * exp (K * t)) := by
    have he : elapsed c ≤ t := max_le ht hct
    have hi : (∫ s in elapsed c..t, growth M p.val c s) ≤ M.b * d := by
      calc
        _ ≤ ∫ _ in elapsed c..t, M.b :=
          integral_mono_on he ((continuous_growth M (hp p) c).intervalIntegrable _ _)
            intervalIntegrable_const (fun s _ =>
              sub_le_self _ (returnRate_pos M _ _).le)
        _ = (t - elapsed c) * M.b := by simp
        _ ≤ _ := by
          rw [mul_comm M.b]
          exact mul_le_mul_of_nonneg_right (by
            have : c ≤ elapsed c := le_max_right _ _
            linarith) M.b_pos.le
    calc
      _ ≤ k / M.ρd * (a * exp (K * t)) * exp (M.b * d) := hestimate p he hi
      _ = _ := by dsimp [D]; ring
  have hden (p : S) {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Icc 0 1) :
      density M p.val x t ≤ D * (a * exp (K * t)) :=
    hcohort p ht (sub_le_sub_left (div_le_div_of_nonneg_right hx.2 M.ρd_pos.le) t)
      (sub_le_self t (div_nonneg hx.1 M.ρd_pos.le))
  have hdenC (p : S) (t : ℝ) : Continuous (fun x => density M p.val x t) :=
    (continuous_density M (hp p)).comp (continuous_id.prodMk continuous_const)
  have hF (p : S) {t : ℝ} (ht : 0 ≤ t) :
      forcing M p.val t ∈ Icc 0 ((K + k) * (a * exp ((K + k) * t))) := by
    have hg : Continuous (fun x => returnRate M x (quiescent M p.val t) * density M p.val x t) :=
      ((continuous_returnRate M).comp (continuous_id.prodMk continuous_const)).mul (hdenC p t)
    have hgi : (∫ x in (0 : ℝ)..1,
        returnRate M x (quiescent M p.val t) * density M p.val x t) ≤
        C * (D * (a * exp (K * t))) := by
      calc
        _ ≤ ∫ _ in (0 : ℝ)..1, C * (D * (a * exp (K * t))) :=
          integral_mono_on zero_le_one (hg.intervalIntegrable _ _) intervalIntegrable_const
            (fun x hx => mul_le_mul (hr _ _) (hden p ht hx) (hcohort0 p _ _) hC.le)
        _ = _ := by simp
    unfold forcing
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr (activeRate_le M _)) (p.2.2.1 t).1.1)
      (mul_nonneg (exp_pos _).le (integral_nonneg zero_le_one fun x _ =>
        mul_nonneg (returnRate_pos M _ _).le (hcohort0 p _ _))), ?_⟩
    calc
      _ ≤ k * (a * exp ((K + k) * t)) + exp (k * t) * (C * (D * (a * exp (K * t)))) := by
        apply add_le_add _ (mul_le_mul_of_nonneg_left hgi (exp_pos _).le)
        apply mul_le_mul (sub_le_self _ (activeRate_pos M _).le) _ (p.2.2.1 t).1.1 hk.le
        simpa only [B, elapsed_eq ht] using (p.2.2.1 t).1.2
      _ = K * (a * exp ((K + k) * t)) := by
        have he : exp (k * t) * exp (K * t) = exp ((K + k) * t) := by
          rw [← exp_add]
          congr 1
          ring
        rw [← he]
        dsimp [K]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk.le) (by positivity)
  have hFupper (p : S) {t : ℝ} (ht : 0 ≤ t) :
      a + (∫ s in (0 : ℝ)..t, forcing M p.val s) ≤ a * exp ((K + k) * t) := by
    have hE (s : ℝ) : HasDerivAt (fun s => a * exp ((K + k) * s))
        ((K + k) * (a * exp ((K + k) * s))) s := by
      apply (((hasDerivAt_id s).const_mul (K + k)).exp.const_mul a).congr_deriv
      simp only [id_eq, mul_one]
      ring
    have hEc : Continuous (fun s : ℝ => (K + k) * (a * exp ((K + k) * s))) := by fun_prop
    have he := integral_eq_sub_of_hasDerivAt (fun s _ => hE s)
      (hEc.intervalIntegrable 0 t)
    simp only [mul_zero, exp_zero, mul_one] at he
    have hle := integral_mono_on (μ := volume) ht
      ((continuous_forcing M (hp p)).intervalIntegrable 0 t)
      (hEc.intervalIntegrable 0 t) (fun s hs => (hF p hs.1).2)
    linarith
  have hcohortB (p : S) {T c u : ℝ} (hT : 0 ≤ T) (hc : c ≤ T) (hu : u ∈ Icc 0 T) :
      |cohort M p.val c u| ≤ H T := by
    rw [abs_of_nonneg (hcohort0 p _ _)]
    have hel : elapsed c ≤ T := max_le hT hc
    have hgabs (s : ℝ) : |growth M p.val c s| ≤ M.b + C := by
      unfold growth
      exact (abs_sub _ _).trans
        (by rw [abs_of_pos M.b_pos, abs_of_pos (returnRate_pos M _ _)]; gcongr; exact hr _ _)
    have hi : (∫ s in elapsed c..u, growth M p.val c s) ≤ (M.b + C) * T := by
      refine (le_abs_self _).trans ?_
      have hh : |u - elapsed c| ≤ T :=
        abs_le.mpr ⟨by linarith [hu.1], (sub_le_self u (le_max_left 0 c)).trans hu.2⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le_const (f := growth M p.val c) (a := elapsed c)
          (b := u) (C := M.b + C) fun s _ => by simpa only [Real.norm_eq_abs] using hgabs s)
    exact hestimate p hel hi
  have hcohortLip (p : S) {T c s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
      (hc : c ≤ T) :
      |cohort M p.val c t - cohort M p.val c s| ≤ (M.b + C) * H T * (t - s) := by
    have hT := hs.trans (hst.trans ht)
    have hg (u : ℝ) : |growth M p.val c u| ≤ M.b + C := by
      unfold growth
      exact (abs_sub _ _).trans
        (by rw [abs_of_pos M.b_pos, abs_of_pos (returnRate_pos M _ _)]; gcongr; exact hr _ _)
    have hder (u : ℝ) : HasDerivAt (cohort M p.val c)
        (growth M p.val c u * cohort M p.val c u) u := deriv_cohort M (hp p) c u
    have hb (u : ℝ) (hu : u ∈ Icc 0 T) : ‖deriv (cohort M p.val c) u‖ ≤ (M.b + C) * H T := by
      rw [(hder u).deriv, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hg u) (hcohortB p hT hc hu) (abs_nonneg _) (by positivity)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using
      (Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => (hder u).differentiableAt)
        hb (convex_Icc 0 T) ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩)
  have hmap (p : S) : update M a p.val ∈ S := by
    refine ⟨?_, ?_, ?_⟩
    · have h0 : elapsed 0 = 0 := elapsed_eq le_rfl
      have hx (x : ℝ) (hx : x ∈ uIcc 0 1) : density M p.val x 0 = m := by
        rw [uIcc_of_le zero_le_one] at hx
        have hx0 : 0 ≤ x := hx.1
        have he : elapsed (0 - x / M.ρd) = 0 :=
          max_eq_left (sub_nonpos.mpr (div_nonneg hx0 M.ρd_pos.le))
        have hpinit : p.val 0 = (a, m) := p.property.1
        rw [density, cohort, he, integral_same, exp_zero, mul_one]
        simpa only [quiescent, h0, hpinit, mul_zero, exp_zero, one_mul] using hinit
      change (a + (∫ s in (0 : ℝ)..elapsed 0, forcing M p.val s),
        ∫ x in (0 : ℝ)..1, density M p.val x (elapsed 0)) = (a, m)
      simp [h0, integral_congr hx]
    · intro t
      have ht : 0 ≤ elapsed t := le_max_left _ _
      refine ⟨⟨?_, hFupper p ht⟩, ⟨?_, ?_⟩⟩
      · exact add_nonneg ha.le (integral_nonneg ht fun s hs => (hF p hs.1).1)
      · exact integral_nonneg zero_le_one fun x _ => hcohort0 p _ _
      · have hh := integral_mono_on (μ := volume) zero_le_one
          ((hdenC p (elapsed t)).intervalIntegrable 0 1)
          (intervalIntegrable_const (c := D * (a * exp (K * elapsed t))))
          (fun _ hx => hden p ht hx)
        simpa only [B, update, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          one_mul] using hh
    · intro n s hs t ht
      wlog hst : s ≤ t generalizing s t
      · rw [dist_comm (update M a p.val s), dist_comm s t]
        exact this t ht s hs (le_of_not_ge hst)
      have hsn : 0 ≤ elapsed s := le_max_left _ _
      have hsn' : elapsed s ≤ elapsed t := elapsed_mono hst
      have htn : elapsed t ≤ (n : ℝ) := max_le (Nat.cast_nonneg n) ht.2
      have hel : elapsed t - elapsed s ≤ t - s := by
        by_cases hh : 0 ≤ s
        · rw [elapsed_eq hh, elapsed_eq (hh.trans hst)]
        · have h : s ≤ 0 := le_of_not_ge hh
          change max 0 t - max 0 s ≤ t - s
          rw [max_eq_left h, sub_zero]
          exact max_le (sub_nonneg.mpr hst) (by linarith only [h])
      have hf : |(update M a p.val t).1 - (update M a p.val s).1| ≤
          (K + k) * (a * exp ((K + k) * ↑n)) * (elapsed t - elapsed s) := by
        simp only [update, add_sub_add_left_eq_sub]
        rw [integral_interval_sub_left ((continuous_forcing M (hp p)).intervalIntegrable _ _)
          ((continuous_forcing M (hp p)).intervalIntegrable _ _)]
        apply abs_primitive_le hsn'
        intro u hu
        rw [abs_of_nonneg (hF p (hsn.trans hu.1)).1]
        exact (hF p (hsn.trans hu.1)).2.trans (by
          gcongr
          exact hu.2.trans htn)
      have hg : |(update M a p.val t).2 - (update M a p.val s).2| ≤
          M.ρd * (((M.b + C) * H n) * d + 2 * H n) * (elapsed t - elapsed s) := by
        simp only [update, integral_density, ← mul_sub, abs_mul, abs_of_pos M.ρd_pos]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (window_lipschitz (continuous_cohort M (hp p)) hd.le hsn hsn' htn
            (fun c hc => hcohortB p (Nat.cast_nonneg n) hc.2 ⟨hsn.trans hsn', htn⟩)
            (fun c hc => hcohortLip p hsn hsn' htn hc.2)) M.ρd_pos.le
      rw [dist_comm (update M a p.val s), Prod.dist_eq,
        Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      refine (max_le (hf.trans ?_) (hg.trans ?_))
      · calc
          _ ≤ L n * (elapsed t - elapsed s) := by
            apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hsn')
            dsimp [L, H]
            exact le_add_of_nonneg_right (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hel (hL n)
      · calc
          _ ≤ L n * (elapsed t - elapsed s) := by
            apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hsn')
            dsimp [L]
            exact le_add_of_nonneg_left (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hel (hL n)
  let updateS (p : S) : S := ⟨update M a p.val, hmap p⟩
  have huc : Continuous updateS := by
    apply Continuous.subtype_mk
    exact continuous_pi fun t =>
      ((continuous_family hEval M).2.2.2.2.2 a).comp
        (continuous_id.prodMk continuous_const)
  let instCompactPaths : CompactSpace S :=
    isCompact_iff_compactSpace.mp (isCompact_pathSet (a, m) B L)
  obtain ⟨p, hpfix⟩ := MathlibExt.Analysis.SchauderTychonoff.exists_fixedPoint
    ⟨_, hz⟩ (convex_pathSet (a, m) B L) updateS huc
  have hfix (t : ℝ) : update M a p.val t = p.val t :=
    congrArg (fun q : S => q.val t) hpfix
  refine ⟨p.val, hp p, fun t => ⟨(p.2.2.1 t).1.1, (p.2.2.1 t).2.1⟩, p.2.1, hfix, ?_⟩
  intro t
  refine mul_pos (exp_pos _) (ha.trans_le ?_)
  rw [← hfix t]
  exact le_add_of_nonneg_right
    (integral_nonneg (le_max_left 0 t) fun s hs => (hF p hs.1).1)

private theorem mass_eq (M : Model) {p : ℝ → ℝ × ℝ} {a : ℝ}
    (hfix : ∀ t, update M a p t = p t) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..1, density M p x t) = (p t).2 := by
  simpa only [update, elapsed_eq ht] using congrArg Prod.snd (hfix t)

private theorem path_isSolution (M : Model) {p : ℝ → ℝ × ℝ} {a : ℝ}
    (hp : Continuous p) (hp0 : ∀ t, 0 ≤ (p t).1 ∧ 0 ≤ (p t).2)
    (hfix : ∀ t, update M a p t = p t) :
    M.IsSolution (quiescent M p) (density M p) := by
  have hA (t : ℝ) : 0 ≤ quiescent M p t := mul_nonneg (exp_pos _).le (hp0 t).1
  have hAc : Continuous (quiescent M p) :=
    ((continuous_const.max continuous_id).const_mul _).rexp.mul hp.fst
  refine ⟨fun t _ => hA t, fun _ _ _ _ => ?_, hAc.continuousOn,
    (continuous_density M hp).continuousOn, ?_, ?_, ?_⟩
  · exact mul_nonneg
      (mul_nonneg (div_nonneg (activeRate_pos M _).le M.ρd_pos.le) (hA _)) (exp_pos _).le
  · intro t ht
    have hP : HasDerivAt (fun t => (p t).1) (forcing M p t) t := by
      apply ((deriv_primitive (continuous_forcing M hp) 0 t).const_add a).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simpa only [update, elapsed_eq hs.le] using (congrArg Prod.fst (hfix s)).symm
    have hE : HasDerivAt (fun t => exp (-M.ω 0 * t))
        (exp (-M.ω 0 * t) * -M.ω 0) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-M.ω 0)).exp
    have hQ : HasDerivAt (quiescent M p)
        (exp (-M.ω 0 * t) * -M.ω 0 * (p t).1 + exp (-M.ω 0 * t) * forcing M p t) t := by
      apply (hE.mul hP).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact congrArg (fun v => exp (-M.ω 0 * v) * (p s).1) (elapsed_eq hs.le)
    have hR : (∫ x in (0 : ℝ)..1, returnRate M x (quiescent M p t) * density M p x t) =
        ∫ x in (0 : ℝ)..1, M.α x (quiescent M p t) * density M p x t := by
      apply integral_congr
      rw [uIcc_of_le zero_le_one]
      intro x hx
      dsimp only
      rw [returnRate_eq M hx (hA t)]
    have he : exp (-M.ω 0 * t) * exp (M.ω 0 * t) = 1 := by
      rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
    refine hQ.congr_deriv ?_
    rw [mass_eq M hfix ht.le]
    simp only [forcing, activeRate, max_eq_right (hp0 t).2]
    rw [hR]
    simp only [quiescent, elapsed_eq ht.le]
    rw [mul_add, ← mul_assoc (exp (-M.ω 0 * t)) (exp (M.ω 0 * t)), he, one_mul]
    ring
  · intro t ht x hx
    let c := t - x / M.ρd
    have hct : M.ρd * (t - c) = x := by
      dsimp [c]
      rw [sub_sub_cancel, mul_div_cancel₀ _ M.ρd_pos.ne']
    have heq : (fun s => density M p (x + M.ρd * s) (t + s)) =
        fun s => cohort M p c (t + s) := by
      funext s
      unfold density
      congr 1
      dsimp [c]
      field_simp [M.ρd_pos.ne']
      ring
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id 0).const_add t
    have hh := (deriv_cohort M hp c (t + 0)).comp 0 hlin
    simpa only [add_zero, mul_one, Function.comp_def, growth, hct,
      returnRate_eq M ⟨hx.1.le, hx.2.le⟩ (hA t), density, c] using hh
  · intro t ht
    rw [mass_eq M hfix ht.le]
    simp [density, cohort, elapsed_eq ht.le, activeRate, max_eq_right (hp0 t).2]

private noncomputable def transportWeight (M : Model) (x : ℝ) : ℝ :=
  exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - returnRate M s 0))

private theorem continuous_transportWeight (M : Model) : Continuous (transportWeight M) := by
  have hc : Continuous (fun s => M.b - returnRate M s 0) :=
    continuous_const.sub ((continuous_returnRate M).comp
      (continuous_id.prodMk continuous_const))
  exact ((continuous_iff_continuousAt.mpr fun t =>
    (deriv_primitive hc 0 t).continuousAt).const_mul (1 / M.ρd)).rexp

private theorem threshold_margin (M : Model) (h : 1 < M.reproductionNumber) :
    ∃ ε > 0, M.ω 0 + ε <
      M.ω ε / M.ρd * exp (-ε * (1 / M.ρd)) *
        ∫ x in (0 : ℝ)..1, M.α x ε * transportWeight M x := by
  let G (r : ℝ) := activeRate M r / M.ρd * exp (-r * (1 / M.ρd)) *
    (∫ x in (0 : ℝ)..1, returnRate M x r * transportWeight M x) - (M.ω 0 + r)
  have hc : Continuous G := by
    exact ((((continuous_activeRate M).div_const M.ρd).mul (by fun_prop)).mul
      (continuous_parametric_intervalIntegral_of_continuous'
        (((continuous_returnRate M).comp (continuous_snd.prodMk continuous_fst)).mul
          ((continuous_transportWeight M).comp continuous_snd)) 0 1)).sub (by fun_prop)
  have hR : (1 / M.ρd) * (∫ x in (0 : ℝ)..1, returnRate M x 0 * transportWeight M x) =
      M.reproductionNumber := by
    unfold Model.reproductionNumber Model.reproductionIntegral
    congr 1
    apply integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    dsimp only
    rw [returnRate_eq M hx le_rfl, transportWeight]
    have hi : (∫ s in (0 : ℝ)..x, (M.b - returnRate M s 0)) =
        ∫ s in (0 : ℝ)..x, (M.b - M.α s 0) := by
      apply integral_congr
      rw [uIcc_of_le hx.1]
      intro s hs
      dsimp only
      rw [returnRate_eq M ⟨hs.1, hs.2.trans hx.2⟩ le_rfl]
    rw [hi]
  have hG : 0 < G 0 := by
    dsimp [G, activeRate]
    simp only [max_self, neg_zero, zero_mul, exp_zero, mul_one, add_zero]
    have hh := mul_lt_mul_of_pos_left h (M.ω_pos 0 le_rfl)
    rw [← hR] at hh
    linarith [show M.ω 0 / M.ρd *
      (∫ x in (0 : ℝ)..1, returnRate M x 0 * transportWeight M x) =
      M.ω 0 * ((1 / M.ρd) * ∫ x in (0 : ℝ)..1,
        returnRate M x 0 * transportWeight M x) by ring]
  have hev₀ : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < G r := hc.continuousAt (Ioi_mem_nhds hG)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < G r := hev₀.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hGε⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hI : (∫ x in (0 : ℝ)..1, returnRate M x ε * transportWeight M x) =
      ∫ x in (0 : ℝ)..1, M.α x ε * transportWeight M x := by
    apply integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    dsimp only
    rw [returnRate_eq M hx hε.le]
  refine ⟨ε, hε, ?_⟩
  simpa only [G, activeRate, max_eq_right hε.le, hI, sub_pos] using hGε

private theorem cohort_lower (M : Model) {p : ℝ → ℝ × ℝ} (hp : Continuous p)
    (hA : ∀ t, 0 ≤ quiescent M p t) {t x : ℝ} (hx : x ∈ Icc 0 1)
    (hc : 0 ≤ t - x / M.ρd) :
    activeRate M (p (t - x / M.ρd)).2 / M.ρd *
      quiescent M p (t - x / M.ρd) * transportWeight M x ≤ density M p x t := by
  let c := t - x / M.ρd
  have hct : c ≤ t := sub_le_self _ (div_nonneg hx.1 M.ρd_pos.le)
  have hlast : M.ρd * (t - c) = x := by
    dsimp [c]
    rw [sub_sub_cancel, mul_div_cancel₀ _ M.ρd_pos.ne']
  have hrate : Continuous (fun s => M.b - returnRate M s 0) :=
    continuous_const.sub ((continuous_returnRate M).comp (continuous_id.prodMk continuous_const))
  have hcomp : Continuous (fun s => M.b - returnRate M (M.ρd * (s - c)) 0) :=
    hrate.comp ((continuous_id.sub continuous_const).const_mul _)
  have hsubst : (∫ s in c..t, (M.b - returnRate M (M.ρd * (s - c)) 0)) =
      (1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - returnRate M s 0) := by
    rw [integral_comp_sub_right (fun s => M.b - returnRate M (M.ρd * s) 0) c,
      sub_self, integral_comp_mul_left (fun s => M.b - returnRate M s 0) M.ρd_pos.ne',
      mul_zero, hlast, smul_eq_mul, one_div]
  have hg : (1 / M.ρd) * (∫ s in (0 : ℝ)..x, (M.b - returnRate M s 0)) ≤
      ∫ s in c..t, growth M p c s := by
    rw [← hsubst]
    refine integral_mono_on hct (hcomp.intervalIntegrable _ _)
      ((continuous_growth M hp c).intervalIntegrable _ _) fun s hs => ?_
    have hy : M.ρd * (s - c) ∈ Icc 0 1 :=
      ⟨mul_nonneg M.ρd_pos.le (sub_nonneg.mpr hs.1),
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 c) M.ρd_pos.le).trans
          (hlast.trans_le hx.2)⟩
    unfold growth
    rw [returnRate_eq M hy le_rfl, returnRate_eq M hy (hA s)]
    exact sub_le_sub_left ((M.α_strictAntiOn _ hy).antitoneOn le_rfl (hA s) (hA s)) _
  change _ ≤ cohort M p c t
  rw [cohort, elapsed_eq hc, transportWeight]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hg)
    (mul_nonneg (div_nonneg (activeRate_pos M _).le M.ρd_pos.le) (hA _))

set_option maxHeartbeats 1000000 in
-- Combining the characteristic estimates at the minimizing time uses nonlinear arithmetic.
/-- **Instability above the threshold** (Doumic-Jauffret, Kim and Perthame, Proposition 5.5).
In the leukaemic stem cell model
(`Model`: maturation speed `ρd > 0`, net division rate `b > 0`, return rate `α(x, A)` continuous,
positive, strictly decreasing in `A` and tending to `0`, and activation rate `ω(y)` continuous,
positive, strictly decreasing in `y` and tending to `0`, on `x ∈ [0, 1]` and `A, y ≥ 0`), if
`ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx > 1`, then the zero steady state is
unstable: it is not Lyapunov stable among nonnegative solutions for the total population
`A(t) + ∫₀¹ Ω(x, t) dx`. The source's proof of Proposition 5.5 uses a bound on `∂α/∂A`, which
`Model` does not assume: it does not require `α` to be differentiable in `A`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.5. -/
public theorem not_zeroStable_of_one_lt_reproductionNumber (M : Model)
    (h : 1 < M.reproductionNumber) : ¬ M.ZeroStable := by
  intro hStable
  obtain ⟨ε, hε, hmargin⟩ := threshold_margin M h
  obtain ⟨δ, hδ, hδstable⟩ := hStable ε hε
  let B := 1 + M.ρd / M.ω 1
  have hω1 : 0 < M.ω 1 := M.ω_pos 1 zero_le_one
  have hB : 0 < B := add_pos one_pos (div_pos M.ρd_pos hω1)
  let m := min 1 (δ / (2 * B))
  have hm : 0 < m := lt_min one_pos (div_pos hδ (mul_pos two_pos hB))
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmω : M.ω 1 ≤ M.ω m := M.ω_strictAntiOn.antitoneOn hm.le zero_le_one hm1
  have hmδ : M.ρd * m / M.ω m + m < δ := by
    calc
      _ ≤ M.ρd * m / M.ω 1 + m := by
        exact add_le_add (div_le_div_of_nonneg_left
          (mul_pos M.ρd_pos hm).le hω1 hmω) le_rfl
      _ = B * m := by dsimp [B]; ring
      _ ≤ B * (δ / (2 * B)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  obtain ⟨p, hp, hp0, hinit, hfix, hpos⟩ := exists_global_path M hm
  let A := quiescent M p
  let Ω := density M p
  have hsol : M.IsSolution A Ω := path_isSolution M hp hp0 hfix
  have hsmall : ∀ t : ℝ, 0 ≤ t → A t + (p t).2 < ε := by
    intro t ht
    rw [← mass_eq M hfix ht]
    refine hδstable A Ω hsol ?_ t ht
    change quiescent M p 0 + (∫ x in (0 : ℝ)..1, density M p x 0) < δ
    rw [mass_eq M hfix le_rfl]
    simpa [quiescent, elapsed_eq (le_refl (0 : ℝ)), hinit] using hmδ
  have hA (t : ℝ) (ht : 0 ≤ t) : A t < ε :=
    (le_add_of_nonneg_right (hp0 t).2).trans_lt (hsmall t ht)
  have hU (t : ℝ) (ht : 0 ≤ t) : (p t).2 < ε :=
    (le_add_of_nonneg_left (hpos t).le).trans_lt (hsmall t ht)
  let d := 1 / M.ρd
  have hd : 0 < d := one_div_pos.mpr M.ρd_pos
  -- At a minimum of the rescaled population, all cohorts born since time zero have
  -- a lower bound in terms of the quiescent population at the minimum.
  let q (t : ℝ) := exp (-ε * t) * A t
  have hqpos (t : ℝ) : 0 < q t := mul_pos (exp_pos _) (hpos t)
  have hAc : Continuous A := ((continuous_const.max continuous_id).const_mul _).rexp.mul hp.fst
  have hqc : Continuous q := ((continuous_id.const_mul (-ε)).rexp).mul hAc
  obtain ⟨u, hu, humin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hd.le) hqc.continuousOn
  let T := d + (ε / q u + 1) / ε
  have hTd : d ≤ T := le_add_of_nonneg_right
    (div_pos (add_pos (div_pos hε (hqpos u)) one_pos) hε).le
  have hT : 0 ≤ T := hd.le.trans hTd
  have hqT : q T < q u := by
    have hmul : ε * T = ε * d + (ε / q u + 1) := by
      dsimp [T]
      rw [mul_add, mul_div_cancel₀ _ hε.ne']
    have hlarge : ε / q u < exp (ε * T) := by
      refine lt_of_lt_of_le ?_ (add_one_le_exp (ε * T))
      rw [hmul]
      linarith [mul_pos hε hd]
    have hlarge' : ε < exp (ε * T) * q u := (div_lt_iff₀ (hqpos u)).mp hlarge
    dsimp [q]
    rw [neg_mul, exp_neg, inv_mul_lt_iff₀ (exp_pos _)]
    exact (hA T hT).trans hlarge'
  obtain ⟨t, ht, htmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hT) hqc.continuousOn
  have htd : d < t := by
    by_contra! htt
    exact (not_lt_of_ge (humin ⟨ht.1, htt⟩))
      ((htmin (right_mem_Icc.mpr hT)).trans_lt hqT)
  have htpos : 0 < t := hd.trans htd
  let coeff := M.ω ε / M.ρd * exp (-ε * d) * A t
  have hcoeff : 0 ≤ coeff :=
    mul_nonneg (mul_nonneg (div_pos (M.ω_pos ε hε.le) M.ρd_pos).le (exp_pos _).le)
      (hpos t).le
  have hlower (x : ℝ) (hx : x ∈ Icc 0 1) :
      coeff * (M.α x ε * transportWeight M x) ≤ M.α x (A t) * Ω x t := by
    let c := t - x / M.ρd
    have hxd : x / M.ρd ≤ d := div_le_div_of_nonneg_right hx.2 M.ρd_pos.le
    have hc : 0 ≤ c := sub_nonneg.mpr (hxd.trans htd.le)
    have hct : c ≤ t := sub_le_self _ (div_nonneg hx.1 M.ρd_pos.le)
    have hmin : q t ≤ q c := htmin ⟨hc, hct.trans ht.2⟩
    have hel : exp (-ε * d) * A t ≤ A c := by
      apply le_of_mul_le_mul_left _ (exp_pos (-ε * c))
      calc
        _ = exp (-ε * (c + d)) * A t := by
          rw [← mul_assoc, ← exp_add]
          congr 2
          ring
        _ ≤ q t := by
          apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr _) (hpos t).le
          exact mul_le_mul_of_nonpos_left (by dsimp [c]; linarith) (neg_nonpos.mpr hε.le)
        _ ≤ q c := hmin
    have hω : M.ω ε ≤ activeRate M (p c).2 := by
      rw [activeRate, max_eq_right (hp0 c).2]
      exact M.ω_strictAntiOn.antitoneOn (hp0 c).2 hε.le (hU c hc).le
    have hΩ : coeff * transportWeight M x ≤ Ω x t := by
      calc
        _ ≤ activeRate M (p c).2 / M.ρd * A c * transportWeight M x := by
          unfold coeff
          rw [mul_assoc (M.ω ε / M.ρd) _ (A t)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (div_le_div_of_nonneg_right hω M.ρd_pos.le) hel
              (mul_nonneg (exp_pos _).le (hpos t).le) (div_pos (activeRate_pos M _) M.ρd_pos).le)
            (exp_pos _).le
        _ ≤ _ := cohort_lower M hp (fun s => (hpos s).le) hx hc
    have hα := (M.α_strictAntiOn x hx).antitoneOn (hpos t).le hε.le (hA t htpos.le).le
    calc
      _ = M.α x ε * (coeff * transportWeight M x) := by ring
      _ ≤ _ := mul_le_mul hα hΩ (mul_nonneg hcoeff (exp_pos _).le)
        (M.α_pos x hx _ (hpos t).le).le
  have hαcont (a : ℝ) (ha : 0 ≤ a) : ContinuousOn (fun x => M.α x a) (Icc 0 1) :=
    M.α_continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx, ha⟩)
  have hi₁ := (hαcont ε hε.le).mul (continuous_transportWeight M).continuousOn
  have hi₂ := (hαcont (A t) (hpos t).le).mul
    ((continuous_density M hp).comp (continuous_id.prodMk (continuous_const (y := t)))).continuousOn
  have hgain : (∫ x in (0 : ℝ)..1, coeff * (M.α x ε * transportWeight M x)) ≤
      ∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t :=
    integral_mono_on zero_le_one
      ((hi₁.const_mul coeff).intervalIntegrable_of_Icc zero_le_one)
      (hi₂.intervalIntegrable_of_Icc zero_le_one) hlower
  rw [intervalIntegral.integral_const_mul] at hgain
  let U := ∫ x in (0 : ℝ)..1, Ω x t
  let gain := ∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t
  have hωU : M.ω U ≤ M.ω 0 := by
    change M.ω (∫ x in (0 : ℝ)..1, density M p x t) ≤ M.ω 0
    rw [mass_eq M hfix htpos.le]
    exact M.ω_strictAntiOn.antitoneOn le_rfl (hp0 t).2 (hp0 t).2
  have hderpos : 0 < -M.ω U * A t + gain - ε * A t := by
    have h₁ := mul_lt_mul_of_pos_right hmargin (hpos t)
    have h₂ := mul_le_mul_of_nonneg_right hωU (hpos t).le
    have h₃ : (M.ω ε / M.ρd * exp (-ε * d) *
        (∫ x in (0 : ℝ)..1, M.α x ε * transportWeight M x)) * A t ≤ gain := by
      calc
        _ = coeff * (∫ x in (0 : ℝ)..1, M.α x ε * transportWeight M x) := by
          dsimp [coeff]
          ring
        _ ≤ gain := hgain
    dsimp [d] at h₃
    nlinarith only [h₁, h₂, h₃]
  have hqDeriv : HasDerivAt q
      (exp (-ε * t) * (-M.ω U * A t + gain - ε * A t)) t := by
    have he : HasDerivAt (fun t => exp (-ε * t)) (exp (-ε * t) * -ε) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-ε)).exp
    exact (he.mul (hsol.hasDerivAt_quiescent t htpos)).congr_deriv (by dsimp [U, gain]; ring)
  have hfirst := MathlibExt.Analysis.Calculus.IntervalMinimizer.mul_sub_nonneg_of_isMinOn_Icc
    ht htmin hqDeriv (left_mem_Icc.mpr hT)
  exact (not_lt_of_ge hfirst)
    (mul_neg_of_pos_of_neg (mul_pos (exp_pos _) hderpos) (sub_neg.mpr htpos))

end WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted
