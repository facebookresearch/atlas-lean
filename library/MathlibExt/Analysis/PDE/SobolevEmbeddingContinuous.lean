/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
import MathlibExt.Analysis.PDE.WeakMollification
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobolev representatives on a bounded Lipschitz domain

Each Lipschitz chart admits a common inward cone. Averaging Taylor's formula over that cone
bounds the value of a smooth function at its vertex by the norms of its derivatives, including
at the critical endpoint `s = d`, `p = 1`. One-sided mollification recovers the weak derivatives
on the cone, without requiring the zero extension to have global weak derivatives.

At finite exponent, translation continuity gives convergence of the mollified derivatives in
`Lᵖ`. The cone estimate then gives uniform convergence on each patch of the closure. On overlaps
these limits agree: each is the limit of the original function along neighbourhoods restricted
to its almost-everywhere values in the domain. For `p = ∞`, finite volume allows the use of the
finite exponent `d + 1`.
-/

public section

namespace WantedExt.Analysis.SobolevEmbeddingContinuousWanted

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.WeakMollification
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

private lemma closed_property_of_ae_on_open {d : ℕ} {D : Set (E d)} (hD : IsOpen D)
    {P : Set (closure D)} (hP : IsClosed P)
    (h : ∀ᵐ x ∂volume.restrict D, ∀ hx : x ∈ closure D, (⟨x, hx⟩ : closure D) ∈ P) :
    ∀ z, z ∈ P := by
  let S := Subtype.val '' P
  have hc : IsClosed S := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ hP
  have ha : ∀ᵐ x ∂volume.restrict D, x ∈ S := by
    filter_upwards [h, ae_restrict_mem hD.measurableSet] with x hx hxD
    exact ⟨⟨x, subset_closure hxD⟩, hx _, rfl⟩
  have hz : volume (Sᶜ ∩ D) = 0 := by
    rw [← Measure.restrict_apply hc.measurableSet.compl]
    exact ae_iff.mp ha
  have hDS : D ⊆ S := by
    intro x hx
    by_contra hxS
    exact ((hc.isOpen_compl.inter hD).measure_pos volume ⟨x, hxS, hx⟩).ne' hz
  intro z
  obtain ⟨w, hw, he⟩ := closure_minimal hDS hc z.property
  exact (Subtype.ext he : w = z) ▸ hw

private lemma representative_unique {d : ℕ} {D : Set (E d)} (hD : IsOpen D)
    {u : E d → ℝ} {c c' : C(closure D, ℝ)}
    (h : ∀ᵐ x ∂volume.restrict D, ∀ hx : x ∈ closure D, c ⟨x, hx⟩ = u x)
    (h' : ∀ᵐ x ∂volume.restrict D, ∀ hx : x ∈ closure D, c' ⟨x, hx⟩ = u x) : c = c' := by
  ext z
  refine closed_property_of_ae_on_open hD (isClosed_eq c.continuous c'.continuous) ?_ z
  filter_upwards [h, h'] with x hx hx' hxD
  exact (hx hxD).trans (hx' hxD).symm

private lemma representative_sup {d : ℕ} {D : Set (E d)} (hD : IsOpen D)
    {u : E d → ℝ} (hu : AEStronglyMeasurable u (volume.restrict D)) {c : C(closure D, ℝ)}
    (h : ∀ᵐ x ∂volume.restrict D, ∀ hx : x ∈ closure D, c ⟨x, hx⟩ = u x) :
    eLpNorm u ⊤ (volume.restrict D) = ⨆ x : closure D, (‖c x‖₊ : ℝ≥0∞) := by
  rw [eLpNorm_exponent_top hu]
  apply le_antisymm
  · apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [h, ae_restrict_mem hD.measurableSet] with x hx hxD
    rw [← hx (subset_closure hxD)]
    exact le_iSup (fun y : closure D => (‖c y‖₊ : ℝ≥0∞)) ⟨x, subset_closure hxD⟩
  · apply iSup_le
    have hc : Continuous (fun x : closure D => (‖c x‖₊ : ℝ≥0∞)) :=
      ENNReal.continuous_coe.comp c.continuous.nnNorm
    have hcst : Continuous (fun _ : closure D => eLpNormEssSup u (volume.restrict D)) :=
      continuous_const
    apply closed_property_of_ae_on_open hD (isClosed_le hc hcst)
    filter_upwards [h, ae_le_eLpNormEssSup (f := u) (μ := volume.restrict D)] with x hx he hxD
    change (‖c ⟨x, hxD⟩‖₊ : ℝ≥0∞) ≤ _
    rw [hx hxD]
    exact he

private lemma multiIndex_mem {d s : ℕ} {m : Fin d → ℕ} (hm : ∑ i, m i ≤ s) :
    m ∈ multiIndices d s := by
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hm⟩
  intro i
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.single_le_sum (f := m)
    (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)).trans hm))

private lemma weak_norm_lt {d s : ℕ} {p : ℝ≥0∞} {D : Set (E d)} {u : E d → ℝ}
    (hu : MemSobolevOn s p D u) {m : Fin d → ℕ} (hm : ∑ i, m i ≤ s) :
    weakDerivNorm D p m u < ⊤ := (Finset.single_le_sum (f := fun m => weakDerivNorm D p m u)
      (fun _ _ => zero_le) (multiIndex_mem hm)).trans_lt hu.2

private lemma exists_weak_memLp {d s : ℕ} {p : ℝ≥0∞} {D : Set (E d)} {u : E d → ℝ}
    (hu : MemSobolevOn s p D u) {m : Fin d → ℕ} (hm : ∑ i, m i ≤ s) :
    ∃ g, IsWeakDerivOn D m u g ∧ MemLp g p (volume.restrict D) := by
  have h := weak_norm_lt hu hm
  simp only [weakDerivNorm, iInf_lt_iff] at h
  obtain ⟨g, ⟨_, hw⟩, hfin⟩ := h
  exact ⟨g, hw, hfin⟩

private lemma norm_sobolev_eq_sum {d s : ℕ} {D : Set (E d)} (hD : IsOpen D)
    {u : E d → ℝ} {p : ℝ≥0∞} (hu : MemSobolevOn s p D u) :
    ∃ g : (Fin d → ℕ) → E d → ℝ,
      (∀ m ∈ multiIndices d s, IsWeakDerivOn D m u (g m) ∧ MemLp (g m) p (volume.restrict D)) ∧
      sobolevNorm s p D u = ∑ m ∈ multiIndices d s, eLpNorm (g m) p (volume.restrict D) := by
  classical
  have h (m : Fin d → ℕ) (hm : m ∈ multiIndices d s) :=
    exists_weak_memLp hu (Finset.mem_filter.mp hm).2
  choose G hG using h
  let g m := if hm : m ∈ multiIndices d s then G m hm else 0
  have hg (m) (hm : m ∈ multiIndices d s) :
      IsWeakDerivOn D m u (g m) ∧ MemLp (g m) p (volume.restrict D) := by
    simpa [g, hm] using hG m hm
  exact ⟨g, hg, Finset.sum_congr rfl (fun m hm =>
    norm_of_weak_deriv hD (hg m hm).1 (hg m hm).2.aestronglyMeasurable)⟩

/-- The Taylor kernel belongs to the finite conjugate space when its exponent is above the
local integrability threshold in dimension `d`. -/
private lemma radial_weight_memLp {d : ℕ} (hd : 1 ≤ d) {a q : ℝ} (hq : 0 < q)
    (ha : -(d : ℝ) < a * q) (R : ℝ) :
    MemLp (fun z : E d => ‖z‖ ^ a) (ENNReal.ofReal q) (volume.restrict (ball 0 R)) := by
  have hm : Measurable (fun z : E d => ‖z‖ ^ a) := by fun_prop
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hq)
    ENNReal.ofReal_ne_top).mp
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.toReal_ofReal hq.le, ← Real.rpow_mul (norm_nonneg _)]
  apply integrableOn_ball_of_norm_le_rpow (α := -(a * q)) (C := 1) (by simpa using hd)
  · rw [finrank_euclideanSpace_fin]
    linarith
  · filter_upwards with z
    simp [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  · exact (show Measurable (fun z : E d => ‖z‖ ^ (a * q)) by fun_prop).aestronglyMeasurable

private lemma radial_weight_critical {d s : ℕ} (hs : d ≤ s) (R : ℝ) :
    MemLp (fun z : E d => ‖z‖ ^ ((s : ℝ) - d)) ⊤ (volume.restrict (ball 0 R)) := by
  have hm : Measurable (fun z : E d => ‖z‖ ^ ((s : ℝ) - d)) := by fun_prop
  apply memLp_top_of_bound hm.aestronglyMeasurable ((max R 1) ^ ((s : ℝ) - d))
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (ball (0 : E d) R) from
    measurableSet_ball)]
    with z hz
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg z) ((mem_ball_zero_iff.mp hz).le.trans (le_max_left _ _))
    (sub_nonneg.mpr (by exact_mod_cast hs))

private lemma radial_weight_supercritical {d s : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hs : (d : ℝ) / p < s) (R : ℝ) :
    MemLp (fun z : E d => ‖z‖ ^ ((s : ℝ) - d)) (ENNReal.ofReal q)
      (volume.restrict (ball 0 R)) := by
  refine radial_weight_memLp hd hpq.symm.pos ?_ R
  have h := hpq.inv_add_inv_eq_one
  have hq := hpq.symm.pos
  have hp := hpq.pos
  have he : q / p + 1 = q := by
    field_simp [hp.ne', hq.ne'] at h ⊢
    linarith
  have hh := mul_lt_mul_of_pos_right hs hq
  have he' : (d : ℝ) / p * q + d = d * q := calc
    _ = d * (q / p + 1) := by ring
    _ = _ := by rw [he]
  linarith only [hh, he']

/-- The integral in the change of variables `z = t • w`: multiplying this bound by `‖z‖^s`
gives a multiple of `‖z‖^(s-d)`. -/
private lemma ray_jacobian_bound {d : ℕ} (hd : 0 < d) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (∫ t in (r / R)..1, t ^ (-(d : ℝ) - 1)) ≤ (R ^ d / d) / r ^ d := by
  have hR := hr.trans_le hrR
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : 0 < r / R := div_pos hr hR
  have hb : r / R ≤ 1 := (div_le_one hR).mpr hrR
  rw [integral_rpow (.inr ⟨by linarith, by simpa [uIcc_of_le hb] using ha.not_ge⟩),
    sub_add_cancel, Real.one_rpow, Real.rpow_neg ha.le, Real.rpow_natCast, div_pow]
  calc
    _ = R ^ d / d / r ^ d - 1 / d := by field_simp; ring
    _ ≤ _ := sub_le_self _ (by positivity)

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (partialDeriv mixedDeriv)
open ContinuousLinearMap Function

private lemma scale_lintegral {d : ℕ} (F : E d → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    ∫⁻ w, F (t • w) = ENNReal.ofReal (t ^ d)⁻¹ * ∫⁻ z, F z := by
  have hmap := Measure.map_addHaar_smul (volume : Measure (E d)) ht.ne'
  rw [finrank_euclideanSpace_fin, abs_of_nonneg (by positivity)] at hmap
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap]
  exact (lintegral_map_equiv F (MeasurableEquiv.smul₀ t ht.ne')).symm

private noncomputable def rayMass {d : ℕ} (R : ℝ) (k : ℕ) (F : E d → ℝ≥0∞)
    (t : ℝ) (z : E d) : ℝ≥0∞ :=
  if ‖z‖ < t * R then ENNReal.ofReal (t ^ (-(d : ℝ) - 1)) *
    (ENNReal.ofReal (‖z‖ ^ (k + 1)) * F z) else 0

private lemma scale_rayMass {d k : ℕ} (R : ℝ) (F : E d → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ k) *
      (∫⁻ w in ball (0 : E d) R, ENNReal.ofReal (‖w‖ ^ (k + 1)) * F (t • w)) =
      ∫⁻ z, rayMass R k F t z := by
  classical
  let B := ball (0 : E d) R
  let H (z : E d) := B.indicator (fun w => ENNReal.ofReal (‖w‖ ^ (k + 1)) * F (t • w)) (t⁻¹ • z)
  have he : (∫⁻ w in B, ENNReal.ofReal (‖w‖ ^ (k + 1)) * F (t • w)) =
      ENNReal.ofReal (t ^ d)⁻¹ * ∫⁻ z, H z := by
    rw [← scale_lintegral H ht,
      ← lintegral_indicator (show MeasurableSet B from measurableSet_ball)]
    simp [H, smul_smul, ht.ne']
  change ENNReal.ofReal (t ^ k) * (∫⁻ w in B, _) = _
  rw [he, ← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro z
  have hz : t⁻¹ • z ∈ B ↔ ‖z‖ < t * R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      ← div_eq_inv_mul, div_lt_iff₀ ht, mul_comm R]
  by_cases h : ‖z‖ < t * R
  · simp only [H, Set.indicator_of_mem (hz.mpr h), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
      rayMass, ite_eq_left h, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (pow_nonneg ht.le k),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      Real.rpow_sub ht, Real.rpow_neg ht.le, Real.rpow_natCast, Real.rpow_one, mul_pow,
      inv_pow, pow_succ]
    congr 1
    field_simp
  · simp [H, Set.indicator_of_notMem (mt hz.mp h), rayMass, h]

private lemma time_mass_bound {d k : ℕ} (hd : 0 < d) (R : ℝ) (hR : 0 < R)
    (F : E d → ℝ≥0∞) (z : E d) :
    (∫⁻ t in Ioc (0 : ℝ) 1, rayMass R k F t z) ≤ (ball (0 : E d) R).indicator
      (fun z => ENNReal.ofReal ((R ^ d / d) * ‖z‖ ^ ((k + 1 : ℕ) - (d : ℝ))) * F z) z := by
  classical
  by_cases hzB : z ∈ ball (0 : E d) R
  · rw [indicator_of_mem hzB]
    by_cases hz : z = 0
    · subst z
      simp [rayMass]
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let a := ‖z‖ / R
    have ha : 0 < a := div_pos hr hR
    have ha1 : a ≤ 1 := (div_le_one hR).mpr (mem_ball_zero_iff.mp hzB).le
    let V := ENNReal.ofReal (‖z‖ ^ (k + 1)) * F z
    let f := fun t : ℝ => t ^ (-(d : ℝ) - 1)
    have he (t : ℝ) : rayMass R k F t z =
        (Ioi a).indicator (fun t => ENNReal.ofReal (f t) * V) t := by
      by_cases ht : a < t
      · rw [indicator_of_mem ht, rayMass, ite_eq_left ((div_lt_iff₀ hR).mp ht)]
      · rw [indicator_of_notMem ht, rayMass, ite_eq_right (mt (div_lt_iff₀ hR).mpr ht)]
    simp_rw [he]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      show Ioi a ∩ Ioc 0 1 = Ioc a 1 by ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; grind,
      lintegral_mul_const _ (by dsimp [f]; fun_prop)]
    have hcont : ContinuousOn f (Icc a 1) :=
      continuousOn_id.rpow_const fun t ht => Or.inl (ha.trans_le ht.1).ne'
    have hfin :=
      (hcont.integrableOn_compact isCompact_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
    have hn : 0 ≤ᵐ[volume.restrict (Ioc a 1)] f := by
      filter_upwards [ae_restrict_mem (μ := volume)
          (show MeasurableSet (Ioc a 1) from measurableSet_Ioc)]
        with t ht
      exact Real.rpow_nonneg (ha.trans ht.1).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hfin hn, ← intervalIntegral.integral_of_le ha1]
    have hest := ENNReal.ofReal_le_ofReal (ray_jacobian_bound hd hr (mem_ball_zero_iff.mp hzB).le)
    calc
      _ ≤ ENNReal.ofReal (R ^ d / d / ‖z‖ ^ d) * V := mul_le_mul_of_nonneg_right hest zero_le
      _ = _ := by
        dsimp [V]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hr,
          Real.rpow_natCast, Real.rpow_natCast]
        congr 2
        ring
  · rw [indicator_of_notMem hzB]
    apply le_of_eq
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (μ := volume)
        (show MeasurableSet (Ioc (0 : ℝ) 1) from measurableSet_Ioc)]
      with t ht
    exact ite_eq_right fun he => hzB (mem_ball_zero_iff.mpr (he.trans_le
      (mul_le_of_le_one_left hR.le ht.2)))

/-- After averaging along the rays of a ball, the order-`k+1` remainder has weight
`‖z‖^(k+1-d)`. This estimate does not discard the lower integration limit `‖z‖/R`, which is
needed at the critical `L¹` endpoint. -/
private lemma integrated_ray_bound {d k : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {F : E d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ k) * ∫⁻ w in ball (0 : E d) R,
      ENNReal.ofReal (‖w‖ ^ (k + 1)) * F (t • w)) ≤ ∫⁻ z in ball (0 : E d) R,
      ENNReal.ofReal ((R ^ d / d) * ‖z‖ ^ ((k + 1 : ℕ) - (d : ℝ))) * F z := by
  have he : Measurable (fun p : ℝ × E d => rayMass R k F p.1 p.2) := by
    unfold rayMass
    apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) <;> fun_prop
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z, rayMass R k F t z := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume)
          (show MeasurableSet (Ioc (0 : ℝ) 1) from measurableSet_Ioc)]
        with t ht
      exact scale_rayMass R F ht.1
    _ = ∫⁻ z, ∫⁻ t in Ioc (0 : ℝ) 1, rayMass R k F t z := lintegral_lintegral_swap he.aemeasurable
    _ ≤ _ := by
      rw [← lintegral_indicator measurableSet_ball]
      exact lintegral_mono (time_mass_bound hd R hR F)

private lemma taylor_from_interior {d k : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (x w : E d) :
    f x = (∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ j f (x + w) (fun _ => -w)) + (k.factorial : ℝ)⁻¹ *
      ∫ t in (0 : ℝ)..1, t ^ k * iteratedFDeriv ℝ (k + 1) f (x + t • w) (fun _ => -w) := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := x + w) (y := -w) (n := k)
    (fun _ _ => hf.contDiffAt.of_le (by simp))
  rw [add_neg_cancel_right] at h
  simp only [smul_eq_mul] at h
  rw [h]
  congr 2
  let A (t : ℝ) := t ^ k * iteratedFDeriv ℝ (k + 1) f (x + t • w) (fun _ => -w)
  have hh := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) A 1
  simp only [sub_self, sub_zero] at hh
  refine Eq.trans (intervalIntegral.integral_congr (g := fun t => A (1 - t)) ?_) hh
  intro t _
  have hx : x + w + t • -w = x + (1 - t) • w := by rw [sub_smul, one_smul, smul_neg]; abel
  simp only [A, hx]

private lemma finite_exponent_of_top {d s : ℕ} {D : Set (E d)} (hD : IsBoundedLipschitzDomain D)
    {u : E d → ℝ} (hu : MemSobolevOn s ⊤ D u) (q : ℝ≥0∞) :
    MemSobolevOn s q D u ∧
      sobolevNorm s q D u ≤ sobolevNorm s ⊤ D u * volume D ^ (1 / q.toReal) := by
  let M := volume D ^ (1 / q.toReal)
  have hvol : volume D ≠ ⊤ := hD.2.1.measure_lt_top.ne
  have hM : M ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hvol).ne
  have hcmp (f : E d → ℝ) (hf : AEStronglyMeasurable f (volume.restrict D)) :
      eLpNorm f q (volume.restrict D) ≤ eLpNorm f ⊤ (volume.restrict D) * M := by
    simpa [M, Measure.restrict_apply_univ] using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := q) (q := ⊤) le_top hf)
  obtain ⟨g, hg, hsum⟩ := norm_sobolev_eq_sum hD.1 hu
  have hnorm : sobolevNorm s q D u ≤ sobolevNorm s ⊤ D u * M := by
    rw [hsum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro m hm
    rw [norm_of_weak_deriv hD.1 (hg m hm).1 (hg m hm).2.aestronglyMeasurable]
    exact hcmp _ (hg m hm).2.aestronglyMeasurable
  exact ⟨⟨(hcmp u hu.1.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hu.1 hM.lt_top),
    hnorm.trans_lt (ENNReal.mul_lt_top hu.2 hM.lt_top)⟩, hnorm⟩

private lemma diagonal_majorant {d : ℕ} (f : E d → ℝ) (j : ℕ) (y w : E d) :
    ‖iteratedFDeriv ℝ j f y (fun _ => -w)‖ₑ ≤
      ENNReal.ofReal (‖w‖ ^ j) * ‖iteratedFDeriv ℝ j f y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa [mul_comm] using (iteratedFDeriv ℝ j f y).le_opNorm (fun _ => -w)

private lemma pointwise_ray_estimate {d k : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (x w : E d) (G : ℕ → E d → ℝ≥0∞)
    (hj : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f (x + w)‖ₑ ≤ G j w)
    (hr : ∀ t ∈ Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (k + 1) f (x + t • w)‖ₑ ≤ G (k + 1) (t • w)) :
    ‖f x‖ₑ ≤ (∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (‖w‖ ^ j) * G j w) +
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ k) *
        (ENNReal.ofReal (‖w‖ ^ (k + 1)) * G (k + 1) (t • w)) := by
  have hfac (j : ℕ) : ‖(j.factorial : ℝ)⁻¹‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos j)
  have hmul (j : ℕ) (b : ℝ) : ‖(j.factorial : ℝ)⁻¹ * b‖ₑ ≤ ‖b‖ₑ := by
    rw [eNorm_mul]
    exact (mul_le_mul_of_nonneg_right (hfac j) zero_le).trans_eq (one_mul _)
  rw [taylor_from_interior (k := k) hf x w]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (eNorm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hmem
    exact (hmul j _).trans ((diagonal_majorant f j _ _).trans
      (mul_le_mul_of_nonneg_left (hj j (Finset.mem_range_succ_iff.mp hmem)) zero_le))
  · apply (hmul k _).trans
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem (μ := volume)
        (show MeasurableSet (Ioc (0 : ℝ) 1) from measurableSet_Ioc)]
      with t ht
    rw [eNorm_mul, ← ofReal_norm (x := t ^ k), Real.norm_of_nonneg (pow_nonneg ht.1.le k)]
    gcongr
    exact (diagonal_majorant f _ _ _).trans (mul_le_mul_of_nonneg_left (hr _ ht) zero_le)

private lemma smooth_cone_estimate {d k : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {B : Set (E d)} (hB : MeasurableSet B) (hBR : B ⊆ ball 0 R)
    {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (x : E d)
    (G : ℕ → E d → ℝ≥0∞) (hG : ∀ j, Measurable (G j))
    (hj : ∀ w ∈ B, ∀ j ≤ k, ‖iteratedFDeriv ℝ j f (x + w)‖ₑ ≤ G j w)
    (hr : ∀ w ∈ B, ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ (k + 1) f (x + t • w)‖ₑ ≤ G (k + 1) (t • w)) :
    ‖f x‖ₑ * volume B ≤
      (∑ j ∈ Finset.range (k + 1), ∫⁻ w in B, ENNReal.ofReal (‖w‖ ^ j) * G j w) +
      ∫⁻ z in ball (0 : E d) R, ENNReal.ofReal ((R ^ d / d) * ‖z‖ ^ ((k + 1 : ℕ) - (d : ℝ))) *
        G (k + 1) z := by
  let A := fun (j : ℕ) (w : E d) => ENNReal.ofReal (‖w‖ ^ j) * G j w
  let H (w : E d) (t : ℝ) :=
    ENNReal.ofReal (t ^ k) * (ENNReal.ofReal (‖w‖ ^ (k + 1)) * G (k + 1) (t • w))
  have hA (j) : Measurable (A j) := by dsimp [A]; fun_prop
  have hH : Measurable (uncurry H) := by
    change Measurable (fun p : E d × ℝ => ENNReal.ofReal (p.2 ^ k) *
      (ENNReal.ofReal (‖p.1‖ ^ (k + 1)) * G (k + 1) (p.2 • p.1)))
    fun_prop
  have hi := setLIntegral_mono' (μ := volume) hB (fun w hw =>
    pointwise_ray_estimate hf x w G (hj w hw) (hr w hw))
  change (∫⁻ _ in B, ‖f x‖ₑ) ≤ ∫⁻ w in B, (∑ j ∈ Finset.range (k + 1), A j w) +
    ∫⁻ t in Ioc (0 : ℝ) 1, H w t at hi
  rw [setLIntegral_const, lintegral_add_left (Finset.measurable_sum _ fun j _ => hA j),
    lintegral_finsetSum _ (fun j _ => hA j), lintegral_lintegral_swap hH.aemeasurable] at hi
  refine hi.trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (integrated_ray_bound hd hR (hG (k + 1)))
  apply lintegral_mono
  intro t
  dsimp only [H]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left (lintegral_mono_set hBR) zero_le

private lemma word_permute {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    {l l' : List (Fin d)} (h : l.Perm l') : wordDiff l f = wordDiff l' f := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (partialDeriv i) ih
  | trans _ _ ih ih' => exact ih.trans ih'
  | swap i j l =>
    funext x
    let F := wordDiff l f
    have hF : ContDiff ℝ ∞ F := word_smooth l hf
    have hD := (hF.fderiv_right (m := 1) (by simp)).differentiable_one x
    change fderiv ℝ (fun z => fderiv ℝ F z _) x _ = fderiv ℝ (fun z => fderiv ℝ F z _) x _
    rw [fderiv_clm_apply hD (differentiableAt_const _),
      fderiv_clm_apply hD (differentiableAt_const _)]
    simpa using (hF.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω)))
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

private lemma word_sorted {d : ℕ} (l : List (Fin d)) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) :
    wordDiff l f = mixedDeriv (fun i => l.count i) f := by
  rw [← word_mixed]
  apply word_permute hf
  apply List.perm_iff_count.mpr
  intro i
  rw [multiWord, List.count_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  simp [List.count_replicate]

private lemma word_frechet {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ)
    (v : Fin j → Fin d) : (fun x => iteratedFDeriv ℝ j f x
      (fun i => EuclideanSpace.single (v i) 1)) = wordDiff (List.ofFn v) f := by
  induction j with
  | zero => funext x; simp [wordDiff]
  | succ j ih =>
    rw [List.ofFn_succ]
    funext x
    change _ = fderiv ℝ (wordDiff (List.ofFn fun i => v i.succ) f) x _
    rw [← ih]
    apply DifferentiableAt.iteratedFDeriv_succ_apply_left'
    exact ((hf.iteratedFDeriv_right (m := 1) (i := j) (by simp)).differentiable (by simp)) x

private lemma norm_iterated_le_mixed {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : E d) :
    ‖iteratedFDeriv ℝ j f x‖ ≤
      ∑ u : Fin j → Fin d, ‖mixedDeriv (fun i => (List.ofFn u).count i) f x‖ := by
  let L := iteratedFDeriv ℝ j f x
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hv (a : Fin j) : v a = ∑ i : Fin d, v a i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr (v a)).symm
  have he : L v =
      ∑ u : Fin j → Fin d, (∏ a, v a (u a)) • L (fun a => EuclideanSpace.single (u a) 1) := by
    conv_lhs => rw [show v = fun a => ∑ i, v a i • EuclideanSpace.single i (1 : ℝ) from funext hv]
    rw [L.map_sum]
    apply Finset.sum_congr rfl
    intro u _
    exact L.map_smul_univ _ _
  change ‖L v‖ ≤ _
  rw [he, Finset.sum_mul]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro u _
  have hu : L (fun i => EuclideanSpace.single (u i) 1) =
      mixedDeriv (fun i => (List.ofFn u).count i) f x :=
    congrFun ((word_frechet hf j u).trans (word_sorted _ hf)) x
  rw [norm_smul, hu, mul_comm]
  gcongr
  rw [norm_prod]
  gcongr with a
  exact PiLp.norm_apply_le (v a) (u a)

private lemma weighted_holder {d : ℕ} {p q : ℝ≥0∞} [q.HolderConjugate p]
    (μ : Measure (E d)) {W g : E d → ℝ} (hW : AEStronglyMeasurable W μ)
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ z, ‖W z‖ₑ * ‖g z‖ₑ ∂μ ≤ eLpNorm W q μ * eLpNorm g p μ := by
  have h := eLpNorm_smul_le_mul_eLpNorm (r := 1) (p := q) (q := p) hW hg
  rw [eLpNorm_one_eq_lintegral_eNorm (hW.smul hg)] at h
  change (∫⁻ z, ‖W z * g z‖ₑ ∂μ) ≤ _ at h
  simpa only [eNorm_mul] using h

/-- A smooth function at the vertex is bounded by an `Lᵖ` norm of majorants of its jets on
one inward cone. The constant is independent of both the function and the vertex. -/
private lemma uniform_smooth_cone_bound {d k : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {B : Set (E d)} (hB : MeasurableSet B) (hBpos : 0 < volume B) (hBR : B ⊆ ball 0 R)
    (p q : ℝ≥0∞) [q.HolderConjugate p]
    (hweight : MemLp (fun z : E d => ‖z‖ ^ ((k + 1 : ℕ) - (d : ℝ))) q
      (volume.restrict (ball 0 R))) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : E d → ℝ) (_ : ContDiff ℝ ∞ f) (x : E d) (g : ℕ → E d → ℝ)
      (_ : ∀ j, Measurable (g j))
      (_ : ∀ w ∈ B, ∀ j ≤ k, ‖iteratedFDeriv ℝ j f (x + w)‖ ≤ ‖g j w‖)
      (_ : ∀ w ∈ B, ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ (k + 1) f (x + t • w)‖ ≤ ‖g (k + 1) (t • w)‖),
      ‖f x‖ₑ ≤ C * ∑ j ∈ Finset.range (k + 2), eLpNorm (g j) p (volume.restrict (ball 0 R)) := by
  let μ := volume.restrict (ball (0 : E d) R)
  let W (j : ℕ) (z : E d) := ‖z‖ ^ j
  let V (z : E d) := ‖z‖ ^ ((k + 1 : ℕ) - (d : ℝ))
  let A := ENNReal.ofReal (R ^ d / d)
  let S := ∑ j ∈ Finset.range (k + 1), eLpNorm (W j) q μ
  let T := A * eLpNorm V q μ
  have hBall : volume (ball (0 : E d) R) < ⊤ := isBounded_ball.measure_lt_top
  have hw (j) : MemLp (W j) q μ := by
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBall.ne
    have hc : Continuous (W j) := continuous_id.norm.pow j
    apply MemLp.of_bound hc.aestronglyMeasurable (R ^ j)
    filter_upwards [ae_restrict_mem (μ := volume)
        (show MeasurableSet (ball (0 : E d) R) from measurableSet_ball)]
      with z hz
    change |‖z‖ ^ j| ≤ R ^ j
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le j
  have hS : S ≠ ⊤ := ENNReal.sum_ne_top.mpr fun j _ => (hw j).ne
  have hT : T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hweight.ne
  refine ⟨(volume B)⁻¹ * (S + T), ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hBpos.ne').lt_top
    (ENNReal.add_lt_top.mpr ⟨hS.lt_top, hT.lt_top⟩), ?_⟩
  intro f hf x g hg hj hr
  let N := ∑ j ∈ Finset.range (k + 2), eLpNorm (g j) p μ
  have hN (j) (h : j < k + 2) : eLpNorm (g j) p μ ≤ N :=
    Finset.single_le_sum (f := fun i => eLpNorm (g i) p μ)
      (fun _ _ => zero_le) (Finset.mem_range.mpr h)
  have h := smooth_cone_estimate hd hR hB hBR hf x (fun j z => ‖g j z‖ₑ) (fun j => (hg j).eNorm)
    (fun w hh j hk => by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hj w hh j hk))
    (fun w hh t ht => by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hr w hh t ht))
  have hlow (j) (hj : j < k + 1) :
      (∫⁻ w in B, ENNReal.ofReal (‖w‖ ^ j) * ‖g j w‖ₑ) ≤ eLpNorm (W j) q μ * N := by
    apply (lintegral_mono_set hBR).trans
    have h' := weighted_holder (p := p) (q := q) μ (hw j).aestronglyMeasurable
      (hg j).aestronglyMeasurable
    simp only [← ofReal_norm (x := W j _), W,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (hN j (by omega)) zero_le)
  have hV (z : E d) : ‖V z‖ₑ = ENNReal.ofReal (V z) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  have hlast := weighted_holder (p := p) (q := q) (W := V) μ hweight.aestronglyMeasurable
    (hg (k + 1)).aestronglyMeasurable
  simp only [hV] at hlast
  have hh : (∫⁻ z in ball (0 : E d) R, ENNReal.ofReal ((R ^ d / d) * V z) * ‖g (k + 1) z‖ₑ) ≤
      T * N := by
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ R ^ d / (d : ℝ) by positivity), mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change A * (∫⁻ z, ENNReal.ofReal (V z) * ‖g (k + 1) z‖ₑ ∂μ) ≤ (A * eLpNorm V q μ) * N
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlast.trans
      (mul_le_mul_of_nonneg_left (hN (k + 1) (by omega)) zero_le)) zero_le
  have hbound : ‖f x‖ₑ * volume B ≤ (S + T) * N := by
    apply h.trans
    rw [add_mul, show S * N = ∑ j ∈ Finset.range (k + 1), eLpNorm (W j) q μ * N
      from Finset.sum_mul ..]
    exact add_le_add (Finset.sum_le_sum fun j hj => hlow j (Finset.mem_range.mp hj)) hh
  have hbfin := (measure_mono hBR).trans_lt hBall
  calc
    _ = (volume B)⁻¹ * (‖f x‖ₑ * volume B) := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel hBpos.ne' hbfin.ne, mul_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbound zero_le).trans_eq (mul_assoc ..).symm

/-- The sum of two displacements in a convex cone stays in the cone as long as
 their two radial parameters add to at most one. -/
private lemma cone_sample {d : ℕ} {D : Set (E d)} {x a w v : E d} {δ t ε : ℝ}
    (hx : ∀ z ∈ ball a δ, ∀ r ∈ Ioc (0 : ℝ) 1, x + r • z ∈ D)
    (hw : (2 : ℝ) • w ∈ ball a δ) (hv : v ∈ ball a δ) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) : x + t • w + ε • v ∈ D := by
  let r := t / 2 + ε
  have hr : 0 < r := by dsimp [r]; linarith [ht.1, hε.1]
  have hsum : (t / 2) / r + ε / r = 1 := by rw [← add_div, div_self hr.ne']
  have hb := convex_ball a δ hw hv (div_nonneg (by linarith [ht.1]) hr.le)
    (div_nonneg hε.1.le hr.le) hsum
  have h := hx _ hb r ⟨hr, by dsimp [r]; linarith [ht.2, hε.2]⟩
  have he : r • (((t / 2) / r) • ((2 : ℝ) • w) + (ε / r) • v) = t • w + ε • v := by
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    congr 2 <;> field_simp
  rwa [he, ← add_assoc] at h

private lemma word_sub {d : ℕ} (l : List (Fin d)) {f h : E d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    wordDiff l (f - h) = wordDiff l f - wordDiff l h := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    change fderiv ℝ (wordDiff l (f - h)) x _ = _
    rw [ih, fderiv_sub ((word_smooth l hf).differentiable (by simp) x)
      ((word_smooth l hh).differentiable (by simp) x)]
    rfl

private lemma mixed_sub {d : ℕ} (m : Fin d → ℕ) {f h : E d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    mixedDeriv m (f - h) = mixedDeriv m f - mixedDeriv m h := by
  simp only [← word_mixed, word_sub _ hf hh]

private def multiplicity {d j : ℕ} (v : Fin j → Fin d) (i : Fin d) := (List.ofFn v).count i

private lemma multiplicity_mem {d j s : ℕ} (v : Fin j → Fin d) (hj : j ≤ s) :
    multiplicity v ∈ multiIndices d s := by
  apply multiIndex_mem
  have h := multiWord_length (multiplicity v)
  have he : (List.ofFn v).Perm (multiWord (multiplicity v) (List.finRange d)) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [multiWord, List.count_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
    simp [List.count_replicate, multiplicity]
  simpa [← h, ← he.length_eq] using hj

private noncomputable def jetMass {d : ℕ} (s : ℕ) (p : ℝ≥0∞) (H : (Fin d → ℕ) → E d → ℝ) :=
  ∑ j ∈ Finset.range (s + 1), ∑ v : Fin j → Fin d, eLpNorm (H (multiplicity v)) p volume

private lemma translated_majorant {d : ℕ} (j : ℕ) (x : E d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (H : (Fin d → ℕ) → E d → ℝ) (hH : ∀ m, Measurable (H m)) (R : ℝ) :
    eLpNorm (fun z => ∑ v : Fin j → Fin d, ‖H (multiplicity v) (x + z)‖) p
      (volume.restrict (ball 0 R)) ≤
        ∑ v : Fin j → Fin d, eLpNorm (H (multiplicity v)) p volume := by
  apply (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
  let A (v : Fin j → Fin d) (z : E d) := ‖H (multiplicity v) (x + z)‖
  have h := eLpNorm_sum_le (μ := (volume : Measure (E d))) (f := A) (s := Finset.univ) hp
  have hs : (fun z => ∑ v : Fin j → Fin d, ‖H (multiplicity v) (x + z)‖) = ∑ v, A v := by
    funext z
    simp [A]
  rw [hs]
  refine h.trans (Finset.sum_le_sum ?_)
  intro v _
  dsimp only [A]
  have hm : Measurable (fun z : E d => H (multiplicity v) (x + z)) := by fun_prop
  rw [eLpNorm_norm (fun z : E d => H (multiplicity v) (x + z)) hm.aestronglyMeasurable]
  exact (eLpNorm_comp_measurePreserving (hH _).aestronglyMeasurable
    (measurePreserving_add_left volume x)).le

private lemma vertex_bound {d k : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {B : Set (E d)} (hB : MeasurableSet B) (hBpos : 0 < volume B) (hBR : B ⊆ ball 0 R)
    {p q : ℝ≥0∞} [q.HolderConjugate p] (hp : 1 ≤ p)
    (hweight : MemLp (fun z : E d => ‖z‖ ^ ((k + 1 : ℕ) - (d : ℝ))) q
      (volume.restrict (ball 0 R))) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : E d → ℝ) (_ : ContDiff ℝ ∞ f) (x : E d)
      (H : (Fin d → ℕ) → E d → ℝ) (_ : ∀ m, Measurable (H m))
      (_ : ∀ w ∈ B, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ m ∈ multiIndices d (k + 1),
        mixedDeriv m f (x + t • w) = H m (x + t • w)), ‖f x‖ₑ ≤ C * jetMass (k + 1) p H := by
  obtain ⟨C, hC, h⟩ := uniform_smooth_cone_bound hd hR hB hBpos hBR p q hweight
  refine ⟨C, hC, ?_⟩
  intro f hf x H hH hder
  let G (j : ℕ) (z : E d) := ∑ v : Fin j → Fin d, ‖H (multiplicity v) (x + z)‖
  have hm j : Measurable (G j) := by dsimp [G]; fun_prop
  have hbound (j : ℕ) (hj : j ≤ k + 1) (w : E d) (hw : w ∈ B) (t) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ j f (x + t • w)‖ ≤ ‖G j (t • w)‖ := by
    refine (norm_iterated_le_mixed hf j _).trans ?_
    rw [Real.norm_of_nonneg (show 0 ≤ G j (t • w) from Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact Finset.sum_le_sum fun v _ => le_of_eq (congrArg norm
      (hder w hw t ht (multiplicity v) (multiplicity_mem v hj)))
  refine (h f hf x G hm (fun w hw j hj => ?_) (fun w hw t ht => hbound _ le_rfl w hw t ht)).trans ?_
  · simpa only [one_smul] using hbound j (by omega) w hw 1 ⟨zero_lt_one, le_rfl⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun j _ => translated_majorant j x hp H hH R)) zero_le


/-- The intersection of the neighbourhood filter with the almost-everywhere filter on an open
 set is nontrivial even at a boundary point of that set. -/
private lemma closure_ae_neBot {d : ℕ} {D : Set (E d)} (hD : IsOpen D) {x : E d}
    (hx : x ∈ closure D) : (𝓝 x ⊓ ae (volume.restrict D)).NeBot := by
  apply Filter.inf_neBot_iff.mpr
  intro U hU A hA
  obtain ⟨V, hVU, hV, hxV⟩ := _root_.mem_nhds_iff.mp hU
  have hne : (V ∩ D).Nonempty := mem_closure_iff_nhds.mp hx V (hV.mem_nhds hxV)
  have hpos := (hV.inter hD).measure_pos volume hne
  have hv : volume.restrict D V ≠ 0 := by
    rw [Measure.restrict_apply hV.measurableSet]
    exact hpos.ne'
  have hn : (V ∩ A).Nonempty := by
    by_contra h
    have hsub : V ⊆ Aᶜ := by intro y hy ha; exact h ⟨y, hy, ha⟩
    exact hv (measure_mono_null hsub (ae_iff.mp hA))
  obtain ⟨y, hy, ha⟩ := hn
  exact ⟨y, hVU hy, ha⟩

private lemma local_ae_limit {d : ℕ} {D U : Set (E d)} (hD : IsOpen D) (hU : IsOpen U)
    {u c : E d → ℝ} (hc : ContinuousOn c (closure D ∩ U))
    (ha : ∀ᵐ y ∂volume.restrict D, y ∈ U → c y = u y) {x : E d} (hx : x ∈ closure D ∩ U) :
    limUnder (𝓝 x ⊓ ae (volume.restrict D)) u = c x := by
  have := closure_ae_neBot hD hx.1
  let l := 𝓝 x ⊓ ae (volume.restrict D)
  have hl : l ≤ 𝓝 x := inf_le_left
  have he : l ≤ ae (volume.restrict D) := inf_le_right
  have hu : U ∈ l := hl (hU.mem_nhds hx.2)
  have hD' : D ∈ l := he (ae_restrict_mem hD.measurableSet)
  have hl' : l ≤ 𝓝[closure D ∩ U] x := le_inf hl (le_principal_iff.mpr
    (inter_mem (mem_of_superset hD' subset_closure) hu))
  exact ((hc x hx).mono_left hl' |>.congr' (by
    filter_upwards [he ha, hu] with y hy hyU; exact hy hyU)).limUnder_eq


private def HasRepEstimate {d s : ℕ} (p : ℝ≥0∞) (D : Set (E d)) (C : ℝ≥0∞) :=
  ∀ (u : E d → ℝ), MemSobolevOn s p D u → ∃ c : C(closure D, ℝ),
    (∀ᵐ x ∂volume.restrict D, ∀ hx : x ∈ closure D, c ⟨x, hx⟩ = u x) ∧
    ∀ x : closure D, ‖c x‖ₑ ≤ C * sobolevNorm s p D u

private lemma join_charts {d s : ℕ} {p : ℝ≥0∞} {D : Set (E d)} (hD : IsOpen D)
    (I : Finset (closure D)) (U : closure D → Set (E d)) (ho : ∀ i, IsOpen (U i))
    (hcover : closure D ⊆ ⋃ i ∈ I, U i)
    (hlocal : ∀ i ∈ I, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u, MemSobolevOn s p D u → ∃ c : E d → ℝ,
      ContinuousOn c (closure D ∩ U i) ∧ (∀ᵐ x ∂volume.restrict D, x ∈ U i → c x = u x) ∧
      ∀ x ∈ closure D ∩ U i, ‖c x‖ₑ ≤ C * sobolevNorm s p D u) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ HasRepEstimate (s := s) p D C := by
  classical
  choose K hK hrep using hlocal
  let C : ℝ≥0∞ := I.attach.sup (fun i => K i.1 i.2)
  have hC : C < ⊤ := Finset.sup_lt_iff (by simp) |>.mpr fun i _ => hK i.1 i.2
  refine ⟨C, hC, ?_⟩
  intro u hu
  choose c hc ha hb using fun i hi => hrep i hi u hu
  let f (x : E d) := limUnder (𝓝 x ⊓ ae (volume.restrict D)) u
  have he i hi : EqOn f (c i hi) (closure D ∩ U i) :=
    fun _ hx => local_ae_limit hD (ho i) (hc i hi) (ha i hi) hx
  have hi (x : E d) (hx : x ∈ closure D) : ∃ i ∈ I, x ∈ U i := by simpa using hcover hx
  have hcont : ContinuousOn f (closure D) := by
    intro x hx
    obtain ⟨i, hI, hU⟩ := hi x hx
    have h := ((hc i hI).congr (he i hI)) x ⟨hx, hU⟩
    simpa only [ContinuousWithinAt,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds ((ho i).mem_nhds hU))] using h
  refine ⟨⟨fun x => f x.1, continuousOn_iff_continuous_domRestrict.mp hcont⟩, ?_, ?_⟩
  · have hA : ∀ᵐ x ∂volume.restrict D, ∀ i : I, x ∈ U i → c i i.property x = u x :=
      ae_all_iff.mpr fun i => ha i i.property
    filter_upwards [hA] with x h hx
    obtain ⟨i, hI, hU⟩ := hi x hx
    exact (he i hI ⟨hx, hU⟩).trans (h ⟨i, hI⟩ hU)
  · intro x
    obtain ⟨i, hI, hU⟩ := hi x x.2
    change ‖f x‖ₑ ≤ _
    rw [he i hI ⟨x.2, hU⟩]
    exact (hb i hI x ⟨x.2, hU⟩).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup (f := fun j : I => K j.1 j.2) (I.mem_attach ⟨i, hI⟩)) zero_le)


private lemma jetMass_le {d s : ℕ} (p : ℝ≥0∞) (F G H : (Fin d → ℕ) → E d → ℝ)
    (h : ∀ m ∈ multiIndices d s, eLpNorm (F m) p volume ≤
      eLpNorm (G m) p volume + eLpNorm (H m) p volume) :
    jetMass s p F ≤ jetMass s p G + jetMass s p H := by
  unfold jetMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => h _ (multiplicity_mem v (Finset.mem_range_succ_iff.mp hj))

private lemma jetMass_tendsto_zero {d s : ℕ} (p : ℝ≥0∞) (H : ℕ → (Fin d → ℕ) → E d → ℝ)
    (h : ∀ m ∈ multiIndices d s, Tendsto (fun n => eLpNorm (H n m) p volume) atTop (𝓝 0)) :
    Tendsto (fun n => jetMass s p (H n)) atTop (𝓝 0) := by
  unfold jetMass
  simpa using tendsto_finsetSum (Finset.range (s + 1)) (fun j hj => tendsto_finsetSum Finset.univ
    (fun v _ => h _ (multiplicity_mem v (Finset.mem_range_succ_iff.mp hj))))

private lemma jetMass_bound {d s : ℕ} (p : ℝ≥0∞) (F : (Fin d → ℕ) → E d → ℝ) :
    jetMass s p F ≤ (∑ j ∈ Finset.range (s + 1), (Fintype.card (Fin j → Fin d) : ℝ≥0∞)) *
      ∑ m ∈ multiIndices d s, eLpNorm (F m) p volume := by
  classical
  unfold jetMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ ≤ ∑ _v : Fin j → Fin d, ∑ m ∈ multiIndices d s, eLpNorm (F m) p volume :=
      Finset.sum_le_sum fun v _ => Finset.single_le_sum (fun _ _ => zero_le)
        (multiplicity_mem v (Finset.mem_range_succ_iff.mp hj))
    _ = _ := by simp [nsmul_eq_mul]

private lemma patch_limit {d : ℕ} (P : Set (E d)) (v : ℕ → E d → ℝ)
    (hv : ∀ n, Continuous (v n)) (B : ℕ → ℝ≥0∞) (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ n l x, x ∈ P → ‖v n x - v l x‖ₑ ≤ B n + B l) :
    ∃ c : E d → ℝ, ContinuousOn c P ∧ ∀ x ∈ P, Tendsto (fun n => v n x) atTop (𝓝 (c x)) := by
  let c (x : E d) := limUnder atTop (fun n => v n x)
  have ht (x) (hx : x ∈ P) : Tendsto (fun n => v n x) atTop (𝓝 (c x)) := by
    apply CauchySeq.tendsto_limUnder
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    by_cases he : ε = ⊤
    · subst ε
      exact ⟨0, fun n _ l _ => edist_lt_top ..⟩
    have hhalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.eventually (gt_mem_nhds hhalf))
    refine ⟨N, fun n hn l hl => ?_⟩
    rw [edist_dist, dist_eq_norm, ofReal_norm]
    exact (h n l x hx).trans_lt ((ENNReal.add_lt_add (hN n hn) (hN l hl)).trans_le (by simp))
  refine ⟨c, ?_, ht⟩
  have hu : TendstoUniformlyOn v c atTop P := by
    rw [EMetric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hB.eventually (gt_mem_nhds hε)] with n hn x hx
    have hh : edist (v n x) (c x) ≤ B n := by
      apply le_of_tendsto_of_tendsto (tendsto_const_nhds.edist (ht x hx))
        (show Tendsto (fun l => B n + B l) atTop (𝓝 (B n)) by simpa using tendsto_const_nhds.add hB)
      exact Eventually.of_forall (fun l => by
        change edist (v n x) (v l x) ≤ B n + B l
        rw [edist_dist, dist_eq_norm, ofReal_norm]
        exact h n l x hx)
    rw [edist_comm]
    exact hh.trans_lt hn
  exact hu.continuousOn (Frequently.of_forall fun n => (hv n).continuousOn)


private lemma cone_regularity {d s : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp' : p ≠ ⊤)
    (hr : (p = 1 ∧ d ≤ s) ∨ (1 < p ∧ (d : ℝ≥0∞) / p < s)) (R : ℝ) :
    ∃ q : ℝ≥0∞, q.HolderConjugate p ∧
      MemLp (fun z : E d => ‖z‖ ^ ((s : ℝ) - d)) q (volume.restrict (ball 0 R)) := by
  rcases hr with ⟨rfl, hs⟩ | ⟨hp, hs⟩
  · exact ⟨⊤, inferInstance, radial_weight_critical hs R⟩
  · have hpr : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').mpr hp
    let q := p.toReal.conjExponent
    have hq : p.toReal.HolderConjugate q := Real.HolderConjugate.conjExponent hpr
    have hsr : (d : ℝ) / p.toReal < s := by
      simpa using (ENNReal.toReal_lt_toReal
        (ENNReal.div_ne_top (by simp) (zero_lt_one.trans hp).ne')
        (by simp)).mpr hs
    refine ⟨ENNReal.ofReal q, ?_, radial_weight_supercritical hd hq hsr R⟩
    rw [← ENNReal.ofReal_toReal hp']
    exact hq.symm.ennrealOfReal

private lemma promote_top {d s : ℕ} {D : Set (E d)} (hD : IsBoundedLipschitzDomain D)
    {q C : ℝ≥0∞} (hC : C < ⊤) (h : HasRepEstimate (s := s) q D C) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ HasRepEstimate (s := s) ⊤ D A := by
  let M := volume D ^ (1 / q.toReal)
  have hM : M < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hD.2.1.measure_lt_top.ne
  refine ⟨C * M, ENNReal.mul_lt_top hC hM, ?_⟩
  intro u hu
  obtain ⟨hq, hnorm⟩ := finite_exponent_of_top hD hu q
  obtain ⟨c, hc, hb⟩ := h u hq
  refine ⟨c, hc, fun x => (hb x).trans ?_⟩
  calc C * sobolevNorm s q D u ≤ C * (sobolevNorm s ⊤ D u * M) := by gcongr
       _ = _ := by ac_rfl


private lemma ball_data {d : ℕ} (a : E d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (B : Set (E d)) (R : ℝ), IsOpen B ∧ B.Nonempty ∧ 0 < R ∧ B ⊆ ball 0 R ∧
      ∀ w ∈ B, (2 : ℝ) • w ∈ ball a δ := by
  let B := (fun w : E d => (2 : ℝ) • w) ⁻¹' ball a δ
  refine ⟨B, ‖a‖ + δ + 1, isOpen_ball.preimage (by fun_prop), ⟨(1 / 2 : ℝ) • a, ?_⟩,
    by positivity, ?_, fun _ h => h⟩
  · change (2 : ℝ) • ((1 / 2 : ℝ) • a) ∈ ball a δ
    simpa [smul_smul] using (mem_ball_self hδ : a ∈ ball a δ)
  · intro w hw
    have hh : dist ((2 : ℝ) • w) a < δ := hw
    have := dist_triangle ((2 : ℝ) • w) a 0
    rw [dist_zero_right, dist_zero_right] at this
    rw [norm_smul] at this
    norm_num at this
    rw [mem_ball_zero_iff]; linarith [norm_nonneg w]


private lemma chart_estimate {d k : ℕ} {D U : Set (E d)} (hD : IsOpen D) (hd : 0 < d)
    {a : E d} {δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ x ∈ closure D ∩ U, ∀ z ∈ ball a δ, ∀ r ∈ Ioc (0 : ℝ) 1, x + r • z ∈ D)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hr : (p = 1 ∧ d ≤ k + 1) ∨ (1 < p ∧ (d : ℝ≥0∞) / p < (k + 1 : ℕ))) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u, MemSobolevOn (k + 1) p D u → ∃ c : E d → ℝ,
      ContinuousOn c (closure D ∩ U) ∧ (∀ᵐ x ∂volume.restrict D, x ∈ U → c x = u x) ∧
      ∀ x ∈ closure D ∩ U, ‖c x‖ₑ ≤ C * sobolevNorm (k + 1) p D u := by
  classical
  obtain ⟨B, R, ho, hne, hR, hBR, hB⟩ := ball_data a hδ
  obtain ⟨q, hq, hw⟩ := cone_regularity hd hp' hr R
  have := hq
  obtain ⟨C, hC, hest⟩ := vertex_bound hd hR ho.measurableSet (ho.measure_pos volume hne) hBR hp hw
  let L := ∑ j ∈ Finset.range (k + 1 + 1), (Fintype.card (Fin j → Fin d) : ℝ≥0∞)
  have hL : L ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.natCast_ne_top _
  refine ⟨C * L, ENNReal.mul_lt_top hC hL.lt_top, ?_⟩
  intro u hu
  obtain ⟨g, hg, hsum⟩ := norm_sobolev_eq_sum hD hu
  let M := multiIndices d (k + 1)
  let F (m : Fin d → ℕ) := if m ∈ M then D.indicator (g m) else 0
  have hF m : MemLp (F m) p volume := by
    by_cases h : m ∈ M
    · simpa only [F, ite_eq_left h] using
        (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr (hg m h).2
    · simpa only [F, ite_eq_right h] using (MemLp.zero : MemLp (0 : E d → ℝ) p volume)
  have hJu : jetMass (k + 1) p F ≤ L * sobolevNorm (k + 1) p D u := by
    apply (jetMass_bound p F).trans_eq
    rw [hsum]
    congr 1
    exact Finset.sum_congr rfl fun m hm => by
      simp [F, M, hm, eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet.nullMeasurableSet]
  obtain ⟨ψ, hψ, hcs, hn, hm, hsp⟩ := unit_mass_in_ball a hδ
  let e (n : ℕ) := ((n : ℝ) + 2)⁻¹
  let K n := inward_kernel ψ (e n)
  have hK n := inward_kernel_properties hψ hcs hn hm (scale_sequence.1 n).1
  let f := D.indicator u
  have hf : MemLp f p volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr hu.1
  let S (f : E d → ℝ) n := f ⋆[lsmul ℝ ℝ] K n
  have hsm {f : E d → ℝ} (hf : MemLp f p volume) n : ContDiff ℝ ∞ (S f n) :=
    (hK n).2.1.contDiff_convolution_right _ (hf.locallyIntegrable hp) (hK n).1
  have hlim {f : E d → ℝ} (hf : MemLp f p volume) :
      Tendsto (fun n => eLpNorm (S f n - f) p volume) atTop (𝓝 0) :=
    (smooth_tendsto hp hp' hf hψ hcs hn hm hsp).comp scale_sequence.2
  let H n m := S (F m) n
  let A n m := H n m - F m
  let J n := jetMass (k + 1) p (A n)
  have hJ : Tendsto J atTop (𝓝 0) := jetMass_tendsto_zero p A fun m _ => hlim (hF m)
  have hder n x (hx : x ∈ closure D ∩ U) w (hw : w ∈ B) t (ht : t ∈ Ioc (0 : ℝ) 1) m (hm : m ∈ M) :
      mixedDeriv m (S f n) (x + t • w) = H n m (x + t • w) := by
    simpa only [H, F, ite_eq_left hm] using smooth_weak_mollification hD hp hu.1 (hg m hm).1
      (hK n).1 (hK n).2.1 (x + t • w) (inward_kernel_supported (scale_sequence.1 n).1
        (fun v hv => cone_sample (hcone x hx) (hB w hw) hv ht (scale_sequence.1 n)) hsp)
  have hbase n x (hx : x ∈ closure D ∩ U) : ‖S f n x‖ₑ ≤ C * (J n + jetMass (k + 1) p F) := by
    apply (hest _ (hsm hf n) _ (H n) (fun m => (hsm (hF m) n).continuous.measurable)
      (hder n x hx)).trans
    gcongr
    apply jetMass_le
    intro m _
    have he : H n m = A n m + F m := (sub_add_cancel ..).symm
    rw [he]
    exact eLpNorm_add_le hp
  have hdiff n l x (hx : x ∈ closure D ∩ U) : ‖S f n x - S f l x‖ₑ ≤ C * J n + C * J l := by
    rw [← mul_add]
    refine (hest _ ((hsm hf n).sub (hsm hf l)) _ (fun m => H n m - H l m)
      (fun m => (hsm (hF m) n).continuous.measurable.sub
        (hsm (hF m) l).continuous.measurable) ?_).trans ?_
    · intro w hw t ht m hm
      change mixedDeriv m (S f n - S f l) (x + t • w) = _
      rw [mixed_sub m (hsm hf n) (hsm hf l)]
      simp only [Pi.sub_apply, hder n x hx w hw t ht m hm, hder l x hx w hw t ht m hm]
    · gcongr
      apply jetMass_le
      intro m _
      have he : H n m - H l m = A n m - A l m := by dsimp [A]; abel
      rw [he]; exact eLpNorm_sub_le hp
  have hCJ : Tendsto (fun n => C * J n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hJ (Or.inr hC.ne)
  obtain ⟨c, hc, hpt⟩ := patch_limit (closure D ∩ U) (S f)
    (fun n => (hsm hf n).continuous) _ hCJ hdiff
  refine ⟨c, hc,?_,?_⟩
  · have hmeas := tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (μ := volume) (p := p)
      (zero_lt_one.trans_le hp).ne' hp' (hlim hf)
    obtain ⟨φ, hφ, ha⟩ := hmeas.exists_seq_tendsto_ae
    filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem hD.measurableSet] with x hx hxD hxU
    simpa [f, hxD] using tendsto_nhds_unique
      ((hpt x ⟨subset_closure hxD, hxU⟩).comp hφ.tendsto_atTop) hx
  · intro x hx
    have hh : Tendsto (fun n => C * (J n + jetMass (k + 1) p F)) atTop
        (𝓝 (C * jetMass (k + 1) p F)) := by
      simp_rw [mul_add]
      simpa using hCJ.add (tendsto_const_nhds (x := C * jetMass (k + 1) p F))
    apply (le_of_tendsto_of_tendsto (hpt x hx |>.eNorm) hh
      (Eventually.of_forall fun n => hbase n x hx)).trans
    exact (mul_le_mul_of_nonneg_left hJu zero_le).trans_eq (mul_assoc ..).symm


private lemma finite_estimate {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) {D : Set (E d)}
    (hD : IsBoundedLipschitzDomain D) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hr : (p = 1 ∧ d ≤ s) ∨ (1 < p ∧ (d : ℝ≥0∞) / p < s)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ HasRepEstimate (s := s) p D C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  obtain ⟨I, ρ, a, δ, hcov, h⟩ := finite_cone_cover hD
  exact join_charts hD.1 I (fun b => ball (b : E d) (ρ b)) (fun _ => isOpen_ball) hcov
    fun i hi => chart_estimate hD.1 hd (h i hi).2.1 (h i hi).2.2 hp hp' hr

-- The supremum identity quantifies over the named `hu` of the original statement;
-- its right-hand side does not depend on that proof.
set_option linter.unusedVariables false in
/-- **Sobolev embedding into continuous functions on bounded Lipschitz domains.** Let `d ≥ 1`,
`D ⊆ ℝᵈ` be a nonempty bounded Lipschitz domain (`IsBoundedLipschitzDomain`, hence open and
bounded, plus `D.Nonempty`, since on the empty domain the supremum `0` is not a maximum),
`1 ≤ p ≤ ∞` and `s ≥ 1` an integer with `s > d / p` when `1 < p` and `s ≥ d` when `p = 1`.
Then every `u ∈ W^{s,p}(D)` (`MemSobolevOn`) agrees almost everywhere on `D` with a unique
continuous function on `closure D`, and there is a constant `C = C(d, s, p, D) > 0` with
`‖u‖_{L^∞(D)} = max_{x ∈ closure D} |u x| ≤ C * ‖u‖_{W^{s,p}(D)}` for all `u ∈ W^{s,p}(D)`
(`eLpNorm` at `⊤` and `sobolevNorm`). The maximum is stated as the supremum over `closure D`;
it is attained since `closure D` is compact and nonempty and the representative is continuous.
The bound `p ≤ ∞` is automatic for `p : ℝ≥0∞`.

Source: S. C. Brenner and L. R. Scott, _The Mathematical Theory of Finite Element Methods_, 3rd
ed., Springer, 2008 (https://doi.org/10.1007/978-0-387-75934-0), Chapter 1, Section 1.4
(Sobolev's Inequality), p. 32, and Chapter 4, Section 4.3, pp. 101–104. -/
theorem sobolev_embedding_continuous
    (d : ℕ) (hd : 1 ≤ d)
    (D : Set (E d)) (hD : IsBoundedLipschitzDomain D) (hDne : D.Nonempty)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (s : ℕ) (hs : 1 ≤ s)
    (hreg : (p = 1 ∧ d ≤ s) ∨ (1 < p ∧ (d : ℝ≥0∞) / p < s)) :
    (∀ u : E d → ℝ, MemSobolevOn s p D u →
      ∃! c : C(closure D, ℝ),
        ∀ᵐ x ∂(volume.restrict D), ∀ hx : x ∈ closure D, c ⟨x, hx⟩ = u x) ∧
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      (∀ (u : E d → ℝ) (hu : MemSobolevOn s p D u) (c : C(closure D, ℝ))
        (_ : ∀ᵐ x ∂(volume.restrict D), ∀ hx : x ∈ closure D, c ⟨x, hx⟩ = u x),
        eLpNorm u ⊤ (volume.restrict D) = ⨆ x : closure D, (‖c x‖₊ : ℝ≥0∞)) ∧
      ∀ (u : E d → ℝ) (_ : MemSobolevOn s p D u),
        eLpNorm u ⊤ (volume.restrict D) ≤ C * sobolevNorm s p D u :=
  set_option linter.unusedVariables true in by
    classical
    obtain ⟨C, hC, h⟩ : ∃ C : ℝ≥0∞, C < ⊤ ∧ HasRepEstimate (s := s) p D C := by
      by_cases htop : p = ⊤
      · subst p
        let q : ℝ≥0∞ := d + 1
        have hq : 1 < q := by dsimp [q]; exact_mod_cast (by omega : 1 < d + 1)
        have hq' : q ≠ ⊤ := by dsimp [q]; finiteness
        have hr : (d : ℝ≥0∞) / q < s := by
          apply lt_of_lt_of_le _ (by exact_mod_cast hs : (1 : ℝ≥0∞) ≤ s)
          rw [ENNReal.div_lt_iff (by simp [q]) (by simp [q])]
          rw [one_mul]
          dsimp [q]
          exact_mod_cast Nat.lt_succ_self d
        obtain ⟨A, hA, he⟩ := finite_estimate hd hs hD q hq.le hq' (.inr ⟨hq, hr⟩)
        exact promote_top hD hA he
      · exact finite_estimate hd hs hD p hp htop hreg
    constructor
    · intro u hu
      obtain ⟨c, hc, _⟩ := h u hu
      exact ⟨c, hc, fun c' hc' => representative_unique hD.1 hc' hc⟩
    · refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), max_lt (by simp) hC,
        fun u hu c hc => representative_sup hD.1 hu.1.aestronglyMeasurable hc, ?_⟩
      intro u hu
      obtain ⟨c, hc, hb⟩ := h u hu
      rw [representative_sup hD.1 hu.1.aestronglyMeasurable hc]
      have : Nonempty (closure D) := ⟨⟨hDne.choose, subset_closure hDne.choose_spec⟩⟩
      apply ciSup_le
      exact fun x => (hb x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) zero_le)


end WantedExt.Analysis.SobolevEmbeddingContinuousWanted
