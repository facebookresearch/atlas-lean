/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Layers in a square

Choose the frequency so that one coordinate crosses an integral number of periods. This gives
exact volume fractions, even for oblique layers. Smooth the one-dimensional derivative and
subtract its mean before taking a primitive. Cutting off the primitive costs arbitrarily
little energy because its amplitude can be made small after fixing the cutoff.
-/

open MeasureTheory Set Filter Topology Function Real
open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => E →L[ℝ] ℝ
local notation "I" => Ioo (0 : ℝ) 1

/-- The open unit square in the Euclidean plane. -/
@[expose] public def cell : Set E := {x | x 0 ∈ I ∧ x 1 ∈ I}

/-- The unit cell is open. -/
public lemma cell_open : IsOpen cell :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- Every point of the unit cell has Euclidean norm at most two. -/
public lemma norm_le_of_mem_cell {x : E} (hx : x ∈ cell) : ‖x‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  rw [Real.norm_of_nonneg hx.1.1.le, Real.norm_of_nonneg hx.2.1.le]
  exact ⟨by norm_num, by nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]⟩

private lemma cell_bounded : Bornology.IsBounded cell :=
  isBounded_iff_forall_norm_le.mpr ⟨2, fun _ hx => norm_le_of_mem_cell hx⟩

private def coords : E ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma coords_volume : MeasurePreserving coords volume (volume.prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

/-- The open unit cell has area one. -/
public lemma cell_volume : volume cell = 1 := by
  change volume (coords ⁻¹' (I ×ˢ I)) = 1
  rw [coords_volume.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ioo]
  simp

private lemma slice {f : ℝ → ℝ} (hf : Periodic f 1) (hi : IntegrableOn f I)
    {n : ℕ} (hn : 0 < n) (b : ℝ) :
    (∫ t in I, f (n * t + b)) = ∫ t in I, f t := by
  have h := hf.intervalIntegrable₀ one_ne_zero
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi)
  have e := hf.intervalIntegral_add_zsmul_eq (n : ℤ) b h
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_one, hf.intervalIntegral_add_eq b 0,
    zero_add] at e
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set (f := f) Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add f hn', mul_zero, zero_add, mul_one, add_comm _ b, e,
    smul_eq_mul, inv_mul_cancel_left₀ hn']

private lemma frequency (p : D) (hp : p ≠ 0) (B : ℝ) :
    ∃ k : ℝ, B < |k| ∧ k ≠ 0 ∧ ∀ f : ℝ → ℝ, Periodic f 1 → Measurable f →
      (∃ M, ∀ t, ‖f t‖ ≤ M) → (∫ x in cell, f (k * p x)) = ∫ t in I, f t := by
  let u : E := EuclideanSpace.single 0 1
  let v : E := EuclideanSpace.single 1 1
  have decomp (x y : ℝ) : coords.symm (x, y) = x • u + y • v := by
    apply coords.injective
    rw [MeasurableEquiv.apply_symm_apply]
    change (x, y) = ((x • u + y • v) 0, (x • u + y • v) 1)
    simp [u, v]
  obtain ⟨c, hc, hor⟩ : ∃ c, c ≠ 0 ∧ (c = p u ∨ c = p v) := by
    by_cases hu : p u = 0
    · refine ⟨p v, fun hv => hp ?_, Or.inr rfl⟩
      ext x
      obtain ⟨⟨x, y⟩, rfl⟩ := coords.symm.surjective x
      simp [decomp, hu, hv]
    · exact ⟨p u, hu, Or.inl rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (B * |c|) 0)
  have hn' : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hn)
  let k : ℝ := n / c
  have hk : k * c = n := div_mul_cancel₀ _ hc
  refine ⟨k, ?_, by unfold k; positivity, ?_⟩
  · rw [show k = n / c from rfl, abs_div, Nat.abs_cast, lt_div_iff₀ (abs_pos.mpr hc)]
    exact (le_max_left _ _).trans_lt hn
  intro f hf hfm hm
  obtain ⟨M, hM⟩ := hm
  have hi : IntegrableOn f I := (integrableOn_const (C := M) (by simp [Real.volume_Ioo])).mono'
    hfm.aestronglyMeasurable (Eventually.of_forall hM)
  have mp := coords_volume.symm.restrict_preimage cell_open.measurableSet
  rw [← mp.integral_comp coords.symm.measurableEmbedding]
  have hc' : coords.symm ⁻¹' cell = I ×ˢ I := by
    change coords.symm ⁻¹' (coords ⁻¹' (I ×ˢ I)) = _
    ext z
    simp
  rw [hc', ← Measure.prod_restrict]
  let F : ℝ × ℝ → ℝ := fun z => f (k * p (coords.symm z))
  have hF : Integrable F ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    have hmeas : Measurable F := hfm.comp (measurable_const.mul
      (p.continuous.measurable.comp coords.symm.measurable))
    refine (integrableOn_const (C := M) (by simp [Measure.prod_prod, Real.volume_Ioo])).mono'
      hmeas.aestronglyMeasurable
      (Eventually.of_forall fun z => hM _)
  have eq (x y : ℝ) : F (x, y) = f (k * p u * x + k * p v * y) := by
    dsimp only [F]
    rw [decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  rcases hor with rfl | rfl
  · rw [integral_prod_symm F hF]
    simp_rw [eq, hk, slice hf hi hn']
    simp [Real.volume_real_Ioo]
  · rw [integral_prod F hF]
    simp_rw [eq, hk, add_comm _ ((n : ℝ) * _), slice hf hi hn']
    simp [Real.volume_real_Ioo]

private def wave (s t : ℝ) : ℝ := sin (π * t) * sin (π * (s - t))

private lemma wave_periodic (s : ℝ) : Periodic (wave s) 1 := by
  intro t
  unfold wave
  rw [show π * (t + 1) = π * t + π by ring,
    show π * (s - (t + 1)) = π * (s - t) - π by ring, sin_add_pi, sin_sub_pi, neg_mul_neg]

private lemma wave_fraction {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (∫ t in I, if 0 < wave s t then (1 : ℝ) else 0) = s := by
  have eq : ∀ t ∈ I, (if 0 < wave s t then (1 : ℝ) else 0) =
      (Ioo 0 s).indicator (fun _ => (1 : ℝ)) t := by
    intro t ht
    have ht' := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
      (mul_lt_of_lt_one_right pi_pos ht.2)
    by_cases h : t < s
    · have h' : 0 < wave s t := mul_pos ht' (sin_pos_of_pos_of_lt_pi
        (mul_pos pi_pos (sub_pos.mpr h)) (mul_lt_of_lt_one_right pi_pos (by linarith [ht.1])))
      rw [ite_eq_left h', indicator_of_mem (show t ∈ Ioo 0 s from ⟨ht.1, h⟩)]
    · have h' : wave s t ≤ 0 := by
        refine mul_nonpos_of_nonneg_of_nonpos ht'.le ?_
        rcases (not_lt.mp h).eq_or_lt with e|e
        · simp [e]
        · exact (sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos (sub_neg.mpr e))
            (by nlinarith [mul_pos pi_pos (show 0 < 1 + (s - t) by linarith [ht.2])])).le
      rw [ite_eq_right (not_lt.mpr h'),
        indicator_of_notMem (show t ∉ Ioo 0 s from fun h' => h h'.2)]
  rw [setIntegral_congr_fun measurableSet_Ioo eq, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hs'.le), setIntegral_const,
    Real.volume_real_Ioo, sub_zero, max_eq_left hs.le, smul_eq_mul, mul_one]

private lemma primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : Periodic g 1)
    (hm : (∫ t in I, g t) = 0) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ Periodic P 1 ∧ ∀ t, HasDerivAt P (g t) t := by
  let P (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hi := hg.continuous.intervalIntegrable (μ := volume)
  have hd (t : ℝ) : HasDerivAt P (g t) t := intervalIntegral.integral_hasDerivAt_right
    (hi 0 t) (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  refine ⟨P, contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩, ?_, hd⟩
  · rwa [show deriv P = g from funext fun x => (hd x).deriv]
  · intro t
    unfold P
    rw [hp.intervalIntegral_add_eq_add 0 t hi, zero_add,
      intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      hm, add_zero]

private lemma profile {a s : ℝ} (ha : 0 < a) (ha' : a < 1) (hs : 0 < s) (hs' : s < 1)
    (c ε : ℝ) (he : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Periodic g 1 ∧ (∫ t in I, g t) = 0 ∧
      (∫ t in I, (if 0 < wave s t then a else 1) * ((1 + g t) ^ 2 * c)) <
        1 / (s / a + (1 - s)) * c + ε := by
  let χ (t : ℝ) := if 0 < wave s t then (1 : ℝ) else 0
  let σ (t : ℝ) := if 0 < wave s t then a else 1
  let h (n : ℕ) (t : ℝ) := smoothTransition (n * wave s t)
  let m (n : ℕ) := ∫ t in I, h n t
  let r := 1 / (s / a + (1 - s))
  let d := r / a - r
  let g (n : ℕ) (t : ℝ) := d * (h n t - m n)
  have hw : ContDiff ℝ ∞ (wave s) := by unfold wave; fun_prop
  have hd (n) : ContDiff ℝ ∞ (h n) :=
    smoothTransition.contDiff.comp (contDiff_const.mul hw)
  have hσ : Measurable σ := Measurable.ite (measurableSet_lt measurable_const
    hw.continuous.measurable) measurable_const measurable_const
  have hσ' (t) : ‖σ t‖ ≤ 1 := by
    unfold σ
    split <;> simp [abs_of_pos ha, ha'.le]
  have hχ : Measurable χ := Measurable.ite (measurableSet_lt measurable_const
    hw.continuous.measurable) measurable_const measurable_const
  have hi : IntegrableOn (fun _ => (1 : ℝ)) I := integrableOn_const (by simp [Real.volume_Ioo])
  have hiχ : IntegrableOn χ I := by
    refine hi.mono' hχ.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    unfold χ
    split <;> simp
  have hb (n t) : ‖h n t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  have hm (n) : ‖m n‖ ≤ 1 := by
    have e := norm_integral_le_of_norm_le_const (μ := volume.restrict I) (f := h n)
      (Eventually.of_forall (hb n))
    simpa [Real.volume_real_Ioo] using e
  have ht (t : ℝ) : Tendsto (fun n => h n t) atTop (𝓝 (χ t)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases e : 0 < wave s t
    · filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const e).eventually
        (eventually_ge_atTop 1)] with n hn
      exact (ite_eq_left e).trans (smoothTransition.one_of_one_le hn).symm
    · exact Eventually.of_forall fun n => (ite_eq_right e).trans (smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (not_lt.mp e))).symm
  have tm : Tendsto m atTop (𝓝 s) := by
    have e : (∫ t in I, χ t) = s := wave_fraction hs hs'
    exact e ▸ (show Tendsto m atTop (𝓝 (∫ t in I, χ t)) from
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (hd n).continuous.aestronglyMeasurable) hi
        (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall ht))
  have hgd (n) : ContDiff ℝ ∞ (g n) := contDiff_const.mul ((hd n).sub contDiff_const)
  have heq : r * (s / a + (1 - s)) = 1 := one_div_mul_cancel (by
    have : 0 < 1 - s := sub_pos.mpr hs'
    positivity)
  have er : 1 - d * s = r := by unfold d; linear_combination -heq
  have elim (t : ℝ) : σ t * ((1 + d * (χ t - s)) ^ 2 * c) =
      r * (r + d * χ t) * c := by
    rw [show 1 + d * (χ t - s) = r + d * χ t by linarith]
    unfold σ χ
    split
    · rw [mul_one, show r + d = r / a by unfold d; ring]
      field_simp
    · ring
  have ei : (∫ t in I, r * (r + d * χ t) * c) = r * c := by
    rw [integral_mul_const, integral_const_mul,
      integral_add (integrableOn_const (by simp [Real.volume_Ioo])) (hiχ.const_mul d),
      integral_const_mul, show (∫ t in I, χ t) = s from wave_fraction hs hs']
    simp only [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one,
      one_smul, show r + d * s = 1 by linarith, mul_one]
  let F (n : ℕ) (t : ℝ) := σ t * ((1 + g n t) ^ 2 * c)
  have tf : Tendsto (fun n => ∫ t in I, F n t) atTop (𝓝 (r * c)) := by
    rw [← ei]
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (1 + ‖d‖ * (1 + 1)) ^ 2 * ‖c‖) (fun n => ?_)
      (integrableOn_const (by simp [Real.volume_Ioo])) (fun n => ?_) ?_
    · exact (hσ.mul (((measurable_const.add (hgd n).continuous.measurable).pow_const
        (2 : ℕ)).mul measurable_const)).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      have h1 := (norm_sub_le (h n t) (m n)).trans (add_le_add (hb n t) (hm n))
      have h2 : ‖1 + g n t‖ ≤ 1 + ‖d‖ * (1 + 1) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, show g n t = d * (h n t - m n) from rfl, norm_mul]
        gcongr
      unfold F
      rw [norm_mul, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (hσ' t)).trans (by gcongr)
    · refine Eventually.of_forall fun t => ?_
      rw [← elim]
      exact tendsto_const_nhds.mul ((tendsto_const_nhds.add
        (tendsto_const_nhds.mul ((ht t).sub tm))).pow 2 |>.mul tendsto_const_nhds)
  obtain ⟨n, hn⟩ := (tf.eventually (gt_mem_nhds (lt_add_of_pos_right (r * c) he))).exists
  refine ⟨g n, hgd n, fun t => ?_, ?_, hn⟩
  · simp only [g, h, wave_periodic s t]
  · have hint := hi.mono' (hd n).continuous.aestronglyMeasurable (Eventually.of_forall (hb n))
    unfold g
    rw [integral_const_mul, integral_sub hint (integrableOn_const (by simp [Real.volume_Ioo]))]
    simp [Real.volume_real_Ioo, m]

private lemma cutoffs :
    ∃ η : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (η n) ∧ tsupport (η n) ⊆ cell ∧
      ∀ x, ‖η n x‖ ≤ 1) ∧ ∀ x ∈ cell, ∀ᶠ n in atTop, η n =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨f, hf, hd, hr⟩ := cell_open.exists_contDiff_support_eq (n := ⊤)
  let η (n : ℕ) (x : E) := smoothTransition (n * f x - 1)
  refine ⟨η, fun n => ⟨smoothTransition.contDiff.comp
    ((contDiff_const.mul hd).sub contDiff_const), ?_, fun x => ?_⟩, ?_⟩
  · have hc : IsClosed {x | 1 ≤ (n : ℝ) * f x} :=
      isClosed_le continuous_const (continuous_const.mul hd.continuous)
    refine (closure_minimal (t := {x | 1 ≤ (n : ℝ) * f x}) ?_ hc).trans ?_
    · exact fun x hx => le_of_not_gt fun h => hx (smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr h.le))
    · rw [← hf]
      intro x hx hzero
      change 1 ≤ (n : ℝ) * f x at hx
      norm_num [hzero] at hx
  · rw [Real.norm_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  · intro x hx
    rw [← hf] at hx
    have hpos := lt_of_le_of_ne (hr (mem_range_self x)).1 (Ne.symm hx)
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos).eventually
      (eventually_gt_atTop 2)] with n hn
    have hc : Continuous (fun y => (n : ℝ) * f y) := continuous_const.mul hd.continuous
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hn)] with y hy
    exact smoothTransition.one_of_one_le (by linarith)

open Classical in
private lemma localize (p : D) {a s b M : ℝ} (ha : 0 < a) (ha' : a < 1)
    (h : ∀ δ : ℝ, 0 < δ → ∃ A ⊆ cell, MeasurableSet A ∧ volume.real A = s ∧
      ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, ‖v x‖ ≤ δ) ∧ (∀ x, ‖fderiv ℝ v x‖ ≤ M) ∧
        (∫ x in cell, (if x ∈ A then a else 1) * ‖p + fderiv ℝ v x‖ ^ 2) ≤ b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ A ⊆ cell, MeasurableSet A ∧ volume.real A = s ∧ ∃ v : E → ℝ,
      ContDiff ℝ ∞ v ∧ tsupport v ⊆ cell ∧ (∀ x, ‖v x‖ ≤ 1) ∧
        (∫ x in cell, (if x ∈ A then a else 1) * ‖p + fderiv ℝ v x‖ ^ 2) < b + ε := by
  obtain ⟨η, hη, hlim⟩ := cutoffs
  have hδ (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x, δ * ‖fderiv ℝ (η n) x‖ ≤ 1 := by
    have hc := HasCompactSupport.of_support_subset_isCompact cell_bounded.isCompact_closure
      ((subset_tsupport (η n)).trans ((hη n).2.1.trans subset_closure))
    obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
      ((hη n).1.continuous_fderiv (by simp))
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine ⟨1 / (C + 1), by positivity, (div_le_self zero_le_one (by linarith)), fun x => ?_⟩
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < C + 1)]
    linarith [hC x]
  choose δ hδ0 hδ1 hδd using hδ
  choose A hA hm hs v hv hvb hdb hvi using fun n => h (δ n) (hδ0 n)
  let w (n : ℕ) := η n * v n
  have hw (n) : ContDiff ℝ ∞ (w n) := (hη n).1.mul (hv n)
  have hwb (n x) : ‖w n x‖ ≤ 1 := by
    rw [show w n x = η n x * v n x from rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((hη n).2.2 x)).trans
      ((hvb n x).trans (hδ1 n))
  have hwd (n x) : ‖fderiv ℝ (w n) x‖ ≤ M + 1 := by
    have hd := (((hη n).1.differentiable (by simp) x).hasFDerivAt.mul
      ((hv n).differentiable (by simp) x).hasFDerivAt).fderiv
    unfold w
    rw [hd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((hη n).2.2 x)).trans (hdb n x)
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hvb n x) (norm_nonneg _)).trans (hδd n x)
  let J (n : ℕ) (f : E → ℝ) (x : E) := (if x ∈ A n then a else 1) * ‖p + fderiv ℝ f x‖ ^ 2
  let C := (‖p‖ + (M + 1)) ^ 2
  have jm (n) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : Measurable (J n f) := by
    exact (Measurable.ite (hm n) measurable_const measurable_const).mul
      ((measurable_const.add (hf.continuous_fderiv (by simp)).measurable).norm.pow_const (2 : ℕ))
  have jb (n) {f : E → ℝ} (hf : ∀ x, ‖fderiv ℝ f x‖ ≤ M + 1) (x) : ‖J n f x‖ ≤ C := by
    have hσ : ‖if x ∈ A n then a else 1‖ ≤ 1 := by split <;> simp [abs_of_pos ha, ha'.le]
    unfold J C
    rw [norm_mul, norm_pow, norm_norm]
    refine (mul_le_of_le_one_left (by positivity) hσ).trans ?_
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add_right (hf x) _)) 2
  have hvd (n x) : ‖fderiv ℝ (v n) x‖ ≤ M + 1 := (hdb n x).trans (by linarith)
  have hfin : volume cell ≠ ⊤ := by simp [cell_volume]
  have ht : Tendsto (fun n => ∫ x in cell, J n (w n) x - J n (v n) x) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := volume.restrict cell)]
    refine tendsto_integral_of_dominated_convergence (fun _ => C + C)
      (fun n => ((jm n (hw n)).sub (jm n (hv n))).aestronglyMeasurable)
      (integrableOn_const hfin) (fun n => Eventually.of_forall fun x =>
        (norm_sub_le _ _).trans (add_le_add (jb n (hwd n) x) (jb n (hvd n) x))) ?_
    filter_upwards [ae_restrict_mem cell_open.measurableSet] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim x hx] with n hn
    have eq : w n =ᶠ[𝓝 x] v n := by
      filter_upwards [hn] with y hy
      change η n y * v n y = v n y
      rw [hy, one_mul]
    simp only [J, eq.fderiv_eq, sub_self]
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨A n, hA n, hm n, hs n, w n, hw n, tsupport_mul_subset_left.trans (hη n).2.1,
    hwb n, ?_⟩
  have hi {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ M + 1) :
      IntegrableOn (J n f) cell := (integrableOn_const hfin).mono'
        (jm n hf).aestronglyMeasurable (Eventually.of_forall (jb n hb))
  rw [integral_sub (hi (hw n) (hwd n)) (hi (hv n) (hvd n))] at hn
  exact (sub_lt_iff_lt_add'.mp hn).trans_le (add_le_add_left (hvi n) _)

open Classical in
private lemma uncut (p : D) {a s : ℝ} (ha : 0 < a) (ha' : a < 1) (hs : 0 < s)
    (hs' : s < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, ∀ δ : ℝ, 0 < δ → ∃ A ⊆ cell, MeasurableSet A ∧ volume.real A = s ∧
      ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, ‖v x‖ ≤ δ) ∧ (∀ x, ‖fderiv ℝ v x‖ ≤ M) ∧
        (∫ x in cell, (if x ∈ A then a else 1) * ‖p + fderiv ℝ v x‖ ^ 2) ≤
          1 / (s / a + (1 - s)) * ‖p‖ ^ 2 + ε := by
  have hw : Continuous (wave s) := by unfold wave; fun_prop
  let χ (t : ℝ) := if 0 < wave s t then (1 : ℝ) else 0
  have hχ : Measurable χ := Measurable.ite (measurableSet_lt measurable_const hw.measurable)
    measurable_const measurable_const
  have hpχ : Periodic χ 1 := fun t => by simp only [χ, wave_periodic s t]
  have hbχ : ∃ M, ∀ t, ‖χ t‖ ≤ M := by
    refine ⟨1, fun t => ?_⟩
    unfold χ
    split <;> simp
  have harea (q : E → ℝ) (hq : Continuous q) (hi : (∫ x in cell, χ (q x)) = ∫ t in I, χ t) :
      ∃ A ⊆ cell, MeasurableSet A ∧ volume.real A = s ∧ ∀ x ∈ cell, x ∈ A ↔ 0 < wave s (q x) := by
    let U := {x | 0 < wave s (q x)}
    have hu : MeasurableSet U := measurableSet_lt measurable_const (hw.comp hq).measurable
    refine ⟨cell ∩ U, inter_subset_left, cell_open.measurableSet.inter hu, ?_,
      fun x hx => and_iff_right hx⟩
    have e (x : E) : χ (q x) = U.indicator (fun _ => (1 : ℝ)) x := rfl
    simp_rw [e] at hi
    rw [setIntegral_indicator hu, setIntegral_const, smul_eq_mul, mul_one] at hi
    exact hi.trans (wave_fraction hs hs')
  by_cases hp : p = 0
  · let q : D := EuclideanSpace.proj 0
    have hq : q ≠ 0 := by
      intro h
      have e := DFunLike.congr_fun h (EuclideanSpace.single 0 1)
      simp [q] at e
    obtain ⟨k, -, -, hk⟩ := frequency q hq 0
    obtain ⟨A, hA, hm, hvol, -⟩ := harea (fun x => k * q x) (continuous_const.mul q.continuous)
      (hk χ hpχ hχ hbχ)
    refine ⟨0, fun δ hδ => ⟨A, hA, hm, hvol, fun _ => 0, contDiff_const, ?_, ?_, ?_⟩⟩
    · simp [hδ.le]
    · simp
    · simp [hp, he.le]
  obtain ⟨g, hg, hgp, hgm, hgi⟩ := profile ha ha' hs hs' (‖p‖ ^ 2) ε he
  obtain ⟨P, hP, hPp, hd⟩ := primitive hg hgp hgm
  obtain ⟨C, hC⟩ := (hPp.isBounded_of_continuous one_ne_zero hP.continuous).exists_norm_le
  obtain ⟨G, hG⟩ := (hgp.isBounded_of_continuous one_ne_zero hg.continuous).exists_norm_le
  refine ⟨G * ‖p‖, fun δ hδ => ?_⟩
  obtain ⟨k, hk, hk0, hfreq⟩ := frequency p hp (C / δ)
  let q (x : E) := k * p x
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul p.contDiff
  obtain ⟨A, hA, hm, hvol, hmem⟩ := harea q hq.continuous (hfreq χ hpχ hχ hbχ)
  let v (x : E) := k⁻¹ * P (q x)
  have hv (x : E) : fderiv ℝ v x = g (q x) • p := by
    have hdq : HasFDerivAt q (k • p) x := p.hasFDerivAt.const_mul k
    have e := (((hd (q x)).comp_hasFDerivAt x hdq).const_mul k⁻¹).fderiv
    rw [smul_comm (g (q x)) k, inv_smul_smul₀ hk0] at e
    exact e
  refine ⟨A, hA, hm, hvol, v, contDiff_const.mul (hP.comp hq), ?_, ?_, ?_⟩
  · intro x
    unfold v
    rw [norm_mul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr hk0)]
    exact (hC _ (mem_range_self _)).trans ((div_lt_iff₀ hδ).mp hk).le
  · intro x
    rw [hv, norm_smul]
    exact mul_le_mul_of_nonneg_right (hG _ (mem_range_self _)) (norm_nonneg _)
  · let f (t : ℝ) := (if 0 < wave s t then a else 1) * ((1 + g t) ^ 2 * ‖p‖ ^ 2)
    have hfp : Periodic f 1 := fun t => by simp only [f, wave_periodic s t, hgp t]
    have hfm : Measurable f := (Measurable.ite (measurableSet_lt measurable_const hw.measurable)
      measurable_const measurable_const).mul
        (((measurable_const.add hg.continuous.measurable).pow_const (2 : ℕ)).mul measurable_const)
    have hfb : ∃ M, ∀ t, ‖f t‖ ≤ M := by
      refine ⟨(1 + G) ^ 2 * ‖p‖ ^ 2, fun t => ?_⟩
      have hσ : ‖if 0 < wave s t then a else 1‖ ≤ 1 := by split <;> simp [abs_of_pos ha, ha'.le]
      have hle := (norm_add_le (1 : ℝ) (g t)).trans (add_le_add le_rfl (hG _ (mem_range_self t)))
      rw [norm_one] at hle
      unfold f
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_norm]
      exact (mul_le_of_le_one_left (by positivity) hσ).trans (by gcongr)
    refine le_trans (le_of_eq ?_) hgi.le
    change _ = ∫ t in I, f t
    rw [← hfreq f hfp hfm hfb]
    refine setIntegral_congr_fun cell_open.measurableSet fun x hx => ?_
    have e : p + fderiv ℝ v x = (1 + g (q x)) • p := by rw [hv, add_smul, one_smul]
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [hmem x hx, f, q]

open Classical in
private lemma rescale (p : D) (z : E) {l a s b : ℝ} (hl : 0 < l)
    {A : Set E} (hA : A ⊆ cell) (hm : MeasurableSet A) (hs : volume.real A = s)
    {v : E → ℝ} (hv : ContDiff ℝ ∞ v) (ht : tsupport v ⊆ cell) (hb : ∀ x, ‖v x‖ ≤ 1)
    (hi : (∫ x in cell, (if x ∈ A then a else 1) * ‖p + fderiv ℝ v x‖ ^ 2) < b) :
    let Q := {x | l⁻¹ • (x - z) ∈ cell}
    ∃ B ⊆ Q, MeasurableSet B ∧ volume.real B = l ^ 2 * s ∧ ∃ w : E → ℝ,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Q ∧ (∀ x, ‖w x‖ ≤ l) ∧
      (∫ x in Q, (if x ∈ B then a else 1) * ‖p + fderiv ℝ w x‖ ^ 2) < l ^ 2 * b := by
  let T : E ≃ₜ E := (Homeomorph.addRight (-z)).trans
    (Homeomorph.smulOfNeZero l⁻¹ (inv_ne_zero hl.ne'))
  have Te (x : E) : T x = l⁻¹ • (x - z) := by rw [sub_eq_add_neg]; rfl
  have he (f : E → ℝ) : (∫ x, f (T x)) = l ^ 2 * ∫ x, f x := by
    simp_rw [Te]
    rw [integral_sub_right_eq_self (fun x => f (l⁻¹ • x)) z,
      Measure.integral_comp_smul_of_nonneg volume f l⁻¹ (hR := (inv_pos.mpr hl).le),
      finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul]
  have hiT (f : E → ℝ) (S : Set E) (hS : MeasurableSet S) :
      (∫ x in T ⁻¹' S, f (T x)) = l ^ 2 * ∫ x in S, f x := by
    rw [← integral_indicator (hS.preimage T.continuous.measurable), ← integral_indicator hS]
    exact he (S.indicator f)
  have hvol := hiT (fun _ => 1) A hm
  simp only [setIntegral_const, smul_eq_mul, mul_one, hs] at hvol
  let w (x : E) := l * v (T x)
  have htD : ContDiff ℝ ∞ (⇑T) := by
    rw [funext Te]
    fun_prop
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (hv.comp htD)
  have hc := HasCompactSupport.of_support_subset_isCompact cell_bounded.isCompact_closure
    ((subset_tsupport v).trans (ht.trans subset_closure))
  have hw' : tsupport w ⊆ T ⁻¹' cell := by
    refine (tsupport_mul_subset_right (f := fun _ => l) (g := v ∘ T)).trans ?_
    rw [tsupport_comp_eq_preimage]
    exact preimage_mono ht
  have hd (x : E) : fderiv ℝ w x = fderiv ℝ v (T x) := by
    have hT : HasFDerivAt (⇑T) (l⁻¹ • ContinuousLinearMap.id ℝ E) x := by
      rw [funext Te]
      exact ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).const_smul l⁻¹
    have e := ((((hv.differentiable (by simp)) (T x)).hasFDerivAt.comp x hT).const_mul l).fderiv
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_inv_smul₀ hl.ne'] at e
    exact e
  change ∃ B ⊆ T ⁻¹' cell, MeasurableSet B ∧ volume.real B = l ^ 2 * s ∧ ∃ w : E → ℝ,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ T ⁻¹' cell ∧ (∀ x, ‖w x‖ ≤ l) ∧
      (∫ x in T ⁻¹' cell, (if x ∈ B then a else 1) * ‖p + fderiv ℝ w x‖ ^ 2) < l ^ 2 * b
  refine ⟨T ⁻¹' A, preimage_mono hA, hm.preimage T.continuous.measurable, hvol, w, hw,
    (hc.comp_homeomorph T).mul_left, hw', ?_, ?_⟩
  · intro x
    unfold w
    rw [norm_mul, Real.norm_of_nonneg hl.le]
    exact mul_le_of_le_one_right hl.le (hb _)
  · have hlt := mul_lt_mul_of_pos_left hi (pow_pos hl 2)
    rw [← hiT _ cell cell_open.measurableSet] at hlt
    simp_rw [hd]
    exact hlt

open Classical in
/-- On any translate of the open square of side `l > 0`, for `0 < a < 1`, a prescribed
fraction `0 < s < 1` and constant differential `p`, a measurable set of that exact fraction
and a smooth perturbation supported compactly inside the square, of magnitude at most `l`,
attain average energy with coefficients `a` on the set and `1` elsewhere strictly below the
harmonic mean times `‖p‖²` plus any `ε > 0`. -/
public theorem exists_layers (p : D) (z : E) {l a s ε : ℝ} (hl : 0 < l) (ha : 0 < a)
    (ha' : a < 1) (hs : 0 < s) (hs' : s < 1) (he : 0 < ε) :
    let Q := {x | l⁻¹ • (x - z) ∈ cell}
    ∃ B ⊆ Q, MeasurableSet B ∧ volume.real B = l ^ 2 * s ∧ ∃ w : E → ℝ,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Q ∧ (∀ x, ‖w x‖ ≤ l) ∧
      (∫ x in Q, (if x ∈ B then a else 1) * ‖p + fderiv ℝ w x‖ ^ 2) <
        l ^ 2 * (1 / (s / a + (1 - s)) * ‖p‖ ^ 2 + ε) := by
  obtain ⟨M, h⟩ := uncut p ha ha' hs hs' (half_pos he)
  obtain ⟨A, hA, hm, hvol, v, hv, ht, hb, hi⟩ := localize p ha ha' h (half_pos he)
  rw [add_assoc, add_halves] at hi
  exact rescale p z hl hA hm hvol hv ht hb hi

end MathlibExt.Analysis.TwoPhaseSquare
