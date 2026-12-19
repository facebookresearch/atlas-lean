/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussKuzminSymmetry
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Seq.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.Real.Irrational
import MathlibExt.Dynamics.Ergodic.Birkhoff
import MathlibExt.MeasureTheory.Measure.Lebesgue.IntervalDensity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continued-fraction string frequencies

Continued-fraction digit shifts are iterates of the Gauss map on fractional parts. Its inverse
branches preserve the Gauss density after summation, and the inverse branches of its iterates
have uniformly bounded distortion. Birkhoff's theorem then counts visits to each digit cylinder.
-/

namespace MetaMathlibExt

open MeasureTheory Filter Topology Real Set
open scoped ENNReal

noncomputable section

private abbrev unitI := Ico (0 : ℝ) 1
private abbrev unitO := Ioo (0 : ℝ) 1
private def gauss (x : ℝ) := Int.fract x⁻¹
private def weight (x : ℝ) := 1 / (1 + x) / log 2
private def gMeasure : Measure ℝ :=
  (volume.restrict unitI).withDensity (fun x ↦ ENNReal.ofReal (weight x))

private theorem mGauss : Measurable gauss := measurable_fract.comp measurable_inv

private theorem gauss_mem (x : ℝ) : gauss x ∈ unitI :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem logTwo : 0 < log 2 := log_pos one_lt_two

private theorem weight_pos {x : ℝ} (hx : 0 ≤ x) : 0 < weight x :=
  div_pos (one_div_pos.mpr (by linarith)) logTwo

private theorem mWeight : Measurable weight := by unfold weight; fun_prop

private theorem gMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    gMeasure s = ∫⁻ x in s ∩ unitI, ENNReal.ofReal (weight x) := by
  rw [gMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]

private theorem apply_within {s : Set ℝ} (hs : MeasurableSet s) (hi : s ⊆ unitI) :
    gMeasure s = ENNReal.ofReal ((∫ x in s, 1 / (1 + x)) / log 2) := by
  have hc : ContinuousOn weight (Icc (0 : ℝ) 1) := by
    unfold weight
    apply ContinuousOn.div_const
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun x hx ↦ (by linarith [hx.1] : 1 + x ≠ 0)
  have hint : IntegrableOn weight s := (hc.integrableOn_compact isCompact_Icc).mono_set
    (hi.trans Ico_subset_Icc_self)
  have hp : 0 ≤ᵐ[volume.restrict s] weight := (ae_restrict_mem hs).mono
    fun _ hx ↦ (weight_pos (hi hx).1).le
  rw [gMeasure_apply hs, inter_eq_self_of_subset_left hi,
    ← ofReal_integral_eq_lintegral_ofReal hint hp]
  simp only [weight, integral_div]

private instance gProbability : IsProbabilityMeasure gMeasure := by
  constructor
  have hp : gMeasure univ = gMeasure unitI := by simp [gMeasure_apply]
  rw [hp, apply_within measurableSet_Ico Subset.rfl, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hi := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (fun x : ℝ => x⁻¹) 1
  simp only [one_div]
  rw [hi, integral_inv (by norm_num [mem_uIcc])]
  norm_num [logTwo.ne']

private theorem ae_unit_iff {p : ℝ → Prop} :
    (∀ᵐ x ∂gMeasure, p x) ↔ ∀ᵐ x ∂volume.restrict unitI, p x := by
  rw [gMeasure, ae_withDensity_iff mWeight.ennreal_ofReal]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_Ico] with x hx hi
    exact hx (ENNReal.ofReal_ne_zero_iff.mpr (weight_pos hi.1))
  · exact fun h ↦ h.mono fun _ hx _ ↦ hx

private theorem pullback_fract {p : ℝ → Prop} (h : ∀ᵐ x ∂volume.restrict unitI, p x) :
    ∀ᵐ x : ℝ, p (Int.fract x) := by
  have hh := (ae_restrict_iff' measurableSet_Ico).mp h
  have h' : ∀ᵐ x : ℝ, x ∉ {z | ¬p z} ∩ unitI := hh.mono (fun _ h₀ hn ↦ hn.1 (h₀ hn.2))
  have hn := measure_eq_zero_iff_ae_notMem.mpr h'
  rw [ae_iff]
  change volume (Int.fract ⁻¹' {z | ¬p z}) = 0
  rw [Int.preimage_fract]
  apply measure_iUnion_null
  intro k
  simpa only [sub_eq_add_neg, measure_preimage_add_right] using
    hn

private abbrev digit (x : ℝ) (j : ℕ) := (GenContFract.of x).partDens.get? j

private theorem digit_step (x : ℝ) (j : ℕ) : digit x (j + 1) = digit (Int.fract x)⁻¹ j := by
  simp only [digit, GenContFract.partDens, Stream'.Seq.map_get?, GenContFract.of_s_succ]

private theorem first_digit (x : ℝ) : digit x 0 =
    if Int.fract x = 0 then none else some ((⌊(Int.fract x)⁻¹⌋ : ℤ) : ℝ) := by
  by_cases h : Int.fract x = 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = k := ⟨⌊x⌋, by simpa [h] using (Int.floor_add_fract x).symm⟩
    simp [digit, GenContFract.partDens, GenContFract.of_s_of_int]
  · rw [ite_eq_right h]
    change (Stream'.Seq.map GenContFract.Pair.b (GenContFract.of x).s).get? 0 = _
    rw [Stream'.Seq.map_get?]
    change Option.map GenContFract.Pair.b (GenContFract.of x).s.head = _
    rw [GenContFract.of_s_head h]
    rfl

private theorem digit_fract (x : ℝ) (j : ℕ) : digit (Int.fract x) j = digit x j := by
  cases j with
  | zero => simp only [first_digit, Int.fract_fract]
  | succ j => simp only [digit_step, Int.fract_fract]

private theorem shift_digit (x : ℝ) (hx : x ∈ unitI) (j : ℕ) :
    digit (gauss x) j = digit x (j + 1) := by
  rw [gauss, digit_fract, digit_step, Int.fract_eq_self.mpr hx]

private theorem iterate_digit (i : ℕ) (x : ℝ) (hx : x ∈ unitI) :
    gauss^[i] x ∈ unitI ∧ ∀ j, digit (gauss^[i] x) j = digit x (i + j) := by
  induction i generalizing x with
  | zero => simpa using And.intro hx (fun j ↦ rfl : ∀ j, digit x j = digit x j)
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hm, hd⟩ := ih _ (gauss_mem x)
    exact ⟨hm, fun j ↦ by rw [hd, shift_digit _ hx, Nat.succ_add]⟩

private theorem digit_event (j d : ℕ) : MeasurableSet {x : ℝ | digit x j = some (d : ℝ)} := by
  induction j with
  | zero =>
    have e : {x : ℝ | digit x 0 = some (d : ℝ)} = {x | Int.fract x ≠ 0} ∩
        (fun x : ℝ ↦ (Int.fract x)⁻¹) ⁻¹' Ico (d : ℝ) (d + 1) := by
      ext x
      by_cases h : Int.fract x = 0
      · simp [first_digit, h]
      · change digit x 0 = some (d : ℝ) ↔ Int.fract x ≠ 0 ∧
          (d : ℝ) ≤ (Int.fract x)⁻¹ ∧ (Int.fract x)⁻¹ < d + 1
        rw [first_digit, ite_eq_right h, Option.some.injEq]
        have e : ((⌊(Int.fract x)⁻¹⌋ : ℤ) : ℝ) = (d : ℝ) ↔
            ⌊(Int.fract x)⁻¹⌋ = (d : ℤ) := by norm_cast
        rw [e, Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨fun h₁ ↦ ⟨h, h₁⟩, And.right⟩
    rw [e]
    exact (measurableSet_eq_fun measurable_fract measurable_const).compl.inter
      ((measurable_inv.comp measurable_fract) measurableSet_Ico)
  | succ j ih =>
    have hm : Measurable (fun x : ℝ ↦ (Int.fract x)⁻¹) := measurable_inv.comp measurable_fract
    have h := ih.preimage hm
    change MeasurableSet {x : ℝ | digit (Int.fract x)⁻¹ j = some (d : ℝ)} at h
    simpa only [digit_step] using h

private theorem cyl_meas (a : List ℕ) : MeasurableSet (cfCylinder a) := by
  have e : cfCylinder a = unitI ∩ ⋂ j : Fin a.length, {x : ℝ | digit x j = some (a[j] : ℝ)} := by
    ext x
    simp [cfCylinder, digit, Fin.forall_iff]
  rw [e]
  exact measurableSet_Ico.inter (MeasurableSet.iInter fun _ ↦ digit_event _ _)

private theorem cylinder_mass (a : List ℕ) : gMeasure.real (cfCylinder a) = gaussKuzminMass a := by
  have h : 0 ≤ gaussKuzminMass a := div_nonneg (setIntegral_nonneg (cyl_meas a)
    (fun x hx ↦ one_div_nonneg.mpr (by linarith [hx.1.1]))) logTwo.le
  change (gMeasure (cfCylinder a)).toReal = _
  rw [apply_within (cyl_meas _) (fun _ h ↦ h.1)]
  exact ENNReal.toReal_ofReal h

private def branch (n : ℕ) (y : ℝ) := ((n : ℝ) + 1 + y)⁻¹

private def branchEquiv (n : ℕ) : ℝ ≃ᵐ ℝ where
  toFun := branch n
  invFun x := x⁻¹ - (n + 1)
  left_inv y := by simp [branch]
  right_inv x := by simp [branch]
  measurable_toFun := by change Measurable (fun y : ℝ ↦ ((n : ℝ) + 1 + y)⁻¹); fun_prop
  measurable_invFun := by change Measurable (fun x : ℝ ↦ x⁻¹ - (n + 1)); fun_prop

private theorem on_branch (n : ℕ) {y : ℝ} (hy : y ∈ unitI) :
    (branch n y ∈ Ioc (0 : ℝ) 1) ∧ ⌊(branch n y)⁻¹⌋ = (n : ℤ) + 1 ∧ gauss (branch n y) = y := by
  have h : (1 : ℝ) ≤ n + 1 + y := by linarith [hy.1, Nat.cast_nonneg (α := ℝ) n]
  have hf : ⌊(n : ℝ) + 1 + y⌋ = (n : ℤ) + 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨⟨inv_pos.mpr (by linarith), (inv_le_one₀ (by linarith)).mpr h⟩, ?_, ?_⟩
  · simpa only [branch, inv_inv] using hf
  · simp only [gauss, branch, inv_inv, Int.fract, hf, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring

private theorem branch_of_point {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ∃ n : ℕ, branch n (gauss x) = x := by
  have hi : (1 : ℝ) ≤ x⁻¹ := (one_le_inv₀ hx.1).mpr hx.2
  have hk : 1 ≤ ⌊x⁻¹⌋ := Int.le_floor.mpr (by simpa using hi)
  refine ⟨(⌊x⁻¹⌋ - 1).toNat, ?_⟩
  have he : (((⌊x⁻¹⌋ - 1).toNat : ℕ) : ℝ) + 1 = (⌊x⁻¹⌋ : ℝ) := by
    exact_mod_cast (show ((⌊x⁻¹⌋ - 1).toNat : ℤ) + 1 = ⌊x⁻¹⌋ by omega)
  rw [branch, he, gauss, Int.floor_add_fract, inv_inv]

private theorem jacobian1 {s : Set ℝ} (hs : MeasurableSet s) {f d : ℝ → ℝ}
    (hd : ∀ x ∈ s, HasDerivAt f (d x) x) (hi : InjOn f s) (w : ℝ → ℝ≥0∞) :
    ∫⁻ y in f '' s, w y = ∫⁻ x in s, ENNReal.ofReal |d x| * w (f x) := by
  exact lintegral_image_eq_lintegral_abs_deriv_mul hs (fun x hx ↦ (hd x hx).hasDerivWithinAt) hi w

private def term (n : ℕ) (y : ℝ) :=
  (1 / ((n : ℝ) + 1 + y) - 1 / ((n : ℝ) + 1 + 1 + y)) / log 2

private theorem branch_weight (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) (hi : s ⊆ unitI) :
    ∫⁻ y in branch n '' s, ENNReal.ofReal (weight y) = ∫⁻ y in s, ENNReal.ofReal (term n y) := by
  have hp (x) (hx : x ∈ s) : 0 < (n : ℝ) + 1 + x := by
    linarith [(hi hx).1, Nat.cast_nonneg (α := ℝ) n]
  have hd (x) (hx : x ∈ s) : HasDerivAt (branch n) (-(1 / ((n : ℝ) + 1 + x) ^ 2)) x := by
    have h := (((hasDerivAt_id' x).const_add ((n : ℝ) + 1)).inv (hp x hx).ne')
    change HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + 1 + t)⁻¹) (-1 / ((n : ℝ) + 1 + x) ^ 2) x at h
    change HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + 1 + t)⁻¹) _ x
    simpa only [neg_div] using h
  rw [jacobian1 hs hd (branchEquiv n).injective.injOn]
  apply setLIntegral_congr_fun hs
  intro y hy
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_neg, abs_of_nonneg (by positivity)]
  congr 1
  have h := hp y hy
  have h' : (n : ℝ) + 1 + 1 + y ≠ 0 := by linarith
  dsimp [term, weight, branch]
  field_simp [h.ne', h', logTwo.ne']
  ring

private theorem transfer_sum {y : ℝ} (hy : 0 ≤ y) :
    ∑' n : ℕ, ENNReal.ofReal (term n y) = ENNReal.ofReal (weight y) := by
  let u (n : ℕ) := (1 / ((n : ℝ) + (1 + y))) / log 2
  have ht (n : ℕ) : term n y = u n - u (n + 1) := by dsimp [u, term]; push_cast; ring_nf
  have hn (n : ℕ) : 0 ≤ term n y := by
    apply div_nonneg _ logTwo.le
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlim : Tendsto u atTop (𝓝 0) := by
    have h := tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (1 + y) tendsto_natCast_atTop_atTop) (a := (1 : ℝ))
    simpa [u] using h.div_const (log 2)
  have hsum : HasSum (fun n ↦ term n y) (u 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hn]
    simp_rw [ht, Finset.sum_range_sub']
    simpa using tendsto_const_nhds.sub hlim
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hsum.summable, hsum.tsum_eq]
  simp [u, weight]

/-- Summing the Jacobian-weighted densities over the disjoint inverse branches
recovers the original density. The two half-open unit intervals differ only at their endpoints. -/
private theorem gauss_preserves : MeasurePreserving gauss gMeasure gMeasure := by
  refine ⟨mGauss, ?_⟩
  ext s hs
  let A := s ∩ unitI
  have hm : MeasurableSet A := hs.inter measurableSet_Ico
  have hpart : (gauss ⁻¹' s) ∩ Ioc (0 : ℝ) 1 = ⋃ n : ℕ, branch n '' A := by
    ext x
    constructor
    · rintro ⟨hsx, hx⟩
      obtain ⟨n, hn⟩ := branch_of_point hx
      exact mem_iUnion.mpr ⟨n, gauss x, ⟨hsx, gauss_mem _⟩, hn⟩
    · intro hx
      obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hx
      obtain ⟨h₁, _, h₂⟩ := on_branch n hy.2
      exact ⟨by simpa [mem_preimage, h₂] using hy.1, h₁⟩
  have hd : Pairwise (fun n m : ℕ ↦ Disjoint (branch n '' A) (branch m '' A)) := by
    intro n m hnm
    apply disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
    have h₁ := (on_branch n hy.2).2.1
    have h₂ := (on_branch m hz.2).2.1
    rw [he] at h₂
    omega
  have hm' (n : ℕ) : MeasurableSet (branch n '' A) :=
    (branchEquiv n).measurableEmbedding.measurableSet_image.mpr hm
  rw [Measure.map_apply mGauss hs, gMeasure_apply (mGauss hs), gMeasure_apply hs,
    setLIntegral_congr (ae_eq_set_inter .rfl Ico_ae_eq_Ioc), hpart, lintegral_iUnion hm' hd]
  simp_rw [branch_weight _ hm inter_subset_right]
  have ht (n : ℕ) : Measurable (fun y ↦ ENNReal.ofReal (term n y)) := by unfold term; fun_prop
  rw [← lintegral_tsum (μ := volume.restrict A) fun n ↦ (ht n).aemeasurable]
  exact setLIntegral_congr_fun hm fun y hy ↦ transfer_sum hy.2.1

/-- An inverse branch in normalized coordinates: its derivative is `d / (1 + b * y) ^ 2`. -/
private def mob (a b d y : ℝ) := a + d * y / (1 + b * y)

private theorem mob_diff (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (d : ℝ) {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) : mob a b d y - mob a b d z =
    d * (y - z) / ((1 + b * y) * (1 + b * z)) := by
  dsimp [mob]
  field_simp [show 0 < 1 + b * y by positivity, show 0 < 1 + b * z by positivity]
  ring

private theorem mob_deriv (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (d : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (mob a b d) (d / (1 + b * y) ^ 2) y := by
  have hp : 1 + b * y ≠ 0 := ne_of_gt (by positivity)
  have h := (((hasDerivAt_id y).const_mul d).div
    (((hasDerivAt_id y).const_mul b).const_add 1) hp).const_add a
  have e : (d * 1 * (1 + b * id y) - d * id y * (b * 1)) / (1 + b * id y) ^ 2 =
      d / (1 + b * y) ^ 2 := by simp only [id_eq]; ring
  rw [e] at h
  exact h

private theorem mob_prepend (a d : ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    mob a b d (branch n y) =
      mob (a + d / (n + 1 + b)) (1 / (n + 1 + b)) (-d / (n + 1 + b) ^ 2) y := by
  have h₁ : 0 < (n : ℝ) + 1 + y := by positivity
  have h₂ : 0 < (n : ℝ) + 1 + b := by positivity
  have h₃ : 0 < (n : ℝ) + 1 + b + y := by positivity
  dsimp [mob, branch]
  field_simp [h₁.ne', h₂.ne', h₃.ne']
  ring

private theorem smaller_branch {d b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |(-d / (n + 1 + b) ^ 2)| / (1 + 1 / (n + 1 + b)) ≤ (|d| / (1 + b)) / 2 := by
  let k : ℝ := n + 1 + b
  have hk : 1 + b ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : 0 < k := by linarith [hb.1]
  have h₀ : 0 < 1 + b := by linarith [hb.1]
  change |(-d / k ^ 2)| / (1 + 1 / k) ≤ _
  rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg k)]
  have he : (|d| / k ^ 2) / (1 + 1 / k) = |d| / (k * (k + 1)) := by
    field_simp [hpos.ne', show k + 1 ≠ 0 by linarith]
  rw [he, div_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  exact mul_le_mul hk (by linarith [hb.1]) (by norm_num) hpos.le

private theorem irr_gauss {x : ℝ} (hx : Irrational x) : Irrational (gauss x) := by
  rintro ⟨q, hq⟩
  apply hx.inv
  refine ⟨(⌊x⁻¹⌋ : ℚ) + q, ?_⟩
  push_cast
  rw [hq]
  exact Int.floor_add_fract _

private theorem branch_open (n : ℕ) {z : ℝ} (hz : z ∈ unitO) : branch n z ∈ unitO := by
  have h : 1 < (n : ℝ) + 1 + z := by linarith [hz.1, Nat.cast_nonneg (α := ℝ) n]
  exact ⟨inv_pos.mpr (by linarith), (inv_lt_one₀ (by linarith)).mpr h⟩

/-- Each refinement through an irrational point has at most half the previous branch length. -/
private theorem branch_through {x : ℝ} (hx : x ∈ unitO) (hir : Irrational x) (n : ℕ) :
    ∃ a b d y : ℝ, b ∈ Icc (0 : ℝ) 1 ∧ d ≠ 0 ∧ y ∈ unitO ∧ Irrational y ∧
      mob a b d y = x ∧ |d| / (1 + b) ≤ (1 / 2 : ℝ) ^ n ∧
      ∀ z ∈ unitO, gauss^[n] (mob a b d z) = z := by
  induction n with
  | zero => exact ⟨0, 0, 1, x, ⟨le_rfl, zero_le_one⟩, one_ne_zero, hx, hir,
      by simp [mob], by norm_num, fun z _ ↦ by simp [mob]⟩
  | succ n ih =>
    obtain ⟨a, b, d, y, hb, hd, hy, hi, he, hl, hf⟩ := ih
    obtain ⟨j, hj⟩ := branch_of_point (x := y) ⟨hy.1, hy.2.le⟩
    let k : ℝ := j + 1 + b
    have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j, hb.1]
    have hp : 0 < k := zero_lt_one.trans_le hk
    have hi' := irr_gauss hi
    have hy' : gauss y ∈ unitO := ⟨lt_of_le_of_ne (gauss_mem y).1 hi'.ne_zero.symm,
      (gauss_mem y).2⟩
    refine ⟨a + d / k, 1 / k, -d / k ^ 2, gauss y, ⟨by positivity, (div_le_one hp).mpr hk⟩,
      div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ hp.ne'), hy', hi', ?_, ?_, ?_⟩
    · rw [← mob_prepend a d hb.1 j hy'.1.le, hj, he]
    · calc _ ≤ (|d| / (1 + b)) / 2 := smaller_branch hb j
           _ ≤ ((1 / 2 : ℝ) ^ n) / 2 := by gcongr
           _ = _ := by rw [pow_succ]; ring
    · intro z hz
      rw [← mob_prepend a d hb.1 j hz.1.le, Function.iterate_succ_apply',
        hf _ (branch_open _ hz)]
      exact (on_branch _ ⟨hz.1.le, hz.2⟩).2.2

private theorem mob_area {s : Set ℝ} (hs : MeasurableSet s) (hi : s ⊆ unitO)
    (a : ℝ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {d : ℝ} (hd : d ≠ 0) :
    ENNReal.ofReal (|d| / 4) * volume s ≤ volume (mob a b d '' s) := by
  have hinj : InjOn (mob a b d) s := by
    intro z hz y hy he
    have he' := mob_diff a hb.1 d (hi hz).1.le (hi hy).1.le
    rw [he, sub_self, eq_comm, div_eq_zero_iff] at he'
    rcases he' with h | h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
    · have : 0 < (1 + b * z) * (1 + b * y) := by
        have := (hi hz).1
        have := (hi hy).1
        have := hb.1
        positivity
      exact (this.ne' h).elim
  have h := jacobian1 hs (fun y hy ↦ mob_deriv a hb.1 d (hi hy).1.le) hinj (fun _ ↦ 1)
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [h, ← Measure.restrict_apply_univ, ← lintegral_const]
  refine lintegral_mono_ae ((ae_restrict_mem hs).mono fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
  have hy' := hi hy
  have hp : 0 < 1 + b * y := by have := hb.1; have := hy'.1; positivity
  rw [abs_div, abs_of_nonneg (sq_nonneg (1 + b * y))]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hp)
  have hh : b * y ≤ 1 := (mul_le_mul hb.2 hy'.2.le hy'.1.le zero_le_one).trans_eq (one_mul _)
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)]

private theorem mob_near (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {d : ℝ} (hd : d ≠ 0)
    {y z : ℝ} (hy : y ∈ unitO) (hz : z ∈ unitO) :
    mob a b d z ∈ Ioo (mob a b d y - 2 * |d|) (mob a b d y + 2 * |d|) := by
  have h₁ : 1 ≤ (1 + b * z) * (1 + b * y) := one_le_mul_of_one_le_of_one_le
    (by nlinarith [mul_nonneg hb hz.1.le]) (by nlinarith [mul_nonneg hb hy.1.le])
  have h₂ : |z - y| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1, hy.2], by linarith [hy.1, hz.2]⟩
  have h : |mob a b d z - mob a b d y| ≤ |d| := by
    rw [mob_diff a hb d hz.1.le hy.1.le, abs_div, abs_mul, abs_of_pos (zero_lt_one.trans_le h₁)]
    exact (div_le_self (by positivity) h₁).trans (mul_le_of_le_one_right (abs_nonneg _) h₂)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have := abs_pos.mpr hd
  exact ⟨by linarith, by linarith⟩

private theorem null_gMeasure {s : Set ℝ} (hs : MeasurableSet s) :
    gMeasure s = 0 ↔ volume (s ∩ unitO) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem, ae_unit_iff, ← measure_eq_zero_iff_ae_notMem,
    Measure.restrict_apply hs, measure_congr (ae_eq_set_inter .rfl Ioo_ae_eq_Ico.symm)]

/-- At a point of density zero outside an invariant set, the shrinking inverse branches
would still contain a fixed positive proportion of that set if it had positive measure. -/
private theorem gErgodic : Ergodic gauss gMeasure := by
  apply Ergodic.of_preimage_eq gauss_preserves
  intro s hs hinv
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hz : volume (s ∩ unitO) = 0
  · exact Or.inl (ae_eq_empty.mpr ((null_gMeasure hs).mpr hz))
  right
  rw [ae_eq_univ, null_gMeasure hs.compl]
  by_contra hpos
  have hir : ∀ᵐ x : ℝ, Irrational x :=
    measure_eq_zero_iff_ae_notMem.mp ((countable_range (fun q : ℚ ↦ (q : ℝ))).measure_zero _)
  obtain ⟨x, hx, hirx, hD⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (hir.and (Real.ae_hasIntervalDensity_indicator hs.nullMeasurableSet)))
  rw [indicator_of_notMem hx.1] at hD
  choose a b d y hb hd hy _ he hl hf using branch_through hx.2 hirx
  let r (n : ℕ) := 2 * |d n|
  have hr (n : ℕ) : 0 < r n := mul_pos two_pos (abs_pos.mpr (hd n))
  have hrl : Tendsto r atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, .of_forall hr⟩
    have H : Tendsto (fun n : ℕ ↦ 4 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 4
    refine squeeze_zero (fun n ↦ (hr n).le) (fun n ↦ ?_) H
    have hn := (div_le_iff₀ (by linarith [(hb n).1] : 0 < 1 + b n)).mp (hl n)
    dsimp [r]
    nlinarith [mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n) (sub_nonneg.mpr (hb n).2)]
  have hlim := hD.comp hrl
  have hfin : volume (s ∩ unitO) ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt
    (show volume unitO < ⊤ by simp)).ne
  have hv : 0 < volume.real (s ∩ unitO) := ENNReal.toReal_pos hz hfin
  have lower (n : ℕ) : volume.real (s ∩ unitO) / 16 ≤
      volume.real (s ∩ Ioo (x - r n) (x + r n)) / (2 * r n) := by
    have he_inv (j : ℕ) (z : ℝ) : gauss^[j] z ∈ s ↔ z ∈ s := by
      induction j generalizing z with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply, ih]; exact Set.ext_iff.mp hinv z
    have hsub : mob (a n) (b n) (d n) '' (s ∩ unitO) ⊆ s ∩ Ioo (x - r n) (x + r n) := by
      rintro _ ⟨z, hz', rfl⟩
      refine ⟨(he_inv n _).mp (by rw [hf n z hz'.2]; exact hz'.1), ?_⟩
      simpa only [← he n, r] using mob_near (a n) (hb n).1 (hd n) (hy n) hz'.2
    have hle := (mob_area (hs.inter measurableSet_Ioo) inter_subset_right (a n) (hb n) (hd n)).trans
      (measure_mono hsub)
    have hreal := ENNReal.toReal_mono (ne_of_lt ((measure_mono inter_subset_right).trans_lt
      (show volume (Ioo (x - r n) (x + r n)) < ⊤ by simp))) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    rw [le_div_iff₀ (mul_pos two_pos (hr n))]
    change _ ≤ (volume _).toReal
    dsimp [r, measureReal_def]
    linarith
  have hh : volume.real (s ∩ unitO) / 16 ≤ 0 := ge_of_tendsto hlim (.of_forall lower)
  linarith

/-- **Generalized Gauss–Kuzmin theorem.** For a real number $x$, let $a_1(x), a_2(x), \dots$ be
the partial denominators of the continued fraction expansion of $x$. For almost every real $x$,
with respect to Lebesgue measure, the following holds: for every string $b = (b_1, \dots, b_n)$
of positive integers, the number of indices $i \in \{0, \dots, N - 1\}$ such that
$a_{i+j}(x) = b_j$ for all $j = 1, \dots, n$, divided by $N$, tends to the Gauss–Kuzmin measure
$P_{GK}(b)$ as $N \to \infty$.

Source: Shreyas Singh, Zhuo Zhang and AJ Hildebrand, *An Elementary Characterization of the
Gauss-Kuzmin Measure in the Theory of Continued Fractions*, INTEGERS 25 (2025), Article A89,
Proposition 1.2 (`integers-2025-A89-prop-1-2`), quoted from Iosifescu and Kraaikamp,
Proposition 4.1.2. -/
public theorem gaussKuzmin_string_frequency :
    ∀ᵐ x : ℝ, ∀ a : List ℕ, (∀ x ∈ a, 0 < x) →
      Tendsto (fun N : ℕ =>
          (((Finset.range N).filter (fun i => ∀ j (hj : j < a.length),
              (GenContFract.of x).partDens.get? (i + j) = some (a[j] : ℝ))).card : ℝ) / N)
        atTop (𝓝 (gaussKuzminMass a)) := by
  classical
  rw [ae_all_iff]
  intro a
  let f := (cfCylinder a).indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable f gMeasure := (integrable_const (1 : ℝ)).indicator (cyl_meas a)
  have h := MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic gErgodic hi
  have hm : ∫ y, f y ∂gMeasure = gaussKuzminMass a := by
    rw [show (∫ y, f y ∂gMeasure) = gMeasure.real (cfCylinder a) by
      simp [f, integral_indicator (cyl_meas a)], cylinder_mass]
  rw [hm] at h
  filter_upwards [pullback_fract (ae_unit_iff.mp h)] with x hx
  intro _
  refine hx.congr fun N ↦ ?_
  have he (i : ℕ) : gauss^[i] (Int.fract x) ∈ cfCylinder a ↔
      ∀ j (hj : j < a.length), digit x (i + j) = some (a[j] : ℝ) := by
    obtain ⟨hy, hd⟩ := iterate_digit i (Int.fract x) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    change (_ ∧ ∀ j (hj : j < a.length), digit _ j = _) ↔ _
    simp only [hy, true_and, hd, digit_fract]
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, f, indicator_apply, he, Finset.sum_boole,
    div_eq_inv_mul, digit]

end

end MetaMathlibExt
