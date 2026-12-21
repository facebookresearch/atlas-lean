/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuranGrid
public import MathlibExt.Combinatorics.ContinuousTuranMonotonicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Computability.Ackermann
public import MathlibExt.Combinatorics.ContinuousTuranRectangleAlteration
public import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound

public import MathlibExt.Combinatorics.ContinuousTuranPlanarIncrement
public import MathlibExt.Combinatorics.ContinuousTuranProjection
public import MathlibExt.Combinatorics.ContinuousTuranStaircase
public import MathlibExt.Combinatorics.ContinuousTuranSuperadditivity
public import MathlibExt.Combinatorics.ContinuousTuran
public import MathlibExt.Combinatorics.ContinuousTuranOpxUnionSegmentLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxDDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridIsBigO
public import MathlibExt.Combinatorics.ContinuousTuranExistsOpxIsBigORpow
public import MathlibExt.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta
import Mathlib.MeasureTheory.Integral.MeanInequalities
import MathlibExt.Combinatorics.ContinuousTuranAvoidance

/-!
# Continuous Turán numbers of three-layer stacks

`MetaMathlibExt.opxD_stack_three_isTheta` gives the growth rate for three-layer stacks
of planar patterns with linear continuous Turán number and at least three distinct
first coordinates.
-/

namespace MetaMathlibExt

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

section Helpers

private abbrev stack (P : Set (ℝ × ℝ)) (c : ℝ) : Set (Fin 3 → ℝ) :=
  {v | (v 0, v 1) ∈ P ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ v 2 = i * c}

private def point (p : ℝ × ℝ) (z : ℝ) : Fin 3 → ℝ := ![p.1, p.2, z]

@[simp] private theorem point_zero (p : ℝ × ℝ) (z : ℝ) : point p z 0 = p.1 := rfl

@[simp] private theorem point_one (p : ℝ × ℝ) (z : ℝ) : point p z 1 = p.2 := rfl

@[simp] private theorem point_two (p : ℝ × ℝ) (z : ℝ) : point p z 2 = z := rfl

private theorem continuous_point : Continuous (fun q : (ℝ × ℝ) × ℝ => point q.1 q.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, point_zero,
    point_one, point_two] <;> fun_prop

private theorem measurePreserving_point :
    MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => point q.1 q.2) volume volume := by
  refine ⟨continuous_point.measurable, ?_⟩
  rw [volume_pi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply continuous_point.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (ℝ × ℝ) × ℝ => point q.1 q.2) ⁻¹' univ.pi s =
      (s 0 ×ˢ s 1) ×ˢ s 2 := by
    ext q
    simp [Fin.forall_fin_succ, and_assoc]
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Fin.prod_univ_three]

private theorem point_mem_stack {P : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ P)
    (c : ℝ) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) :
    point p (i * c) ∈ stack P c :=
  ⟨hp, i, hi, hi', rfl⟩

private theorem stack_contains_of_common_slice {P : Set (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    {S : Set (Fin 3 → ℝ)} {z : Fin 3 → ℝ} (h01 : z 0 + c ≤ z 1) (h12 : z 1 + c ≤ z 2)
    (h : PointSetContainsPattern {p | ∀ i, point p (z i) ∈ S} P) :
    ContainsPatternD S (stack P c) := by
  obtain ⟨f, g, hf, hg, hmem⟩ := h
  let k (t : ℝ) := if t = c then z 0 else if t = 2 * c then z 1 else z 2
  have h₁ : k c = z 0 := by simp [k]
  have h₂ : k (2 * c) = z 1 := by simp [k, show 2 * c ≠ c by linarith]
  have h₃ : k (3 * c) = z 2 := by
    simp [k, show 3 * c ≠ c by linarith, show 3 * c ≠ 2 * c by linarith]
  refine ⟨![f, g, k], ?_, ?_⟩
  · intro i p hp q hq hlt
    fin_cases i
    · exact hf _ hp.1 _ hq.1 hlt
    · exact hg _ hp.1 _ hq.1 hlt
    · change p 2 - q 2 ≤ k (p 2) - k (q 2)
      change q 2 < p 2 at hlt
      obtain ⟨a, ha, ha', hpa⟩ := hp.2
      obtain ⟨b, hb, hb', hqb⟩ := hq.2
      rw [hpa, hqb] at hlt ⊢
      interval_cases a <;> interval_cases b <;>
        norm_num at hlt <;> norm_num [h₁, h₂, h₃] <;> linarith
  · intro p hp
    obtain ⟨a, ha, ha', hpa⟩ := hp.2
    have heq : (fun i => (![f, g, k] : Fin 3 → ℝ → ℝ) i (p i)) =
        point (f (p 0), g (p 1)) (k (p 2)) := by
      funext i
      fin_cases i <;> rfl
    rw [heq, hpa]
    interval_cases a
    · simpa [h₁] using hmem (p 0, p 1) hp.1 (0 : Fin 3)
    · simpa [h₂] using hmem (p 0, p 1) hp.1 (1 : Fin 3)
    · simpa [h₃] using hmem (p 0, p 1) hp.1 (2 : Fin 3)

private theorem common_slice_free {P : Set (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    {S : Set (Fin 3 → ℝ)} (hfree : ¬ ContainsPatternD S (stack P c)) {z : Fin 3 → ℝ}
    (hgap : ∀ i j, i ≠ j → c ≤ |z i - z j|) :
    ¬ PointSetContainsPattern {p | ∀ i, point p (z i) ∈ S} P := by
  classical
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    simpa [hij, hc.not_ge] using hgap i j hne
  let Z := Finset.univ.image z
  have hZ : Z.card = 3 := by simp [Z, Finset.card_image_of_injective _ hinj]
  let e := Z.orderIsoOfFin hZ
  have he (i : Fin 3) : ∃ j, (e i : ℝ) = z j := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (show (e i : ℝ) ∈ Finset.univ.image z from
      (e i).property)
    exact ⟨j, hj.symm⟩
  have hstep (i j : Fin 3) (hij : i < j) : (e i : ℝ) + c ≤ e j := by
    obtain ⟨a, ha⟩ := he i
    obtain ⟨b, hb⟩ := he j
    have hlt : (e i : ℝ) < e j := e.strictMono hij
    rw [ha, hb] at hlt ⊢
    have hne : b ≠ a := fun h => (ne_of_lt hlt) (congrArg z h.symm)
    have h := hgap b a hne
    rwa [abs_of_pos (sub_pos.mpr hlt), le_sub_iff_add_le'] at h
  rintro ⟨f, g, hf, hg, hmem⟩
  apply hfree
  refine stack_contains_of_common_slice (z := fun i => (e i : ℝ)) hc
    (hstep 0 1 (by decide)) (hstep 1 2 (by decide)) ⟨f, g, hf, hg, ?_⟩
  intro p hp i
  obtain ⟨j, hj⟩ := he i
  rw [hj]
  exact hmem p hp j

private theorem volume_planar_box (n : ℝ) :
    volume (Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n) = ENNReal.ofReal n ^ 2 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, sq]

private theorem volume_height_box (n : ℝ) (d : ℕ) :
    volume (univ.pi fun _ : Fin d => Icc (0 : ℝ) n) = ENNReal.ofReal n ^ d := by
  rw [volume_pi_pi]
  simp [Real.volume_Icc]

private def closeHeights (n c : ℝ) (i j : Fin 3) : Set (Fin 3 → ℝ) :=
  (univ.pi fun _ => Icc 0 n) ∩ {z | |z i - z j| < c}

private theorem measurableSet_closeHeights (n c : ℝ) (i j : Fin 3) :
    MeasurableSet (closeHeights n c i j) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Icc).inter
    (measurableSet_lt (by fun_prop) measurable_const)

private theorem volume_closeHeights {n c : ℝ} (i j : Fin 3) (hij : i ≠ j) :
    volume (closeHeights n c i j) ≤ ENNReal.ofReal (2 * c) * ENNReal.ofReal n ^ 2 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let B := e.symm ⁻¹' closeHeights n c i j
  have hBm : MeasurableSet B := e.symm.measurable (measurableSet_closeHeights n c i j)
  have hpre : e ⁻¹' B = closeHeights n c i j := by ext z; simp [B]
  obtain ⟨k, hk⟩ : j ∈ range i.succAbove := by simpa [Fin.range_succAbove] using hij.symm
  have hcoords (t : ℝ) (w : Fin 2 → ℝ) :
      e.symm (t, w) i = t ∧ ∀ k, e.symm (t, w) (i.succAbove k) = w k := by
    have h := e.apply_symm_apply (t, w)
    exact ⟨congrArg Prod.fst h, fun k => congrFun (congrArg Prod.snd h) k⟩
  rw [← hpre, (volume_preserving_piFinSuccAbove _ i).measure_preimage hBm.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply_symm hBm]
  let D : Set (Fin 2 → ℝ) := univ.pi fun _ => Icc 0 n
  calc
    _ ≤ ∫⁻ w, D.indicator (fun _ => ENNReal.ofReal (2 * c)) w := by
      refine lintegral_mono fun w => ?_
      by_cases hw : w ∈ D
      · rw [indicator_of_mem hw]
        calc
          _ ≤ volume (Ioo (w k - c) (w k + c)) := by
            apply measure_mono
            intro t ht
            have ht' : |e.symm (t, w) i - e.symm (t, w) j| < c := ht.2
            rw [← hk, (hcoords t w).1, (hcoords t w).2, abs_lt] at ht'
            exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
          _ = _ := by rw [Real.volume_Ioo]; ring_nf
      · rw [indicator_of_notMem hw]
        have hempty : (fun t => (t, w)) ⁻¹' B = ∅ := by
          apply eq_empty_of_forall_notMem
          intro t ht
          apply hw
          intro l _
          have hb : e.symm (t, w) ∈ univ.pi fun _ => Icc 0 n := ht.1
          simpa only [(hcoords t w).2] using hb (i.succAbove l) (mem_univ _)
        simp [hempty]
    _ = _ := by
      rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Icc) _,
        volume_height_box]

private theorem stack_upper {P : Set (ℝ × ℝ)}
    (hlin : (fun n : ℝ => opx n P) =O[Filter.atTop] (fun n : ℝ => n)) {c : ℝ} (hc : 0 < c) :
    (fun n : ℝ => opxD 3 n (stack P c)) =O[Filter.atTop] (fun n : ℝ => n ^ (8 / 3 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := hlin.exists_pos
  refine Asymptotics.IsBigO.of_bound ((C + 6 * c) ^ (1 / 3 : ℝ)) ?_
  filter_upwards [hbound.bound, Filter.eventually_ge_atTop 1] with n hlin_n hn
  have hn0 : 0 < n := by linarith
  rw [Real.norm_of_nonneg (opx_nonneg ..), Real.norm_of_nonneg hn0.le] at hlin_n
  rw [Real.norm_of_nonneg (opxD_nonneg ..), Real.norm_of_nonneg (by positivity)]
  apply (opxD_le_iff (by positivity)).2
  intro S hS hSn hfree
  let A := Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n
  let Z := univ.pi fun _ : Fin 3 => Icc (0 : ℝ) n
  have hZ : MeasurableSet Z := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hmem {p : ℝ × ℝ} {z : ℝ} (hp : point p z ∈ S) : p ∈ A ∧ z ∈ Icc 0 n := by
    obtain ⟨hlo, hhi⟩ := hSn hp
    exact ⟨⟨⟨hlo 0, hhi 0⟩, ⟨hlo 1, hhi 1⟩⟩, ⟨hlo 2, hhi 2⟩⟩
  let T (z : Fin 3 → ℝ) : Set (ℝ × ℝ) := {p | ∀ i, point p (z i) ∈ S}
  have hTopen (z : Fin 3 → ℝ) : IsOpen (T z) := by
    dsimp only [T]
    rw [Set.ofPred_forall]
    change IsOpen (⋂ i : Fin 3, (fun p => point p (z i)) ⁻¹' S)
    refine isOpen_iInter_of_finite fun i => hS.preimage ?_
    have hi : Continuous (fun p : ℝ × ℝ => (p, z i)) := by fun_prop
    exact continuous_point.comp hi
  have hTA (z : Fin 3 → ℝ) : T z ⊆ A := fun _ hp => (hmem (hp 0)).1
  -- A close pair costs one free height coordinate in the volume estimate.
  let B := closeHeights n c 0 1 ∪ closeHeights n c 0 2 ∪ closeHeights n c 1 2
  have hB : MeasurableSet B :=
    ((measurableSet_closeHeights ..).union (measurableSet_closeHeights ..)).union
      (measurableSet_closeHeights ..)
  have hBvol : volume B ≤ 3 * (ENNReal.ofReal (2 * c) * ENNReal.ofReal n ^ 2) := calc
    volume B ≤ volume (closeHeights n c 0 1) + volume (closeHeights n c 0 2) +
        volume (closeHeights n c 1 2) :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ _ := by
      rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
      exact add_le_add (add_le_add (volume_closeHeights 0 1 (by decide))
        (volume_closeHeights 0 2 (by decide))) (volume_closeHeights 1 2 (by decide))
  have hTv (z : Fin 3 → ℝ) :
      volume (T z) ≤ Z.indicator (fun _ => ENNReal.ofReal (C * n)) z +
        B.indicator (fun _ => ENNReal.ofReal n ^ 2) z := by
    by_cases hz : z ∈ Z
    · rw [indicator_of_mem hz]
      by_cases hb : z ∈ B
      · rw [indicator_of_mem hb]
        exact (measure_mono (hTA z)).trans
          (by rw [volume_planar_box]; exact le_add_left le_rfl)
      · rw [indicator_of_notMem hb, add_zero]
        have hgap : ∀ i j, i ≠ j → c ≤ |z i - z j| := by
          have h01 : c ≤ |z 0 - z 1| := le_of_not_gt fun h => hb (Or.inl (Or.inl ⟨hz, h⟩))
          have h02 : c ≤ |z 0 - z 2| := le_of_not_gt fun h => hb (Or.inl (Or.inr ⟨hz, h⟩))
          have h12 : c ≤ |z 1 - z 2| := le_of_not_gt fun h => hb (Or.inr ⟨hz, h⟩)
          intro i j hij
          fin_cases i <;> fin_cases j <;> first
          | exact (hij rfl).elim
          | assumption
          | rwa [abs_sub_comm]
        have hfin : volume (T z) ≠ ⊤ :=
          measure_ne_top_of_subset (hTA z) (by rw [volume_planar_box]; simp)
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal
          ((volume_real_le_opx_of_avoids (hTopen z) (hTA z) (common_slice_free hc hfree hgap)).trans
            hlin_n)
    · rw [indicator_of_notMem hz]
      have hempty : T z = ∅ := eq_empty_of_forall_notMem fun _ hp =>
        hz fun i _ => (hmem (hp i)).2
      simp [hempty]
  -- Integrating the common slices in the other order gives the third moment of the fibers.
  let W : Set ((ℝ × ℝ) × (Fin 3 → ℝ)) := {q | ∀ i, point q.1 (q.2 i) ∈ S}
  have hW : MeasurableSet W := by
    dsimp only [W]
    rw [Set.ofPred_forall]
    change MeasurableSet (⋂ i : Fin 3, (fun q : (ℝ × ℝ) × (Fin 3 → ℝ) =>
      point q.1 (q.2 i)) ⁻¹' S)
    refine MeasurableSet.iInter fun i => hS.measurableSet.preimage ?_
    have hi : Measurable (fun q : (ℝ × ℝ) × (Fin 3 → ℝ) => (q.1, q.2 i)) := by fun_prop
    exact continuous_point.measurable.comp hi
  let m (p : ℝ × ℝ) := volume {t : ℝ | point p t ∈ S}
  have hm : Measurable m :=
    measurable_measure_prodMk_left (continuous_point.measurable hS.measurableSet)
  have hvolS : volume S = ∫⁻ p in A, m p := by
    rw [← measurePreserving_point.measure_preimage hS.measurableSet.nullMeasurableSet,
      Measure.volume_eq_prod (ℝ × ℝ) ℝ,
      Measure.prod_apply (continuous_point.measurable hS.measurableSet),
      setLIntegral_eq_of_support_subset]
    · rfl
    · intro p hp
      by_contra hpA
      have he : {t : ℝ | point p t ∈ S} = ∅ :=
        eq_empty_of_forall_notMem fun _ ht => hpA (hmem ht).1
      exact hp (by simp [m, he])
  have hWpow : volume W = ∫⁻ p, m p ^ (3 : ℝ) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hW]
    apply lintegral_congr
    intro p
    have hpre : Prod.mk p ⁻¹' W = univ.pi fun _ : Fin 3 => {t : ℝ | point p t ∈ S} := by
      ext z
      simp [W]
    rw [hpre, volume_pi_pi]
    simp [m]
  have hWle : volume W ≤ ENNReal.ofReal ((C + 6 * c) * n ^ 4) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hW]
    calc
      _ ≤ ∫⁻ z, Z.indicator (fun _ => ENNReal.ofReal (C * n)) z +
          B.indicator (fun _ => ENNReal.ofReal n ^ 2) z := lintegral_mono hTv
      _ ≤ ENNReal.ofReal (C * n) * ENNReal.ofReal n ^ 3 +
          ENNReal.ofReal n ^ 2 * (3 * (ENNReal.ofReal (2 * c) * ENNReal.ofReal n ^ 2)) := by
        rw [lintegral_add_right _ (measurable_const.indicator hB), lintegral_indicator_const hZ,
          lintegral_indicator_const hB, volume_height_box]
        gcongr
      _ = _ := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
        rw [← ENNReal.ofReal_pow hn0.le, ← ENNReal.ofReal_pow hn0.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hconj : (3 : ℝ).HolderConjugate (3 / 2) := by
    convert Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 3) using 1
    norm_num [Real.conjExponent]
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A) hconj
    hm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at hHolder
  have hpow : ∫⁻ p in A, m p ^ (3 : ℝ) ≤ ENNReal.ofReal ((C + 6 * c) * n ^ 4) :=
    (setLIntegral_le_lintegral _ _).trans (hWpow ▸ hWle)
  have hv : volume S ≤ ENNReal.ofReal (((C + 6 * c) * n ^ 4) ^ (1 / 3 : ℝ) *
      (n ^ 2) ^ (2 / 3 : ℝ)) := by
    rw [hvolS]
    refine hHolder.trans ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    rw [volume_planar_box, ENNReal.ofReal_pow hn0.le]
    norm_num only [one_div_div, div_one]
    gcongr
  have heq : ((C + 6 * c) * n ^ 4) ^ (1 / 3 : ℝ) * (n ^ 2) ^ (2 / 3 : ℝ) =
      (C + 6 * c) ^ (1 / 3 : ℝ) * n ^ (8 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc, ← Real.rpow_natCast n 4,
      ← Real.rpow_natCast n 2, ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le,
      ← Real.rpow_add hn0]
    norm_num
  rw [heq] at hv
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hv

private theorem cylinder_lower {P : Set (ℝ × ℝ)} {c n : ℝ} (hn : 0 ≤ n)
    {X Y : Finset ℝ} (hX : ∀ x ∈ X, ∃ p ∈ P, p.1 = x)
    (hY : ∀ y ∈ Y, ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ y = i * c) :
    n * opx n ((X : Set ℝ) ×ˢ (Y : Set ℝ)) ≤ opxD 3 n (stack P c) := by
  rcases hn.eq_or_lt with rfl | hn
  · simpa only [zero_mul] using opxD_nonneg 3 0 (stack P c)
  rw [mul_comm, ← le_div_iff₀ hn]
  apply (opx_le_iff (div_nonneg (opxD_nonneg ..) hn.le)).2
  intro S hS hSn hfree
  let T := {v : Fin 3 → ℝ | (v 0, v 2) ∈ S ∧ v 1 ∈ Ioo 0 n}
  have hT : IsOpen T := (hS.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hTn : T ⊆ Icc 0 (fun _ => n) := by
    intro v hv
    obtain ⟨hx, hz⟩ := hSn hv.1
    have hy := hv.2
    exact ⟨fun i => by fin_cases i <;> first | exact hx.1 | exact hy.1.le | exact hz.1,
      fun i => by fin_cases i <;> first | exact hx.2 | exact hy.2.le | exact hz.2⟩
  have hTfree : ¬ ContainsPatternD T (stack P c) := by
    rintro ⟨f, hf, hmem⟩
    have hpre {q : ℝ × ℝ} (hq : q ∈ (X : Set ℝ) ×ˢ (Y : Set ℝ)) :
        ∃ v ∈ stack P c, v 0 = q.1 ∧ v 2 = q.2 := by
      obtain ⟨p, hp, hpx⟩ := hX _ hq.1
      obtain ⟨i, hi, hi', hqi⟩ := hY _ hq.2
      exact ⟨point p (i * c), point_mem_stack hp c hi hi', hpx, hqi.symm⟩
    apply hfree
    refine ⟨f 0, f 2, ?_, ?_, ?_⟩
    · intro p hp q hq hlt
      obtain ⟨v, hv, rfl₀, _⟩ := hpre hp
      obtain ⟨w, hw, rfl₁, _⟩ := hpre hq
      rw [← rfl₀, ← rfl₁] at hlt ⊢
      exact hf 0 v hv w hw hlt
    · intro p hp q hq hlt
      obtain ⟨v, hv, _, hp'⟩ := hpre hp
      obtain ⟨w, hw, _, hq'⟩ := hpre hq
      rw [← hp', ← hq'] at hlt ⊢
      exact hf 2 v hv w hw hlt
    · intro p hp
      obtain ⟨v, hv, hx, hz⟩ := hpre hp
      rw [← hx, ← hz]
      exact (hmem v hv).1
  have hΦ : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => point (q.1.1, q.2) q.1.2)
      volume volume := by
    have hswap : MeasurePreserving (Prod.map Prod.swap id : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ)
        volume volume := by
      simp only [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
    have hrot : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => point (q.1.2, q.2) q.1.1)
        volume volume := by
      exact measurePreserving_point.comp (Measure.measurePreserving_swap.comp
        (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)))
    exact hrot.comp hswap
  have hvol : volume.real T = volume.real S * n := by
    rw [measureReal_def, ← hΦ.measure_preimage hT.measurableSet.nullMeasurableSet]
    change (volume (S ×ˢ Ioo 0 n)).toReal = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hn.le, measureReal_def]
  rw [le_div_iff₀ hn, ← hvol]
  exact volumeReal_le_opxD hT hTn hTfree

private theorem stack_lower {P : Set (ℝ × ℝ)}
    (hP : ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, p.1 ≠ q.1 ∧ p.1 ≠ r.1 ∧ q.1 ≠ r.1)
    {c : ℝ} (hc : 0 < c) :
    (fun n : ℝ => n ^ (8 / 3 : ℝ)) =O[Filter.atTop] (fun n : ℝ => opxD 3 n (stack P c)) := by
  classical
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := hP
  let X : Finset ℝ := {p.1, q.1, r.1}
  let Y : Finset ℝ := {c, 2 * c, 3 * c}
  have hX : X.card = 3 := by simp [X, hpq, hpr, hqr]
  have hY : Y.card = 3 := by
    have h₁ : c ≠ 2 * c := by linarith
    have h₂ : c ≠ 3 * c := by linarith
    have h₃ : 2 * c ≠ 3 * c := by linarith
    simp [Y, h₁, h₂, h₃]
  have hXproj : ∀ x ∈ X, ∃ s ∈ P, s.1 = x := by
    intro x hx
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨p, hp, rfl⟩
    · exact ⟨q, hq, rfl⟩
    · exact ⟨r, hr, rfl⟩
  have hYproj : ∀ y ∈ Y, ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ y = i * c := by
    intro y hy
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨1, by decide, by decide, by norm_num⟩
    · exact ⟨2, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by norm_num⟩
  obtain ⟨C, hC, hbound⟩ :=
    ((opx_grid_three_columns_isTheta hX hY.ge).2.comp_tendsto
      (tendsto_nat_floor_atTop (α := ℝ))).exists_pos
  refine Asymptotics.IsBigO.of_bound (2 ^ (5 / 3 : ℝ) * C) ?_
  filter_upwards [hbound.bound, Filter.eventually_ge_atTop (2 : ℝ)] with n hgrid hn
  have hn0 : 0 ≤ n := by linarith
  have hfloor : (⌊n⌋₊ : ℝ) ≤ n := Nat.floor_le hn0
  have hfloor₂ : n ≤ 2 * (⌊n⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one n]
  change ‖(⌊n⌋₊ : ℝ) ^ (5 / 3 : ℝ)‖ ≤ C * ‖opx (⌊n⌋₊ : ℕ) _‖ at hgrid
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (opx_nonneg ..)] at hgrid
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (opxD_nonneg ..)]
  calc
    n ^ (8 / 3 : ℝ) = n ^ (5 / 3 : ℝ) * n := by
      rw [← Real.rpow_add_one (by linarith : n ≠ 0)]
      norm_num
    _ ≤ (2 * (⌊n⌋₊ : ℝ)) ^ (5 / 3 : ℝ) * n := by gcongr
    _ ≤ (2 ^ (5 / 3 : ℝ) * C) * (n * opx n ((X : Set ℝ) ×ˢ (Y : Set ℝ))) := by
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      calc
        _ ≤ (2 ^ (5 / 3 : ℝ) * (C * opx n ((X : Set ℝ) ×ˢ (Y : Set ℝ)))) * n := by
          gcongr
          exact hgrid.trans (mul_le_mul_of_nonneg_left (opx_mono_left _ hfloor) hC.le)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cylinder_lower hn0 hXproj hYproj) (by positivity)

end Helpers

/-- **Three-layer stacks of patterns with linear continuous Turán number.** Let
$P \subseteq \mathbb{R}^2$ contain three points with pairwise distinct $x$-coordinates, and
suppose that $\mathrm{opx}(n, P) = O(n)$ as the real number $n$ tends to infinity. Let $c > 0$
and $Q_{P,3,c} = \{(x, y, z) : (x, y) \in P,\ z \in \{c, 2c, 3c\}\} \subseteq \mathbb{R}^3$. Then
$\mathrm{opx}(n, Q_{P,3,c}, 3) = \Theta(n^{8/3})$ as the real number $n$ tends to infinity.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.17
(`integers-2024-A1-cor-5-17`), second sentence. -/
public theorem opxD_stack_three_isTheta {P : Set (ℝ × ℝ)}
    (hP : ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, p.1 ≠ q.1 ∧ p.1 ≠ r.1 ∧ q.1 ≠ r.1)
    (hlin : (fun n : ℝ => opx n P) =O[Filter.atTop] (fun n : ℝ => n)) {c : ℝ} (hc : 0 < c) :
    (fun n : ℝ => opxD 3 n {v | (v 0, v 1) ∈ P ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ v 2 = i * c})
      =Θ[Filter.atTop] (fun n : ℝ => n ^ (8 / 3 : ℝ))
    := by
  exact ⟨stack_upper hlin hc, stack_lower hP hc⟩

end

end MetaMathlibExt
