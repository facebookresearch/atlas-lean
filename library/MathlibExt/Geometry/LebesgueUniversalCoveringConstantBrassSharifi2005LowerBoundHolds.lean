/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Isometry
public import MathlibExt.Geometry.LebesgueUniversalCoveringJung
public import MathlibExt.Geometry.LebesgueUniversalCoveringHansen
public import MathlibExt.Geometry.LebesgueUniversalCoveringSprague
public import MathlibExt.Geometry.LebesgueUniversalCoveringWidth
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantPal1920HexagonUpperBoundHolds
public
import MathlibExt.Geometry.LebesgueUniversalCoveringConstantPal1920TruncatedHexagonUpperBoundHolds
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantElekes1994MinimalCoverExistsHolds

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Brass–Sharifi lower bound for Lebesgue's universal covering constant

Every universal convex cover in the plane has area at least $0.832$.
We use weighted directional widths of a disk and two rational test polygons.
A finite rational certificate bounds those widths for every relative placement.

Peter Brass and Mehrbod Sharifi, *A lower bound for Lebesgue's universal cover problem*,
Int. J. Comput. Geom. Appl. 15 (2005), 537–544.
-/

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal Pointwise Topology

namespace MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

@[expose] public noncomputable section

/-- **Statement of the Brass–Sharifi lower bound.** This is the proposition that the Lebesgue
universal covering constant (the infimum of the areas of universal convex covers) is at least
$0.832$.

Brass and Sharifi obtained this bound by a rigorous computer-aided argument. -/
def brassSharifi2005LowerBound : Prop :=
  ENNReal.ofReal 0.832 ≤ lebesgueUniversalCoveringConstant

end

noncomputable section

private def halfDisk : Set ℂ := Metric.closedBall 0 (1 / 2)

private def planeCoordinates : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private def horizontal (s : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc 0 s ×ˢ {0}

private lemma volume_add_horizontal {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hc : Convex ℝ K) {p q : ℝ × ℝ} (hp : p ∈ K) (hq : q ∈ K)
    {s : ℝ} (hs : 0 ≤ s) :
    volume.real K + s * (p.2 - q.2) ≤ volume.real (K + horizontal s) := by
  have hH : IsCompact (horizontal s) := isCompact_Icc.prod isCompact_singleton
  have hL := hK.add hH
  have hKL : K ⊆ K + horizontal s := fun x hx =>
    ⟨x, hx, 0, ⟨⟨le_rfl, hs⟩, rfl⟩, add_zero _⟩
  by_cases hpq : q.2 ≤ p.2
  · let D := (K + horizontal s) \ K
    have hD : MeasurableSet D := hL.isClosed.measurableSet.diff hK.isClosed.measurableSet
    have hf (y : ℝ) (hy : y ∈ Icc q.2 p.2) :
        ENNReal.ofReal s ≤ volume ((fun x : ℝ => (x, y)) ⁻¹' D) := by
      let S : Set ℝ := (fun x => (x, y)) ⁻¹' K
      have hS : IsCompact S := by
        refine (hK.image continuous_fst).of_isClosed_subset
          (hK.isClosed.preimage (Continuous.prodMk_left y)) ?_
        exact fun x hx => ⟨(x, y), hx, rfl⟩
      have hne : S.Nonempty := by
        let f : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
        have hsub : segment ℝ q.2 p.2 ⊆ Prod.snd '' K :=
          (hc.linear_image f).segment_subset (mem_image_of_mem _ hq) (mem_image_of_mem _ hp)
        rw [segment_eq_Icc hpq] at hsub
        obtain ⟨x, hx, hxy⟩ := hsub hy
        exact ⟨x.1, by simpa [S, ← hxy] using hx⟩
      obtain ⟨b, hb, hbmax⟩ := hS.exists_isMaxOn hne continuous_id.continuousOn
      have hvol : volume (Ioc b (b + s)) = ENNReal.ofReal s := by
        rw [Real.volume_Ioc, add_sub_cancel_left]
      rw [← hvol]
      refine measure_mono (fun x hx => ?_)
      refine ⟨⟨(b, y), hb, (x - b, 0), ?_, ?_⟩, ?_⟩
      · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
      · ext <;> simp
      · exact fun h => (not_le_of_gt hx.1) (hbmax h)
    have hbnd : ENNReal.ofReal (s * (p.2 - q.2)) ≤ volume D := by
      change _ ≤ (volume.prod volume) D
      rw [Measure.prod_apply_symm hD, ENNReal.ofReal_mul hs]
      calc
        _ = ∫⁻ y : ℝ, (Icc q.2 p.2).indicator (fun _ => ENNReal.ofReal s) y := by
          rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
            Real.volume_Icc]
        _ ≤ _ := lintegral_mono fun y => by
          by_cases hy : y ∈ Icc q.2 p.2
          · simpa [hy] using hf y hy
          · simp [hy]
    have hDfin : volume D ≠ ⊤ :=
      ne_top_of_le_ne_top hL.measure_lt_top.ne (measure_mono sdiff_subset)
    have hbnd' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hDfin).2 hbnd
    rw [ENNReal.toReal_ofReal (mul_nonneg hs (sub_nonneg.mpr hpq))] at hbnd'
    change _ ≤ volume.real ((K + horizontal s) \ K) at hbnd'
    rw [measureReal_sdiff hKL hK.isClosed.measurableSet hL.measure_lt_top.ne] at hbnd'
    linarith
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs (by linarith))).trans
      (measureReal_mono hKL hL.measure_lt_top.ne)

private lemma volume_image_eq {E F : Type*} [MeasureSpace E] [MeasureSpace F]
    (f : E ≃ᵐ F) (hf : MeasurePreserving f)
    (s : Set E) : volume (f '' s) = volume s := by
  rw [← hf.map_eq, f.map_apply, f.injective.preimage_image]

private def cross (v z : ℂ) : ℝ := v.re * z.im - v.im * z.re

private lemma cross_sub (v z w : ℂ) : cross v (z - w) = cross v z - cross v w := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

private lemma volume_add_segment {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K)
    {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K) (v : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    volume.real K + s * (cross v p - cross v q) ≤
      volume.real (K + segment ℝ 0 (s • v)) := by
  by_cases hv : v = 0
  · simp [hv, cross]
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u : Circle := ⟨v / (‖v‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    simp [hnv]⟩
  let r := (rotation u).symm
  let f := r.toContinuousLinearEquiv.trans Complex.equivRealProdCLM
  have hf : MeasurePreserving f :=
    Complex.volume_preserving_equiv_real_prod.comp r.measurePreserving
  have hvol (A : Set ℂ) : volume.real (f '' A) = volume.real A :=
    congrArg ENNReal.toReal (volume_image_eq f.toHomeomorph.toMeasurableEquiv hf A)
  have hr (z : ℂ) : r z = conj (u : ℂ) * z := by
    change (rotation u).symm z = conj (u : ℂ) * z
    rw [rotation_symm, rotation_apply, Circle.coe_inv_eq_conj]
  have hvu : v = ‖v‖ • (u : ℂ) := by
    rw [Complex.real_smul]
    change v = (‖v‖ : ℂ) * (v / (‖v‖ : ℂ))
    have h : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hnv
    field_simp
  have hru : r (u : ℂ) = 1 := by
    change (rotation u).symm (u : ℂ) = 1
    rw [← (rotation u).symm_apply_apply 1, rotation_apply, mul_one]
  have hvf : f v = (‖v‖, 0) := by
    change Complex.equivRealProdCLM (r v) = _
    have hrv : r v = ‖v‖ • (1 : ℂ) := by
      conv_lhs => rw [hvu]
      rw [map_smul, hru]
    simp [hrv]
  have hcross (z : ℂ) : ‖v‖ * (f z).2 = cross v z := by
    have hcz : (f z).2 = (r z).im := rfl
    rw [hcz, hr]
    change ‖v‖ * (conj (v / (‖v‖ : ℂ)) * z).im = cross v z
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, cross]
    field_simp
    ring
  have hseg : f '' segment ℝ 0 (s • v) = horizontal (s * ‖v‖) := by
    change f.toLinearEquiv.toLinearMap.toAffineMap '' _ = _
    rw [image_segment]
    change segment ℝ (f 0) (f (s • v)) = _
    rw [map_zero, map_smul, hvf]
    change segment ℝ 0 (s * ‖v‖, s * 0) = _
    rw [mul_zero]
    let g : ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.inl ℝ ℝ ℝ
    calc
      _ = g.toAffineMap '' segment ℝ 0 (s * ‖v‖) := by
        rw [image_segment]
        rfl
      _ = _ := by
        rw [segment_eq_Icc (by positivity)]
        ext x
        simp [horizontal, g, Prod.ext_iff, and_comm, eq_comm]
  have hadd :
      f '' (K + segment ℝ 0 (s • v)) = f '' K + horizontal (s * ‖v‖) := by
    rw [← hseg]
    exact image_add f
  have h := volume_add_horizontal (hK.image f.continuous)
    (hc.linear_image f.toLinearEquiv.toLinearMap)
    (mem_image_of_mem f hp) (mem_image_of_mem f hq) (mul_nonneg hs (norm_nonneg v))
  change volume.real (f '' K) + (s * ‖v‖) * ((f p).2 - (f q).2) ≤
    volume.real (f '' K + horizontal (s * ‖v‖)) at h
  rw [hvol, ← hadd, hvol] at h
  rwa [mul_assoc, mul_sub, hcross, hcross] at h

private def symmetricSegment (s : ℝ) (v : ℂ) : Set ℂ :=
  segment ℝ (-(s / 2) • v) ((s / 2) • v)

private lemma volume_add_symmetricSegment {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K)
    {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K) (v : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    volume.real K + s * (cross v p - cross v q) ≤
      volume.real (K + symmetricSegment s v) := by
  let b := -(s / 2) • v
  have hseg : symmetricSegment s v = b +ᵥ segment ℝ 0 (s • v) := by
    rw [vadd_segment]
    simp only [vadd_eq_add, add_zero, symmetricSegment, b]
    rw [← add_smul]
    congr 2
    ring
  rw [hseg]
  change _ ≤ volume.real (K + ((b + ·) '' segment ℝ 0 (s • v)))
  rw [← singleton_add, ← add_assoc, add_comm K ({b} : Set ℂ), add_assoc, singleton_add,
    image_add_left, measureReal_def (s := (fun x => -b + x) ⁻¹' (K + segment ℝ 0 (s • v))),
    measure_preimage_add]
  exact volume_add_segment hK hc hp hq v hs

private def segmentSum (v : ℕ → ℂ) (s : ℝ) (n : ℕ) : Set ℂ :=
  ∑ i ∈ Finset.range n, symmetricSegment s (v i)

private lemma segmentSum_properties (v : ℕ → ℂ) (s : ℝ) (n : ℕ) :
    IsCompact (segmentSum v s n) ∧ Convex ℝ (segmentSum v s n) ∧ 0 ∈ segmentSum v s n := by
  induction n with
  | zero =>
    change IsCompact ({0} : Set ℂ) ∧ Convex ℝ ({0} : Set ℂ) ∧ (0 : ℂ) ∈ ({0} : Set ℂ)
    exact ⟨isCompact_singleton, convex_singleton _, mem_singleton _⟩
  | succ n ih =>
    rw [segmentSum, Finset.sum_range_succ, ← segmentSum]
    have h0 : 0 ∈ symmetricSegment s (v n) := by
      simpa [symmetricSegment, midpoint_eq_smul_add] using
        midpoint_mem_segment (𝕜 := ℝ) (-((s / 2) • v n)) ((s / 2) • v n)
    have hcompact : IsCompact (symmetricSegment s (v n)) := by
      rw [symmetricSegment, segment_eq_image_lineMap]
      exact isCompact_Icc.image (by fun_prop)
    exact ⟨ih.1.add hcompact, ih.2.1.add (convex_segment _ _),
      by simpa only [add_zero] using add_mem_add ih.2.2 h0⟩

private lemma segmentSum_smul (v : ℕ → ℂ) (s : ℝ) (n : ℕ) :
    segmentSum v s n = s • segmentSum v 1 n := by
  induction n with
  | zero =>
    change ({0} : Set ℂ) = s • ({0} : Set ℂ)
    simp
  | succ n ih =>
    simp only [segmentSum, Finset.sum_range_succ] at ih ⊢
    rw [smul_add, ← ih]
    congr 1
    let f : ℂ →ₗ[ℝ] ℂ := s • LinearMap.id
    change symmetricSegment s (v n) = f.toAffineMap '' symmetricSegment 1 (v n)
    rw [symmetricSegment, symmetricSegment, image_segment]
    change segment ℝ (-(s / 2) • v n) ((s / 2) • v n) =
      segment ℝ (s • ((-(1 / 2 : ℝ)) • v n)) (s • ((1 / 2 : ℝ) • v n))
    simp only [smul_smul]
    congr 2 <;> ring

private lemma volume_add_segmentSum {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K)
    (v p q : ℕ → ℂ) {s : ℝ} (hs : 0 ≤ s) {n : ℕ}
    (hp : ∀ i < n, p i ∈ K) (hq : ∀ i < n, q i ∈ K) :
    volume.real K + s * (∑ i ∈ Finset.range n, (cross (v i) (p i) - cross (v i) (q i))) ≤
      volume.real (K + segmentSum v s n) := by
  induction n with
  | zero => simp [segmentSum]
  | succ n ih =>
    have hKn : K ⊆ K + segmentSum v s n := fun x hx =>
      ⟨x, hx, 0, (segmentSum_properties v s n).2.2, add_zero _⟩
    have hstep := volume_add_symmetricSegment (hK.add (segmentSum_properties v s n).1)
      (hc.add (segmentSum_properties v s n).2.1) (hKn (hp n (Nat.lt_succ_self _)))
      (hKn (hq n (Nat.lt_succ_self _))) (v n) hs
    have hprev := ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))
      (fun i hi => hq i (Nat.lt_succ_of_lt hi))
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    have hseg : segmentSum v s (n + 1) = segmentSum v s n + symmetricSegment s (v n) :=
      Finset.sum_range_succ _ _
    rw [hseg, ← add_assoc]
    exact (add_le_add_left hprev _).trans hstep

private lemma width_sum_le_twice_area {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K)
    (v p q : ℕ → ℂ) {n : ℕ} (hZ : segmentSum v 1 n ⊆ K)
    (hp : ∀ i < n, p i ∈ K) (hq : ∀ i < n, q i ∈ K) :
    (∑ i ∈ Finset.range n, (cross (v i) (p i) - cross (v i) (q i))) ≤
      2 * volume.real K := by
  have hscale {s : ℝ} (hs : 0 < s) : K + segmentSum v s n ⊆ (1 + s) • K := by
    rw [segmentSum_smul]
    rintro _ ⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩
    have hs' : 0 < 1 + s := by positivity
    refine ⟨(1 / (1 + s)) • x + (s / (1 + s)) • z,
      hc hx (hZ hz) (by positivity) (by positivity) ?_, ?_⟩
    · rw [← add_div, div_self hs'.ne']
    · have hmul (a : ℝ) : (1 + s) * (a / (1 + s)) = a := by field_simp
      change (1 + s) • ((1 / (1 + s)) • x + (s / (1 + s)) • z) = x + s • z
      rw [smul_add, smul_smul, smul_smul, hmul, hmul, one_smul]
  have hbound (s : ℝ) (hs : 0 < s) :
      (∑ i ∈ Finset.range n, (cross (v i) (p i) - cross (v i) (q i))) ≤
        (2 + s) * volume.real K := by
    have hI : IsCompact ((1 + s) • K) :=
      hK.image (f := fun x : ℂ => (1 + s) • x) (by fun_prop)
    have hfin : volume ((1 + s) • K) ≠ ⊤ := hI.measure_lt_top.ne
    have h := (volume_add_segmentSum hK hc v p q hs.le hp hq).trans
      (measureReal_mono (hscale hs) hfin)
    rw [measureReal_def (s := (1 + s) • K), Measure.addHaar_smul_of_nonneg volume (by positivity),
      Complex.finrank_real_complex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    rw [← measureReal_def] at h
    apply le_of_mul_le_mul_left _ hs
    linarith only [h]
  have hcont : Continuous (fun s : ℝ => (2 + s) * volume.real K) := by fun_prop
  have hlim := (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  simpa using ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun s hs => hbound s hs)

private def dot (u z : ℂ) : ℝ := u.re * z.re + u.im * z.im

private lemma dot_inner (u z : ℂ) : dot u z = inner ℝ u z := by
  simp only [dot, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma dot_sub (u z w : ℂ) : dot u (z - w) = dot u z - dot u w := by
  simp [dot_inner, inner_sub_right]

private lemma dot_neg_left (u z : ℂ) : dot (-u) z = -dot u z := by
  simp [dot_inner, inner_neg_left]

private lemma dot_neg_right (u z : ℂ) : dot u (-z) = -dot u z := by
  simp [dot_inner, inner_neg_right]

private lemma dot_segmentSum_le (v : ℕ → ℂ) (u : ℂ) {n : ℕ} {z : ℂ}
    (hz : z ∈ segmentSum v 1 n) :
    dot u z ≤ (∑ i ∈ Finset.range n, |dot u (v i)|) / 2 := by
  induction n generalizing z with
  | zero =>
    have h : z = 0 := hz
    simp [h, dot_inner]
  | succ n ih =>
    rw [segmentSum, Finset.sum_range_succ, ← segmentSum] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    have hf : dot u (x + y) = dot u x + dot u y := by simp [dot_inner, inner_add_right]
    have hy' : dot u y ≤ |dot u (v n)| / 2 := by
      let f : ℂ →ₗ[ℝ] ℝ := innerₗ ℂ u
      have hmem := mem_image_of_mem f.toAffineMap hy
      rw [symmetricSegment, image_segment] at hmem
      have h : dot u y ∈ segment ℝ (-(dot u (v n) / 2)) (dot u (v n) / 2) := by
        change inner ℝ u y ∈ segment ℝ (inner ℝ u ((-(1 / 2 : ℝ)) • v n))
          (inner ℝ u ((1 / 2 : ℝ) • v n)) at hmem
        simpa only [dot_inner, inner_smul_right, neg_mul, div_mul_eq_mul_div, one_mul]
          using hmem
      rw [segment_eq_Icc'] at h
      exact h.2.trans (max_le (by linarith [neg_le_abs (dot u (v n))])
        (by linarith [le_abs_self (dot u (v n))]))
    rw [hf, Finset.sum_range_succ]
    linarith [ih hx]

private def rationalArc (i : ℕ) : ℚ × ℚ :=
  let t : ℚ := i / 40 - 1
  (t / (1 + t ^ 2), (t ^ 2 - 1) / (2 * (1 + t ^ 2)))

private def ratComplex (z : ℚ × ℚ) : ℂ := ⟨z.1, z.2⟩

private def arc (i : ℕ) : ℂ := ratComplex (rationalArc i)

private def rationalChord (i : ℕ) : ℚ × ℚ := rationalArc (i + 1) - rationalArc i

private def chord (i : ℕ) : ℂ := ratComplex (rationalChord i)

private lemma chord_eq (i : ℕ) : chord i = arc (i + 1) - arc i := by
  apply Complex.ext <;> simp [chord, arc, rationalChord, ratComplex]

private lemma arc_norm (i : ℕ) : ‖arc i‖ = 1 / 2 := by
  suffices ‖arc i‖ ^ 2 = (1 / 2) ^ 2 by
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp this
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  let t : ℚ := i / 40 - 1
  have hd : (1 + t ^ 2 : ℚ) ≠ 0 := by positivity
  change ((t / (1 + t ^ 2) : ℚ) : ℝ) * ((t / (1 + t ^ 2) : ℚ) : ℝ) +
    (((t ^ 2 - 1) / (2 * (1 + t ^ 2)) : ℚ) : ℝ) *
      (((t ^ 2 - 1) / (2 * (1 + t ^ 2)) : ℚ) : ℝ) = (1 / 2) ^ 2
  have he : (t / (1 + t ^ 2)) * (t / (1 + t ^ 2)) +
      ((t ^ 2 - 1) / (2 * (1 + t ^ 2))) * ((t ^ 2 - 1) / (2 * (1 + t ^ 2))) =
        (1 / 2) ^ 2 := by field_simp; ring
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    using congrArg (fun x : ℚ => (x : ℝ)) he

private lemma opposite_arc : arc 80 = -arc 0 := by
  apply Complex.ext <;> norm_num [arc, ratComplex, rationalArc]

private lemma chord_re_pos {i : ℕ} (hi : i < 80) : 0 < (chord i).re := by
  have h : ∀ j : Fin 80, 0 < (rationalChord j).1 := by decide +kernel
  change (0 : ℝ) < ((rationalChord i).1 : ℝ)
  exact_mod_cast h ⟨i, hi⟩

private def chordSlope (i : ℕ) : ℝ := (chord i).im / (chord i).re

private lemma chordSlope_le {i j : ℕ} (hij : i ≤ j) (hj : j < 80) :
    chordSlope i ≤ chordSlope j := by
  have h : ∀ k : Fin 79,
      (rationalChord k).2 / (rationalChord k).1 ≤
        (rationalChord (k + 1 : ℕ)).2 / (rationalChord (k + 1 : ℕ)).1 := by decide +kernel
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans (by
      change ((rationalChord j).2 : ℝ) / ((rationalChord j).1 : ℝ) ≤
        ((rationalChord (j + 1)).2 : ℝ) / ((rationalChord (j + 1)).1 : ℝ)
      have h' := h ⟨j, by omega⟩
      exact_mod_cast h' )

private lemma abs_dot_chord_sum_le (u : ℂ) :
    (∑ i ∈ Finset.range 80, |dot u (chord i)|) ≤ ‖u‖ := by
  suffices h : ∀ w : ℂ, 0 ≤ w.im →
      (∑ i ∈ Finset.range 80, |dot w (chord i)|) ≤ ‖w‖ by
    by_cases hu : 0 ≤ u.im
    · exact h u hu
    · simpa [dot_neg_left] using h (-u) (by simpa using le_of_lt (lt_of_not_ge hu))
  intro w hw
  let f (i : ℕ) : ℝ := dot w (arc i)
  have hdiff (i : ℕ) : f (i + 1) - f i = dot w (chord i) := by
    rw [chord_eq, dot_sub]
  have hsign (i : ℕ) (hi : i < 80) :
      0 ≤ dot w (chord i) ↔ 0 ≤ w.re + w.im * chordSlope i := by
    have hf : dot w (chord i) = (chord i).re * (w.re + w.im * chordSlope i) := by
      simp only [dot, chordSlope]
      field_simp [(chord_re_pos hi).ne']
    rw [hf, mul_nonneg_iff_of_pos_left (chord_re_pos hi)]
  classical
  let P (i : ℕ) : Prop := 80 ≤ i ∨ 0 ≤ dot w (chord i)
  have hne : ∃ i, P i := ⟨80, Or.inl le_rfl⟩
  let k := Nat.find hne
  have hk : k ≤ 80 := Nat.find_min' hne (Or.inl le_rfl)
  have hs (i : ℕ) (hi : i < 80) :
      (i < k → dot w (chord i) ≤ 0) ∧ (k ≤ i → 0 ≤ dot w (chord i)) := by
    refine ⟨fun hik => ?_, fun hki => ?_⟩
    · have hlt : ¬ P i := Nat.find_min hne hik
      exact le_of_lt (lt_of_not_ge fun h => hlt (.inr h))
    · have hki' : k < 80 := hki.trans_lt hi
      have hkpos : 0 ≤ w.re + w.im * chordSlope k := (hsign k hki').mp <|
        (Nat.find_spec hne).resolve_left (by omega)
      exact (hsign i hi).mpr <| hkpos.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (chordSlope_le hki hi) hw) _)
  let g (i : ℕ) : ℝ := if i ≤ k then -f i else f i - 2 * f k
  have hsum : (∑ i ∈ Finset.range 80, |dot w (chord i)|) =
      ∑ i ∈ Finset.range 80, (g (i + 1) - g i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases hik : i < k
    · rw [abs_of_nonpos ((hs i hi').1 hik), ← hdiff]
      simp only [g, ite_eq_left (show i + 1 ≤ k by omega), ite_eq_left hik.le]
      ring
    · rw [abs_of_nonneg ((hs i hi').2 (by omega)), ← hdiff]
      by_cases h : i = k
      · subst h
        simp [g]
        ring
      · simp only [g, ite_eq_right (show ¬i + 1 ≤ k by omega), ite_eq_right (show ¬i ≤ k by omega)]
        ring
  have hg : g 80 = f 80 - 2 * f k := by
    by_cases h : 80 ≤ k
    · have he : k = 80 := by omega
      simp [g, he]
      ring
    · simp [g, h]
  have hf0 : f 80 = -f 0 := by simp [f, opposite_arc, dot_neg_right]
  have hg0 : g 0 = -f 0 := by simp [g]
  rw [hsum, Finset.sum_range_sub, hg, hg0, hf0]
  have h := abs_real_inner_le_norm w (arc k)
  rw [← dot_inner, arc_norm] at h
  linarith [(neg_le_abs (f k)).trans h]

private lemma segmentSum_chord_subset_halfDisk : segmentSum chord 1 80 ⊆ halfDisk := by
  intro z hz
  have h := (dot_segmentSum_le chord z hz).trans
    (div_le_div_of_nonneg_right (abs_dot_chord_sum_le z) (by norm_num))
  rw [dot_inner, real_inner_self_eq_norm_sq] at h
  change dist z 0 ≤ 1 / 2
  rw [dist_zero_right]
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - (1 / 2 : ℝ))]

private def triangleVertices : Fin 3 → ℚ × ℚ :=
  ![(0.57734, 0), (-0.28867, 0.5), (-0.28867, -0.5)]

private def pentagonVertices : Fin 5 → ℚ × ℚ :=
  ![(0.52572, 0), (0.16245, 0.5), (-0.42531, 0.309), (-0.42531, -0.309), (0.16245, -0.5)]

private def distSq (a b : ℚ × ℚ) : ℚ :=
  (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

private lemma sq_dist_ratComplex (a b : ℚ × ℚ) :
    dist (ratComplex a) (ratComplex b) ^ 2 = (distSq a b : ℝ) := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [ratComplex, Complex.sub_re, Complex.sub_im, distSq, pow_two]

private def testPolygon {n : ℕ} (v : Fin n → ℚ × ℚ) : Set Plane :=
  convexHull ℝ (range fun i => planeCoordinates.symm (ratComplex (v i)))

private lemma unitDiameter_testPolygon {n : ℕ} (v : Fin n → ℚ × ℚ)
    (h : ∀ i j, distSq (v i) (v j) ≤ 1) {i j : Fin n} (hij : distSq (v i) (v j) = 1) :
    IsUnitDiameterConvexSet (testPolygon v) := by
  let p (k : Fin n) := planeCoordinates.symm (ratComplex (v k))
  refine ⟨⟨p i, subset_convexHull ℝ _ (mem_range_self i)⟩, convex_convexHull _ _, ?_⟩
  rw [testPolygon, convexHull_diam]
  have hdist (k l : Fin n) : dist (p k) (p l) ^ 2 = (distSq (v k) (v l) : ℝ) := by
    simp only [p, planeCoordinates.symm.dist_map, sq_dist_ratComplex]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one ?_) ?_
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    have hkl : (distSq (v k) (v l) : ℝ) ≤ 1 := by exact_mod_cast h k l
    exact (sq_le_sq₀ dist_nonneg zero_le_one).mp (by linarith [hdist k l])
  · have hd : dist (p i) (p j) = 1 := by
      apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
      rw [hdist, hij]
      norm_num
    rw [← hd]
    exact Metric.dist_le_diam_of_mem (finite_range p).isBounded
      (mem_range_self i) (mem_range_self j)

private lemma triangle_unit : IsUnitDiameterConvexSet (testPolygon triangleVertices) :=
  unitDiameter_testPolygon triangleVertices (by decide +kernel)
    (i := 1) (j := 2) (by decide +kernel)

private lemma pentagon_unit : IsUnitDiameterConvexSet (testPolygon pentagonVertices) :=
  unitDiameter_testPolygon pentagonVertices (by decide +kernel)
    (i := 1) (j := 4) (by decide +kernel)

private lemma pentagon_conj (i : Fin 5) :
    ∃ j : Fin 5, conj (ratComplex (pentagonVertices i)) =
      ratComplex (pentagonVertices j) := by
  fin_cases i
  · exact ⟨0, by apply Complex.ext <;> norm_num [pentagonVertices, ratComplex]⟩
  · exact ⟨4, by apply Complex.ext <;> norm_num [pentagonVertices, ratComplex]⟩
  · exact ⟨3, by apply Complex.ext <;> norm_num [pentagonVertices, ratComplex]⟩
  · exact ⟨2, by apply Complex.ext <;> norm_num [pentagonVertices, ratComplex]⟩
  · exact ⟨1, by apply Complex.ext <;> norm_num [pentagonVertices, ratComplex]⟩

private lemma convexHull_closure_volume_le {S L : Set ℂ} (hL : Convex ℝ L) (hSL : S ⊆ L) :
    volume (closure (convexHull ℝ S)) ≤ volume L := by
  refine (measure_mono (closure_mono (convexHull_min hSL hL))).trans ?_
  rw [← union_sdiff_cancel interior_subset_closure]
  exact (measure_union_le _ _).trans (by
    change volume (interior L) + volume (frontier L) ≤ _
    rw [hL.addHaar_frontier volume, add_zero]
    exact measure_mono interior_subset)

private lemma isometry_measurePreserving (e : Plane ≃ᵢ ℂ) : MeasurePreserving e := by
  have he : (e : Plane → ℂ) = fun x => e.toRealLinearIsometryEquiv x + e 0 := by
    funext x
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [he]
  exact (measurePreserving_add_right volume (e 0)).comp
    e.toRealLinearIsometryEquiv.measurePreserving

private structure Placement where
  triangleOffset : ℂ
  pentagonOffset : ℂ
  pentagonRotation : ℂ

private def triangleAt (w : Placement) (i : Fin 3) : ℂ :=
  w.triangleOffset + ratComplex (triangleVertices i)

private def pentagonAt (w : Placement) (i : Fin 5) : ℂ :=
  w.pentagonOffset + w.pentagonRotation * ratComplex (pentagonVertices i)

private lemma exists_test_placement {Ω : Set Plane} (hΩ : IsUniversalConvexCover Ω) :
    ∃ (K : Set ℂ) (w : Placement), IsCompact K ∧ Convex ℝ K ∧
      halfDisk ⊆ K ∧ (∀ i, triangleAt w i ∈ K) ∧ (∀ i, pentagonAt w i ∈ K) ∧
      ‖w.pentagonRotation‖ = 1 ∧ volume K ≤ planarArea Ω := by
  have hD : IsUnitDiameterConvexSet (Metric.closedBall (0 : Plane) (1 / 2)) := by
    refine ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩, convex_closedBall 0 _, ?_⟩
    rw [Metric.diam_closedBall_eq _ (by norm_num)]
    norm_num
  obtain ⟨eD, hD⟩ := hΩ.2.2 _ hD
  obtain ⟨eT, hT⟩ := hΩ.2.2 _ triangle_unit
  obtain ⟨eP, hP⟩ := hΩ.2.2 _ pentagon_unit
  let b := planeCoordinates (eT.symm (eD 0))
  let e : Plane ≃ᵢ ℂ := (eT.symm.trans planeCoordinates.toIsometryEquiv).trans
    (IsometryEquiv.addRight (-b))
  let L := e '' Ω
  have hL : Convex ℝ L := hΩ.2.1.affine_image e.toRealAffineIsometryEquiv.toAffineMap
  have hDisk : halfDisk ⊆ L := by
    have h := image_mono (f := e) hD
    rw [IsometryEquiv.image_closedBall, IsometryEquiv.image_closedBall] at h
    have he : e (eD 0) = 0 := by simp [e, b]
    simpa only [he, halfDisk] using h
  let f : ℂ ≃ᵢ ℂ := (planeCoordinates.symm.toIsometryEquiv.trans eP).trans e
  let A := f.toRealLinearIsometryEquiv
  obtain ⟨a, ha⟩ := linear_isometry_complex A
  let w : Placement := ⟨-b, f 0, a⟩
  have hTriangle : ∀ i, triangleAt w i ∈ L := by
    intro i
    have h := hT (mem_image_of_mem eT
      (subset_convexHull ℝ _ (mem_range_self i)))
    refine ⟨_, h, ?_⟩
    simp [e, triangleAt, w, add_comm]
  have hf (i : Fin 5) : f (ratComplex (pentagonVertices i)) ∈ L :=
    mem_image_of_mem e (hP (mem_image_of_mem eP
      (subset_convexHull ℝ _ (mem_range_self i))))
  have hPentagon : ∀ i, pentagonAt w i ∈ L := by
    intro i
    have hfA (z : ℂ) : f z = f 0 + A z := by
      simp [A, IsometryEquiv.toRealLinearIsometryEquiv_apply]
    rcases ha with ha | ha
    · have h := hf i
      rw [hfA, ha, rotation_apply] at h
      exact h
    · obtain ⟨j, hj⟩ := pentagon_conj i
      have hi : conj (ratComplex (pentagonVertices j)) =
          ratComplex (pentagonVertices i) := by rw [← hj]; exact star_star _
      have h := hf j
      rw [hfA, ha, LinearIsometryEquiv.trans_apply, rotation_apply] at h
      change f 0 + (a : ℂ) * conj (ratComplex (pentagonVertices j)) ∈ L at h
      rw [hi] at h
      exact h
  let S := halfDisk ∪ range (triangleAt w) ∪ range (pentagonAt w)
  let K := closure (convexHull ℝ S)
  have hs : Bornology.IsBounded S :=
    (Metric.isBounded_closedBall.union (finite_range _).isBounded).union
      (finite_range _).isBounded
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_convexHull.mpr hs).closure
  have hSK : S ⊆ K := (subset_convexHull ℝ S).trans subset_closure
  refine ⟨K, w, hK, (convex_convexHull _ _).closure, ?_, ?_, ?_, Circle.norm_coe a, ?_⟩
  · exact fun z hz => hSK (Or.inl (Or.inl hz))
  · exact fun i => hSK (Or.inl (Or.inr (mem_range_self i)))
  · exact fun i => hSK (Or.inr (mem_range_self i))
  · refine (convexHull_closure_volume_le hL ?_).trans_eq ?_
    · exact union_subset (union_subset hDisk (range_subset_iff.mpr hTriangle))
        (range_subset_iff.mpr hPentagon)
    · exact volume_image_eq e.toHomeomorph.toMeasurableEquiv (isometry_measurePreserving e) Ω

-- Each row gives the two polygon-vertex weights in successive directions, with
-- the disk point receiving the remaining weight. Equal consecutive entries share a count.
private structure Blend where
  triangleIndex : Fin 3
  triangleUnits : ℕ
  pentagonIndex : Fin 5
  pentagonUnits : ℕ

private def blendRows : Array (List (ℕ × Blend)) := #[
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 5801, 0, 0⟩), (2, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 83⟩),
   (1, ⟨0, 0, 2, 99995⟩), (13, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 95447⟩), (5, ⟨0, 0, 0, 0⟩),
   (1, ⟨1, 1, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 40297, 0, 0⟩), (17, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 4, 650⟩), (1, ⟨0, 0, 4, 99415⟩), (15, ⟨0, 0, 4, 100000⟩),
   (1, ⟨2, 28308, 4, 71692⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 479, 0, 99521⟩),
   (6, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 11880⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 88240⟩),
   (1, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 17547, 1, 82453⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 3, 0, 0⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 18⟩),
   (1, ⟨0, 0, 2, 99991⟩), (13, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99819⟩), (4, ⟨0, 0, 0, 0⟩),
   (1, ⟨1, 24, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99994, 3, 3⟩), (19, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 4, 4⟩), (1, ⟨0, 0, 4, 64380⟩), (1, ⟨0, 0, 4, 99997⟩), (12, ⟨0, 0, 4, 100000⟩),
   (1, ⟨2, 14081, 4, 85919⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 8904, 0, 91096⟩),
   (7, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 61811⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 1, 1, 49208⟩),
   (1, ⟨0, 69127, 1, 30873⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99083, 0, 0⟩), (6, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 86116⟩),
   (13, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99112⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨1, 4245, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99926, 3, 74⟩), (1, ⟨1, 1041, 3, 97255⟩), (1, ⟨0, 0, 3, 1⟩),
   (19, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 1⟩), (1, ⟨0, 0, 4, 45985⟩), (1, ⟨0, 0, 4, 99997⟩),
   (10, ⟨0, 0, 4, 100000⟩), (1, ⟨2, 6850, 4, 93150⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 17776, 0, 82224⟩), (8, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99959⟩), (1, ⟨0, 0, 0, 2⟩),
   (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 64293, 1, 703⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 98890, 0, 0⟩), (7, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 110⟩),
   (1, ⟨0, 0, 2, 99998⟩), (12, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 93003⟩), (2, ⟨0, 0, 0, 0⟩),
   (1, ⟨1, 78896, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 40012, 3, 59988⟩),
   (1, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99812⟩), (1, ⟨0, 0, 3, 44⟩), (21, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 4, 10734⟩), (1, ⟨0, 0, 4, 99989⟩), (8, ⟨0, 0, 4, 100000⟩), (1, ⟨2, 23, 4, 99977⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 93408, 0, 6592⟩), (10, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 66984⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 2506, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 79571, 0, 0⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 73893⟩),
   (12, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 92393⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨1, 99986, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 17162, 3, 82838⟩), (3, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 51245⟩), (22, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 22738⟩), (1, ⟨0, 0, 4, 99998⟩),
   (6, ⟨0, 0, 4, 100000⟩), (1, ⟨2, 21, 4, 99979⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 99998, 0, 2⟩), (11, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99998⟩), (1, ⟨0, 0, 0, 20⟩),
   (11, ⟨0, 0, 0, 0⟩), (1, ⟨0, 99997, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 91972, 0, 0⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 4299⟩),
   (12, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99999⟩), (22, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 6942, 3, 93058⟩), (4, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99997⟩),
   (1, ⟨0, 0, 3, 13975⟩), (22, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 2458⟩), (1, ⟨0, 0, 4, 99983⟩),
   (4, ⟨0, 0, 4, 100000⟩), (1, ⟨2, 10440, 4, 89560⟩), (22, ⟨2, 100000, 0, 0⟩),
   (1, ⟨0, 0, 0, 99988⟩), (12, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 9746⟩), (10, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 87796, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99996, 0, 0⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 99559⟩),
   (11, ⟨0, 0, 2, 100000⟩), (1, ⟨1, 99997, 2, 3⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 52, 3, 99948⟩), (7, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 75739⟩), (1, ⟨0, 0, 3, 1⟩),
   (21, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 23078⟩), (1, ⟨0, 0, 4, 99999⟩), (2, ⟨0, 0, 4, 100000⟩),
   (1, ⟨2, 17156, 4, 82844⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 99991, 0, 0⟩), (1, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 0, 91021⟩), (12, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99689⟩), (9, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 79597, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 24950, 0, 0⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 20⟩),
   (1, ⟨0, 0, 2, 99996⟩), (9, ⟨0, 0, 2, 100000⟩), (1, ⟨1, 82446, 2, 17554⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 68, 3, 99932⟩), (9, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 94986⟩), (1, ⟨0, 0, 3, 21⟩), (21, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 73013⟩),
   (1, ⟨0, 0, 4, 100000⟩), (1, ⟨2, 64294, 4, 35706⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 66176, 0, 0⟩), (2, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 20476⟩), (13, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 93973⟩), (7, ⟨0, 0, 0, 0⟩), (1, ⟨0, 99857, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99999, 1, 1⟩), (1, ⟨0, 79013, 1, 20330⟩),
   (15, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 99574⟩), (7, ⟨0, 0, 2, 100000⟩), (1, ⟨1, 16741, 2, 83259⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 22222, 3, 77778⟩), (12, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 92964⟩), (1, ⟨0, 0, 3, 29⟩), (19, ⟨0, 0, 0, 0⟩), (1, ⟨2, 895, 4, 3102⟩),
   (1, ⟨2, 99987, 4, 13⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 14335, 0, 0⟩), (3, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 0, 10869⟩), (14, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 70257⟩), (5, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 99997, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 16646, 1, 83354⟩), (1, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 90201⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 8244⟩), (6, ⟨0, 0, 2, 100000⟩),
   (1, ⟨1, 432, 2, 99568⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 28686, 3, 71314⟩),
   (15, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99645⟩), (1, ⟨0, 0, 3, 1101⟩), (17, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 39389, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 1, 0, 0⟩), (5, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 0, 93014⟩), (13, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99996⟩), (1, ⟨0, 0, 0, 105⟩),
   (2, ⟨0, 0, 0, 0⟩), (1, ⟨0, 6172, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 92062, 1, 7938⟩), (4, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 15604⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 74693⟩), (4, ⟨0, 0, 2, 100000⟩),
   (1, ⟨1, 83, 2, 99917⟩), (22, ⟨1, 100000, 0, 0⟩), (18, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 99997⟩), (1, ⟨0, 0, 3, 54493⟩), (1, ⟨0, 0, 3, 1⟩), (13, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 18811, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 12, 0, 0⟩), (6, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 0, 5⟩), (1, ⟨0, 0, 0, 99998⟩), (13, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99988⟩),
   (1, ⟨0, 0, 0, 64⟩), (1, ⟨0, 81443, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 81335, 1, 18665⟩), (6, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 8377⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 99604⟩), (2, ⟨0, 0, 2, 100000⟩),
   (1, ⟨1, 850, 2, 99150⟩), (22, ⟨1, 100000, 0, 0⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 95678⟩),
   (19, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99999⟩), (1, ⟨0, 0, 3, 68335⟩), (1, ⟨0, 0, 3, 1⟩),
   (10, ⟨0, 0, 0, 0⟩), (1, ⟨2, 183, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 7341, 0, 0⟩),
   (8, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 5542⟩), (14, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 73834, 0, 26166⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 6, 1, 99994⟩), (7, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 41416⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 67363⟩), (1, ⟨0, 0, 2, 100000⟩),
   (1, ⟨1, 48766, 2, 51234⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 48361, 0, 0⟩), (2, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 3, 36⟩), (1, ⟨0, 0, 3, 99930⟩), (21, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 98981⟩),
   (1, ⟨0, 0, 3, 11⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨2, 99976, 0, 0⟩), (20, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 65172, 0, 0⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 2⟩), (1, ⟨0, 0, 0, 99962⟩),
   (11, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 7447, 0, 92553⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (10, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 95790⟩), (12, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 2, 3⟩), (1, ⟨1, 99922, 2, 78⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 18790, 0, 0⟩),
   (5, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 84762⟩), (22, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 83206⟩),
   (5, ⟨0, 0, 0, 0⟩), (1, ⟨2, 18787, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 99923, 4, 77⟩),
   (1, ⟨0, 0, 4, 3⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 96264⟩), (10, ⟨0, 0, 0, 100000⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 3945, 1, 96055⟩), (11, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 99996⟩), (1, ⟨0, 0, 1, 22⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨1, 65265, 0, 0⟩),
   (20, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99973, 0, 0⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 1⟩),
   (1, ⟨0, 0, 3, 92232⟩), (21, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99883⟩), (1, ⟨0, 0, 3, 24⟩),
   (2, ⟨0, 0, 0, 0⟩), (1, ⟨2, 44847, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 48977, 4, 51023⟩),
   (1, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 75655⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 29433⟩),
   (7, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 3, 0, 99997⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 86388, 1, 13272⟩), (14, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 12444⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨1, 84, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 3186, 0, 0⟩), (11, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 51453⟩), (1, ⟨0, 0, 3, 99999⟩),
   (19, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99999⟩), (1, ⟨2, 425, 3, 3217⟩),
   (22, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 2272, 4, 97728⟩), (2, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 99998⟩), (1, ⟨0, 0, 4, 60⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 41⟩),
   (1, ⟨0, 0, 0, 99951⟩), (5, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 71960, 0, 28040⟩),
   (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 80718, 0, 0⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 29276⟩),
   (14, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 50305⟩), (6, ⟨0, 0, 0, 0⟩), (1, ⟨1, 17, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 25588, 0, 0⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 6⟩),
   (1, ⟨0, 0, 3, 78762⟩), (1, ⟨0, 0, 3, 99999⟩), (17, ⟨0, 0, 3, 100000⟩), (1, ⟨2, 99998, 3, 2⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 17, 4, 99983⟩), (4, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 99994⟩), (1, ⟨0, 0, 4, 28⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 2⟩),
   (1, ⟨0, 0, 0, 99324⟩), (2, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 1, 0, 99999⟩),
   (1, ⟨0, 99575, 0, 425⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 177, 0, 0⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 15073⟩),
   (14, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 64125⟩), (4, ⟨0, 0, 0, 0⟩), (1, ⟨1, 2, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 98099, 2, 1⟩), (19, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 72⟩),
   (1, ⟨0, 0, 3, 95490⟩), (13, ⟨0, 0, 3, 100000⟩), (1, ⟨2, 15240, 3, 84760⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 8080, 4, 91920⟩), (7, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 7223⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 15⟩), (1, ⟨0, 1, 0, 99935⟩),
   (1, ⟨0, 68184, 0, 31816⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99865, 0, 0⟩), (6, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 3⟩),
   (1, ⟨0, 0, 1, 99971⟩), (13, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 7316⟩), (2, ⟨0, 0, 0, 0⟩),
   (1, ⟨1, 72529, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 59811, 2, 40189⟩),
   (1, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 57228⟩), (21, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 4519⟩),
   (1, ⟨0, 0, 3, 99962⟩), (9, ⟨0, 0, 3, 100000⟩), (1, ⟨2, 165, 3, 99835⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 88413, 4, 11587⟩), (9, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 90680⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 21032, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 82372, 0, 0⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 52151⟩),
   (12, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 99990⟩), (1, ⟨0, 0, 1, 1⟩), (1, ⟨1, 99981, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 17396, 2, 82604⟩), (3, ⟨0, 0, 2, 100000⟩),
   (1, ⟨0, 0, 2, 78316⟩), (1, ⟨0, 0, 2, 1⟩), (21, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 3⟩),
   (1, ⟨0, 0, 3, 86672⟩), (6, ⟨0, 0, 3, 100000⟩), (1, ⟨2, 2583, 3, 97417⟩),
   (22, ⟨2, 100000, 0, 0⟩), (12, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 9935⟩), (11, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 99998, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99998, 0, 0⟩), (11, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 9935⟩),
   (12, ⟨0, 0, 1, 100000⟩), (22, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 2583, 2, 97417⟩),
   (6, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 86672⟩), (1, ⟨0, 0, 2, 3⟩), (21, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 3, 1⟩), (1, ⟨0, 0, 3, 78316⟩), (3, ⟨0, 0, 3, 100000⟩), (1, ⟨2, 17396, 3, 82604⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 99981, 0, 0⟩), (1, ⟨0, 0, 4, 1⟩), (1, ⟨0, 0, 4, 99990⟩),
   (12, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 52151⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨0, 82372, 0, 0⟩),
   (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 21032, 0, 0⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 90680⟩),
   (9, ⟨0, 0, 1, 100000⟩), (1, ⟨1, 88413, 1, 11587⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 165, 2, 99835⟩), (9, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99962⟩), (1, ⟨0, 0, 2, 4519⟩),
   (21, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 57228⟩), (1, ⟨0, 0, 3, 100000⟩), (1, ⟨2, 59811, 3, 40189⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 72529, 0, 0⟩), (2, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 7316⟩),
   (13, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 99971⟩), (1, ⟨0, 0, 4, 3⟩), (6, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 99865, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 68184, 0, 31816⟩), (1, ⟨0, 1, 0, 99935⟩),
   (1, ⟨0, 0, 0, 15⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 7223⟩), (7, ⟨0, 0, 1, 100000⟩),
   (1, ⟨1, 8080, 1, 91920⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 15240, 2, 84760⟩),
   (13, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 95491⟩), (1, ⟨0, 0, 2, 72⟩), (19, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 98099, 3, 1⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 2, 0, 0⟩), (4, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 4, 64125⟩), (14, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 15073⟩), (3, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 177, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99575, 0, 425⟩), (1, ⟨0, 1, 0, 99999⟩),
   (2, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99324⟩), (1, ⟨0, 0, 0, 2⟩), (13, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 1, 28⟩), (1, ⟨0, 0, 1, 99994⟩), (4, ⟨0, 0, 1, 100000⟩), (1, ⟨1, 17, 1, 99983⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99998, 2, 2⟩), (17, ⟨0, 0, 2, 100000⟩),
   (1, ⟨0, 0, 2, 99999⟩), (1, ⟨0, 0, 2, 78762⟩), (1, ⟨0, 0, 2, 6⟩), (14, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 25588, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 17, 0, 0⟩), (6, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 4, 50305⟩), (14, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 29276⟩), (1, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 80718, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 71960, 0, 28040⟩), (5, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 99951⟩), (1, ⟨0, 0, 0, 41⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 60⟩),
   (1, ⟨0, 0, 1, 99998⟩), (2, ⟨0, 0, 1, 100000⟩), (1, ⟨1, 2272, 1, 97728⟩),
   (22, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 425, 2, 3217⟩), (1, ⟨0, 0, 2, 99999⟩),
   (19, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99999⟩), (1, ⟨0, 0, 2, 51453⟩), (11, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 3186, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 84, 0, 0⟩), (8, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 4, 12444⟩), (14, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 86388, 4, 13272⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 3, 0, 99997⟩), (7, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 29433⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 75655⟩), (1, ⟨0, 0, 1, 100000⟩),
   (1, ⟨1, 48977, 1, 51023⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 44847, 0, 0⟩), (2, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 2, 24⟩), (1, ⟨0, 0, 2, 99883⟩), (21, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 92232⟩),
   (1, ⟨0, 0, 2, 1⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨2, 99973, 0, 0⟩), (20, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 65265, 0, 0⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 22⟩), (1, ⟨0, 0, 4, 99996⟩),
   (11, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 3945, 4, 96055⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (10, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 96264⟩), (12, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 1, 3⟩), (1, ⟨1, 99923, 1, 77⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 18787, 0, 0⟩),
   (5, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 83206⟩), (22, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 84762⟩),
   (5, ⟨0, 0, 0, 0⟩), (1, ⟨2, 18790, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 99922, 3, 78⟩),
   (1, ⟨0, 0, 3, 3⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 95790⟩), (10, ⟨0, 0, 4, 100000⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 7447, 0, 92553⟩), (11, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 99962⟩), (1, ⟨0, 0, 0, 2⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨1, 65172, 0, 0⟩),
   (20, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99976, 0, 0⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 11⟩),
   (1, ⟨0, 0, 2, 98981⟩), (21, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99930⟩), (1, ⟨0, 0, 2, 36⟩),
   (2, ⟨0, 0, 0, 0⟩), (1, ⟨2, 48361, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 48766, 3, 51234⟩),
   (1, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 67363⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 41416⟩),
   (7, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 6, 4, 99994⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 73834, 0, 26166⟩), (14, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 5542⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨1, 7341, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 183, 0, 0⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 1⟩), (1, ⟨0, 0, 2, 68335⟩),
   (1, ⟨0, 0, 2, 99999⟩), (19, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 95678⟩), (1, ⟨0, 0, 0, 0⟩),
   (22, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 850, 3, 99150⟩), (2, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 99604⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 8377⟩), (6, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 81335, 4, 18665⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 81443, 0, 0⟩), (1, ⟨0, 0, 0, 64⟩), (1, ⟨0, 0, 0, 99988⟩),
   (13, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99998⟩), (1, ⟨0, 0, 0, 5⟩), (6, ⟨0, 0, 0, 0⟩),
   (1, ⟨1, 12, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 18811, 0, 0⟩), (13, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 2, 1⟩), (1, ⟨0, 0, 2, 54493⟩), (1, ⟨0, 0, 2, 99997⟩), (18, ⟨0, 0, 2, 100000⟩),
   (22, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 83, 3, 99917⟩), (4, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 74693⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 15604⟩), (4, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 92062, 4, 7938⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 6172, 0, 0⟩), (2, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 105⟩),
   (1, ⟨0, 0, 0, 99996⟩), (13, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 93014⟩), (5, ⟨0, 0, 0, 0⟩),
   (1, ⟨1, 1, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 39389, 0, 0⟩), (17, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 2, 1101⟩), (1, ⟨0, 0, 2, 99645⟩), (15, ⟨0, 0, 2, 100000⟩),
   (1, ⟨2, 28687, 2, 71313⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 432, 3, 99568⟩),
   (6, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 8244⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 90202⟩),
   (1, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 16646, 4, 83354⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99997, 0, 0⟩), (5, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 70257⟩),
   (14, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 10869⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨1, 14335, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99987, 1, 13⟩), (1, ⟨1, 895, 1, 3102⟩), (19, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 2, 29⟩), (1, ⟨0, 0, 2, 92964⟩), (12, ⟨0, 0, 2, 100000⟩),
   (1, ⟨2, 22222, 2, 77778⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 16741, 3, 83259⟩),
   (7, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99574⟩), (15, ⟨0, 0, 0, 0⟩), (1, ⟨0, 79013, 4, 20330⟩),
   (1, ⟨0, 99999, 4, 1⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99857, 0, 0⟩), (7, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 93973⟩),
   (13, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 20476⟩), (2, ⟨0, 0, 0, 0⟩), (1, ⟨1, 66176, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 64294, 1, 35706⟩), (1, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 73013⟩), (21, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 21⟩), (1, ⟨0, 0, 2, 94986⟩),
   (9, ⟨0, 0, 2, 100000⟩), (1, ⟨2, 68, 2, 99932⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 82446, 3, 17554⟩), (9, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99996⟩), (1, ⟨0, 0, 3, 20⟩),
   (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 24950, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 79597, 0, 0⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 99689⟩),
   (12, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 91021⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨1, 99991, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 17156, 1, 82844⟩), (2, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 99999⟩), (1, ⟨0, 0, 1, 23078⟩), (21, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 1⟩),
   (1, ⟨0, 0, 2, 75739⟩), (7, ⟨0, 0, 2, 100000⟩), (1, ⟨2, 52, 2, 99948⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 99997, 3, 3⟩), (11, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 99559⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 99996, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 87796, 0, 0⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 9746⟩),
   (12, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99988⟩), (22, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 10440, 1, 89560⟩), (4, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 99983⟩),
   (1, ⟨0, 0, 1, 2458⟩), (22, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 13975⟩), (1, ⟨0, 0, 2, 99997⟩),
   (4, ⟨0, 0, 2, 100000⟩), (1, ⟨2, 6942, 2, 93058⟩), (22, ⟨2, 100000, 0, 0⟩),
   (1, ⟨0, 0, 3, 99999⟩), (12, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 4299⟩), (10, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 91972, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99997, 0, 0⟩), (11, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 20⟩),
   (1, ⟨0, 0, 0, 99998⟩), (11, ⟨0, 0, 0, 100000⟩), (1, ⟨1, 99998, 0, 2⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 21, 1, 99979⟩), (6, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 99998⟩), (1, ⟨0, 0, 1, 22738⟩), (22, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 51245⟩),
   (3, ⟨0, 0, 2, 100000⟩), (1, ⟨2, 17162, 2, 82838⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 99986, 0, 0⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 92393⟩), (12, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 73893⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨0, 79571, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 2506, 0, 0⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 66984⟩),
   (10, ⟨0, 0, 0, 100000⟩), (1, ⟨1, 93408, 0, 6592⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 23, 1, 99977⟩), (8, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 99989⟩), (1, ⟨0, 0, 1, 10734⟩),
   (21, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 44⟩), (1, ⟨0, 0, 2, 99812⟩), (1, ⟨0, 0, 2, 100000⟩),
   (1, ⟨2, 40012, 2, 59988⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 78896, 0, 0⟩), (2, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 3, 93003⟩), (12, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99998⟩), (1, ⟨0, 0, 3, 110⟩),
   (7, ⟨0, 0, 0, 0⟩), (1, ⟨0, 98890, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 64293, 4, 703⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 2⟩),
   (1, ⟨0, 0, 0, 99959⟩), (8, ⟨0, 0, 0, 100000⟩), (1, ⟨1, 17776, 0, 82224⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 6850, 1, 93150⟩), (10, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 99997⟩), (1, ⟨0, 0, 1, 45985⟩), (1, ⟨0, 0, 1, 1⟩), (19, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 2, 1⟩), (1, ⟨2, 1041, 2, 97255⟩), (1, ⟨2, 99926, 2, 74⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 4245, 0, 0⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 99112⟩), (13, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 86116⟩), (6, ⟨0, 0, 0, 0⟩), (1, ⟨0, 99083, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 69127, 4, 30873⟩), (1, ⟨0, 1, 4, 49208⟩),
   (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 61811⟩), (7, ⟨0, 0, 0, 100000⟩), (1, ⟨1, 8904, 0, 91096⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 14081, 1, 85919⟩), (12, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 99997⟩), (1, ⟨0, 0, 1, 64380⟩), (1, ⟨0, 0, 1, 4⟩), (19, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 99994, 2, 3⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 24, 0, 0⟩), (4, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 3, 99819⟩), (13, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99991⟩), (1, ⟨0, 0, 3, 18⟩),
   (3, ⟨0, 0, 0, 0⟩), (1, ⟨0, 3, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 17547, 4, 82453⟩), (1, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 88240⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 11880⟩), (6, ⟨0, 0, 0, 100000⟩),
   (1, ⟨1, 479, 0, 99521⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 28308, 1, 71692⟩),
   (15, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 99415⟩), (1, ⟨0, 0, 1, 650⟩), (17, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 40297, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 1, 0, 0⟩), (5, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 3, 95447⟩), (13, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99995⟩), (1, ⟨0, 0, 3, 83⟩),
   (2, ⟨0, 0, 0, 0⟩), (1, ⟨0, 5801, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99896, 4, 104⟩), (1, ⟨0, 5, 4, 99995⟩),
   (2, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 92901⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 2229⟩),
   (5, ⟨0, 0, 0, 100000⟩), (1, ⟨1, 2, 0, 99998⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 99806, 1, 194⟩), (17, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 99995⟩),
   (1, ⟨0, 0, 1, 42902⟩), (1, ⟨0, 0, 1, 1⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨2, 25857, 0, 0⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 17, 0, 0⟩), (6, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 63571⟩),
   (13, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99996⟩), (1, ⟨0, 0, 3, 200⟩), (1, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 80470, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 82387, 4, 17613⟩), (4, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 99702⟩), (1, ⟨0, 0, 4, 5⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 151⟩),
   (1, ⟨0, 0, 0, 99999⟩), (3, ⟨0, 0, 0, 100000⟩), (1, ⟨1, 149, 0, 99851⟩),
   (22, ⟨1, 100000, 0, 0⟩), (19, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 99998⟩),
   (1, ⟨0, 0, 1, 57218⟩), (1, ⟨0, 0, 1, 1⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨2, 10059, 0, 0⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 6, 0, 0⟩), (7, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 44207⟩),
   (14, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 48331⟩), (1, ⟨0, 82348, 0, 0⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 72622, 4, 27378⟩), (5, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 99995⟩), (1, ⟨0, 0, 4, 494⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 4⟩),
   (1, ⟨0, 0, 0, 99974⟩), (2, ⟨0, 0, 0, 100000⟩), (1, ⟨1, 1088, 0, 98912⟩),
   (22, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 10, 1, 48⟩), (1, ⟨0, 0, 1, 99947⟩), (19, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 99999⟩), (1, ⟨0, 0, 1, 57550⟩), (1, ⟨0, 0, 1, 1⟩), (10, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 1002, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 1015, 0, 0⟩), (8, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 3, 10368⟩), (14, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 83119, 3, 16874⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 1, 4, 99999⟩), (6, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 78818⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 2⟩), (1, ⟨0, 0, 0, 99972⟩),
   (1, ⟨0, 0, 0, 100000⟩), (1, ⟨1, 17188, 0, 82812⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 91830, 0, 0⟩), (2, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 84472⟩), (21, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 81012⟩), (1, ⟨0, 0, 1, 1⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨2, 99992, 0, 0⟩),
   (20, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 35848, 0, 0⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 3⟩),
   (1, ⟨0, 0, 3, 99991⟩), (12, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 48580, 3, 51420⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 1, 4, 99999⟩), (8, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 11645⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 1220⟩), (1, ⟨0, 0, 0, 100000⟩),
   (1, ⟨1, 66882, 0, 33118⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 39698, 0, 0⟩), (3, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 1, 11941⟩), (22, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 78487⟩), (8, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 99987, 0, 0⟩), (20, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 82499, 0, 0⟩), (11, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 3, 38⟩), (1, ⟨0, 0, 3, 99993⟩), (10, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 166, 3, 99834⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (10, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 97946⟩), (12, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 0, 1⟩), (1, ⟨1, 99963, 0, 37⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 18630, 0, 0⟩),
   (5, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 71713⟩), (22, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 93650⟩),
   (5, ⟨0, 0, 0, 0⟩), (1, ⟨2, 18948, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 99838, 2, 162⟩),
   (1, ⟨0, 0, 2, 7⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 91107⟩), (10, ⟨0, 0, 3, 100000⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 256, 4, 99744⟩), (11, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 7087⟩), (11, ⟨0, 0, 0, 0⟩), (1, ⟨1, 88667, 0, 0⟩), (20, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 99992, 0, 0⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 29520⟩), (1, ⟨0, 0, 1, 99999⟩),
   (21, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 53930⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨2, 39302, 0, 0⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 73241, 2, 26759⟩), (1, ⟨0, 0, 2, 100000⟩),
   (1, ⟨0, 0, 2, 1345⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 70⟩), (1, ⟨0, 0, 3, 99990⟩),
   (7, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 1, 3, 99999⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 55172, 4, 44828⟩), (13, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 4864⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨1, 19742, 0, 0⟩), (20, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 99999, 0, 0⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 12⟩), (1, ⟨0, 0, 1, 96951⟩),
   (20, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 99785⟩), (1, ⟨0, 0, 1, 16⟩), (1, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 99626, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 413, 2, 99587⟩),
   (2, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 8443⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 15573⟩),
   (7, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 99945, 3, 55⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 92630, 4, 54⟩), (1, ⟨0, 0, 4, 99998⟩),
   (13, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 99999⟩), (1, ⟨0, 0, 4, 24⟩), (7, ⟨0, 0, 0, 0⟩),
   (1, ⟨1, 8, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 5587, 0, 0⟩), (12, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 1, 17831⟩), (1, ⟨0, 0, 1, 99992⟩), (19, ⟨0, 0, 1, 100000⟩),
   (1, ⟨2, 65, 1, 99203⟩), (22, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 6870, 2, 93130⟩),
   (3, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 78411⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 13613⟩),
   (5, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 67923, 3, 32077⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 80260, 0, 0⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 95⟩),
   (1, ⟨0, 0, 4, 99991⟩), (13, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 63901⟩), (6, ⟨0, 0, 0, 0⟩),
   (1, ⟨1, 17, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 25874, 0, 0⟩), (14, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 1, 1⟩), (1, ⟨0, 0, 1, 39676⟩), (1, ⟨0, 0, 1, 99994⟩), (17, ⟨0, 0, 1, 100000⟩),
   (1, ⟨2, 99607, 1, 393⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 1, 2, 99999⟩),
   (5, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 3880⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 89798⟩),
   (2, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 7, 3, 99993⟩), (1, ⟨0, 99922, 3, 78⟩),
   (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 344, 0, 0⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 85874⟩),
   (14, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 22122⟩), (4, ⟨0, 0, 0, 0⟩), (1, ⟨1, 16, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99638, 0, 0⟩), (18, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 4⟩),
   (1, ⟨0, 0, 1, 56245⟩), (1, ⟨0, 0, 1, 99996⟩), (13, ⟨0, 0, 1, 100000⟩),
   (1, ⟨2, 15584, 1, 84416⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 8007, 2, 91993⟩),
   (6, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99892⟩), (1, ⟨0, 0, 2, 1⟩), (13, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 3, 7⟩), (1, ⟨0, 1, 3, 99772⟩), (1, ⟨0, 69897, 3, 30103⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99658, 0, 0⟩), (6, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 56603⟩),
   (13, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 99964⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨1, 13942, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99552, 0, 448⟩), (1, ⟨1, 133, 0, 99697⟩),
   (1, ⟨0, 0, 0, 14⟩), (20, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 5786⟩), (1, ⟨0, 0, 1, 99966⟩),
   (10, ⟨0, 0, 1, 100000⟩), (1, ⟨2, 2432, 1, 97568⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 30884, 2, 69116⟩), (8, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99990⟩), (1, ⟨0, 0, 2, 11⟩),
   (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 58899, 3, 64⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 88696, 0, 0⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 54413⟩),
   (13, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 1893⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨1, 95701, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 23454, 0, 76546⟩), (2, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 81756⟩), (22, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 50⟩), (1, ⟨0, 0, 1, 98364⟩),
   (7, ⟨0, 0, 1, 100000⟩), (1, ⟨2, 3052, 1, 96948⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 99999, 2, 1⟩), (11, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 9600⟩), (11, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 49, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 89093, 0, 0⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 6405⟩),
   (12, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 99997⟩), (22, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 8319, 0, 91681⟩), (4, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99993⟩),
   (1, ⟨0, 0, 0, 6361⟩), (22, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 7376⟩), (1, ⟨0, 0, 1, 99994⟩),
   (4, ⟨0, 0, 1, 100000⟩), (1, ⟨2, 7938, 1, 92062⟩), (22, ⟨2, 100000, 0, 0⟩),
   (1, ⟨0, 0, 2, 99997⟩), (12, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 5886⟩), (10, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 89547, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 53, 0, 0⟩), (11, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 4061⟩),
   (11, ⟨0, 0, 4, 100000⟩), (1, ⟨1, 99997, 4, 3⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 1352, 0, 98648⟩), (7, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99705⟩), (1, ⟨0, 0, 0, 305⟩),
   (22, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 75533⟩), (2, ⟨0, 0, 1, 100000⟩), (1, ⟨2, 24347, 1, 75653⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 94954, 0, 0⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 363⟩),
   (13, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 54948⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨0, 87856, 0, 0⟩),
   (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 71733, 3, 2658⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 99476⟩),
   (8, ⟨0, 0, 4, 100000⟩), (1, ⟨1, 14725, 4, 85275⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 12952, 0, 87048⟩), (10, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99999⟩),
   (1, ⟨0, 0, 0, 76844⟩), (1, ⟨0, 0, 0, 5⟩), (20, ⟨0, 0, 0, 0⟩), (1, ⟨2, 2866, 1, 89976⟩),
   (1, ⟨2, 99968, 1, 32⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 5467, 0, 0⟩), (3, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 2, 97866⟩), (13, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99098⟩), (6, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 99542, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 30128, 3, 69872⟩), (1, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 48495⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 42907⟩), (6, ⟨0, 0, 4, 100000⟩),
   (1, ⟨1, 1495, 4, 98505⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 30888, 0, 69112⟩),
   (14, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99996⟩), (1, ⟨0, 0, 0, 58713⟩), (1, ⟨0, 0, 0, 5⟩),
   (17, ⟨0, 0, 0, 0⟩), (1, ⟨2, 53770, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 2, 0, 0⟩),
   (5, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 99970⟩), (13, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99994⟩),
   (1, ⟨0, 0, 2, 46⟩), (2, ⟨0, 0, 0, 0⟩), (1, ⟨0, 9309, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 94729, 3, 5271⟩), (4, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 73528⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 41606⟩), (4, ⟨0, 0, 4, 100000⟩),
   (1, ⟨1, 5, 4, 99995⟩), (22, ⟨1, 100000, 0, 0⟩), (19, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 99951⟩), (1, ⟨0, 0, 0, 2885⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨2, 21145, 0, 0⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 14, 0, 0⟩), (7, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 93876⟩),
   (13, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 99973⟩), (1, ⟨0, 0, 2, 45⟩), (1, ⟨0, 81113, 0, 0⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99234, 3, 766⟩), (6, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 99836⟩), (1, ⟨0, 0, 3, 8⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 52602⟩),
   (2, ⟨0, 0, 4, 100000⟩), (1, ⟨1, 200, 4, 99800⟩), (22, ⟨1, 100000, 0, 0⟩), (1, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 0, 26848⟩), (21, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 97444⟩), (1, ⟨0, 0, 0, 10⟩),
   (9, ⟨0, 0, 0, 0⟩), (1, ⟨2, 55, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 19020, 0, 0⟩),
   (9, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 56718⟩), (13, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 56275, 2, 43725⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 10, 3, 99990⟩), (8, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 38646⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 5⟩), (1, ⟨0, 0, 4, 99998⟩),
   (1, ⟨1, 83502, 4, 16498⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 38859, 0, 0⟩), (3, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 0, 4798⟩), (1, ⟨0, 0, 0, 99999⟩), (21, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99998⟩),
   (1, ⟨0, 0, 0, 4532⟩), (7, ⟨0, 0, 0, 0⟩), (1, ⟨2, 99999, 0, 0⟩), (20, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 98633, 0, 0⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 92347⟩), (10, ⟨0, 0, 2, 100000⟩),
   (1, ⟨0, 590, 2, 99410⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 590, 3, 99410⟩), (10, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 92347⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨1, 98633, 0, 0⟩), (20, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 99999, 0, 0⟩), (7, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 4532⟩), (1, ⟨0, 0, 0, 99998⟩),
   (21, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99999⟩), (1, ⟨0, 0, 0, 4798⟩), (3, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 38859, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 83502, 1, 16498⟩),
   (1, ⟨0, 0, 1, 99998⟩), (1, ⟨0, 0, 1, 5⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 38646⟩),
   (8, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 10, 2, 99990⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 56275, 3, 43725⟩), (13, ⟨0, 0, 3, 100000⟩),
   (1, ⟨0, 0, 3, 56718⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨1, 19020, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 55, 0, 0⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 10⟩), (1, ⟨0, 0, 0, 97444⟩),
   (21, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 26848⟩), (1, ⟨0, 0, 0, 0⟩), (22, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 200, 1, 99800⟩), (2, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 52602⟩), (13, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 2, 8⟩), (1, ⟨0, 0, 2, 99836⟩), (6, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 99234, 2, 766⟩),
   (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 81113, 0, 0⟩), (1, ⟨0, 0, 3, 45⟩), (1, ⟨0, 0, 3, 99973⟩),
   (13, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 93876⟩), (7, ⟨0, 0, 0, 0⟩), (1, ⟨1, 14, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 21145, 0, 0⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 2885⟩),
   (1, ⟨0, 0, 0, 99951⟩), (19, ⟨0, 0, 0, 100000⟩), (22, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 5, 1, 99995⟩), (4, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 41606⟩), (14, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 2, 73528⟩), (4, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 94729, 2, 5271⟩),
   (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 9309, 0, 0⟩), (2, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 46⟩),
   (1, ⟨0, 0, 3, 99994⟩), (13, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99970⟩), (5, ⟨0, 0, 0, 0⟩),
   (1, ⟨1, 2, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 53770, 0, 0⟩), (17, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 0, 5⟩), (1, ⟨0, 0, 0, 58713⟩), (1, ⟨0, 0, 0, 99996⟩), (14, ⟨0, 0, 0, 100000⟩),
   (1, ⟨2, 30888, 0, 69112⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 1495, 1, 98505⟩),
   (6, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 42907⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 48495⟩),
   (1, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 30128, 2, 69872⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99542, 0, 0⟩), (6, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 99098⟩),
   (13, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 97866⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨1, 5467, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99968, 4, 32⟩), (1, ⟨1, 2866, 4, 89976⟩),
   (20, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 5⟩), (1, ⟨0, 0, 0, 76844⟩), (1, ⟨0, 0, 0, 99999⟩),
   (10, ⟨0, 0, 0, 100000⟩), (1, ⟨2, 12952, 0, 87048⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 14725, 1, 85275⟩), (8, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 99476⟩), (14, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 71733, 2, 2658⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 87856, 0, 0⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 54948⟩),
   (13, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 363⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨1, 94954, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 24347, 4, 75653⟩), (2, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 75533⟩), (22, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 305⟩), (1, ⟨0, 0, 0, 99705⟩),
   (7, ⟨0, 0, 0, 100000⟩), (1, ⟨2, 1352, 0, 98648⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 99997, 1, 3⟩), (11, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 4061⟩), (11, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 53, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 89547, 0, 0⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 5886⟩),
   (12, ⟨0, 0, 3, 100000⟩), (1, ⟨0, 0, 3, 99997⟩), (22, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 7938, 4, 92062⟩), (4, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 99994⟩),
   (1, ⟨0, 0, 4, 7376⟩), (22, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 6361⟩), (1, ⟨0, 0, 0, 99993⟩),
   (4, ⟨0, 0, 0, 100000⟩), (1, ⟨2, 8319, 0, 91681⟩), (22, ⟨2, 100000, 0, 0⟩),
   (1, ⟨0, 0, 1, 99997⟩), (12, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 6405⟩), (10, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 89093, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 49, 0, 0⟩), (11, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 9600⟩),
   (11, ⟨0, 0, 3, 100000⟩), (1, ⟨1, 99999, 3, 1⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 3052, 4, 96948⟩), (7, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 98364⟩), (1, ⟨0, 0, 4, 50⟩),
   (22, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 81756⟩), (2, ⟨0, 0, 0, 100000⟩), (1, ⟨2, 23454, 0, 76546⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 95701, 0, 0⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 1893⟩),
   (13, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 54413⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨0, 88696, 0, 0⟩),
   (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 58899, 2, 64⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 11⟩),
   (1, ⟨0, 0, 3, 99990⟩), (8, ⟨0, 0, 3, 100000⟩), (1, ⟨1, 30884, 3, 69116⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 2432, 4, 97568⟩), (10, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 99966⟩), (1, ⟨0, 0, 4, 5786⟩), (20, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 0, 14⟩),
   (1, ⟨2, 133, 0, 99697⟩), (1, ⟨2, 99552, 0, 448⟩), (21, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 13942, 0, 0⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 99964⟩), (13, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 0, 1, 56603⟩), (6, ⟨0, 0, 0, 0⟩), (1, ⟨0, 99658, 0, 0⟩), (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 69897, 2, 30103⟩), (1, ⟨0, 1, 2, 99772⟩), (1, ⟨0, 0, 2, 7⟩),
   (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 1⟩), (1, ⟨0, 0, 3, 99892⟩), (6, ⟨0, 0, 3, 100000⟩),
   (1, ⟨1, 8007, 3, 91993⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 15584, 4, 84416⟩),
   (13, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 99996⟩), (1, ⟨0, 0, 4, 56245⟩), (1, ⟨0, 0, 4, 4⟩),
   (18, ⟨0, 0, 0, 0⟩), (1, ⟨2, 99638, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 16, 0, 0⟩),
   (4, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 22122⟩), (14, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 85874⟩),
   (3, ⟨0, 0, 0, 0⟩), (1, ⟨0, 344, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99922, 2, 78⟩), (1, ⟨0, 7, 2, 99993⟩),
   (2, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 89798⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 3880⟩),
   (5, ⟨0, 0, 3, 100000⟩), (1, ⟨1, 1, 3, 99999⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 99607, 4, 393⟩), (17, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 99994⟩),
   (1, ⟨0, 0, 4, 39676⟩), (1, ⟨0, 0, 4, 1⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨2, 25874, 0, 0⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 17, 0, 0⟩), (6, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 63901⟩),
   (13, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 99991⟩), (1, ⟨0, 0, 1, 95⟩), (1, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 80260, 0, 0⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 67923, 2, 32077⟩), (5, ⟨0, 0, 2, 100000⟩),
   (1, ⟨0, 0, 2, 13613⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 78411⟩), (3, ⟨0, 0, 3, 100000⟩),
   (1, ⟨1, 6870, 3, 93130⟩), (22, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 65, 4, 99203⟩),
   (19, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 99992⟩), (1, ⟨0, 0, 4, 17831⟩), (12, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 5587, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 8, 0, 0⟩), (7, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 1, 24⟩), (1, ⟨0, 0, 1, 99999⟩), (13, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 0, 1, 99998⟩),
   (1, ⟨0, 92630, 1, 54⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(15, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 99945, 2, 55⟩), (7, ⟨0, 0, 2, 100000⟩),
   (1, ⟨0, 0, 2, 15573⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 8443⟩), (2, ⟨0, 0, 3, 100000⟩),
   (1, ⟨1, 413, 3, 99587⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99626, 0, 0⟩), (1, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 4, 16⟩), (1, ⟨0, 0, 4, 99785⟩), (20, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 96951⟩),
   (1, ⟨0, 0, 4, 12⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨2, 99999, 0, 0⟩), (20, ⟨2, 100000, 0, 0⟩),
   (1, ⟨2, 19742, 0, 0⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 4864⟩), (13, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 55172, 1, 44828⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 1, 2, 99999⟩), (7, ⟨0, 0, 2, 100000⟩),
   (1, ⟨0, 0, 2, 99990⟩), (1, ⟨0, 0, 2, 70⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 3, 1345⟩),
   (1, ⟨0, 0, 3, 100000⟩), (1, ⟨1, 73241, 3, 26759⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 39302, 0, 0⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 53930⟩), (21, ⟨0, 0, 4, 100000⟩),
   (1, ⟨0, 0, 4, 99999⟩), (1, ⟨0, 0, 4, 29520⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨2, 99992, 0, 0⟩),
   (20, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 88667, 0, 0⟩), (11, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 7087⟩),
   (11, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 256, 1, 99744⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (10, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 91107⟩), (12, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 3, 7⟩), (1, ⟨1, 99838, 3, 162⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 18948, 0, 0⟩),
   (5, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 93650⟩), (22, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 71713⟩),
   (5, ⟨0, 0, 0, 0⟩), (1, ⟨2, 18630, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 99963, 0, 37⟩),
   (1, ⟨0, 0, 0, 1⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 97946⟩), (10, ⟨0, 0, 1, 100000⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 166, 2, 99834⟩), (10, ⟨0, 0, 2, 100000⟩),
   (1, ⟨0, 0, 2, 99993⟩), (1, ⟨0, 0, 2, 38⟩), (11, ⟨0, 0, 0, 0⟩), (1, ⟨1, 82499, 0, 0⟩),
   (20, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99987, 0, 0⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 78488⟩),
   (22, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 11941⟩), (3, ⟨0, 0, 0, 0⟩), (1, ⟨2, 39698, 0, 0⟩),
   (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 66882, 0, 33118⟩), (1, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 1220⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 11645⟩), (8, ⟨0, 0, 1, 100000⟩),
   (1, ⟨0, 1, 1, 99999⟩), (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 48580, 2, 51420⟩), (12, ⟨0, 0, 2, 100000⟩),
   (1, ⟨0, 0, 2, 99991⟩), (1, ⟨0, 0, 2, 3⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨1, 35848, 0, 0⟩),
   (20, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 99992, 0, 0⟩), (9, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 1⟩),
   (1, ⟨0, 0, 4, 81012⟩), (21, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 84472⟩), (2, ⟨0, 0, 0, 0⟩),
   (1, ⟨2, 91830, 0, 0⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 17188, 0, 82812⟩),
   (1, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 99972⟩), (1, ⟨0, 0, 0, 2⟩), (13, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 1, 78818⟩), (6, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 1, 1, 99999⟩),
   (16, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 83119, 2, 16874⟩), (14, ⟨0, 0, 2, 100000⟩),
   (1, ⟨0, 0, 2, 10368⟩), (8, ⟨0, 0, 0, 0⟩), (1, ⟨1, 1015, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩),
   (1, ⟨1, 1002, 0, 0⟩), (10, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 1⟩), (1, ⟨0, 0, 4, 57550⟩),
   (1, ⟨0, 0, 4, 99999⟩), (19, ⟨0, 0, 4, 100000⟩), (1, ⟨0, 0, 4, 99947⟩), (1, ⟨2, 10, 4, 48⟩),
   (22, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 1088, 0, 98912⟩), (2, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 99974⟩), (1, ⟨0, 0, 0, 4⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 494⟩),
   (1, ⟨0, 0, 1, 99995⟩), (5, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 72622, 1, 27378⟩),
   (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 82348, 0, 0⟩), (1, ⟨0, 0, 2, 48331⟩),
   (14, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 44207⟩), (7, ⟨0, 0, 0, 0⟩), (1, ⟨1, 6, 0, 0⟩),
   (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 10059, 0, 0⟩), (12, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 4, 1⟩),
   (1, ⟨0, 0, 4, 57218⟩), (1, ⟨0, 0, 4, 99998⟩), (19, ⟨0, 0, 4, 100000⟩),
   (22, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 149, 0, 99851⟩), (3, ⟨0, 0, 0, 100000⟩),
   (1, ⟨0, 0, 0, 99999⟩), (1, ⟨0, 0, 0, 151⟩), (13, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 5⟩),
   (1, ⟨0, 0, 1, 99702⟩), (4, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 82387, 1, 17613⟩),
   (15, ⟨0, 100000, 0, 0⟩)],
  [(16, ⟨0, 100000, 0, 0⟩), (1, ⟨0, 80470, 0, 0⟩), (1, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 2, 200⟩),
   (1, ⟨0, 0, 2, 99996⟩), (13, ⟨0, 0, 2, 100000⟩), (1, ⟨0, 0, 2, 63571⟩), (6, ⟨0, 0, 0, 0⟩),
   (1, ⟨1, 17, 0, 0⟩), (21, ⟨1, 100000, 0, 0⟩), (1, ⟨1, 25857, 0, 0⟩), (14, ⟨0, 0, 0, 0⟩),
   (1, ⟨0, 0, 4, 1⟩), (1, ⟨0, 0, 4, 42902⟩), (1, ⟨0, 0, 4, 99995⟩), (17, ⟨0, 0, 4, 100000⟩),
   (1, ⟨2, 99806, 4, 194⟩), (21, ⟨2, 100000, 0, 0⟩), (1, ⟨2, 2, 0, 99998⟩),
   (5, ⟨0, 0, 0, 100000⟩), (1, ⟨0, 0, 0, 2229⟩), (14, ⟨0, 0, 0, 0⟩), (1, ⟨0, 0, 1, 92901⟩),
   (2, ⟨0, 0, 1, 100000⟩), (1, ⟨0, 5, 1, 99995⟩), (1, ⟨0, 99896, 1, 104⟩),
   (15, ⟨0, 100000, 0, 0⟩)]
]

private def blendAt (k i : ℕ) : Blend :=
  ((blendRows[k]?.getD []).flatMap fun (n, b) => List.replicate n b).getD i ⟨0, 0, 0, 0⟩

private def triangleUnits (b : Blend) : ℕ := min b.triangleUnits 100000

private def pentagonUnits (b : Blend) : ℕ := min b.pentagonUnits (100000 - triangleUnits b)

private def triangleWeight (b : Blend) : ℚ := triangleUnits b / 100000

private def pentagonWeight (b : Blend) : ℚ := pentagonUnits b / 100000

private def diskWeight (b : Blend) : ℚ := 1 - triangleWeight b - pentagonWeight b

private lemma diskWeight_nonneg (b : Blend) : 0 ≤ diskWeight b := by
  have h : min b.triangleUnits 100000 +
      min b.pentagonUnits (100000 - min b.triangleUnits 100000) ≤ 100000 := by
    have h₁ := min_le_right b.triangleUnits 100000
    have h₂ := min_le_right b.pentagonUnits (100000 - min b.triangleUnits 100000)
    omega
  have h' : ((min b.triangleUnits 100000 : ℕ) : ℚ) +
      ((min b.pentagonUnits (100000 - min b.triangleUnits 100000) : ℕ) : ℚ) ≤ 100000 := by
    exact_mod_cast h
  simp only [diskWeight, triangleWeight, pentagonWeight, triangleUnits, pentagonUnits]
  linarith

private def signedChord (i : ℕ) : ℚ × ℚ :=
  if i < 80 then rationalChord i else -rationalChord (i - 80)

private def rationalMidpoint (i : ℕ) : ℚ × ℚ :=
  (-(1 / 2 : ℚ)) • (rationalArc i + rationalArc (i + 1))

private def diskSample (i : ℕ) : ℚ × ℚ :=
  if i < 80 then rationalMidpoint i else -rationalMidpoint (i - 80)

private lemma diskSample_mem (i : ℕ) : ratComplex (diskSample i) ∈ halfDisk := by
  have h (j : ℕ) : ‖ratComplex (rationalMidpoint j)‖ ≤ 1 / 2 := by
    have hm : ratComplex (rationalMidpoint j) = (-1 / 2 : ℝ) • (arc j + arc (j + 1)) := by
      apply Complex.ext <;> simp [rationalMidpoint, ratComplex, arc, smul_eq_mul] <;> ring
    rw [hm, norm_smul]
    norm_num
    have ht := norm_add_le (arc j) (arc (j + 1))
    rw [arc_norm, arc_norm] at ht
    linarith
  change dist (ratComplex (diskSample i)) 0 ≤ 1 / 2
  rw [dist_zero_right]
  by_cases hi : i < 80
  · simpa [diskSample, hi] using h i
  · have he : ratComplex (diskSample i) = -ratComplex (rationalMidpoint (i - 80)) := by
      apply Complex.ext <;> simp [diskSample, hi, ratComplex]
    rw [he, norm_neg]
    exact h _

private def blendedPoint (w : Placement) (i : ℕ) (b : Blend) : ℂ :=
  (diskWeight b : ℝ) • ratComplex (diskSample i) +
    (triangleWeight b : ℝ) • triangleAt w b.triangleIndex +
    (pentagonWeight b : ℝ) • pentagonAt w b.pentagonIndex

private lemma blendedPoint_mem {K : Set ℂ} {w : Placement} (hc : Convex ℝ K)
    (hD : halfDisk ⊆ K) (hT : ∀ i, triangleAt w i ∈ K) (hP : ∀ i, pentagonAt w i ∈ K)
    (i : ℕ) (b : Blend) : blendedPoint w i b ∈ K := by
  let a : Fin 3 → ℝ := ![diskWeight b, triangleWeight b, pentagonWeight b]
  let z : Fin 3 → ℂ :=
    ![ratComplex (diskSample i), triangleAt w b.triangleIndex, pentagonAt w b.pentagonIndex]
  have hd : (0 : ℝ) ≤ diskWeight b := by exact_mod_cast diskWeight_nonneg b
  have ha : ∀ j ∈ Finset.univ, 0 ≤ a j := by
    intro j _
    fin_cases j
    · exact hd
    · change 0 ≤ (triangleWeight b : ℝ)
      unfold triangleWeight
      positivity
    · change 0 ≤ (pentagonWeight b : ℝ)
      unfold pentagonWeight
      positivity
  have hasum : ∑ j, a j = 1 := by
    simp [Fin.sum_univ_three, a, diskWeight]
    ring
  have hz : ∀ j ∈ Finset.univ, z j ∈ K := by
    intro j _
    fin_cases j <;> simp [z, hD (diskSample_mem i), hT, hP]
  simpa [Fin.sum_univ_three, a, z, blendedPoint, add_assoc] using hc.sum_mem ha hasum hz

private def rationalCross (v z : ℚ × ℚ) : ℚ := v.1 * z.2 - v.2 * z.1

private def rationalDot (v z : ℚ × ℚ) : ℚ := v.1 * z.1 + v.2 * z.2

private def directionCoefficients (i : ℕ) (b : Blend) : Fin 7 → ℚ :=
  let v := signedChord i
  let d := diskWeight b
  let t := triangleWeight b
  let p := pentagonWeight b
  let T := triangleVertices b.triangleIndex
  let P := pentagonVertices b.pentagonIndex
  ![d * rationalCross v (diskSample i) + t * rationalCross v T,
    -(t * v.2), t * v.1, -(p * v.2), p * v.1, p * rationalCross v P, p * rationalDot v P]

private def placementCoordinates (w : Placement) : Fin 7 → ℝ :=
  ![1, w.triangleOffset.re, w.triangleOffset.im, w.pentagonOffset.re, w.pentagonOffset.im,
    w.pentagonRotation.re, w.pentagonRotation.im]

private lemma directionCoefficients_eval (w : Placement) (i : ℕ) (b : Blend) :
    (∑ j, (directionCoefficients i b j : ℝ) * placementCoordinates w j) =
      cross (ratComplex (signedChord i)) (blendedPoint w i b) := by
  simp [Fin.sum_univ_succ, directionCoefficients, placementCoordinates, blendedPoint,
    rationalCross, rationalDot, cross, ratComplex, triangleAt, pentagonAt, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im]
  ring


-- A shared denominator permits the finite check to sum integer numerators before dividing.
private def arcDenominator : ℤ :=
  332808709646029181411428938936533746808883755352846232737254892500316192483065681440000

private def scaledPair (d : ℤ) (z : ℤ × ℤ) : ℚ × ℚ :=
  ((z.1 : ℚ) / d, (z.2 : ℚ) / d)

private def arcNumerator (i : ℕ) : ℤ × ℤ :=
  let t : ℤ := (i : ℤ) - 40
  let d := arcDenominator / (2 * (1600 + t ^ 2))
  (80 * t * d, (t ^ 2 - 1600) * d)

private def chordNumerator (i : ℕ) : ℤ × ℤ :=
  if i < 80 then arcNumerator (i + 1) - arcNumerator i
  else -(arcNumerator (i - 80 + 1) - arcNumerator (i - 80))

private def sampleNumerator (i : ℕ) : ℤ × ℤ :=
  if i < 80 then -(arcNumerator i + arcNumerator (i + 1))
  else arcNumerator (i - 80) + arcNumerator (i - 80 + 1)

private def triangleNumerator : Fin 3 → ℤ × ℤ := ![(57734, 0), (-28867, 50000), (-28867, -50000)]

private def pentagonNumerator : Fin 5 → ℤ × ℤ :=
  ![(52572, 0), (16245, 50000), (-42531, 30900), (-42531, -30900), (16245, -50000)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
-- The check evaluates the exact numerators for all the chord directions.
private lemma chordNumerator_eq (i : Fin 160) :
    scaledPair arcDenominator (chordNumerator i) = signedChord i := by
  have h : ∀ j : Fin 160, scaledPair arcDenominator (chordNumerator j) = signedChord j :=
    by decide +kernel
  exact h i

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
-- The check evaluates the exact numerators for all the disk samples.
private lemma sampleNumerator_eq (i : Fin 160) :
    scaledPair (2 * arcDenominator) (sampleNumerator i) = diskSample i := by
  have h : ∀ j : Fin 160, scaledPair (2 * arcDenominator) (sampleNumerator j) = diskSample j :=
    by decide +kernel
  exact h i

private lemma triangleNumerator_eq (i : Fin 3) :
    scaledPair 100000 (triangleNumerator i) = triangleVertices i := by
  have h : ∀ j : Fin 3, scaledPair 100000 (triangleNumerator j) = triangleVertices j :=
    by decide +kernel
  exact h i

private lemma pentagonNumerator_eq (i : Fin 5) :
    scaledPair 100000 (pentagonNumerator i) = pentagonVertices i := by
  have h : ∀ j : Fin 5, scaledPair 100000 (pentagonNumerator j) = pentagonVertices j :=
    by decide +kernel
  exact h i

private def integerCross (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

private def integerDot (x y : ℤ × ℤ) : ℤ := x.1 * y.1 + x.2 * y.2

private def coefficientDenominator : ℤ := 2 * arcDenominator ^ 2 * 100000 ^ 2

private def directionNumerator (i : ℕ) (b : Blend) : Fin 7 → ℤ :=
  let v := chordNumerator i
  let t : ℤ := triangleUnits b
  let p : ℤ := pentagonUnits b
  let d := 100000 - t - p
  let T := triangleNumerator b.triangleIndex
  let P := pentagonNumerator b.pentagonIndex
  let e := 2 * arcDenominator
  let f := 100000 * e
  ![100000 * d * integerCross v (sampleNumerator i) + e * t * integerCross v T,
    -(f * t * v.2), f * t * v.1, -(f * p * v.2), f * p * v.1,
    e * p * integerCross v P, e * p * integerDot v P]

private lemma directionNumerator_eq (i : ℕ) (hi : i < 160) (b : Blend) (j : Fin 7) :
    (directionNumerator i b j : ℚ) / (coefficientDenominator : ℚ) =
      directionCoefficients i b j := by
  have hD : (arcDenominator : ℚ) ≠ 0 := by norm_num [arcDenominator]
  have hv := chordNumerator_eq ⟨i, hi⟩
  have hd := sampleNumerator_eq ⟨i, hi⟩
  change scaledPair _ (chordNumerator i) = signedChord i at hv
  change scaledPair _ (sampleNumerator i) = diskSample i at hd
  fin_cases j <;>
    simp [directionNumerator, coefficientDenominator, directionCoefficients, ← hv, ← hd,
      ← triangleNumerator_eq, ← pentagonNumerator_eq, scaledPair, integerCross, integerDot,
      rationalCross, rationalDot, diskWeight, triangleWeight, pentagonWeight] <;>
    field_simp [hD] <;> ring

private def rowNumerator (k : ℕ) (j : Fin 7) : ℤ :=
  ∑ i ∈ Finset.range 160, directionNumerator i (blendAt k i) j

private def rowCoefficients (k : ℕ) (j : Fin 7) : ℚ :=
  (rowNumerator k j : ℚ) / (coefficientDenominator : ℚ)

private lemma rowCoefficients_sum (k : ℕ) (j : Fin 7) :
    rowCoefficients k j = ∑ i ∈ Finset.range 160, directionCoefficients i (blendAt k i) j := by
  rw [rowCoefficients, rowNumerator, Int.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => directionNumerator_eq i (Finset.mem_range.mp hi) _ j

private lemma rowCoefficients_eval (k : ℕ) (w : Placement) :
    (∑ j, (rowCoefficients k j : ℝ) * placementCoordinates w j) =
      ∑ i ∈ Finset.range 160,
        cross (ratComplex (signedChord i)) (blendedPoint w i (blendAt k i)) := by
  simp_rw [rowCoefficients_sum, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [directionCoefficients_eval]

private lemma rowCoefficients_le {K : Set ℂ} {w : Placement}
    (hK : IsCompact K) (hc : Convex ℝ K) (hD : halfDisk ⊆ K)
    (hT : ∀ i, triangleAt w i ∈ K) (hP : ∀ i, pentagonAt w i ∈ K) (k : ℕ) :
    (∑ j, (rowCoefficients k j : ℝ) * placementCoordinates w j) ≤ 2 * volume.real K := by
  let f (i : ℕ) := blendedPoint w i (blendAt k i)
  have h := width_sum_le_twice_area hK hc chord f (fun i => f (80 + i))
    (segmentSum_chord_subset_halfDisk.trans hD)
    (fun i _ => blendedPoint_mem hc hD hT hP i _) (fun i _ => blendedPoint_mem hc hD hT hP _ _)
  rw [rowCoefficients_eval]
  change (∑ i ∈ Finset.range (80 + 80), cross (ratComplex (signedChord i)) (f i)) ≤ _
  rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) h
  have hi' := Finset.mem_range.mp hi
  have hv : ratComplex (signedChord (80 + i)) = -chord i := by
    apply Complex.ext <;>
      simp [signedChord, not_lt_of_ge (show 80 ≤ 80 + i by omega), chord, ratComplex]
  have hu : ratComplex (signedChord i) = chord i := by simp [signedChord, hi', chord]
  rw [hu, hv]
  simp only [cross, Complex.neg_re, Complex.neg_im]
  ring

private def rotationSign (k : ℕ) : ℚ := if k < 40 then 1 else -1

private def intervalLeft (k : ℕ) : ℚ := ((k % 40 : ℕ) : ℚ) / 20 - 1

private def intervalRight (k : ℕ) : ℚ := intervalLeft k + 1 / 20

private def constantTerm (k : ℕ) : ℚ :=
  rowCoefficients k 0 - 2 *
    (|rowCoefficients k 1| + |rowCoefficients k 2| +
      |rowCoefficients k 3| + |rowCoefficients k 4|) - 208 / 125

private def cosTerm (k : ℕ) : ℚ := rotationSign k * rowCoefficients k 5

private def sinTerm (k : ℕ) : ℚ := rotationSign k * rowCoefficients k 6

private def rotationPolynomial (k : ℕ) (x : ℚ) : ℚ :=
  (constantTerm k + cosTerm k) + 2 * sinTerm k * x + (constantTerm k - cosTerm k) * x ^ 2

private def rowValid (k : ℕ) : Prop :=
  max (constantTerm k - cosTerm k) 0 * (intervalRight k - intervalLeft k) ^ 2 / 4 ≤
    min (rotationPolynomial k (intervalLeft k)) (rotationPolynomial k (intervalRight k))


private instance instDecidableRowValid (k : ℕ) : Decidable (rowValid k) := by
  unfold rowValid
  infer_instance

private lemma quadratic_nonneg_on {a b c l u x : ℝ}
    (hl : l ≤ x) (hu : x ≤ u) (hlu : l < u)
    (h : max a 0 * (u - l) ^ 2 / 4 ≤ min (c + b * l + a * l ^ 2) (c + b * u + a * u ^ 2)) :
    0 ≤ c + b * x + a * x ^ 2 := by
  let f (y : ℝ) := c + b * y + a * y ^ 2
  let d := max a 0 * (u - l) ^ 2 / 4
  have hh₁ : d ≤ f l := h.trans (min_le_left _ _)
  have hh₂ : d ≤ f u := h.trans (min_le_right _ _)
  have hprod : 0 ≤ (x - l) * (u - x) := mul_nonneg (by linarith) (by linarith)
  have hd : a * ((x - l) * (u - x)) ≤ d := by
    have hle : (x - l) * (u - x) ≤ (u - l) ^ 2 / 4 := by
      nlinarith only [sq_nonneg (2 * x - (u + l))]
    dsimp [d]
    rw [mul_div_assoc]
    exact mul_le_mul (le_max_left _ _) hle hprod (le_max_right _ _)
  have hf : (u - l) * (f x + a * ((x - l) * (u - x))) =
      (u - x) * f l + (x - l) * f u := by dsimp [f]; ring
  have he : d ≤ f x + a * ((x - l) * (u - x)) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hlu)
    rw [hf]
    have h₁ := mul_le_mul_of_nonneg_left hh₁ (sub_nonneg.mpr hu)
    have h₂ := mul_le_mul_of_nonneg_left hh₂ (sub_nonneg.mpr hl)
    linarith only [h₁, h₂]
  change 0 ≤ f x
  linarith

private lemma exists_rotation_interval {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ (k : Fin 80) (t : ℝ), (intervalLeft k : ℝ) ≤ t ∧ t ≤ (intervalRight k : ℝ) ∧
      z.re * (1 + t ^ 2) = (rotationSign k : ℝ) * (1 - t ^ 2) ∧
      z.im * (1 + t ^ 2) = (rotationSign k : ℝ) * (2 * t) := by
  let ε : ℝ := if 0 ≤ z.re then 1 else -1
  let c := ε * z.re
  let s := ε * z.im
  have hε : ε * ε = 1 := by by_cases h : 0 ≤ z.re <;> simp [ε, h]
  have hc : 0 ≤ c := by
    by_cases h : 0 ≤ z.re
    · simp [c, ε, h]
    · simpa [c, ε, h] using (le_of_lt (lt_of_not_ge h))
  have hunit : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hsquare : c ^ 2 + s ^ 2 = 1 := by
    change (ε * z.re) ^ 2 + (ε * z.im) ^ 2 = 1
    rw [mul_pow, mul_pow, ← mul_add, hunit, pow_two, hε, mul_one]
  have hd : 0 < 1 + c := by linarith
  let t := s / (1 + c)
  have hs : |s| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    nlinarith only [hsquare, sq_nonneg c]
  have ht : |t| ≤ 1 := by
    dsimp [t]
    rw [abs_div, abs_of_pos hd, div_le_one₀ hd]
    linarith
  have hform : 1 + t ^ 2 = 2 / (1 + c) := by
    dsimp [t]
    field_simp
    nlinarith only [hsquare]
  have hcform : c * (1 + t ^ 2) = 1 - t ^ 2 := by
    calc
      _ = 2 - (1 + t ^ 2) := by rw [hform]; field_simp; ring
      _ = _ := by ring
  have hsform : s * (1 + t ^ 2) = 2 * t := by rw [hform]; dsimp [t]; ring
  let y := (t + 1) * 20
  have hy₀ : 0 ≤ y := by dsimp [y]; linarith [(abs_le.mp ht).1]
  have hy₁ : y ≤ 40 := by dsimp [y]; linarith [(abs_le.mp ht).2]
  let m := min ⌊y⌋₊ 39
  have hm : m < 40 := Nat.lt_of_le_of_lt (min_le_right _ _) (by decide)
  have hlow : (m : ℝ) ≤ y :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hy₀)
  have hupp : y ≤ (m : ℝ) + 1 := by
    by_cases h : ⌊y⌋₊ ≤ 39
    · simpa only [m, min_eq_left h] using (Nat.lt_floor_add_one y).le
    · have he : (m : ℝ) + 1 = 40 := by
        norm_num [m, min_eq_right (by omega : 39 ≤ ⌊y⌋₊)]
      exact he ▸ hy₁
  let k : Fin 80 := ⟨if 0 ≤ z.re then m else 40 + m, by split <;> omega⟩
  have hmod : (k : ℕ) % 40 = m := by
    by_cases h : 0 ≤ z.re
    · simp [k, h, Nat.mod_eq_of_lt hm]
    · simp [k, h, Nat.mod_eq_of_lt hm]
  have hkε : (rotationSign k : ℝ) = ε := by
    by_cases h : 0 ≤ z.re
    · simp [k, rotationSign, h, hm, ε]
    · simp [k, rotationSign, h, ε, not_lt_of_ge (Nat.le_add_right 40 m)]
  have hleft : (intervalLeft k : ℝ) = (m : ℝ) / 20 - 1 := by
    simp [intervalLeft, hmod]
  have hright : (intervalRight k : ℝ) = (m : ℝ) / 20 - 1 + 1 / 20 := by
    simp [intervalRight, hleft]
  refine ⟨k, t, ?_, ?_, ?_, ?_⟩
  · rw [hleft]
    linarith only [hlow]
  · rw [hright]
    linarith only [hupp]
  · rw [hkε, ← hcform, ← mul_assoc]
    change _ = (ε * (ε * z.re)) * _
    rw [← mul_assoc ε, hε, one_mul]
  · rw [hkε, ← hsform, ← mul_assoc]
    change _ = (ε * (ε * z.im)) * _
    rw [← mul_assoc ε, hε, one_mul]

private lemma mul_ge_neg_two_abs (a x : ℝ) (hx : |x| ≤ 2) : -(2 * |a|) ≤ a * x := by
  have h : |a * x| ≤ 2 * |a| := by
    rw [abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  linarith only [h, neg_abs_le (a * x)]

private lemma rowCoefficients_lower (hvalid : ∀ k : Fin 80, rowValid k) (w : Placement)
    (hrot : ‖w.pentagonRotation‖ = 1)
    (htx : |w.triangleOffset.re| ≤ 2) (hty : |w.triangleOffset.im| ≤ 2)
    (hpx : |w.pentagonOffset.re| ≤ 2) (hpy : |w.pentagonOffset.im| ≤ 2) :
    ∃ k : Fin 80, (208 / 125 : ℝ) ≤
      ∑ j, (rowCoefficients k j : ℝ) * placementCoordinates w j := by
  obtain ⟨k, t, hl, hu, hcos, hsin⟩ := exists_rotation_interval hrot
  let a : ℝ := constantTerm k
  let c : ℝ := cosTerm k
  let s : ℝ := sinTerm k
  let l : ℝ := intervalLeft k
  let u : ℝ := intervalRight k
  have hlu : l < u := by dsimp [l, u, intervalRight]; push_cast; linarith
  have ht := hvalid k
  unfold rowValid rotationPolynomial at ht
  have hends : max (a - c) 0 * (u - l) ^ 2 / 4 ≤
      min (a + c + 2 * s * l + (a - c) * l ^ 2) (a + c + 2 * s * u + (a - c) * u ^ 2) := by
    dsimp [a, c, s, l, u]
    exact_mod_cast ht
  have hpoly := quadratic_nonneg_on hl hu hlu hends
  have hc' : c = (rotationSign k : ℝ) * (rowCoefficients k 5 : ℝ) := by
    simp [c, cosTerm]
  have hs' : s = (rotationSign k : ℝ) * (rowCoefficients k 6 : ℝ) := by
    simp [s, sinTerm]
  have hrot' : 0 ≤ a + (rowCoefficients k 5 : ℝ) * w.pentagonRotation.re +
      (rowCoefficients k 6 : ℝ) * w.pentagonRotation.im := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + t ^ 2 by positivity)
    rw [zero_mul, add_mul, add_mul, mul_assoc, hcos, mul_assoc, hsin]
    rw [hc', hs'] at hpoly
    nlinarith only [hpoly]
  let R (j : Fin 7) : ℝ := rowCoefficients k j
  have hlin : (208 / 125 : ℝ) ≤
      R 0 + R 1 * w.triangleOffset.re + R 2 * w.triangleOffset.im +
      R 3 * w.pentagonOffset.re + R 4 * w.pentagonOffset.im +
      R 5 * w.pentagonRotation.re + R 6 * w.pentagonRotation.im := by
    have ha : 0 ≤ R 0 - 2 * (|R 1| + |R 2| + |R 3| + |R 4|) - 208 / 125 +
        R 5 * w.pentagonRotation.re + R 6 * w.pentagonRotation.im := by
      simpa only [R, a, constantTerm, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
        Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using hrot'
    linarith only [ha, mul_ge_neg_two_abs (R 1) _ htx, mul_ge_neg_two_abs (R 2) _ hty,
      mul_ge_neg_two_abs (R 3) _ hpx, mul_ge_neg_two_abs (R 4) _ hpy]
  refine ⟨k, ?_⟩
  change (208 / 125 : ℝ) ≤ ∑ j, R j * placementCoordinates w j
  convert hlin using 1
  simp [Fin.sum_univ_succ, placementCoordinates]
  ring

private lemma average_mem {n : ℕ} (hn : n ≠ 0) {K : Set ℂ} (hc : Convex ℝ K) {f : Fin n → ℂ}
    (hf : ∀ i, f i ∈ K) : ((n : ℝ)⁻¹) • ∑ i, f i ∈ K := by
  rw [Finset.smul_sum]
  apply hc.sum_mem (w := fun _ : Fin n => (n : ℝ)⁻¹) (t := Finset.univ)
  · intro i hi
    positivity
  · simp [nsmul_eq_mul, hn]
  · exact fun i _ => hf i

private lemma triangleOffset_mem {K : Set ℂ} {w : Placement} (hc : Convex ℝ K)
    (hT : ∀ i, triangleAt w i ∈ K) : w.triangleOffset ∈ K := by
  have h := average_mem (by decide : (3 : ℕ) ≠ 0) hc hT
  have he : (3 : ℝ)⁻¹ • (∑ i, triangleAt w i) = w.triangleOffset := by
    apply Complex.ext <;>
      norm_num [triangleAt, triangleVertices, ratComplex, Fin.sum_univ_succ, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring
  simpa only [Nat.cast_ofNat, he] using h

private lemma pentagonOffset_mem {K : Set ℂ} {w : Placement} (hc : Convex ℝ K)
    (hP : ∀ i, pentagonAt w i ∈ K) : w.pentagonOffset ∈ K := by
  have h := average_mem (by decide : (5 : ℕ) ≠ 0) hc hP
  have he : (5 : ℝ)⁻¹ • (∑ i, pentagonAt w i) = w.pentagonOffset := by
    apply Complex.ext <;>
      norm_num [pentagonAt, pentagonVertices, ratComplex, Fin.sum_univ_succ, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul] <;> ring
  simpa only [Nat.cast_ofNat, he] using h

private lemma abs_coord_le_of_small_area {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K)
    (hD : halfDisk ⊆ K) (hsmall : volume.real K < 0.832) {z : ℂ} (hz : z ∈ K) :
    |z.re| ≤ 2 ∧ |z.im| ≤ 2 := by
  have h0 : (0 : ℂ) ∈ K := hD (Metric.mem_closedBall_self (by norm_num))
  have hw (v : ℂ) (hv : ‖v‖ ≤ 1) {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K) :
      cross v p - cross v q ≤ 2 * volume.real K := by
    have hsub : segmentSum (fun _ => v) 1 1 ⊆ halfDisk := by
      simp only [segmentSum, Finset.sum_range_one, symmetricSegment]
      apply (convex_closedBall 0 (1 / 2 : ℝ)).segment_subset <;>
        simp [Metric.mem_closedBall] <;> linarith
    simpa using width_sum_le_twice_area hK hc (fun _ => v) (fun _ => p) (fun _ => q)
      (hsub.trans hD) (fun _ _ => hp) (fun _ _ => hq)
  have hrr := hw Complex.I (by simp) hz h0
  have hrl := hw Complex.I (by simp) h0 hz
  have hii := hw 1 (by simp) hz h0
  have hil := hw 1 (by simp) h0 hz
  simp [cross] at hrr hrl hii hil
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩


private lemma brassSharifi_of_valid_rows (hvalid : ∀ k : Fin 80, rowValid k) :
    brassSharifi2005LowerBound := by
  change ENNReal.ofReal 0.832 ≤ sInf admissibleCoverAreas
  refine le_sInf ?_
  rintro _ ⟨Ω, hΩ, rfl⟩
  obtain ⟨K, w, hK, hc, hD, hT, hP, hrot, harea⟩ := exists_test_placement hΩ
  refine le_trans ?_ harea
  rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne]
  apply ENNReal.ofReal_le_ofReal
  change (0.832 : ℝ) ≤ volume.real K
  by_contra! hsmall
  obtain ⟨htx, hty⟩ := abs_coord_le_of_small_area hK hc hD hsmall (triangleOffset_mem hc hT)
  obtain ⟨hpx, hpy⟩ := abs_coord_le_of_small_area hK hc hD hsmall (pentagonOffset_mem hc hP)
  obtain ⟨k, hk⟩ := rowCoefficients_lower hvalid w hrot htx hty hpx hpy
  have h := hk.trans (rowCoefficients_le hK hc hD hT hP k)
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Check the exact inequalities on the eighty rotation intervals.
private lemma rowValid_all (k : Fin 80) : rowValid k := by
  fin_cases k <;> decide +kernel

/-- **Brass–Sharifi lower bound.** The Lebesgue universal covering constant (the infimum of the
areas of universal convex covers) is at least $0.832$.

Source: Brass and Sharifi, A lower bound for Lebesgue's universal cover problem (2005). -/
public theorem brassSharifi2005LowerBound_holds : brassSharifi2005LowerBound :=
  brassSharifi_of_valid_rows rowValid_all

end

end MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted
