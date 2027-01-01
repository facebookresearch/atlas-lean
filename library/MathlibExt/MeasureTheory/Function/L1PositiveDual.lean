/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Positive functionals on real L¹

A positive continuous linear functional on real `L¹` has a nonnegative `L∞` density when the
measure is sigma-finite.

## References

- [S. Axler, *Measure, Integration & Real Analysis*
  (§9B, Theorem 9.42)][axler2020measure].
-/

public section

namespace MeasureTheory

open Filter Function Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem indicator_one_nonneg {s : Set X} (hs : MeasurableSet s) (hf : μ s ≠ ∞) :
    0 ≤ indicatorConstLp (μ := μ) 1 hs hf (1 : ℝ) := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hf) (c := (1 : ℝ))]
    with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

private theorem hasSum_indicator_one {s : ℕ → Set X} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (hf : μ (⋃ i, s i) ≠ ∞)
    (hfin : ∀ i, μ (s i) ≠ ∞) :
    HasSum (fun i => indicatorConstLp (μ := μ) 1 (hs i) (hfin i) (1 : ℝ))
      (indicatorConstLp (μ := μ) 1 (.iUnion hs) hf (1 : ℝ)) := by
  let f : ℕ → Lp ℝ 1 μ := fun i => indicatorConstLp 1 (hs i) (hfin i) 1
  have hbound (i : ℕ) : ‖f i‖ₑ ≤ μ (s i) := by
    simpa [f] using (eNorm_indicatorConstLp_le (p := 1) (μ := μ) (hs := hs i)
      (hμs := hfin i) (c := (1 : ℝ)))
  have hsnorm : ∑' i, ‖f i‖ₑ ≠ ∞ := by
    apply ne_of_lt
    calc
      ∑' i, ‖f i‖ₑ ≤ ∑' i, μ (s i) := tsum_le_tsum hbound
      _ = μ (⋃ i, s i) := (measure_iUnion hd hs).symm
      _ < ∞ := hf.lt_top
  have hsum : Summable f := Summable.of_eNorm hsnorm
  suffices heq : ∑' i, f i = indicatorConstLp (μ := μ) 1 (.iUnion hs) hf (1 : ℝ) by
    simpa [heq] using hsum.hasSum
  apply Lp.ext
  have hfi : ∀ᵐ x ∂μ, ∀ i, f i x = (s i).indicator (fun _ => (1 : ℝ)) x :=
    ae_all_iff.2 fun i => indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_tsum hsnorm, hfi,
    indicatorConstLp_coeFn (p := 1) (hs := .iUnion hs) (hμs := hf) (c := (1 : ℝ))]
    with x hfx hix hux
  rw [hfx, hux]
  by_cases hx : x ∈ ⋃ i, s i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [tsum_eq_single i]
    · rw [hix, Set.indicator_of_mem hi, Set.indicator_of_mem hx]
    · intro j hj
      rw [hix, Set.indicator_of_notMem]
      exact fun h => Set.disjoint_left.mp (hd hj.symm) hi h
  · rw [Set.indicator_of_notMem hx]
    have hz (i : ℕ) : f i x = 0 := by
      rw [hix, Set.indicator_of_notMem (fun hi => hx (mem_iUnion.2 ⟨i, hi⟩))]
    simp [hz]

private theorem ofReal_apply_indicator_iUnion (F : Lp ℝ 1 μ →L[ℝ] ℝ)
    (hF : ∀ f, 0 ≤ f → 0 ≤ F f) {s : ℕ → Set X} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (hf : μ (⋃ i, s i) ≠ ∞)
    (hfin : ∀ i, μ (s i) ≠ ∞) :
    ENNReal.ofReal (F (indicatorConstLp 1 (.iUnion hs) hf 1)) =
      ∑' i, ENNReal.ofReal (F (indicatorConstLp 1 (hs i) (hfin i) 1)) := by
  have hsum : HasSum (fun i => F (indicatorConstLp 1 (hs i) (hfin i) 1))
      (F (indicatorConstLp 1 (.iUnion hs) hf 1)) :=
    (hasSum_indicator_one hs hd hf hfin).map F.toAddMonoidHom F.continuous
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg]
  · intro i
    exact hF _ (indicator_one_nonneg (hs i) (hfin i))
  · exact hsum.summable

private theorem indicator_one_congr {u v : Set X} (e : u = v) (hu : MeasurableSet u)
    (hv : MeasurableSet v) (huf : μ u ≠ ∞) (hvf : μ v ≠ ∞) :
    indicatorConstLp (μ := μ) 1 hu huf (1 : ℝ) = indicatorConstLp 1 hv hvf 1 := by
  subst v
  rfl

private noncomputable def positiveDualMeasureOn (F : Lp ℝ 1 μ →L[ℝ] ℝ)
    (hF : ∀ f, 0 ≤ f → 0 ≤ F f) {u : Set X} (hu : MeasurableSet u) (huf : μ u ≠ ∞) :
    Measure X := by
  let hfinite (s : Set X) : μ (s ∩ u) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt huf.lt_top).ne
  let m (s : Set X) (hs : MeasurableSet s) : ℝ≥0∞ :=
    ENNReal.ofReal (F (indicatorConstLp 1 (hs.inter hu) (hfinite s) 1))
  refine Measure.ofMeasurable m ?_ ?_
  · simp [m]
  · intro f hfm hd
    have he : (⋃ i, f i) ∩ u = ⋃ i, f i ∩ u := Set.iUnion_inter u f
    have hm (i : ℕ) := (hfm i).inter hu
    have hfin : μ (⋃ i, f i ∩ u) ≠ ∞ := he ▸ hfinite (⋃ i, f i)
    dsimp only [m]
    rw [indicator_one_congr he ((MeasurableSet.iUnion hfm).inter hu) (.iUnion hm) _ hfin]
    exact ofReal_apply_indicator_iUnion F hF hm
      (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
      hfin (fun i => hfinite (f i))

private theorem positiveDualMeasureOn_apply (F : Lp ℝ 1 μ →L[ℝ] ℝ)
    (hF : ∀ f, 0 ≤ f → 0 ≤ F f) {u s : Set X} (hu : MeasurableSet u) (huf : μ u ≠ ∞)
    (hs : MeasurableSet s) : positiveDualMeasureOn F hF hu huf s =
      ENNReal.ofReal (F (indicatorConstLp 1 (hs.inter hu)
        ((measure_mono inter_subset_right).trans_lt huf.lt_top).ne (1 : ℝ))) := by
  unfold positiveDualMeasureOn
  rw [Measure.ofMeasurable_apply _ hs]

private theorem positiveDualMeasureOn_le (F : Lp ℝ 1 μ →L[ℝ] ℝ)
    (hF : ∀ f, 0 ≤ f → 0 ≤ F f) {u : Set X} (hu : MeasurableSet u) (huf : μ u ≠ ∞) :
    positiveDualMeasureOn F hF hu huf ≤ ENNReal.ofReal ‖F‖ • μ.restrict u := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [positiveDualMeasureOn_apply _ _ _ _ hs, smul_apply, smul_eq_mul,
    Measure.restrict_apply hs]
  let i := indicatorConstLp (μ := μ) 1 (hs.inter hu)
    ((measure_mono inter_subset_right).trans_lt huf.lt_top).ne (1 : ℝ)
  have hnorm : ‖i‖ = μ.real (s ∩ u) := by
    simp [i, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  have h := (le_abs_self (F i)).trans (by simpa only [Real.norm_eq_abs] using F.le_opNorm i)
  rw [hnorm] at h
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  rw [ENNReal.ofReal_mul (norm_nonneg _), measureReal_def,
    ENNReal.ofReal_toReal ((measure_mono inter_subset_right).trans_lt huf.lt_top).ne]

private theorem exists_measure_of_positiveL1Functional [SigmaFinite μ]
    (F : Lp ℝ 1 μ →L[ℝ] ℝ) (hF : ∀ f, 0 ≤ f → 0 ≤ F f) :
    ∃ ν : Measure X, ν ≤ ENNReal.ofReal ‖F‖ • μ ∧
      ∀ (s : Set X) (hs : MeasurableSet s) (hf : μ s ≠ ∞),
        ν s = ENNReal.ofReal (F (indicatorConstLp 1 hs hf 1)) := by
  let u : ℕ → Set X := disjointed (spanningSets μ)
  have hum : ∀ n, MeasurableSet (u n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets μ)
  have huf (n : ℕ) : μ (u n) ≠ ∞ :=
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)).ne
  let νn (n : ℕ) : Measure X := positiveDualMeasureOn F hF (hum n) (huf n)
  refine ⟨Measure.sum νn, ?_, ?_⟩
  · refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
    have hsum : (∑' n, μ.restrict (u n) s) = μ s := by
      rw [← Measure.sum_apply _ hs]
      exact congrArg (fun ν : Measure X => ν s) (sum_restrict_disjointed_spanningSets μ μ)
    calc
      ∑' n, νn n s ≤ ∑' n, ENNReal.ofReal ‖F‖ * μ.restrict (u n) s := by
        refine tsum_le_tsum fun n => ?_
        exact (Measure.le_iff'.mp (positiveDualMeasureOn_le F hF (hum n) (huf n))) s
      _ = ENNReal.ofReal ‖F‖ * μ s := by rw [ENNReal.tsum_mul_left, hsum]
  · intro s hs hf
    have hset : (⋃ n, s ∩ u n) = s := by
      change (⋃ n, s ∩ disjointed (spanningSets μ) n) = s
      rw [← Set.inter_iUnion, iUnion_disjointed, iUnion_spanningSets, inter_univ]
    have haf (n : ℕ) : μ (s ∩ u n) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (huf n).lt_top).ne
    have h := ofReal_apply_indicator_iUnion F hF (fun n => hs.inter (hum n))
      (fun i j hij => ((disjoint_disjointed (spanningSets μ)) hij).mono
        inter_subset_right inter_subset_right)
      (by simpa only [hset] using hf) haf
    rw [Measure.sum_apply _ hs]
    simp only [νn, positiveDualMeasureOn_apply _ _ _ _ hs]
    simpa only [hset] using h.symm

/-- A positive bounded real functional on `L¹(μ)` for a sigma-finite measure has an
essentially bounded, nonnegative density. The `p = 1` proof and nonnegative-density
conclusion are derived here.

Source: [S. Axler, *Measure, Integration & Real Analysis*
(§9B, Theorem 9.42, for the dual representation)][axler2020measure]. -/
theorem exists_nonneg_Linfty_density_of_positiveL1Functional [SigmaFinite μ]
    (F : Lp ℝ 1 μ →L[ℝ] ℝ) (hF : ∀ f, 0 ≤ f → 0 ≤ F f) :
    ∃ ψ : Lp ℝ ∞ μ, 0 ≤ᵐ[μ] ψ ∧ ∀ f : Lp ℝ 1 μ,
      F f = ∫ x, ψ x * f x ∂μ := by
  classical
  obtain ⟨ν, hν, hνapply⟩ := exists_measure_of_positiveL1Functional F hF
  let νsigma : SigmaFinite ν := ⟨⟨{
    set := spanningSets μ
    set_mem := fun _ => Set.mem_univ _
    finite := fun n => ((Measure.le_iff'.mp hν) (spanningSets μ n)).trans_lt (by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top μ n))
    spanning := iUnion_spanningSets μ }⟩⟩
  have hνac : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hν
  let g : X → ℝ := fun x => (ν.rnDeriv μ x).toReal
  have hg : Measurable g := (ν.measurable_rnDeriv μ).ennreal_toReal
  have hbound : ν.rnDeriv μ ≤ᵐ[μ] fun _ => ENNReal.ofReal ‖F‖ := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ν.measurable_rnDeriv μ) fun s _ _ => ?_
    rw [setLIntegral_const]
    have hv := (Measure.le_iff'.mp hν) s
    rw [smul_apply, smul_eq_mul] at hv
    exact (Measure.setLIntegral_rnDeriv_le s).trans hv
  have hmem : MemLp g ∞ μ := by
    apply memLp_top_of_bound hg.aestronglyMeasurable ‖F‖
    filter_upwards [hbound] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ g x from ENNReal.toReal_nonneg)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  let ψ := hmem.toLp g
  have hψ : ⇑ψ =ᵐ[μ] g := hmem.coeFn_toLp
  refine ⟨ψ, hψ.mono fun x hx => hx.symm ▸ ENNReal.toReal_nonneg, ?_⟩
  let B := ContinuousLinearMap.mul ℝ ℝ
  let P : Lp ℝ 1 μ →L[ℝ] ℝ := B.lpPairing μ ∞ 1 ψ
  have hP (f : Lp ℝ 1 μ) : P f = ∫ x, ψ x * f x ∂μ := B.lpPairing_eq_integral ψ f
  have hi (s : Set X) (hs : MeasurableSet s) (hf : μ s ≠ ∞) :
      P (indicatorConstLp 1 hs hf 1) = F (indicatorConstLp 1 hs hf 1) := by
    let u := indicatorConstLp (μ := μ) 1 hs hf (1 : ℝ)
    calc
      P u = ∫ x, ψ x * u x ∂μ := hP u
      _ = ∫ x, s.indicator g x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hψ, indicatorConstLp_coeFn (p := 1) (hs := hs)
          (hμs := hf) (c := (1 : ℝ))] with x hx hux
        rw [hx, hux]
        by_cases hxs : x ∈ s <;> simp [hxs]
      _ = ∫ x in s, g x ∂μ := integral_indicator hs
      _ = ν.real s := Measure.setIntegral_toReal_rnDeriv' hνac hs
      _ = F u := by
        rw [measureReal_def, hνapply s hs hf, ENNReal.toReal_ofReal]
        exact hF _ (indicator_one_nonneg hs hf)
  have hEq : ∀ f : Lp ℝ 1 μ, P f = F f := by
    intro f
    refine Lp.induction ENNReal.one_ne_top (fun f => P f = F f) ?_ ?_
      (isClosed_eq P.continuous F.continuous) f
    · intro c s hs hfs
      change P (indicatorConstLp (μ := μ) 1 hs hfs.ne c) =
        F (indicatorConstLp (μ := μ) 1 hs hfs.ne c)
      have heq : indicatorConstLp (μ := μ) 1 hs hfs.ne c =
          c • indicatorConstLp (μ := μ) 1 hs hfs.ne (1 : ℝ) := by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hfs.ne) (c := c),
          Lp.coeFn_smul c (indicatorConstLp (μ := μ) 1 hs hfs.ne (1 : ℝ)),
          indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hfs.ne) (c := (1 : ℝ))]
          with x h₁ h₂ h₃
        rw [h₁, h₂]
        change s.indicator (fun _ => c) x =
          c • (indicatorConstLp (μ := μ) 1 hs hfs.ne (1 : ℝ)) x
        rw [h₃]
        by_cases hx : x ∈ s <;> simp [hx, smul_eq_mul]
      rw [heq, map_smul, map_smul, hi s hs hfs.ne]
    · intro f₁ f₂ hf₁ hf₂ _ h₁ h₂
      rw [map_add, map_add, h₁, h₂]
  intro f
  exact (hEq f).symm.trans (hP f)

end MeasureTheory
