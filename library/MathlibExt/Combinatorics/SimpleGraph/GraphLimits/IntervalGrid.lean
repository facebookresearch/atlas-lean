/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.Graphon
public import MathlibExt.Probability.CorrelationInequalities.ContinuousFKG
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform interval grids for graphons

Permuting equal-length grid cells preserves the uniform measure on the unit interval.
-/

public section

namespace MathlibExt.Combinatorics.SimpleGraph.GraphLimits.IntervalGrid

open MeasureTheory Set Filter
open StatMech.Probability (unitMeasure)

/-- The index among `N + 1` equal cells: use the left-closed, right-open intervals on `[0, 1)`
and assign the endpoint `1` to the last cell. -/
@[expose] noncomputable def gridIdx (N : ℕ) (x : ℝ) : Fin (N + 1) :=
  ⟨min ⌊((N : ℝ) + 1) * x⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The grid index is measurable. -/
lemma measurable_gridIdx (N : ℕ) : Measurable (gridIdx N) := by
  have h : Measurable fun x : ℝ => ⌊((N : ℝ) + 1) * x⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  exact (measurable_from_nat (f := fun k : ℕ =>
    (⟨min k N, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N + 1)))).comp h

/-- On `[0, 1)`, the index is the floor of the rescaled coordinate. -/
lemma gridIdx_of_mem_Ico (N : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (gridIdx N x : ℕ) = ⌊((N : ℝ) + 1) * x⌋₊ := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hy : 0 ≤ ((N : ℝ) + 1) * x := mul_nonneg hN.le hx.1
  have hlt : ((N : ℝ) + 1) * x < (N : ℝ) + 1 := mul_lt_of_lt_one_right hN hx.2
  have h := (Nat.floor_lt hy).2 (show ((N : ℝ) + 1) * x < ((N + 1 : ℕ) : ℝ) by push_cast; exact hlt)
  simp [gridIdx, min_eq_left (by omega : ⌊((N : ℝ) + 1) * x⌋₊ ≤ N)]

/-- On `[0, 1)`, translate each cell to its image under `e`, preserving the offset in the cell. -/
@[expose] noncomputable def shuffle (N : ℕ) (e : Fin (N + 1) ≃ Fin (N + 1)) (x : ℝ) : ℝ :=
  (((e (gridIdx N x) : ℕ) : ℝ) + Int.fract (((N : ℝ) + 1) * x)) / ((N : ℝ) + 1)

private lemma measurable_shuffle (N : ℕ) (e : Fin (N + 1) ≃ Fin (N + 1)) :
    Measurable (shuffle N e) :=
  (((measurable_of_finite fun i : Fin (N + 1) => ((e i : ℕ) : ℝ)).comp
    (measurable_gridIdx N)).add
      (measurable_fract.comp (measurable_const.mul measurable_id))).div_const _

/-- **The rearrangement is measure preserving.** -/
lemma measurePreserving_shuffle (N : ℕ) (e : Fin (N + 1) ≃ Fin (N + 1)) :
    MeasurePreserving (shuffle N e) unitMeasure unitMeasure := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set I : Fin (N + 1) → Set ℝ := fun p =>
    Ico (((p : ℕ) : ℝ) / ((N : ℝ) + 1)) ((((p : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) with hI
  have hfloor : ∀ p x, x ∈ I p → ⌊((N : ℝ) + 1) * x⌋₊ = (p : ℕ) := by
    intro p x hx
    obtain ⟨h1, h2⟩ := hx
    rw [div_le_iff₀ hN] at h1
    rw [lt_div_iff₀ hN] at h2
    have h0 : 0 ≤ ((N : ℝ) + 1) * x := by
      have : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [Nat.floor_eq_iff h0]
    constructor <;> linarith
  have hunion : (⋃ p, I p) = Ico (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨p, h1, h2⟩
      refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
      rw [div_le_one hN]
      have : ((p : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have := p.2
        have : (p : ℕ) ≤ N := by omega
        exact_mod_cast Nat.add_le_add_right this 1
      exact this
    · rintro ⟨h0, h1⟩
      have hy0 : 0 ≤ ((N : ℝ) + 1) * x := by positivity
      have hlt : ⌊((N : ℝ) + 1) * x⌋₊ < N + 1 :=
        (Nat.floor_lt hy0).2 (by push_cast; exact mul_lt_of_lt_one_right hN h1)
      refine ⟨⟨_, hlt⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hN]
        have := Nat.floor_le hy0
        dsimp only
        linarith
      · rw [lt_div_iff₀ hN]
        have := Nat.lt_floor_add_one (((N : ℝ) + 1) * x)
        dsimp only
        linarith
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro p q hpq
    refine Set.disjoint_left.2 fun x hp hq => hpq (Fin.ext ?_)
    rw [← hfloor p x hp, ← hfloor q x hq]
  have hmeas : ∀ p, MeasurableSet (I p) := fun p => measurableSet_Ico
  have hU : unitMeasure = volume.restrict (⋃ p, I p) := by
    rw [hunion]
    exact (Measure.restrict_congr_set Ico_ae_eq_Icc).symm
  refine ⟨measurable_shuffle N e, ?_⟩
  rw [hU, Measure.restrict_iUnion hdisj hmeas,
    Measure.map_sum (measurable_shuffle N e).aemeasurable]
  have hpiece : ∀ p, Measure.map (shuffle N e) (volume.restrict (I p)) =
      volume.restrict (I (e p)) := by
    intro p
    set c : ℝ := (((e p : ℕ) : ℝ) - (p : ℕ)) / ((N : ℝ) + 1) with hc
    have hae : shuffle N e =ᵐ[volume.restrict (I p)] fun x => x + c := by
      filter_upwards [ae_restrict_mem (hmeas p)] with x hx
      have hx01 : x ∈ Ico (0 : ℝ) 1 := hunion ▸ mem_iUnion.2 ⟨p, hx⟩
      have hg : gridIdx N x = p := Fin.ext (by rw [gridIdx_of_mem_Ico N hx01, hfloor p x hx])
      have hfl : ⌊((N : ℝ) + 1) * x⌋ = (((p : ℕ) : ℤ)) := by
        have h0 : 0 ≤ ((N : ℝ) + 1) * x := mul_nonneg hN.le hx01.1
        rw [← Int.natCast_floor_eq_floor h0, hfloor p x hx]
      have hfr : Int.fract (((N : ℝ) + 1) * x) = ((N : ℝ) + 1) * x - ((p : ℕ) : ℝ) := by
        rw [← Int.self_sub_floor, hfl]
        push_cast
        ring
      simp only [shuffle, hg, hfr, hc]
      field_simp
      ring
    rw [Measure.map_congr hae]
    have hpre : (fun x => x + c) ⁻¹' I (e p) = I p := by
      ext x
      simp only [mem_preimage, hI, mem_Ico, hc]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · rw [div_le_iff₀ hN] at h1 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne'] at h1
          linarith
        · rw [lt_div_iff₀ hN] at h2 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne'] at h2
          linarith
      · rintro ⟨h1, h2⟩
        constructor
        · rw [div_le_iff₀ hN] at h1 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne']
          linarith
        · rw [lt_div_iff₀ hN] at h2 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne']
          linarith
    have := (measurePreserving_add_right volume c).restrict_preimage (hmeas (e p))
    rw [hpre] at this
    exact this.map_eq
  simp_rw [hpiece]
  exact Measure.sum_comp_equiv e (fun q => volume.restrict (I q))

/-- The product of two uniform interval measures is area restricted to the unit square. -/
lemma unitI_prod_eq :
    unitMeasure.prod unitMeasure = volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := by
  rw [unitMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- The absolute integral over any cut rectangle is at most the `L¹` norm on the unit square. -/
lemma abs_setIntegral_le_integral_abs {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (unitMeasure.prod unitMeasure)) (q : CutPair) :
    |∫ z in q.1.1 ×ˢ q.1.2, f z| ≤ ∫ p, |f p| ∂(unitMeasure.prod unitMeasure) := by
  rw [unitI_prod_eq] at hf ⊢
  calc |∫ z in q.1.1 ×ˢ q.1.2, f z| ≤ ∫ z in q.1.1 ×ˢ q.1.2, |f z| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc 0 1, |f z| :=
        setIntegral_mono_set hf.abs (ae_of_all _ fun _ => abs_nonneg _)
          (Eventually.of_forall fun z hz => prod_mono q.2.2.2.1 q.2.2.2.2 hz)

end MathlibExt.Combinatorics.SimpleGraph.GraphLimits.IntervalGrid
