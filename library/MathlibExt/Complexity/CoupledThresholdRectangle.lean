/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Set MeasureTheory

private lemma nestedDiff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B : Set Ω} (ha : MeasurableSet A) (ab : A ⊆ B) (C : Set Ω) (hc : MeasurableSet C) :
    μ.real (B∩C)-μ.real (A∩C)=μ.real ((B\A)∩C) := by
  have sub : A∩C ⊆ B∩C := inter_subset_inter_left _ ab
  rw [← measureReal_sdiff sub (ha.inter hc)]; congr 1; ext x
  change ((x∈B ∧ x∈C) ∧ ¬(x∈A ∧ x∈C)) ↔ ((x∈B ∧ x∉A) ∧ x∈C); tauto

/-- **Rectangle mass is the mixed increment of a joint threshold probability.**
For a coupling of two uniform ranks write $C(u,v)=P[X\le u,Y\le v]$ on the closed unit
square. Between nested threshold pairs the mixed difference equals the probability of the
open-left, closed-right rectangle. This is at most either side length. Moving just one
threshold changes the probability by at most its displacement, and moving both costs at
most the sum of the displacements. Dependence between the ranks is unrestricted.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.19(e), p. 374, which asks for the coordinatewise Lipschitz
bound for the Gaussian quadrant probability parametrized by marginal masses. The exact rectangle
increment, the tighter one-coordinate increment bounds, and the Lipschitz conclusion for
arbitrary uniform-marginal couplings are proved here. Gaussian dependence is not necessary. -/
theorem coupled_threshold_rectangle (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hx : ∀ u ∈ Icc (0 : ℝ) 1, μ.real (Prod.fst ⁻¹' Iic u) = u)
    (hy : ∀ v ∈ Icc (0 : ℝ) 1, μ.real (Prod.snd ⁻¹' Iic v) = v) :
    let C := fun u v : ℝ => μ.real (Iic u ×ˢ Iic v)
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      u≤a → v≤b → let D := C a b-C u b-(C a v-C u v)
      D=μ.real (Ioc u a ×ˢ Ioc v b) ∧ D∈Icc 0 (min (a-u) (b-v))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        |C a b-C u v| ≤ |a-u|+|b-v| := by
  intro C; let X (t : ℝ) := (Prod.fst ⁻¹' Iic t : Set (ℝ × ℝ))
  let Y (t : ℝ) := (Prod.snd ⁻¹' Iic t : Set (ℝ × ℝ))
  have xm t : MeasurableSet (X t) := measurable_fst measurableSet_Iic
  have ym t : MeasurableSet (Y t) := measurable_snd measurableSet_Iic
  have xi : Monotone X := fun _ _ h => preimage_mono (Iic_subset_Iic.mpr h)
  have yi : Monotone Y := fun _ _ h => preimage_mono (Iic_subset_Iic.mpr h)
  have form u v : C u v=μ.real (X u∩Y v) := rfl
  have dx {u a : ℝ} (h : u≤a) v : C a v-C u v=μ.real ((X a\X u)∩Y v) :=
    nestedDiff μ (xm u) (xi h) _ (ym v)
  have dy {v b : ℝ} (h : v≤b) u : C u b-C u v=μ.real ((Y b\Y v)∩X u) := by
    simpa only [form,inter_comm] using nestedDiff μ (ym v) (yi h) (X u) (xm u)
  have xl {u a} (hu : u∈Icc (0 : ℝ) 1) (ha : a∈Icc (0 : ℝ) 1) (h : u≤a) :
      μ.real (X a\X u)=a-u := by rw [measureReal_sdiff (xi h) (xm u),hx a ha,hx u hu]
  have yl {v b} (hv : v∈Icc (0 : ℝ) 1) (hb : b∈Icc (0 : ℝ) 1) (h : v≤b) :
      μ.real (Y b\Y v)=b-v := by rw [measureReal_sdiff (yi h) (ym v),hy b hb,hy v hv]
  constructor
  · intro u hu a ha v hv b hb h k D
    have id : D=μ.real ((Y b\Y v)∩(X a\X u)) := by
      dsimp only [D]; rw [dx h,dx h,inter_comm _ (Y b),inter_comm _ (Y v)]
      exact nestedDiff μ (ym v) (yi k) _ ((xm a).diff (xm u))
    rw [id]; refine ⟨?_,measureReal_nonneg,le_min ?_ ?_⟩
    · congr 1; ext z; simp [X,Y]; tauto
    · exact (measureReal_mono inter_subset_right).trans_eq (xl hu ha h)
    · exact (measureReal_mono inter_subset_left).trans_eq (yl hv hb k)
  · intro u hu a ha v hv b hb
    have x {u a} (hu : u∈Icc (0 : ℝ) 1) (ha : a∈Icc (0 : ℝ) 1) (h : u≤a) t :
        |C a t-C u t|≤|a-u| := by
      rw [dx h,abs_of_nonneg measureReal_nonneg,abs_of_nonneg (sub_nonneg.mpr h)]
      exact (measureReal_mono inter_subset_left).trans_eq (xl hu ha h)
    have y {v b} (hv : v∈Icc (0 : ℝ) 1) (hb : b∈Icc (0 : ℝ) 1) (h : v≤b) t :
        |C t b-C t v|≤|b-v| := by
      rw [dy h,abs_of_nonneg measureReal_nonneg,abs_of_nonneg (sub_nonneg.mpr h)]
      exact (measureReal_mono inter_subset_left).trans_eq (yl hv hb h)
    apply (abs_sub_le _ (C u b) _).trans; apply add_le_add
    · rcases le_total u a with h|h
      · exact x hu ha h b
      · simpa only [abs_sub_comm] using x ha hu h b
    · rcases le_total v b with h|h
      · exact y hv hb h u
      · simpa only [abs_sub_comm] using y hb hv h u

end MathlibExt.Complexity
