/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.IndependentGoodsRevenue

/-!
# Finite-support specialization of the Hart–Nisan inequality

The bound of Hart and Nisan, [arXiv:1204.1846v2](https://arxiv.org/abs/1204.1846v2),
Theorem 1, for mechanisms whose IC and IR constraints hold only on the product of two finite
sets of values. The reduction to `IndependentGoodsRevenue` is this file's own: such a rule
extends to a measurable rule on all values by offering its finite menu and opting out,
choosing a best menu item off the finite product and keeping the original choices on it
(ties included).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MechanismDesign

private theorem exists_measurable_maximizer {V A : Type*} [MeasurableSpace V] [MeasurableSpace A]
    [DecidableEq A] (u : V → A → ℝ) (hu : Measurable (Function.uncurry u)) (d : A) (s : Finset A) :
    ∃ f : V → A, Measurable f ∧ (∀ x, f x ∈ insert d s) ∧
      ∀ x a, a ∈ insert d s → u x a ≤ u x (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => d, measurable_const, by simp, ?_⟩
    intro x a ha
    have : a = d := by simpa using ha
    subst a
    exact le_rfl
  | @insert a s _ ih =>
    obtain ⟨f, hf, hfmem, hfmax⟩ := ih
    let C : Set V := {x | u x (f x) ≤ u x a}
    let g : V → A := C.piecewise (fun _ => a) f
    have hc : MeasurableSet C := measurableSet_le
      (hu.comp (measurable_id.prodMk hf)) (hu.comp (measurable_id.prodMk measurable_const))
    refine ⟨g, measurable_const.piecewise hc hf, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ C
      · simp [g, hx]
      · simp only [g, piecewise_eq_of_notMem C _ _ hx]
        rw [Finset.insert_comm]
        exact Finset.mem_insert_of_mem (hfmem x)
    · intro x b hb
      rw [Finset.insert_comm] at hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · by_cases hx : x ∈ C
        · rw [show g x = b from piecewise_eq_of_mem C _ f hx]
        · rw [show g x = f x from piecewise_eq_of_notMem C _ f hx]
          exact (lt_of_not_ge hx).le
      · by_cases hx : x ∈ C
        · rw [show g x = a from piecewise_eq_of_mem C _ f hx]
          exact (hfmax x b hb).trans hx
        · rw [show g x = f x from piecewise_eq_of_notMem C _ f hx]
          exact hfmax x b hb

private theorem exists_extension {V A ι : Type*} [MeasurableSpace V] [MeasurableSpace A]
    [MeasurableSingletonClass V] [MeasurableSpace ι] [Finite ι] {v : V → A → ℝ}
    (e : ι ↪ V) (M : MeasurableSellingMechanism (fun i => v (e i)))
    (hv : Measurable (Function.uncurry v)) (a₀ : A) (h₀ : ∀ x, v x a₀ = 0) :
    ∃ N : MeasurableSellingMechanism v, ∀ i, N.payment (e i) = M.payment i := by
  classical
  have := Fintype.ofFinite ι
  let outcome (i : ι) : A × ℝ := (M.alloc i, M.payment i)
  let d : A × ℝ := (a₀, 0)
  let s := Finset.univ.image outcome
  let u (x : V) (o : A × ℝ) := v x o.1 - o.2
  have hu : Measurable (Function.uncurry u) :=
    (hv.comp (measurable_fst.prodMk measurable_snd.fst)).sub measurable_snd.snd
  obtain ⟨f, hf, hfm, hfu⟩ := exists_measurable_maximizer u hu d s
  let F (x : V) := if h : x ∈ range e then outcome (Classical.choose h) else f x
  have hF : Measurable F := by
    apply measurable_of_measurable_on_compl_finite (range e) (finite_range e)
    have H := hf.comp (measurable_subtype_coe (p := (· ∈ (range e)ᶜ)))
    convert H using 1
    funext x
    exact dite_eq_right x.property
  have hmem (i : ι) : outcome i ∈ insert d s :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hFe (i : ι) : F (e i) = outcome i := by
    have h : e i ∈ range e := mem_range_self i
    simp only [F, dite_eq_left h]
    exact congrArg outcome (e.injective (Classical.choose_spec h))
  have hFm (x : V) : F x ∈ insert d s := by
    by_cases hx : x ∈ range e
    · simpa only [F, dite_eq_left hx] using hmem (Classical.choose hx)
    · simpa only [F, dite_eq_right hx] using hfm x
  have hFu (x : V) (o : A × ℝ) (ho : o ∈ insert d s) : u x o ≤ u x (F x) := by
    by_cases hx : x ∈ range e
    · obtain ⟨i, rfl⟩ := hx
      rw [hFe]
      rcases Finset.mem_insert.mp ho with rfl | ho
      · simpa only [u, d, h₀, sub_zero] using M.ir i
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ho
        exact M.dsic i j
    · simpa only [F, dite_eq_right hx] using hfu x o ho
  let N : MeasurableSellingMechanism v :=
    ⟨fun x => (F x).1, fun x => (F x).2, hF.fst, hF.snd,
      fun x r => hFu x (F r) (hFm r), fun x => by
        simpa only [u, d, h₀, sub_zero] using hFu x d (Finset.mem_insert_self d s)⟩
  exact ⟨N, fun i => congrArg Prod.snd (hFe i)⟩

/-- For finite sets `s` and `t` of values and probability laws `μ` on `s` and `ν` on `t`, the
optimal revenue under `μ.prod ν` over mechanisms on `s × t`, which are IC and IR only on those
reports, is at most twice the separate revenue of the pushforwards of `μ` and `ν` to `ℝ≥0`. -/
theorem finite_optimalRevenue_prod_le_two_separateRevenue (s t : Finset ℝ≥0)
    (μ : Measure ↥s) (ν : Measure ↥t) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurableSellingMechanism.optimalRevenue
        (fun (z : ↥s × ↥t) => twoGoodValue (z.1, z.2)) (μ.prod ν) ≤
      2 * separateRevenue (μ.map Subtype.val) (ν.map Subtype.val) := by
  let e : (↥s × ↥t) ↪ (ℝ≥0 × ℝ≥0) :=
    ⟨fun z => (z.1, z.2), fun _ _ h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
  have he : Measurable e := measurable_fst.subtype_coe.prodMk measurable_snd.subtype_coe
  have hv : Measurable (Function.uncurry twoGoodValue) := by
    unfold Function.uncurry twoGoodValue
    exact (measurable_fst.fst.coe_nnreal_real.mul measurable_snd.fst.subtype_coe).add
      (measurable_fst.snd.coe_nnreal_real.mul measurable_snd.snd.subtype_coe)
  let a₀ : AllocationProbability := ⟨0, by simp⟩
  let : IsProbabilityMeasure (μ.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ν.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  refine iSup_le fun M => ?_
  obtain ⟨N, hN⟩ := exists_extension e M hv (a₀, a₀) (by simp [twoGoodValue, a₀])
  have hmap : (μ.map Subtype.val).prod (ν.map Subtype.val) = (μ.prod ν).map e :=
    Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe
  have hrev : M.positiveRevenue (μ.prod ν) =
      N.positiveRevenue ((μ.map Subtype.val).prod (ν.map Subtype.val)) := by
    rw [MeasurableSellingMechanism.positiveRevenue, MeasurableSellingMechanism.positiveRevenue,
      hmap, lintegral_map N.measurable_payment.ennreal_ofReal he]
    simp only [hN]
  rw [hrev]
  exact (le_iSup (fun M : MeasurableSellingMechanism twoGoodValue =>
    M.positiveRevenue ((μ.map Subtype.val).prod (ν.map Subtype.val))) N).trans
      (optimalRevenue_prod_le_two_separateRevenue _ _)

/-- For finite sets `s` and `t` of values and probability laws `μ` on `s` and `ν` on `t`, the
supremum of signed expected revenues under `μ.prod ν` of mechanisms on `s × t` is at most
twice the separate revenue of the pushforwards of `μ` and `ν` to `ℝ≥0`. -/
theorem finite_iSup_expectedRevenue_prod_le_two_separateRevenue (s t : Finset ℝ≥0)
    (μ : Measure ↥s) (ν : Measure ↥t) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (⨆ M : MeasurableSellingMechanism (fun (z : ↥s × ↥t) => twoGoodValue (z.1, z.2)),
      M.expectedRevenue (μ.prod ν)) ≤
      ((2 * separateRevenue (μ.map Subtype.val) (ν.map Subtype.val) : ℝ≥0∞) : EReal) := by
  refine iSup_le fun M => (M.expectedRevenue_le_positiveRevenue _).trans ?_
  rw [EReal.coe_ennreal_le_coe_ennreal_iff]
  have h := le_iSup (fun N : MeasurableSellingMechanism
    (fun (z : ↥s × ↥t) => twoGoodValue (z.1, z.2)) => N.positiveRevenue (μ.prod ν)) M
  exact h.trans (finite_optimalRevenue_prod_le_two_separateRevenue s t μ ν)

end MathlibExt.GameTheory.MechanismDesign
