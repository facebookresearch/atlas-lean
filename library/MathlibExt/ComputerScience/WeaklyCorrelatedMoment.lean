/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import MathlibExt.ComputerScience.BoundedDifferencesMoment
import MathlibExt.Probability.Concentration.McDiarmidPi

/-!
# Moment inequality for sums of weakly correlated functions

Let `μ i`, `i : Fin n`, be probability laws on a measurable space `𝓩`, let `M, β ≥ 0`, and let
`g i` be measurable functions of a sample `Z` from the product law `Measure.pi μ`, integrable
under it. Suppose that `|E[g i | Z i]| ≤ M` and `E[g i | Z j, j ≠ i] = 0` almost surely, and
that changing one coordinate `j ≠ i` changes `g i` by at most `β`. Then for every real `p ≥ 2`,
`‖∑ i, g i‖_p ≤ 12 √2 p n β ⌈log₂ n⌉ + 4 M √(p n)`.

## Main results

* `ProbabilityTheory.eLpNorm_sum_le_of_weakly_correlated`: the bound above; the
  extended-valued norm bound also asserts finiteness.

## Proof outline

Conditional expectations given a set of coordinates are written as partial integrals:
integrating out the coordinates in `T` replaces them by those of an independent sample, and
this resampling preserves the product law. The proof follows Bousquet, Klochkov and
Zhivotovskiy. For a level `l`, the block `B_l(i)` is the set of indices with the same quotient
by `2 ^ l` as `i`, and `g_i^l` is the partial integral of `g i` over `B_l(i) \ {i}`. Then
`g_i^0 = g i`, the top level `k = ⌈log₂ n⌉` gives `g_i^k = E[g i | Z i]`, and `g i` telescopes
into `E[g i | Z i]` plus the increments `g_i^l - g_i^(l+1)`, `l < k`.

* The variables `E[g i | Z i]` are independent and centred and are at most `M` in absolute
  value almost surely. After a change on a null set, their sum has bounded differences `2 M`,
  and the bounded differences moment inequality bounds its norm by `4 M √(p n)`.
* An increment of level `l` depends only on `Z i` and the coordinates outside `B_l(i)`, has
  mean zero in `Z i`, is bounded by `2 ^ (l + 1) β`, and has `p`-th moment at most
  `2 (√(2 ^ l p) β) ^ p` by McDiarmid's inequality on the sibling block. Conditionally on the
  coordinates outside a block, the increments of the block are independent, centred and
  bounded, and a Bernstein-type moment bound gives norm at most `4 p 2 ^ l β` for the block.
  The triangle inequality over the at most `n / 2 ^ l + 1` blocks gives `8 p n β` per level.

Together these give `8 p n β ⌈log₂ n⌉ + 4 M √(p n)`, which is at most the stated bound since
`8 ≤ 12 √2`. The source pads the sample to a power of two and bounds the blocks with the
Marcinkiewicz–Zygmund inequality. Here the last block of a level may be incomplete, and the
boundedness of the increments allows the elementary Bernstein-type argument instead.

## References

* [O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable
  Algorithms* (Theorem 4)][bousquet2020sharper]
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Resampling a set of coordinates -/

private theorem measurable_piecewise_prod {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (T : Finset (Fin n)) :
    Measurable (fun q : (Fin n → 𝓩) × (Fin n → 𝓩) => T.piecewise q.2 q.1) := by
  refine Measurable.of_eval (fun j => ?_)
  by_cases hj : j ∈ T
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hj]
    fun_prop
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hj]
    fun_prop

private theorem measurable_piecewise_left {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (T : Finset (Fin n)) (x : Fin n → 𝓩) :
    Measurable (fun y : Fin n → 𝓩 => T.piecewise y x) :=
  (measurable_piecewise_prod T).comp measurable_prodMk_left

/-- Replacing the coordinates in `T` of a sample by those of an independent sample gives a
sample with the same law. -/
private theorem measurePreserving_piecewise {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (T : Finset (Fin n)) :
    MeasurePreserving (fun q : (Fin n → 𝓩) × (Fin n → 𝓩) => T.piecewise q.2 q.1)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨measurable_piecewise_prod T, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_piecewise_prod T) (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (Fin n → 𝓩) × (Fin n → 𝓩) => T.piecewise q.2 q.1) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j => if j ∈ T then Set.univ else s j) ×ˢ
        Set.univ.pi (fun j => if j ∈ T then s j else Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · by_cases hj : j ∈ T
        · simp [hj]
        · simpa [hj, Finset.piecewise_eq_of_notMem _ _ _ hj] using h j
      · by_cases hj : j ∈ T
        · simpa [hj, Finset.piecewise_eq_of_mem _ _ _ hj] using h j
        · simp [hj]
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j ∈ T
      · simpa [hj, Finset.piecewise_eq_of_mem _ _ _ hj] using h2 j
      · simpa [hj, Finset.piecewise_eq_of_notMem _ _ _ hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases hj : j ∈ T <;> simp [hj]

private theorem integral_integral_piecewise {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (T : Finset (Fin n))
    {F : (Fin n → 𝓩) → ℝ} (hF : Integrable F (Measure.pi μ)) :
    ∫ x, ∫ y, F (T.piecewise y x) ∂Measure.pi μ ∂Measure.pi μ = ∫ x, F x ∂Measure.pi μ := by
  have hmp := measurePreserving_piecewise μ T
  rw [← integral_prod (fun q : (Fin n → 𝓩) × (Fin n → 𝓩) => F (T.piecewise q.2 q.1))
    (hmp.integrable_comp_of_integrable hF)]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)]

private theorem ae_ae_piecewise {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (T : Finset (Fin n))
    {q : (Fin n → 𝓩) → Prop} (h : ∀ᵐ x ∂Measure.pi μ, q x) :
    ∀ᵐ x ∂Measure.pi μ, ∀ᵐ y ∂Measure.pi μ, q (T.piecewise y x) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_piecewise μ T).quasiMeasurePreserving.ae h)

private theorem ae_integrable_piecewise {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (T : Finset (Fin n))
    {F : (Fin n → 𝓩) → ℝ} (hF : Integrable F (Measure.pi μ)) :
    ∀ᵐ x ∂Measure.pi μ, Integrable (fun y => F (T.piecewise y x)) (Measure.pi μ) :=
  ((measurePreserving_piecewise μ T).integrable_comp_of_integrable hF).prod_right_ae

private theorem integrable_integral_piecewise {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (T : Finset (Fin n))
    {F : (Fin n → 𝓩) → ℝ} (hF : Integrable F (Measure.pi μ)) :
    Integrable (fun x => ∫ y, F (T.piecewise y x) ∂Measure.pi μ) (Measure.pi μ) :=
  ((measurePreserving_piecewise μ T).integrable_comp_of_integrable hF).integral_prod_left

/-- The partial integral of `f` over the coordinates in `T`, the others being fixed. -/
private noncomputable def partialInt {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) (T : Finset (Fin n)) (f : (Fin n → 𝓩) → ℝ)
    (x : Fin n → 𝓩) : ℝ :=
  ∫ y, f (T.piecewise y x) ∂Measure.pi μ

private theorem measurable_partialInt {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (T : Finset (Fin n))
    {f : (Fin n → 𝓩) → ℝ} (hf : Measurable f) : Measurable (partialInt μ T f) :=
  ((hf.comp (measurable_piecewise_prod T)).stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi μ)).measurable

private theorem integrable_partialInt {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (T : Finset (Fin n))
    {f : (Fin n → 𝓩) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    Integrable (partialInt μ T f) (Measure.pi μ) :=
  ((measurePreserving_piecewise μ T).integrable_comp_of_integrable hf).integral_prod_left

private theorem integral_partialInt {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (T : Finset (Fin n))
    {f : (Fin n → 𝓩) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    ∫ x, partialInt μ T f x ∂Measure.pi μ = ∫ x, f x ∂Measure.pi μ :=
  integral_integral_piecewise μ T hf

private theorem partialInt_empty {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (f : (Fin n → 𝓩) → ℝ) :
    partialInt μ ∅ f = f := by
  funext x
  simp [partialInt]

private theorem partialInt_congr {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) (T : Finset (Fin n)) (f : (Fin n → 𝓩) → ℝ)
    {z z' : Fin n → 𝓩} (h : ∀ j ∉ T, z j = z' j) : partialInt μ T f z = partialInt μ T f z' := by
  have hz : ∀ y : Fin n → 𝓩, T.piecewise y z = T.piecewise y z' := fun y =>
    Finset.piecewise_congr T (fun _ _ => rfl) h
  simp only [partialInt, hz]

/-- Integrating out `T₂` and then `T₁` is integrating out `T₁ ∪ T₂`. -/
private theorem partialInt_partialInt {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (T₁ T₂ : Finset (Fin n))
    (f : (Fin n → 𝓩) → ℝ) (x : Fin n → 𝓩)
    (hx : Integrable (fun w => f ((T₁ ∪ T₂).piecewise w x)) (Measure.pi μ)) :
    partialInt μ T₁ (partialInt μ T₂ f) x = partialInt μ (T₁ ∪ T₂) f x := by
  have key : ∀ y y' : Fin n → 𝓩,
      T₂.piecewise y' (T₁.piecewise y x) = (T₁ ∪ T₂).piecewise (T₂.piecewise y' y) x := by
    intro y y'
    funext j
    by_cases h2 : j ∈ T₂
    · rw [Finset.piecewise_eq_of_mem _ _ _ h2,
        Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_union_right _ h2),
        Finset.piecewise_eq_of_mem _ _ _ h2]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ h2]
      by_cases h1 : j ∈ T₁
      · rw [Finset.piecewise_eq_of_mem _ _ _ h1,
          Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_union_left _ h1),
          Finset.piecewise_eq_of_notMem _ _ _ h2]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ h1,
          Finset.piecewise_eq_of_notMem _ _ _ (by simp [h1, h2])]
  have h := integral_integral_piecewise μ T₂ hx
  simp only [partialInt, key]
  exact h

/-! ### Bounded differences -/

private theorem abs_sub_le_card_mul_of_eqOn {n : ℕ} {𝓩 : Type*} {G : (Fin n → 𝓩) → ℝ}
    {i : Fin n} {β : ℝ}
    (hG : ∀ j : Fin n, j ≠ i → ∀ x y, |G (Function.update x j y) - G x| ≤ β)
    (D : Finset (Fin n)) (hiD : i ∉ D) {a b : Fin n → 𝓩} (hab : ∀ j ∉ D, a j = b j) :
    |G a - G b| ≤ D.card * β := by
  have hfc : ∀ (w : Fin n → 𝓩) (j : Fin n) (v : 𝓩),
      |G (D.piecewise (Function.update w j v) b) - G (D.piecewise w b)| ≤
        if j ∈ D then β else 0 := by
    intro w j v
    by_cases hj : j ∈ D
    · rw [ite_eq_left hj, ← Finset.update_piecewise_of_mem _ _ _ hj]
      exact hG j (fun h => hiD (h ▸ hj)) _ _
    · rw [ite_eq_right hj, Finset.piecewise_congr D
        (fun k hk => Function.update_of_ne (fun h : k = j => hj (h ▸ hk)) _ _)
        (fun _ _ => rfl)]
      simp
  have h := abs_sub_le_sum_of_bounded_differences (Ω := fun _ => 𝓩)
    (f := fun w => G (D.piecewise w b)) hfc a b
  have ha : D.piecewise a b = a :=
    funext fun j => by by_cases hj : j ∈ D <;> simp [hj, hab j]
  simp only [ha, Finset.piecewise_same] at h
  rwa [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at h

private theorem integrable_of_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → ℝ} (hF : Measurable F) (c C : ℝ)
    (h : ∀ y, |F y - c| ≤ C) : Integrable F P :=
  Integrable.of_bound hF.aestronglyMeasurable (|c| + C) (Filter.Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    have h1 := h y
    have h2 := abs_sub_abs_le_abs_sub (F y) c
    linarith)

private theorem integrable_abs_rpow_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) {p : ℝ} (hp : 0 ≤ p) : Integrable (fun ω => |f ω| ^ p) P :=
  integrable_of_abs_sub_le (hf.abs.pow_const p) 0 (C ^ p) fun ω => by
    rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hC ω) hp

private theorem integrable_fiber {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] {G : (Fin n → 𝓩) → ℝ}
    (hGm : Measurable G) {i : Fin n} {β : ℝ}
    (hG : ∀ j : Fin n, j ≠ i → ∀ x y, |G (Function.update x j y) - G x| ≤ β)
    {T : Finset (Fin n)} (hiT : i ∉ T) (x : Fin n → 𝓩) :
    Integrable (fun y => G (T.piecewise y x)) (Measure.pi μ) :=
  integrable_of_abs_sub_le (hGm.comp (measurable_piecewise_left T x)) (G x) _ fun _ =>
    abs_sub_le_card_mul_of_eqOn hG T hiT fun _ hj => Finset.piecewise_eq_of_notMem _ _ _ hj

private theorem abs_partialInt_sub_partialInt_le {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] {G : (Fin n → 𝓩) → ℝ}
    (hGm : Measurable G) {i : Fin n} {β : ℝ}
    (hG : ∀ j : Fin n, j ≠ i → ∀ x y, |G (Function.update x j y) - G x| ≤ β)
    {T₁ T₂ : Finset (Fin n)} (h₁ : i ∉ T₁) (h₂ : i ∉ T₂) {z₁ z₂ : Fin n → 𝓩}
    (D : Finset (Fin n)) (hiD : i ∉ D)
    (hD : ∀ y : Fin n → 𝓩, ∀ k ∉ D, T₁.piecewise y z₁ k = T₂.piecewise y z₂ k) :
    |partialInt μ T₁ G z₁ - partialInt μ T₂ G z₂| ≤ D.card * β := by
  unfold partialInt
  rw [← integral_sub (integrable_fiber μ hGm hG h₁ z₁) (integrable_fiber μ hGm hG h₂ z₂)]
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi μ) (C := D.card * β)
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact abs_sub_le_card_mul_of_eqOn hG D hiD (hD y))
  simpa [probReal_univ] using h

/-- Partial integrals keep the bounded differences. -/
private theorem abs_partialInt_update_sub_le {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] {G : (Fin n → 𝓩) → ℝ}
    (hGm : Measurable G) {i : Fin n} {β : ℝ}
    (hG : ∀ j : Fin n, j ≠ i → ∀ x y, |G (Function.update x j y) - G x| ≤ β)
    {T : Finset (Fin n)} (hiT : i ∉ T) (j : Fin n) (hji : j ≠ i) (z : Fin n → 𝓩) (v : 𝓩) :
    |partialInt μ T G (Function.update z j v) - partialInt μ T G z| ≤ β := by
  have h := abs_partialInt_sub_partialInt_le μ hGm hG hiT hiT {j} (by simpa using hji.symm)
    (z₁ := Function.update z j v) (z₂ := z) fun y k hk => by
      by_cases hkT : k ∈ T
      · simp [hkT]
      · simp [hkT, Function.update_of_ne (by simpa using hk)]
  simpa using h

private theorem abs_partialInt_sub_partialInt_le_of_subset {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] {G : (Fin n → 𝓩) → ℝ}
    (hGm : Measurable G) {i : Fin n} {β : ℝ}
    (hG : ∀ j : Fin n, j ≠ i → ∀ x y, |G (Function.update x j y) - G x| ≤ β)
    {T T' : Finset (Fin n)} (hTT' : T ⊆ T') (hiT' : i ∉ T') (z : Fin n → 𝓩) :
    |partialInt μ T G z - partialInt μ T' G z| ≤ (T' \ T).card * β :=
  abs_partialInt_sub_partialInt_le μ hGm hG (fun h => hiT' (hTT' h)) hiT' (T' \ T)
    (fun h => hiT' (Finset.sdiff_subset h)) fun y k hk => by
      by_cases hkT : k ∈ T
      · simp [hkT, hTT' hkT]
      · have hkT' : k ∉ T' := fun h => hk (Finset.mem_sdiff.mpr ⟨h, hkT⟩)
        simp [hkT, hkT']

/-! ### Conditional expectations as partial integrals -/

private theorem partialInt_ae_eq_condExp {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)]
    {m : MeasurableSpace (Fin n → 𝓩)} (hm : m ≤ MeasurableSpace.pi) (T : Finset (Fin n))
    {f : (Fin n → 𝓩) → ℝ} (hfi : Integrable f (Measure.pi μ))
    (hmeas : StronglyMeasurable[m] (partialInt μ T f))
    (hset : ∀ s, MeasurableSet[m] s → ∀ x y, T.piecewise y x ∈ s ↔ x ∈ s) :
    partialInt μ T f =ᵐ[Measure.pi μ] (Measure.pi μ)[f|m] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hfi
    (fun s _ _ => (integrable_partialInt μ T hfi).integrableOn) (fun s hs _ => ?_)
    hmeas.aestronglyMeasurable
  rw [← integral_indicator (hm s hs), ← integral_indicator (hm s hs)]
  have hind : s.indicator (partialInt μ T f) =
      fun x => ∫ y, s.indicator f (T.piecewise y x) ∂Measure.pi μ := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      exact (Set.indicator_of_mem ((hset s hs x y).mpr hx) f).symm
    · rw [Set.indicator_of_notMem hx]
      symm
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      exact Set.indicator_of_notMem (fun h => hx ((hset s hs x y).mp h)) f
  rw [hind, integral_integral_piecewise μ T (hfi.indicator (hm s hs))]

private theorem partialInt_erase_eq {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) (i : Fin n) (f : (Fin n → 𝓩) → ℝ) (x : Fin n → 𝓩) :
    partialInt μ (Finset.univ.erase i) f x = ∫ y, f (Function.update y i (x i)) ∂Measure.pi μ := by
  have hupd : ∀ y : Fin n → 𝓩, (Finset.univ.erase i).piecewise y x =
      Function.update y i (x i) := by
    intro y
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  simp only [partialInt, hupd]

private theorem measurable_integral_update {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    {f : (Fin n → 𝓩) → ℝ} (hf : Measurable f) :
    Measurable (fun v : 𝓩 => ∫ y, f (Function.update y i v) ∂Measure.pi μ) :=
  ((hf.comp (measurable_update' (a := i))).comp
    (measurable_snd.prodMk measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable

private theorem partialInt_ae_eq_condExp_coord {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    {f : (Fin n → 𝓩) → ℝ} (hf : Measurable f) (hfi : Integrable f (Measure.pi μ)) :
    partialInt μ (Finset.univ.erase i) f =ᵐ[Measure.pi μ]
      condExp (MeasurableSpace.comap (fun z : Fin n → 𝓩 => z i) inferInstance)
        (Measure.pi μ) f := by
  have hfun : partialInt μ (Finset.univ.erase i) f =
      (fun v : 𝓩 => ∫ y, f (Function.update y i v) ∂Measure.pi μ) ∘
        (fun z : Fin n → 𝓩 => z i) :=
    funext fun x => partialInt_erase_eq μ i f x
  refine partialInt_ae_eq_condExp μ (Measurable.comap_le (measurable_pi_apply i)) _ hfi ?_ ?_
  · rw [hfun]
    exact ((measurable_integral_update μ i hf).comp (comap_measurable _)).stronglyMeasurable
  · intro s hs x y
    obtain ⟨s', _, rfl⟩ := hs
    simp [Set.mem_preimage]

private theorem partialInt_ae_eq_condExp_compl {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    {f : (Fin n → 𝓩) → ℝ} (hf : Measurable f) (hfi : Integrable f (Measure.pi μ)) :
    partialInt μ {i} f =ᵐ[Measure.pi μ]
      condExp (MeasurableSpace.comap
        (fun z : Fin n → 𝓩 => fun j : {j : Fin n // j ≠ i} => z j) inferInstance)
        (Measure.pi μ) f := by
  set E : ({j : Fin n // j ≠ i} → 𝓩) × (Fin n → 𝓩) → (Fin n → 𝓩) :=
    fun q j => if h : j = i then q.2 i else q.1 ⟨j, h⟩ with hE
  have hEm : Measurable E := by
    refine Measurable.of_eval (fun j => ?_)
    by_cases h : j = i
    · simp only [hE, h, dite_true]
      fun_prop
    · simp only [hE, h, dite_false]
      fun_prop
  have hψ : Measurable (fun w => ∫ y, f (E (w, y)) ∂Measure.pi μ) :=
    (hf.comp hEm).stronglyMeasurable.integral_prod_right'.measurable
  have hfun : partialInt μ {i} f = (fun w => ∫ y, f (E (w, y)) ∂Measure.pi μ) ∘
      (fun z : Fin n → 𝓩 => fun j : {j : Fin n // j ≠ i} => z j) := by
    funext x
    simp only [partialInt, Function.comp]
    congr 1
    funext y
    congr 1
    funext j
    by_cases h : j = i
    · subst h
      simp [hE]
    · simp [hE, h]
  refine partialInt_ae_eq_condExp μ (Measurable.comap_le (by fun_prop)) _ hfi ?_ ?_
  · rw [hfun]
    exact (hψ.comp (comap_measurable _)).stronglyMeasurable
  · intro s hs x y
    obtain ⟨s', _, rfl⟩ := hs
    have hR : (fun j : {j : Fin n // j ≠ i} => ({i} : Finset (Fin n)).piecewise y x j) =
        fun j : {j : Fin n // j ≠ i} => x j := by
      funext j
      exact Finset.piecewise_eq_of_notMem _ _ _ (by simpa using j.2)
    simp only [Set.mem_preimage, hR]

/-! ### Centring -/

private theorem partialInt_singleton_partialInt_ae_eq_zero {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    {f : (Fin n → 𝓩) → ℝ} (hfi : Integrable f (Measure.pi μ))
    (h0 : partialInt μ {i} f =ᵐ[Measure.pi μ] 0) (T : Finset (Fin n)) :
    partialInt μ {i} (partialInt μ T f) =ᵐ[Measure.pi μ] 0 := by
  have h1 := ae_integrable_piecewise μ ({i} ∪ T) hfi
  have h2 := ae_ae_piecewise μ T h0
  filter_upwards [h1, h2] with x hx1 hx2
  have hx1' : Integrable (fun w => f ((T ∪ {i}).piecewise w x)) (Measure.pi μ) := by
    rwa [Finset.union_comm]
  rw [Pi.zero_apply, partialInt_partialInt μ {i} T f x hx1, Finset.union_comm,
    ← partialInt_partialInt μ T {i} f x hx1']
  exact integral_eq_zero_of_ae hx2

private theorem partialInt_singleton_sub_ae_eq_zero {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    {f : (Fin n → 𝓩) → ℝ} (hfi : Integrable f (Measure.pi μ))
    (h0 : partialInt μ {i} f =ᵐ[Measure.pi μ] 0) (T T' : Finset (Fin n)) :
    partialInt μ {i} (fun x => partialInt μ T f x - partialInt μ T' f x) =ᵐ[Measure.pi μ] 0 := by
  filter_upwards [partialInt_singleton_partialInt_ae_eq_zero μ i hfi h0 T,
    partialInt_singleton_partialInt_ae_eq_zero μ i hfi h0 T',
    ae_integrable_piecewise μ {i} (integrable_partialInt μ T hfi),
    ae_integrable_piecewise μ {i} (integrable_partialInt μ T' hfi)] with x h1 h2 h3 h4
  have e1 : ∫ y, partialInt μ T f (({i} : Finset (Fin n)).piecewise y x) ∂Measure.pi μ = 0 := h1
  have e2 : ∫ y, partialInt μ T' f (({i} : Finset (Fin n)).piecewise y x) ∂Measure.pi μ = 0 := h2
  change ∫ y, (partialInt μ T f (({i} : Finset (Fin n)).piecewise y x) -
    partialInt μ T' f (({i} : Finset (Fin n)).piecewise y x)) ∂Measure.pi μ = 0
  rw [integral_sub h3 h4, e1, e2, sub_zero]

/-! ### Moments from exponential moments -/

private theorem abs_rpow_le_exp_add_exp {x t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    |x| ^ p ≤ (p / t) ^ p * Real.exp (-p) * (Real.exp (t * x) + Real.exp ((-t) * x)) := by
  have hpt : 0 < p / t := div_pos hp ht
  set u := t * |x| / p with hu
  have hu0 : 0 ≤ u := by positivity
  have hx : |x| = p / t * u := by
    rw [hu]
    field_simp
  have hup : u ^ p ≤ Real.exp (p * (u - 1)) := by
    rcases hu0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hp.ne']
      exact (Real.exp_pos _).le
    · rw [Real.rpow_def_of_pos h, mul_comm]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hp.le)
  have hexp : Real.exp (p * (u - 1)) = Real.exp (-p) * Real.exp (t * |x|) := by
    rw [← Real.exp_add]
    congr 1
    rw [hu]
    field_simp
    ring
  have habs : Real.exp (t * |x|) ≤ Real.exp (t * x) + Real.exp ((-t) * x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      linarith [Real.exp_pos ((-t) * x)]
    · rw [abs_of_nonpos h, show t * -x = (-t) * x by ring]
      linarith [Real.exp_pos (t * x)]
  calc |x| ^ p = (p / t) ^ p * u ^ p := by rw [hx, Real.mul_rpow hpt.le hu0]
    _ ≤ (p / t) ^ p * (Real.exp (-p) * Real.exp (t * |x|)) := by
        rw [← hexp]
        exact mul_le_mul_of_nonneg_left hup (by positivity)
    _ ≤ (p / t) ^ p * Real.exp (-p) * (Real.exp (t * x) + Real.exp ((-t) * x)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left habs (by positivity)

/-- If `E exp (t Y)` and `E exp (-t Y)` are at most `exp p`, then `E |Y| ^ p ≤ 2 (p / t) ^ p`. -/
private theorem integral_abs_rpow_le_of_mgf_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {t p : ℝ} (ht : 0 < t) (hp : 0 < p)
    (hYp : Integrable (fun ω => |Y ω| ^ p) P)
    (h1 : Integrable (fun ω => Real.exp (t * Y ω)) P)
    (h2 : Integrable (fun ω => Real.exp ((-t) * Y ω)) P)
    (hm1 : mgf Y P t ≤ Real.exp p) (hm2 : mgf Y P (-t) ≤ Real.exp p) :
    ∫ ω, |Y ω| ^ p ∂P ≤ 2 * (p / t) ^ p := by
  calc ∫ ω, |Y ω| ^ p ∂P
      ≤ ∫ ω, (p / t) ^ p * Real.exp (-p) *
          (Real.exp (t * Y ω) + Real.exp ((-t) * Y ω)) ∂P :=
        integral_mono hYp ((h1.add h2).const_mul _) fun ω => abs_rpow_le_exp_add_exp ht hp
    _ = (p / t) ^ p * Real.exp (-p) * (mgf Y P t + mgf Y P (-t)) := by
        rw [integral_const_mul, integral_add h1 h2]
        rfl
    _ ≤ (p / t) ^ p * Real.exp (-p) * (Real.exp p + Real.exp p) := by gcongr
    _ = 2 * (p / t) ^ p := by
        rw [mul_assoc, mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        ring

/-- Moments of a sub-Gaussian variable with variance proxy `c`. -/
private theorem integral_abs_rpow_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {c : NNReal}
    (hX : HasSubgaussianMGF X c P) {p : ℝ} (hp : 0 < p)
    (hXp : Integrable (fun ω => |X ω| ^ p) P) :
    ∫ ω, |X ω| ^ p ∂P ≤ 2 * Real.sqrt (c * p) ^ p := by
  by_cases hc : c = 0
  · subst hc
    have h0 := hX.ae_eq_zero_of_hasSubgaussianMGF_zero
    rw [integral_eq_zero_of_ae (h0.mono fun ω h => by simp [h, Real.zero_rpow hp.ne'])]
    positivity
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    set t := Real.sqrt (p / c) with ht_def
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hp hc')
    have ht2 : t ^ 2 = p / c := Real.sq_sqrt (div_pos hp hc').le
    have htc : (c : ℝ) * t ^ 2 / 2 ≤ p := by
      rw [ht2]
      field_simp
      linarith
    have hm1 : mgf X P t ≤ Real.exp p := (hX.mgf_le t).trans (Real.exp_le_exp.mpr htc)
    have hm2 : mgf X P (-t) ≤ Real.exp p :=
      (hX.mgf_le (-t)).trans (Real.exp_le_exp.mpr (by rwa [neg_sq]))
    have h := integral_abs_rpow_le_of_mgf_le ht hp hXp (hX.integrable_exp_mul t)
      (hX.integrable_exp_mul (-t)) hm1 hm2
    have hpt : p / t = Real.sqrt (c * p) := by
      rw [eq_comm, eq_div_iff ht.ne', ht_def, ← Real.sqrt_mul (by positivity),
        show (c : ℝ) * p * (p / c) = p ^ 2 by field_simp, Real.sqrt_sq hp.le]
    rwa [hpt] at h

/-! ### A Bernstein-type moment bound for independent bounded centred sums -/

private theorem integral_sq_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) {b : ℝ}
    (hXb : ∀ ω, |X ω| ≤ b) {p : ℝ} (hp : 2 ≤ p) :
    (∫ ω, X ω ^ 2 ∂P) ^ (p / 2) ≤ ∫ ω, |X ω| ^ p ∂P := by
  have hp2 : 0 ≤ p / 2 := by linarith
  have hsq : ∀ ω, X ω ^ 2 ≤ b ^ 2 := fun ω => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hXb ω) 2
  have hi1 : Integrable (fun ω => X ω ^ 2) P :=
    integrable_of_abs_sub_le (hXm.pow_const 2) 0 (b ^ 2) fun ω => by
      rw [sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact hsq ω
  have hi2 : Integrable ((fun x : ℝ => x ^ (p / 2)) ∘ fun ω => X ω ^ 2) P :=
    integrable_of_abs_sub_le ((hXm.pow_const 2).pow_const (p / 2)) 0 ((b ^ 2) ^ (p / 2))
      fun ω => by
        simp only [Function.comp, sub_zero]
        rw [abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
        exact Real.rpow_le_rpow (sq_nonneg _) (hsq ω) hp2
  have h := (convexOn_rpow (by linarith : (1 : ℝ) ≤ p / 2)).map_integral_le
    (Real.continuous_rpow_const hp2).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun ω => sq_nonneg (X ω)) hi1 hi2
  refine h.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
  simp only
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  norm_num
  ring_nf

private theorem mgf_le_exp_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) {b : ℝ}
    (hXb : ∀ ω, |X ω| ≤ b) (hX0 : ∫ ω, X ω ∂P = 0) {s : ℝ} (hs : |s| * b ≤ 1) :
    mgf X P s ≤ Real.exp (s ^ 2 * ∫ ω, X ω ^ 2 ∂P) := by
  have hXi : Integrable X P := integrable_of_abs_sub_le hXm 0 b (by simpa using hXb)
  have hX2i : Integrable (fun ω => X ω ^ 2) P :=
    integrable_of_abs_sub_le (hXm.pow_const 2) 0 (b ^ 2) fun ω => by
      rw [sub_zero, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hXb ω) 2
  have hsX : ∀ ω, |s * X ω| ≤ 1 := fun ω => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hXb ω) (abs_nonneg s)).trans hs
  have hexpi : Integrable (fun ω => Real.exp (s * X ω)) P :=
    integrable_of_abs_sub_le (hXm.const_mul s).exp 0 (Real.exp 1) fun ω => by
      rw [sub_zero, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hsX ω))
  have hpt : ∀ ω, Real.exp (s * X ω) ≤ 1 + s * X ω + s ^ 2 * X ω ^ 2 := by
    intro ω
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hsX ω))).2
    nlinarith [h]
  have i0 : Integrable (fun ω => s * X ω) P := hXi.const_mul s
  have i1 : Integrable (fun ω => 1 + s * X ω) P := (integrable_const 1).add i0
  have i2 : Integrable (fun ω => s ^ 2 * X ω ^ 2) P := hX2i.const_mul _
  calc mgf X P s = ∫ ω, Real.exp (s * X ω) ∂P := rfl
    _ ≤ ∫ ω, (1 + s * X ω + s ^ 2 * X ω ^ 2) ∂P := integral_mono hexpi (i1.add i2) hpt
    _ = 1 + s ^ 2 * ∫ ω, X ω ^ 2 ∂P := by
        rw [integral_add i1 i2, integral_add (integrable_const 1) i0, integral_const_mul,
          integral_const_mul, hX0]
        simp
    _ ≤ Real.exp (s ^ 2 * ∫ ω, X ω ^ 2 ∂P) := by
        linarith [Real.add_one_le_exp (s ^ 2 * ∫ ω, X ω ^ 2 ∂P)]

private theorem sqrt_mul_sum_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (A : Finset ι)
    {b : ℝ} (hXb : ∀ i ∈ A, ∀ ω, |X i ω| ≤ b) {p : ℝ} (hp : 2 ≤ p) :
    Real.sqrt (p * ∑ i ∈ A, ∫ ω, X i ω ^ 2 ∂P) ^ p ≤
      p ^ (p / 2) * ((A.card : ℝ) ^ (p / 2 - 1) * ∑ i ∈ A, ∫ ω, |X i ω| ^ p ∂P) := by
  have hp0 : 0 ≤ p := by linarith
  have hv : ∀ i ∈ A, 0 ≤ ∫ ω, X i ω ^ 2 ∂P := fun i _ =>
    integral_nonneg fun ω => sq_nonneg _
  have hV : 0 ≤ ∑ i ∈ A, ∫ ω, X i ω ^ 2 ∂P := Finset.sum_nonneg hv
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
    Real.mul_rpow hp0 hV]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg A (by linarith) hv).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
  exact integral_sq_rpow_le (hXm i) (hXb i hi) hp

/-- A Bernstein-type moment bound: for independent centred variables bounded by `b`,
`E |∑ X i| ^ p ≤ 2 (p b) ^ p + 2 p ^ (p / 2) |A| ^ (p / 2 - 1) ∑ E |X i| ^ p`. -/
private theorem integral_abs_sum_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hXm : ∀ i, Measurable (X i)) (A : Finset ι) {b : ℝ} (hb : 0 ≤ b)
    (hXb : ∀ i ∈ A, ∀ ω, |X i ω| ≤ b) (hX0 : ∀ i ∈ A, ∫ ω, X i ω ∂P = 0) {p : ℝ}
    (hp : 2 ≤ p) :
    ∫ ω, |∑ i ∈ A, X i ω| ^ p ∂P ≤
      2 * (p * b) ^ p + 2 * (p ^ (p / 2) *
        ((A.card : ℝ) ^ (p / 2 - 1) * ∑ i ∈ A, ∫ ω, |X i ω| ^ p ∂P)) := by
  have hp0 : 0 < p := by linarith
  set V := ∑ i ∈ A, ∫ ω, X i ω ^ 2 ∂P with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  set Y : Ω → ℝ := fun ω => ∑ i ∈ A, X i ω with hY
  have hYm : Measurable Y := Finset.measurable_fun_sum A fun i _ => hXm i
  have hYb : ∀ ω, |Y ω| ≤ A.card * b := fun ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using Finset.sum_le_card_nsmul A _ b fun i hi => hXb i hi ω)
  have hYp : Integrable (fun ω => |Y ω| ^ p) P :=
    integrable_abs_rpow_of_abs_le hYm hYb hp0.le
  have hexpi : ∀ s, Integrable (fun ω => Real.exp (s * Y ω)) P := fun s =>
    integrable_of_abs_sub_le (hYm.const_mul s).exp 0 (Real.exp (|s| * (A.card * b)))
      fun ω => by
        rw [sub_zero, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hYb ω) (abs_nonneg s)
  have hmgf : ∀ s, |s| * b ≤ 1 → mgf Y P s ≤ Real.exp (s ^ 2 * V) := by
    intro s hs
    have h := hind.mgf_sum hXm A (t := s)
    have hYeq : (∑ i ∈ A, X i) = Y := by
      funext ω
      simp [hY, Finset.sum_apply]
    rw [hYeq] at h
    rw [h, hV, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i hi =>
      mgf_le_exp_of_abs_le (hXm i) (hXb i hi) (hX0 i hi) hs
  have hmain : ∫ ω, |Y ω| ^ p ∂P ≤ 2 * (p * b) ^ p + 2 * Real.sqrt (p * V) ^ p := by
    rcases hb.eq_or_lt with hb0 | hbpos
    · have hY0 : ∀ ω, Y ω = 0 := fun ω => Finset.sum_eq_zero fun i hi =>
        abs_nonpos_iff.mp (hb0 ▸ hXb i hi ω)
      simp only [hY0, abs_zero, Real.zero_rpow hp0.ne', integral_zero]
      positivity
    · by_cases hVb : V ≤ p * b ^ 2
      · have ht : 0 < 1 / b := by positivity
        have hs1 : |1 / b| * b ≤ 1 := by
          rw [abs_of_pos ht, one_div_mul_cancel hbpos.ne']
        have hs2 : |-(1 / b)| * b ≤ 1 := by rwa [abs_neg]
        have hexp : (1 / b) ^ 2 * V ≤ p := by
          rw [div_pow, one_pow, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          exact hVb
        have h := integral_abs_rpow_le_of_mgf_le ht hp0 hYp (hexpi _) (hexpi _)
          ((hmgf _ hs1).trans (Real.exp_le_exp.mpr hexp))
          ((hmgf _ hs2).trans (Real.exp_le_exp.mpr (by rwa [neg_sq])))
        rw [div_div_eq_mul_div, div_one] at h
        have : 0 ≤ 2 * Real.sqrt (p * V) ^ p := by positivity
        linarith
      · replace hVb := not_le.mp hVb
        have hVpos : 0 < V := lt_of_le_of_lt (by positivity) hVb
        set t := Real.sqrt (p / V) with ht_def
        have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hp0 hVpos)
        have ht2 : t ^ 2 = p / V := Real.sq_sqrt (div_pos hp0 hVpos).le
        have htb : t * b ≤ 1 := by
          have h1 : (t * b) ^ 2 ≤ 1 := by
            rw [mul_pow, ht2, div_mul_eq_mul_div, div_le_one hVpos]
            linarith
          nlinarith [mul_pos ht hbpos]
        have hs1 : |t| * b ≤ 1 := by rwa [abs_of_pos ht]
        have hs2 : |-t| * b ≤ 1 := by rwa [abs_neg]
        have hexp : t ^ 2 * V ≤ p := by
          rw [ht2, div_mul_cancel₀ _ hVpos.ne']
        have h := integral_abs_rpow_le_of_mgf_le ht hp0 hYp (hexpi _) (hexpi _)
          ((hmgf _ hs1).trans (Real.exp_le_exp.mpr hexp))
          ((hmgf _ hs2).trans (Real.exp_le_exp.mpr (by rwa [neg_sq])))
        have hpt : p / t = Real.sqrt (p * V) := by
          rw [eq_comm, eq_div_iff ht.ne', ht_def, ← Real.sqrt_mul (by positivity),
            show p * V * (p / V) = p ^ 2 by field_simp, Real.sqrt_sq hp0.le]
        rw [hpt] at h
        have : 0 ≤ 2 * (p * b) ^ p := by positivity
        linarith
  have hvar := sqrt_mul_sum_rpow_le (P := P) hXm A hXb hp
  linarith

/-! ### Dyadic blocks -/

/-- The dyadic block of level `l` containing `i`: the indices with the same quotient by
`2 ^ l`. -/
private def dyadicBlock {n : ℕ} (l : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => j.val / 2 ^ l = i.val / 2 ^ l

private theorem mem_dyadicBlock {n : ℕ} {l : ℕ} {i j : Fin n} :
    j ∈ dyadicBlock l i ↔ j.val / 2 ^ l = i.val / 2 ^ l := by
  simp [dyadicBlock]

private theorem dyadicBlock_zero {n : ℕ} (i : Fin n) : dyadicBlock 0 i = {i} := by
  ext j
  simp [dyadicBlock, Fin.ext_iff]

private theorem dyadicBlock_subset_succ {n : ℕ} (l : ℕ) (i : Fin n) :
    dyadicBlock l i ⊆ dyadicBlock (l + 1) i := by
  intro j hj
  rw [mem_dyadicBlock] at hj ⊢
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hj]

private theorem dyadicBlock_eq_univ {n : ℕ} {l : ℕ} (hl : n ≤ 2 ^ l) (i : Fin n) :
    dyadicBlock l i = Finset.univ := by
  ext j
  simp only [mem_dyadicBlock, Finset.mem_univ, iff_true]
  rw [Nat.div_eq_of_lt (j.2.trans_le hl), Nat.div_eq_of_lt (i.2.trans_le hl)]

private theorem card_filter_div_le {n : ℕ} (l c : ℕ) :
    (Finset.univ.filter fun j : Fin n => j.val / 2 ^ l = c).card ≤ 2 ^ l := by
  have hpos : 0 < 2 ^ l := by positivity
  calc (Finset.univ.filter fun j : Fin n => j.val / 2 ^ l = c).card
      ≤ (Finset.Ico (c * 2 ^ l) (c * 2 ^ l + 2 ^ l)).card := by
        refine Finset.card_le_card_of_injOn (fun j => j.val) (fun j hj => ?_)
          (fun a _ b _ h => Fin.ext h)
        have hj' : j.val / 2 ^ l = c := by simpa using hj
        rw [Finset.mem_coe, Finset.mem_Ico, ← hj']
        exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hpos⟩
    _ = 2 ^ l := by simp

private theorem card_dyadicBlock_le {n : ℕ} (l : ℕ) (i : Fin n) : (dyadicBlock l i).card ≤ 2 ^ l :=
  card_filter_div_le l (i.val / 2 ^ l)

/-! ### The level increments -/

/-- The increment between the partial integrals of `G` over the other coordinates of the
blocks of levels `l` and `l + 1` containing `i`. -/
private noncomputable def levelIncrement {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) (G : (Fin n → 𝓩) → ℝ) (l : ℕ) (i : Fin n)
    (x : Fin n → 𝓩) : ℝ :=
  partialInt μ ((dyadicBlock l i).erase i) G x - partialInt μ ((dyadicBlock (l + 1) i).erase i) G x

private theorem measurable_levelIncrement {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] {G : (Fin n → 𝓩) → ℝ}
    (hGm : Measurable G) (l : ℕ) (i : Fin n) : Measurable (levelIncrement μ G l i) :=
  (measurable_partialInt μ _ hGm).sub (measurable_partialInt μ _ hGm)

private theorem abs_levelIncrement_le {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] {G : (Fin n → 𝓩) → ℝ}
    (hGm : Measurable G) {i : Fin n} {β : ℝ} (hβ : 0 ≤ β)
    (hG : ∀ j : Fin n, j ≠ i → ∀ x y, |G (Function.update x j y) - G x| ≤ β)
    (l : ℕ) (x : Fin n → 𝓩) : |levelIncrement μ G l i x| ≤ 2 ^ (l + 1) * β := by
  refine (abs_partialInt_sub_partialInt_le_of_subset μ hGm hG
    (Finset.erase_subset_erase i (dyadicBlock_subset_succ l i)) (Finset.notMem_erase i _) x).trans
    (mul_le_mul_of_nonneg_right ?_ hβ)
  have h : ((dyadicBlock (l + 1) i).erase i \ (dyadicBlock l i).erase i).card ≤ 2 ^ (l + 1) :=
    (Finset.card_le_card Finset.sdiff_subset).trans
      (Finset.card_erase_le.trans (card_dyadicBlock_le (l + 1) i))
  exact_mod_cast h

private theorem levelIncrement_congr {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) (G : (Fin n → 𝓩) → ℝ) (l : ℕ) (i : Fin n)
    {z z' : Fin n → 𝓩} (h : ∀ j, (j = i ∨ j ∉ dyadicBlock l i) → z j = z' j) :
    levelIncrement μ G l i z = levelIncrement μ G l i z' := by
  have hmem : ∀ (s : Finset (Fin n)) (j : Fin n), j ∉ s.erase i → j = i ∨ j ∉ s := by
    intro s j hj
    by_cases hji : j = i
    · exact Or.inl hji
    · exact Or.inr fun hs => hj (Finset.mem_erase.mpr ⟨hji, hs⟩)
  unfold levelIncrement
  rw [partialInt_congr μ _ G fun j hj => h j (hmem _ j hj),
    partialInt_congr μ _ G fun j hj => h j ((hmem _ j hj).imp_right fun hs hl =>
      hs (dyadicBlock_subset_succ l i hl))]

/-- Lᵖ bound for a level increment, from McDiarmid's inequality on the sibling block. -/
private theorem integral_abs_levelIncrement_rpow_le {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)] {G : (Fin n → 𝓩) → ℝ}
    (hGm : Measurable G) {i : Fin n} {β : ℝ} (hβ : 0 ≤ β)
    (hG : ∀ j : Fin n, j ≠ i → ∀ x y, |G (Function.update x j y) - G x| ≤ β)
    (l : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    ∫ x, |levelIncrement μ G l i x| ^ p ∂Measure.pi μ ≤ 2 * (Real.sqrt (2 ^ l * p) * β) ^ p := by
  have hp0 : 0 < p := by linarith
  set T := (dyadicBlock l i).erase i with hT
  set T' := (dyadicBlock (l + 1) i).erase i with hT'
  set S := T' \ T with hS
  have hTT' : T ⊆ T' := Finset.erase_subset_erase i (dyadicBlock_subset_succ l i)
  have hiT' : i ∉ T' := Finset.notMem_erase i _
  have hiT : i ∉ T := fun h => hiT' (hTT' h)
  have hiS : i ∉ S := fun h => hiT' (Finset.sdiff_subset h)
  have hST : S ∪ T = T' := Finset.sdiff_union_of_subset hTT'
  have hSc : (S.card : ℝ) ≤ 2 ^ (l + 1) := by
    have h : S.card ≤ 2 ^ (l + 1) :=
      (Finset.card_le_card Finset.sdiff_subset).trans
        (Finset.card_erase_le.trans (card_dyadicBlock_le (l + 1) i))
    exact_mod_cast h
  have hdlT : ∀ x, levelIncrement μ G l i x = partialInt μ T G x - partialInt μ T' G x :=
    fun x => rfl
  clear_value S T T'
  set u := partialInt μ T G with hu
  have hum : Measurable u := measurable_partialInt μ T hGm
  have hub : ∀ j : Fin n, j ≠ i → ∀ x y, |u (Function.update x j y) - u x| ≤ β :=
    fun j hj x y => abs_partialInt_update_sub_le μ hGm hG hiT j hj x y
  have hdl : ∀ x, levelIncrement μ G l i x = u x - partialInt μ S u x := by
    intro x
    have h := partialInt_partialInt μ S T G x (by rw [hST]; exact integrable_fiber μ hGm hG hiT' x)
    rw [hST] at h
    rw [hdlT, ← h]
  have hdlb : ∀ x, |levelIncrement μ G l i x| ≤ 2 ^ (l + 1) * β :=
    abs_levelIncrement_le μ hGm hβ hG l
  have hint : Integrable (fun x => |levelIncrement μ G l i x| ^ p) (Measure.pi μ) :=
    integrable_abs_rpow_of_abs_le (measurable_levelIncrement μ hGm l i) hdlb hp0.le
  have hbound : ∀ x, ∫ y, |levelIncrement μ G l i (S.piecewise y x)| ^ p ∂Measure.pi μ ≤
      2 * (Real.sqrt (2 ^ l * p) * β) ^ p := by
    intro x
    set F : (Fin n → 𝓩) → ℝ := fun y => u (S.piecewise y x) with hF
    have hFm : Measurable F := hum.comp (measurable_piecewise_left S x)
    set c : Fin n → NNReal := fun j => if j ∈ S then ⟨β, hβ⟩ else 0 with hc
    have hFc : ∀ y j v, |F (Function.update y j v) - F y| ≤ c j := by
      intro y j v
      by_cases hj : j ∈ S
      · simp only [hF, hc, hj]
        rw [← Finset.update_piecewise_of_mem _ _ _ hj]
        exact hub j (fun h => hiS (h ▸ hj)) _ _
      · simp only [hF, hc, hj]
        rw [Finset.piecewise_congr S
          (fun k hk => Function.update_of_ne (fun h : k = j => hj (h ▸ hk)) _ _)
          (fun _ _ => rfl)]
        simp
    have hsub := hasSubgaussianMGF_sub_integral_of_bounded_differences (Ω := fun _ => 𝓩)
      (μ := μ) hFm hFc
    have heq : ∀ y, levelIncrement μ G l i (S.piecewise y x) = F y - ∫ y', F y' ∂Measure.pi μ := by
      intro y
      rw [hdl, partialInt_congr μ S u (z := S.piecewise y x) (z' := x)
        (fun j hj => Finset.piecewise_eq_of_notMem _ _ _ hj)]
      rfl
    have hint' : Integrable (fun y => |F y - ∫ y', F y' ∂Measure.pi μ| ^ p)
        (Measure.pi μ) := by
      simp_rw [← heq]
      exact integrable_abs_rpow_of_abs_le
        ((measurable_levelIncrement μ hGm l i).comp (measurable_piecewise_left S x))
        (fun _ => hdlb _) hp0.le
    have h := integral_abs_rpow_le_of_hasSubgaussianMGF hsub hp0 hint'
    have hcs : ((∑ j, c j ^ 2 / 4 : NNReal) : ℝ) = S.card * β ^ 2 / 4 := by
      push_cast
      rw [← Finset.sum_div]
      congr 1
      have hcj : ∀ j, ((c j : NNReal) : ℝ) ^ 2 = if j ∈ S then β ^ 2 else 0 := by
        intro j
        by_cases hj : j ∈ S
        · simp only [hc, hj, ite_true]
          rfl
        · simp [hc, hj]
      simp only [hcj, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hsq : Real.sqrt ((∑ j, c j ^ 2 / 4 : NNReal) * p) ≤ Real.sqrt (2 ^ l * p) * β := by
      calc Real.sqrt ((∑ j, c j ^ 2 / 4 : NNReal) * p)
          ≤ Real.sqrt (2 ^ l * p * β ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            rw [hcs]
            have h2 : (S.card : ℝ) * β ^ 2 / 4 ≤ 2 ^ l * β ^ 2 := by
              have : (S.card : ℝ) ≤ 2 * 2 ^ l := by rw [← pow_succ']; exact hSc
              nlinarith [sq_nonneg β]
            have h3 := mul_le_mul_of_nonneg_right h2 hp0.le
            linarith
        _ = Real.sqrt (2 ^ l * p) * β := by
            rw [Real.sqrt_mul' _ (sq_nonneg β), Real.sqrt_sq hβ]
    calc ∫ y, |levelIncrement μ G l i (S.piecewise y x)| ^ p ∂Measure.pi μ
        = ∫ y, |F y - ∫ y', F y' ∂Measure.pi μ| ^ p ∂Measure.pi μ := by simp_rw [heq]
      _ ≤ 2 * Real.sqrt ((∑ j, c j ^ 2 / 4 : NNReal) * p) ^ p := h
      _ ≤ 2 * (Real.sqrt (2 ^ l * p) * β) ^ p := by
          gcongr
  have hm := integral_mono (integrable_integral_piecewise μ S hint)
    (integrable_const (2 * (Real.sqrt (2 ^ l * p) * β) ^ p)) hbound
  rw [integral_integral_piecewise μ S hint, integral_const, probReal_univ, one_smul] at hm
  exact hm

/-! ### The estimate for one block and for one level -/

private theorem eLpNorm_le_of_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {p C : ℝ} (hp : 0 < p)
    (hC : 0 ≤ C) (hint : Integrable (fun ω => |f ω| ^ p) P)
    (h : ∫ ω, |f ω| ^ p ∂P ≤ C ^ p) : eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal C := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le]
  have hl : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, |f ω| ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun ω => ?_
    rw [← Real.norm_eq_abs, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hI : 0 ≤ ∫ ω, |f ω| ^ p ∂P := integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  rw [hl, ENNReal.ofReal_rpow_of_nonneg hI (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (∫ ω, |f ω| ^ p ∂P) ^ (1 / p) ≤ (C ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hI h (by positivity)
    _ = C := by rw [← Real.rpow_mul hC, mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem block_arith {p β a m : ℝ} (hp : 2 ≤ p) (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (ham : a ≤ m) (hm : 0 < m) :
    2 * (p * (2 * m * β)) ^ p + 2 * (p ^ (p / 2) * (a ^ (p / 2 - 1) *
      (a * (2 * (Real.sqrt (m * p) * β) ^ p)))) ≤ (4 * p * m * β) ^ p := by
  have hp0 : 0 < p := by linarith
  set w := p * m * β with hw
  have hw0 : 0 ≤ w := by positivity
  have ha2 : a ^ (p / 2 - 1) * a ≤ m ^ (p / 2) := by
    calc a ^ (p / 2 - 1) * a ≤ m ^ (p / 2 - 1) * m :=
          mul_le_mul (Real.rpow_le_rpow ha ham (by linarith)) ham ha (by positivity)
      _ = m ^ (p / 2) := by rw [Real.rpow_sub_one hm.ne', div_mul_cancel₀ _ hm.ne']
  have hvar : p ^ (p / 2) * m ^ (p / 2) * (Real.sqrt (m * p) * β) ^ p = w ^ p := by
    have hpm : 0 < p * m := mul_pos hp0 hm
    have hs : Real.sqrt (m * p) ^ p = (p * m) ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), mul_comm m p]
      congr 1
      ring
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hβ, hs, ← Real.mul_rpow hp0.le hm.le, hw,
      Real.mul_rpow hpm.le hβ, ← mul_assoc, ← Real.rpow_add hpm, add_halves]
  have h1 : (p * (2 * m * β)) ^ p = 2 ^ p * w ^ p := by
    rw [show p * (2 * m * β) = 2 * w by ring, Real.mul_rpow (by norm_num) hw0]
  have h4 : (4 * p * m * β) ^ p = 2 ^ p * 2 ^ p * w ^ p := by
    rw [show 4 * p * m * β = 2 * 2 * w by ring, Real.mul_rpow (by norm_num) hw0,
      Real.mul_rpow (by norm_num) (by norm_num)]
  have hu : (4 : ℝ) ≤ 2 ^ p := by
    calc (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  have hL : 2 * (p ^ (p / 2) * (a ^ (p / 2 - 1) * (a * (2 * (Real.sqrt (m * p) * β) ^ p)))) ≤
      4 * w ^ p := by
    have he : p ^ (p / 2) * (a ^ (p / 2 - 1) * (a * (2 * (Real.sqrt (m * p) * β) ^ p))) =
        2 * (p ^ (p / 2) * (a ^ (p / 2 - 1) * a) * (Real.sqrt (m * p) * β) ^ p) := by ring
    have h' : p ^ (p / 2) * (a ^ (p / 2 - 1) * a) * (Real.sqrt (m * p) * β) ^ p ≤
        p ^ (p / 2) * m ^ (p / 2) * (Real.sqrt (m * p) * β) ^ p := by
      gcongr
    rw [hvar] at h'
    rw [he]
    linarith
  rw [h1, h4]
  have hwp : 0 ≤ w ^ p := by positivity
  have h2p : 0 ≤ (2 : ℝ) ^ p := by positivity
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) h2p) hwp,
    mul_nonneg (sub_nonneg.mpr hu) hwp]

/-- One block: conditionally on the coordinates outside the block, the increments are
independent, centred and bounded, and the Bernstein-type bound applies. -/
private theorem eLpNorm_block_le {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)]
    (g : Fin n → (Fin n → 𝓩) → ℝ) (hg : ∀ i, Measurable (g i))
    (hg_int : ∀ i, Integrable (g i) (Measure.pi μ)) {β : ℝ} (hβ : 0 ≤ β)
    (h_bdiff : ∀ i j : Fin n, j ≠ i → ∀ x y, |g i (Function.update x j y) - g i x| ≤ β)
    (h0 : ∀ i, partialInt μ {i} (g i) =ᵐ[Measure.pi μ] 0) (l c : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun x => ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val / 2 ^ l = c),
      levelIncrement μ (g i) l i x) (ENNReal.ofReal p) (Measure.pi μ) ≤
        ENNReal.ofReal (4 * p * 2 ^ l * β) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n),
      A = Finset.univ.filter (fun j : Fin n => j.val / 2 ^ l = c) := ⟨_, rfl⟩
  rw [← hA]
  have hblk : ∀ i ∈ A, dyadicBlock l i = A := by
    intro i hi
    rw [hA] at hi ⊢
    have hi' : i.val / 2 ^ l = c := by simpa using hi
    ext j
    simp [mem_dyadicBlock, hi']
  have hAc : (A.card : ℝ) ≤ 2 ^ l := by
    rw [hA]
    exact_mod_cast card_filter_div_le l c
  set b : ℝ := 2 ^ (l + 1) * β with hb
  have hb0 : 0 ≤ b := by positivity
  have hdlm : ∀ i, Measurable (levelIncrement μ (g i) l i) := fun i =>
    measurable_levelIncrement μ (hg i) l i
  have hdlb : ∀ i x, |levelIncrement μ (g i) l i x| ≤ b := fun i x =>
    abs_levelIncrement_le μ (hg i) hβ (h_bdiff i) l x
  have hdl0 : ∀ i, partialInt μ {i} (levelIncrement μ (g i) l i) =ᵐ[Measure.pi μ] 0 := fun i =>
    partialInt_singleton_sub_ae_eq_zero μ i (hg_int i) (h0 i) _ _
  have hdlp : ∀ i, Integrable (fun x => |levelIncrement μ (g i) l i x| ^ p) (Measure.pi μ) :=
    fun i => integrable_abs_rpow_of_abs_le (hdlm i) (hdlb i) hp0.le
  have hGm : Measurable (fun x => ∑ i ∈ A, levelIncrement μ (g i) l i x) :=
    Finset.measurable_fun_sum A fun i _ => hdlm i
  have hGb : ∀ x, |∑ i ∈ A, levelIncrement μ (g i) l i x| ≤ A.card * b := fun x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using Finset.sum_le_card_nsmul A _ b fun i _ => hdlb i x)
  have hGp : Integrable (fun x => |∑ i ∈ A, levelIncrement μ (g i) l i x| ^ p) (Measure.pi μ) :=
    integrable_abs_rpow_of_abs_le hGm hGb hp0.le
  have hupd : ∀ (x : Fin n → 𝓩) (i : Fin n) (y : Fin n → 𝓩),
      Function.update x i (y i) = ({i} : Finset (Fin n)).piecewise y x :=
    fun x i y => (Finset.piecewise_singleton y x i).symm
  set Q : Fin n → (Fin n → 𝓩) → ℝ := fun i x =>
    ∫ y, |levelIncrement μ (g i) l i (Function.update x i (y i))| ^ p ∂Measure.pi μ with hQ
  have hcond : ∀ᵐ x ∂Measure.pi μ,
      ∫ y, |∑ i ∈ A, levelIncrement μ (g i) l i (A.piecewise y x)| ^ p ∂Measure.pi μ ≤
        2 * (p * b) ^ p + 2 * (p ^ (p / 2) * ((A.card : ℝ) ^ (p / 2 - 1) *
          ∑ i ∈ A, Q i x)) := by
    filter_upwards [ae_all_iff.mpr hdl0] with x hx
    have hind : iIndepFun (fun i y => levelIncrement μ (g i) l i (Function.update x i (y i)))
        (Measure.pi μ) :=
      iIndepFun_pi (X := fun i v => levelIncrement μ (g i) l i (Function.update x i v))
        fun i => ((hdlm i).comp (measurable_update x)).aemeasurable
    have hXm : ∀ i, Measurable
        (fun y : Fin n → 𝓩 => levelIncrement μ (g i) l i (Function.update x i (y i))) :=
      fun i => (hdlm i).comp ((measurable_update x).comp (measurable_pi_apply i))
    have hX0 : ∀ i ∈ A,
        ∫ y, levelIncrement μ (g i) l i (Function.update x i (y i)) ∂Measure.pi μ = 0 := by
      intro i _
      simp only [hupd]
      exact hx i
    have h := integral_abs_sum_rpow_le hind hXm A hb0 (fun i _ y => hdlb i _) hX0 hp
    have hsum : ∀ y, ∑ i ∈ A, levelIncrement μ (g i) l i (A.piecewise y x) =
        ∑ i ∈ A, levelIncrement μ (g i) l i (Function.update x i (y i)) := by
      intro y
      refine Finset.sum_congr rfl fun i hi => levelIncrement_congr μ (g i) l i fun j hj => ?_
      rcases hj with rfl | hj
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi, Function.update_self]
      · rw [hblk i hi] at hj
        have hji : j ≠ i := fun h => hj (h ▸ hi)
        rw [Finset.piecewise_eq_of_notMem _ _ _ hj, Function.update_of_ne hji]
    simp only [hsum]
    exact h
  have hQint : ∀ i, Integrable (Q i) (Measure.pi μ) := by
    intro i
    have h := integrable_integral_piecewise μ {i} (hdlp i)
    simp only [hQ, hupd]
    exact h
  have hQle : ∀ i, ∫ x, Q i x ∂Measure.pi μ ≤ 2 * (Real.sqrt (2 ^ l * p) * β) ^ p := by
    intro i
    simp only [hQ, hupd]
    rw [integral_integral_piecewise μ {i} (hdlp i)]
    exact integral_abs_levelIncrement_rpow_le μ (hg i) hβ (h_bdiff i) l hp
  have hQsum : Integrable (fun x => ∑ i ∈ A, Q i x) (Measure.pi μ) :=
    integrable_finsetSum A fun i _ => hQint i
  have hRint : Integrable (fun x => p ^ (p / 2) * ((A.card : ℝ) ^ (p / 2 - 1) *
      ∑ i ∈ A, Q i x)) (Measure.pi μ) :=
    (hQsum.const_mul _).const_mul _
  have hRint' : Integrable (fun x => 2 * (p * b) ^ p + 2 * (p ^ (p / 2) *
      ((A.card : ℝ) ^ (p / 2 - 1) * ∑ i ∈ A, Q i x))) (Measure.pi μ) :=
    (integrable_const _).add (hRint.const_mul 2)
  have hmono := integral_mono_ae (integrable_integral_piecewise μ A hGp) hRint' hcond
  rw [integral_integral_piecewise μ A hGp, integral_add (integrable_const _)
    (hRint.const_mul 2), integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_finsetSum A fun i _ => hQint i] at hmono
  have hsumQ : ∑ i ∈ A, ∫ x, Q i x ∂Measure.pi μ ≤
      A.card * (2 * (Real.sqrt (2 ^ l * p) * β) ^ p) :=
    (Finset.sum_le_sum fun i _ => hQle i).trans (by simp)
  have hm : (0 : ℝ) < 2 ^ l := by positivity
  have harith := block_arith hp hβ (Nat.cast_nonneg A.card) hAc hm
  have hb2 : b = 2 * 2 ^ l * β := by rw [hb, pow_succ]; ring
  refine eLpNorm_le_of_integral_rpow_le hGm.aestronglyMeasurable hp0 (by positivity) hGp ?_
  refine hmono.trans (le_trans ?_ harith)
  rw [hb2]
  gcongr

/-- One level: the triangle inequality over the blocks. -/
private theorem eLpNorm_level_le {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)]
    (g : Fin n → (Fin n → 𝓩) → ℝ) (hg : ∀ i, Measurable (g i))
    (hg_int : ∀ i, Integrable (g i) (Measure.pi μ)) {β : ℝ} (hβ : 0 ≤ β)
    (h_bdiff : ∀ i j : Fin n, j ≠ i → ∀ x y, |g i (Function.update x j y) - g i x| ≤ β)
    (h0 : ∀ i, partialInt μ {i} (g i) =ᵐ[Measure.pi μ] 0) (l : ℕ) (hl : 2 ^ l ≤ n) {p : ℝ}
    (hp : 2 ≤ p) :
    eLpNorm (fun x => ∑ i, levelIncrement μ (g i) l i x) (ENNReal.ofReal p) (Measure.pi μ) ≤
      ENNReal.ofReal (8 * p * n * β) := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      j.val / 2 ^ l ∈ Finset.range (n / 2 ^ l + 1) :=
    fun j _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right j.2.le))
  have hdecomp : (fun x => ∑ i, levelIncrement μ (g i) l i x) = ∑ c ∈ Finset.range (n / 2 ^ l + 1),
      fun x => ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val / 2 ^ l = c),
        levelIncrement μ (g i) l i x := by
    funext x
    rw [Finset.sum_apply]
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hdecomp]
  refine (eLpNorm_sum_le hp1).trans ((Finset.sum_le_sum fun c _ =>
    eLpNorm_block_le μ g hg hg_int hβ h_bdiff h0 l c hp).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN : ((n / 2 ^ l + 1 : ℕ) : ℝ) * 2 ^ l ≤ 2 * n := by
    have h : (n / 2 ^ l + 1) * 2 ^ l ≤ 2 * n := by
      calc (n / 2 ^ l + 1) * 2 ^ l = n / 2 ^ l * 2 ^ l + 2 ^ l := by ring
        _ ≤ n + n := add_le_add (Nat.div_mul_le_self n _) hl
        _ = 2 * n := by ring
    exact_mod_cast h
  calc ((n / 2 ^ l + 1 : ℕ) : ℝ) * (4 * p * 2 ^ l * β)
      = 4 * p * β * (((n / 2 ^ l + 1 : ℕ) : ℝ) * 2 ^ l) := by ring
    _ ≤ 4 * p * β * (2 * n) := by gcongr
    _ = 8 * p * n * β := by ring

/-! ### The term `∑ E[g i | Z i]` -/

private theorem eLpNorm_sum_partialInt_erase_le {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (μ : Fin n → Measure 𝓩) [∀ i, IsProbabilityMeasure (μ i)]
    (g : Fin n → (Fin n → 𝓩) → ℝ) (hg : ∀ i, Measurable (g i))
    (hg_int : ∀ i, Integrable (g i) (Measure.pi μ)) {M : ℝ} (hM : 0 ≤ M)
    (hcoord : ∀ i, ∀ᵐ x ∂Measure.pi μ, |partialInt μ (Finset.univ.erase i) (g i) x| ≤ M)
    (h0 : ∀ i, partialInt μ {i} (g i) =ᵐ[Measure.pi μ] 0) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun x => ∑ i, partialInt μ (Finset.univ.erase i) (g i) x) (ENNReal.ofReal p)
      (Measure.pi μ) ≤ ENNReal.ofReal (4 * M * Real.sqrt (p * n)) := by
  set ψ : Fin n → 𝓩 → ℝ := fun i v =>
    max (-M) (min M (∫ y, g i (Function.update y i v) ∂Measure.pi μ)) with hψ
  have hψm : ∀ i, Measurable (ψ i) := fun i =>
    measurable_const.max (measurable_const.min (measurable_integral_update μ i (hg i)))
  have hψb : ∀ i v, -M ≤ ψ i v ∧ ψ i v ≤ M := fun i v =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  set f : (Fin n → 𝓩) → ℝ := fun x => ∑ i, ψ i (x i) with hf
  have hfm : Measurable f :=
    Finset.measurable_fun_sum _ fun i _ => (hψm i).comp (measurable_pi_apply i)
  have hfc : ∀ x j v, |f (Function.update x j v) - f x| ≤ 2 * M := by
    intro x j v
    have he : f (Function.update x j v) - f x = ψ j v - ψ j (x j) := by
      simp only [hf, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [Function.update_of_ne hij, sub_self]
      · simp
    rw [he, abs_le]
    constructor <;> linarith [hψb j v, hψb j (x j)]
  have hfae : (fun x => ∑ i, partialInt μ (Finset.univ.erase i) (g i) x) =ᵐ[Measure.pi μ] f := by
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hx i
    rw [partialInt_erase_eq] at h ⊢
    simp only [hψ]
    rw [min_eq_right (le_of_abs_le h), max_eq_right (neg_le_of_abs_le h)]
  have hint : ∫ x, f x ∂Measure.pi μ = 0 := by
    rw [← integral_congr_ae hfae,
      integral_finsetSum _ fun i _ => integrable_partialInt μ _ (hg_int i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_partialInt μ _ (hg_int i), ← integral_partialInt μ {i} (hg_int i)]
    exact integral_eq_zero_of_ae (h0 i)
  have h := eLpNorm_sub_integral_le_of_bounded_differences μ f hfm (2 * M) (by positivity)
    hfc p hp
  rw [hint] at h
  simp only [sub_zero] at h
  rw [eLpNorm_congr_ae hfae]
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [mul_comm (n : ℝ) p]
  ring

/-- **Moment inequality for sums of weakly correlated functions.** Let the coordinates have
independent probability laws `μ i`, and let `g i` be measurable and integrable under their
product law. Suppose `M ≥ 0`, `β ≥ 0`, the conditional expectation of `g i` given coordinate
`i` has absolute value at most `M` almost surely, its conditional expectation given all
other coordinates is zero almost surely, and changing any coordinate `j ≠ i` changes
`g i` by at most `β`. For every real `p ≥ 2`, the Lᵖ norm of the sum is at most
`12 * √2 * p * n * β * ⌈log₂ n⌉ + 4 * M * √(p * n)`.

Independence is represented by `Measure.pi μ`; the marginal laws may differ. Conditioning
uses the σ-algebras generated by the coordinate projection and the projection onto its
complement. Measurability and integrability make the conditional expectations meaningful.
The extended-valued norm bound also asserts finiteness. The ceiling logarithm is
`Nat.clog 2 n`; for `n = 0` it is zero and the sum is empty.

The bounded-differences moment prerequisite is
`ProbabilityTheory.eLpNorm_sub_integral_le_of_bounded_differences`.

Source: O. Bousquet, Y. Klochkov and N. Zhivotovskiy,
[*Sharper Bounds for Uniformly Stable Algorithms*](https://arxiv.org/abs/1910.07833),
COLT 2020, Theorem 4. -/
public theorem eLpNorm_sum_le_of_weakly_correlated
    {n : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩] (μ : Fin n → Measure 𝓩)
    [∀ i, IsProbabilityMeasure (μ i)] (g : Fin n → (Fin n → 𝓩) → ℝ)
    (hg : ∀ i, Measurable (g i)) (hg_int : ∀ i, Integrable (g i) (Measure.pi μ))
    (M β : ℝ) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (h_cond_coord : ∀ i, ∀ᵐ x ∂Measure.pi μ,
      |condExp (MeasurableSpace.comap (fun z : Fin n → 𝓩 => z i) inferInstance)
        (Measure.pi μ) (g i) x| ≤ M)
    (h_cond_compl : ∀ i,
      condExp (MeasurableSpace.comap
        (fun z : Fin n → 𝓩 => fun j : {j : Fin n // j ≠ i} => z j) inferInstance)
        (Measure.pi μ) (g i) =ᵐ[Measure.pi μ] 0)
    (h_bdiff : ∀ i j : Fin n, j ≠ i → ∀ x y,
      |g i (Function.update x j y) - g i x| ≤ β)
    (p : ℝ) (hp : 2 ≤ p) :
    eLpNorm (fun x => ∑ i, g i x) (ENNReal.ofReal p) (Measure.pi μ) ≤
      ENNReal.ofReal
        (12 * Real.sqrt 2 * p * (n : ℝ) * β * (Nat.clog 2 n : ℝ) +
          4 * M * Real.sqrt (p * (n : ℝ))) := by
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have h0 : ∀ i, partialInt μ {i} (g i) =ᵐ[Measure.pi μ] 0 := fun i =>
    (partialInt_ae_eq_condExp_compl μ i (hg i) (hg_int i)).trans (h_cond_compl i)
  have hcoord : ∀ i, ∀ᵐ x ∂Measure.pi μ, |partialInt μ (Finset.univ.erase i) (g i) x| ≤ M := by
    intro i
    filter_upwards [partialInt_ae_eq_condExp_coord μ i (hg i) (hg_int i), h_cond_coord i]
      with x h1 h2
    rwa [h1]
  have htel : (fun x => ∑ i, g i x) =
      (fun x => ∑ i, partialInt μ (Finset.univ.erase i) (g i) x) +
        ∑ l ∈ Finset.range (Nat.clog 2 n), fun x => ∑ i, levelIncrement μ (g i) l i x := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htele : ∑ l ∈ Finset.range (Nat.clog 2 n),
        (partialInt μ ((dyadicBlock l i).erase i) (g i) x -
          partialInt μ ((dyadicBlock (l + 1) i).erase i) (g i) x) =
          partialInt μ ((dyadicBlock 0 i).erase i) (g i) x -
            partialInt μ ((dyadicBlock (Nat.clog 2 n) i).erase i) (g i) x :=
      Finset.sum_range_sub' _ _
    simp only [levelIncrement]
    rw [htele, dyadicBlock_zero, Finset.erase_singleton, partialInt_empty,
      dyadicBlock_eq_univ (Nat.le_pow_clog one_lt_two n)]
    ring
  rw [htel]
  refine (eLpNorm_add_le hp1).trans ((add_le_add
    (eLpNorm_sum_partialInt_erase_le μ g hg hg_int hM hcoord h0 hp)
    ((eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun l hl =>
      eLpNorm_level_le μ g hg hg_int hβ h_bdiff h0 l
        ((Nat.lt_clog_iff_pow_lt one_lt_two).mp (Finset.mem_range.mp hl)).le hp))).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 : (8 : ℝ) ≤ 12 * Real.sqrt 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hk : 0 ≤ p * n * β * (Nat.clog 2 n : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h8 hk]

end ProbabilityTheory

end
