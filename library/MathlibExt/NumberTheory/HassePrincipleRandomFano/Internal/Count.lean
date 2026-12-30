/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting lattice points by the volumes of their cells
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoCount

open MeasureTheory Set
open scoped Pointwise

variable {r : ℕ}

/-- Coordinatewise floor. -/
private noncomputable def flo (t : Fin r → ℝ) : Fin r → ℤ := fun i => ⌊t i⌋

/-- The unit box with corner `m`. -/
private def cell (m : Fin r → ℤ) : Set (Fin r → ℝ) := {t | flo t = m}

private lemma cell_eq (m : Fin r → ℤ) :
    cell m = Set.pi univ fun i => Ico ((m i : ℝ)) ((m i : ℝ) + 1) := by
  ext t
  simp only [cell, mem_ofPred_eq, Set.mem_pi, mem_univ, mem_Ico, true_implies]
  constructor
  · rintro rfl i
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  · intro h
    funext i
    exact Int.floor_eq_iff.mpr (h i)

private lemma volume_cell (m : Fin r → ℤ) : volume (cell m) = 1 := by
  rw [cell_eq, Real.volume_pi_Ico]
  simp

private lemma measurableSet_cell (m : Fin r → ℤ) : MeasurableSet (cell m) := by
  rw [cell_eq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- The number of integer points of a finite set is the volume of the union of their cells. -/
private lemma ncard_eq_volume (S : Set (Fin r → ℤ)) (hS : S.Finite) :
    (S.ncard : ENNReal) = volume {t | flo t ∈ S} := by
  have he : {t | flo t ∈ S} = ⋃ m ∈ hS.toFinset, cell m := by
    ext t; simp [cell]
  rw [he, measure_biUnion_finset]
  · simp [volume_cell, Set.ncard_eq_toFinset_card S hS]
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun t ha hb => hab (ha.symm.trans hb)
  · intro m _; exact measurableSet_cell m

private lemma frac_mem (t : Fin r → ℝ) (i : Fin r) : 0 ≤ t i - flo t i ∧ t i - flo t i < 1 := by
  simp only [flo]
  exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (t i)]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the linear map `Φ` satisfies `‖Φ s‖ ≤ ρ` on `[0,1)ʳ`, the union of the cells of the integer
points in the pulled-back closed ball of radius `R` lies between the pulled-back balls of radii
`R - ρ` and `R + ρ`. -/
private lemma sub_flo_set (Φ : (Fin r → ℝ) →ₗ[ℝ] E) {ρ : ℝ}
    (hρ : ∀ s : Fin r → ℝ, (∀ i, 0 ≤ s i ∧ s i < 1) → ‖Φ s‖ ≤ ρ) (c : E) (R : ℝ) :
    {t | ‖c + Φ t‖ ≤ R - ρ} ⊆ {t | flo t ∈ {m : Fin r → ℤ | ‖c + Φ (fun i => (m i : ℝ))‖ ≤ R}} ∧
    {t | flo t ∈ {m : Fin r → ℤ | ‖c + Φ (fun i => (m i : ℝ))‖ ≤ R}} ⊆
      {t | ‖c + Φ t‖ ≤ R + ρ} := by
  have key (t : Fin r → ℝ) : c + Φ t = (c + Φ (fun i => (flo t i : ℝ))) +
      Φ (fun i => t i - flo t i) := by
    rw [add_assoc, ← map_add]; congr 2; funext i; simp
  have hb (t : Fin r → ℝ) : ‖Φ (fun i => t i - flo t i)‖ ≤ ρ := hρ _ (frac_mem t)
  constructor
  · intro t ht
    simp only [mem_ofPred_eq] at ht ⊢
    have h1 := key t
    have : c + Φ (fun i => (flo t i : ℝ)) = (c + Φ t) - Φ (fun i => t i - flo t i) := by
      rw [h1]; abel
    rw [this]
    linarith [norm_sub_le (c + Φ t) (Φ fun i => t i - flo t i), hb t]
  · intro t ht
    simp only [mem_ofPred_eq] at ht ⊢
    rw [key t]
    linarith [norm_add_le (c + Φ fun i => (flo t i : ℝ)) (Φ fun i => t i - flo t i), hb t]

/-- If `‖c + Φ t₀‖ ≤ δ` and `R + δ > 0`, the pulled-back ball has volume at most `(R + δ)^r` times
the volume of the centred pulled-back unit ball. -/
private lemma volume_ball_le (Φ : (Fin r → ℝ) →ₗ[ℝ] E) (c : E) {t₀ : Fin r → ℝ} {δ R : ℝ}
    (hδ : ‖c + Φ t₀‖ ≤ δ) (hR : 0 < R + δ) :
    volume {t | ‖c + Φ t‖ ≤ R} ≤
      ENNReal.ofReal ((R + δ) ^ r) * volume {t | ‖Φ t‖ ≤ 1} := by
  have hsub : {t | ‖c + Φ t‖ ≤ R} ⊆ (fun s => s + t₀) '' ((R + δ) • {t | ‖Φ t‖ ≤ 1}) := by
    intro t ht
    refine ⟨t - t₀, ?_, by simp⟩
    refine ⟨(R + δ)⁻¹ • (t - t₀), ?_, by simp [smul_smul, hR.ne']⟩
    simp only [mem_ofPred_eq, map_smul, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hR]
    rw [inv_mul_le_iff₀ hR, mul_one, map_sub]
    have : Φ t - Φ t₀ = (c + Φ t) - (c + Φ t₀) := by abel
    rw [this]
    linarith [norm_sub_le (c + Φ t) (c + Φ t₀), (show ‖c + Φ t‖ ≤ R from ht)]
  calc volume {t | ‖c + Φ t‖ ≤ R}
      ≤ volume ((fun s => s + t₀) '' ((R + δ) • {t | ‖Φ t‖ ≤ 1})) := measure_mono hsub
    _ = volume ((R + δ) • {t | ‖Φ t‖ ≤ 1}) := by
        rw [Set.image_add_right, measure_preimage_add_right]
    _ = _ := by
        rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hR _)]

private lemma le_volume_ball (Φ : (Fin r → ℝ) →ₗ[ℝ] E) (c : E) {t₀ : Fin r → ℝ} {δ R : ℝ}
    (hδ : ‖c + Φ t₀‖ ≤ δ) (hR : 0 < R - δ) :
    ENNReal.ofReal ((R - δ) ^ r) * volume {t | ‖Φ t‖ ≤ 1} ≤
      volume {t | ‖c + Φ t‖ ≤ R} := by
  have hsub : (fun s => s + t₀) '' ((R - δ) • {t | ‖Φ t‖ ≤ 1}) ⊆ {t | ‖c + Φ t‖ ≤ R} := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    simp only [mem_ofPred_eq] at hs ⊢
    rw [map_add, map_smul, show c + ((R - δ) • Φ s + Φ t₀) = (R - δ) • Φ s + (c + Φ t₀) by abel]
    calc ‖(R - δ) • Φ s + (c + Φ t₀)‖ ≤ ‖(R - δ) • Φ s‖ + ‖c + Φ t₀‖ := norm_add_le _ _
      _ ≤ (R - δ) * 1 + δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
          gcongr
      _ = R := by ring
  calc ENNReal.ofReal ((R - δ) ^ r) * volume {t | ‖Φ t‖ ≤ 1}
      = volume ((R - δ) • {t | ‖Φ t‖ ≤ 1}) := by
        rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hR _)]
    _ = volume ((fun s => s + t₀) '' ((R - δ) • {t | ‖Φ t‖ ≤ 1})) := by
        rw [Set.image_add_right, measure_preimage_add_right]
    _ ≤ _ := measure_mono hsub

/-- If the integer points in the pulled-back ball form a finite set, their number is at most
`(R + ρ + δ)^r` times the centred unit preimage volume, assuming `‖Φ s‖ ≤ ρ` on `[0,1)ʳ`,
`‖c + Φ t₀‖ ≤ δ` and `R + ρ + δ > 0`. -/
private lemma ncard_le (Φ : (Fin r → ℝ) →ₗ[ℝ] E) {ρ : ℝ}
    (hρ : ∀ s : Fin r → ℝ, (∀ i, 0 ≤ s i ∧ s i < 1) → ‖Φ s‖ ≤ ρ) (c : E) {t₀ : Fin r → ℝ}
    {δ R : ℝ} (hδ : ‖c + Φ t₀‖ ≤ δ) (hR : 0 < R + ρ + δ)
    (hS : {m : Fin r → ℤ | ‖c + Φ (fun i => (m i : ℝ))‖ ≤ R}.Finite) :
    ({m : Fin r → ℤ | ‖c + Φ (fun i => (m i : ℝ))‖ ≤ R}.ncard : ENNReal) ≤
      ENNReal.ofReal ((R + ρ + δ) ^ r) * volume {t | ‖Φ t‖ ≤ 1} := by
  rw [ncard_eq_volume _ hS]
  exact (measure_mono (sub_flo_set Φ hρ c R).2).trans (volume_ball_le Φ c hδ hR)

/-- If the integer points in the pulled-back ball form a finite set, their number is at least
`(R - ρ - δ)^r` times the centred unit preimage volume, assuming `‖Φ s‖ ≤ ρ` on `[0,1)ʳ`,
`‖c + Φ t₀‖ ≤ δ` and `R - ρ - δ > 0`. -/
private lemma le_ncard (Φ : (Fin r → ℝ) →ₗ[ℝ] E) {ρ : ℝ}
    (hρ : ∀ s : Fin r → ℝ, (∀ i, 0 ≤ s i ∧ s i < 1) → ‖Φ s‖ ≤ ρ) (c : E) {t₀ : Fin r → ℝ}
    {δ R : ℝ} (hδ : ‖c + Φ t₀‖ ≤ δ) (hR : 0 < R - ρ - δ)
    (hS : {m : Fin r → ℤ | ‖c + Φ (fun i => (m i : ℝ))‖ ≤ R}.Finite) :
    ENNReal.ofReal ((R - ρ - δ) ^ r) * volume {t | ‖Φ t‖ ≤ 1} ≤
      ({m : Fin r → ℤ | ‖c + Φ (fun i => (m i : ℝ))‖ ≤ R}.ncard : ENNReal) := by
  rw [ncard_eq_volume _ hS]
  exact (le_volume_ball Φ c (R := R - ρ) hδ hR).trans (measure_mono (sub_flo_set Φ hρ c R).1)

section Fibre

variable (Z : AddSubgroup E) (Φ : (Fin r → ℝ) →ₗ[ℝ] E)

/-- The points of the additive subgroup `Z` in `g + range Φ` in a closed ball decompose into cells
when `g ∈ Z`, `Φ` maps integer vectors into `Z` and `F` is the finite set of parameters in `[0,1)ʳ`
mapping into `Z`. -/
private lemma fibre_eq (hZ : ∀ m : Fin r → ℤ, Φ (fun i => (m i : ℝ)) ∈ Z)
    (F : Finset (Fin r → ℝ)) (hF : ∀ t, t ∈ F ↔ Φ t ∈ Z ∧ ∀ i, 0 ≤ t i ∧ t i < 1)
    {g : E} (hg : g ∈ Z) (A : ℝ) :
    {a : E | a ∈ Z ∧ a - g ∈ LinearMap.range Φ ∧ ‖a‖ ≤ A} =
      ⋃ f ∈ F, (fun m : Fin r → ℤ => g + Φ f + Φ (fun i => (m i : ℝ))) ''
        {m : Fin r → ℤ | ‖(g + Φ f) + Φ (fun i => (m i : ℝ))‖ ≤ A} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, LinearMap.mem_range]
  constructor
  · rintro ⟨ha, ⟨t, ht⟩, hA⟩
    have hft : Φ (fun i => t i - flo t i) ∈ Z := by
      have : Φ (fun i => t i - flo t i) = (a - g) - Φ (fun i => (flo t i : ℝ)) := by
        rw [← ht, ← map_sub]; congr 1
      rw [this]
      exact Z.sub_mem (Z.sub_mem ha hg) (hZ _)
    refine ⟨fun i => t i - flo t i, (hF _).mpr ⟨hft, frac_mem t⟩, flo t, ?_, ?_⟩
    · have : g + Φ (fun i => t i - flo t i) + Φ (fun i => (flo t i : ℝ)) = a := by
        rw [add_assoc, ← map_add]
        have : ((fun i => t i - flo t i) + fun i => (flo t i : ℝ)) = t := by funext i; simp
        rw [this, ht]; abel
      rw [this]; exact hA
    · rw [add_assoc, ← map_add]
      have : ((fun i => t i - flo t i) + fun i => (flo t i : ℝ)) = t := by funext i; simp
      rw [this, ht]; abel
  · rintro ⟨f, hf, m, hm, rfl⟩
    refine ⟨?_, ⟨f + fun i => (m i : ℝ), by rw [map_add]; abel⟩, hm⟩
    exact Z.add_mem (Z.add_mem hg ((hF f).mp hf).1) (hZ m)

private lemma fibre_ncard (hΦ : Function.Injective Φ)
    (hZ : ∀ m : Fin r → ℤ, Φ (fun i => (m i : ℝ)) ∈ Z)
    (F : Finset (Fin r → ℝ)) (hF : ∀ t, t ∈ F ↔ Φ t ∈ Z ∧ ∀ i, 0 ≤ t i ∧ t i < 1)
    (hfin : ∀ R, {a : E | a ∈ Z ∧ ‖a‖ ≤ R}.Finite) {g : E} (hg : g ∈ Z) (A : ℝ) :
    ({a : E | a ∈ Z ∧ a - g ∈ LinearMap.range Φ ∧ ‖a‖ ≤ A}.ncard : ENNReal) =
      ∑ f ∈ F, ({m : Fin r → ℤ | ‖(g + Φ f) + Φ (fun i => (m i : ℝ))‖ ≤ A}.ncard : ENNReal) := by
  classical
  have hinj (f : Fin r → ℝ) :
      Function.Injective fun m : Fin r → ℤ => g + Φ f + Φ (fun i => (m i : ℝ)) := by
    intro m m' h
    have := hΦ (add_left_cancel h)
    funext i; exact_mod_cast congrFun this i
  have hMfin (f : Fin r → ℝ) (hf : f ∈ F) :
      {m : Fin r → ℤ | ‖(g + Φ f) + Φ (fun i => (m i : ℝ))‖ ≤ A}.Finite := by
    refine Set.Finite.of_finite_image ?_ (hinj f).injOn
    refine (hfin A).subset ?_
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨Z.add_mem (Z.add_mem hg ((hF f).mp hf).1) (hZ m), hm⟩
  rw [fibre_eq Z Φ hZ F hF hg A]
  have hdisj : (F : Set (Fin r → ℝ)).PairwiseDisjoint fun f =>
      (fun m : Fin r → ℤ => g + Φ f + Φ (fun i => (m i : ℝ))) ''
        {m : Fin r → ℤ | ‖(g + Φ f) + Φ (fun i => (m i : ℝ))‖ ≤ A} := by
    intro f hf f' hf' hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨m, _, rfl⟩ ⟨m', _, he⟩
    apply hne
    have h1 := hΦ (show Φ (f' + fun i => (m' i : ℝ)) = Φ (f + fun i => (m i : ℝ)) by
      rw [map_add, map_add]
      exact add_left_cancel (a := g) (by rw [← add_assoc, ← add_assoc]; exact he))
    have hfF := ((hF f).mp hf).2
    have hfF' := ((hF f').mp hf').2
    funext i
    have hi := congrFun h1 i
    simp only [Pi.add_apply] at hi
    have e1 : ⌊f' i + (m' i : ℝ)⌋ = m' i := by
      rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨(hfF' i).1, (hfF' i).2⟩, zero_add]
    have e2 : ⌊f i + (m i : ℝ)⌋ = m i := by
      rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨(hfF i).1, (hfF i).2⟩, zero_add]
    have hmm : m' i = m i := by rw [← e1, ← e2, hi]
    rw [hmm] at hi
    linarith
  have hU : (⋃ f ∈ F, (fun m : Fin r → ℤ => g + Φ f + Φ (fun i => (m i : ℝ))) ''
        {m : Fin r → ℤ | ‖(g + Φ f) + Φ (fun i => (m i : ℝ))‖ ≤ A}) =
      ⋃ f ∈ (F : Set (Fin r → ℝ)), (fun m : Fin r → ℤ => g + Φ f + Φ (fun i => (m i : ℝ))) ''
        {m : Fin r → ℤ | ‖(g + Φ f) + Φ (fun i => (m i : ℝ))‖ ≤ A} := by simp
  rw [hU, Set.Finite.ncard_biUnion F.finite_toSet (fun f hf => (hMfin f hf).image _) hdisj,
    finsum_mem_coe_finset]
  push_cast
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Set.ncard_image_of_injective _ (hinj f)]

private lemma cell_finite (hΦ : Function.Injective Φ)
    (hZ : ∀ m : Fin r → ℤ, Φ (fun i => (m i : ℝ)) ∈ Z)
    (hfin : ∀ R, {a : E | a ∈ Z ∧ ‖a‖ ≤ R}.Finite) {c : E} (hc : c ∈ Z) (A : ℝ) :
    {m : Fin r → ℤ | ‖c + Φ (fun i => (m i : ℝ))‖ ≤ A}.Finite := by
  have hinj : Function.Injective fun m : Fin r → ℤ => c + Φ (fun i => (m i : ℝ)) := by
    intro m m' h
    have := hΦ (add_left_cancel h)
    funext i; exact_mod_cast congrFun this i
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (hfin A).subset ?_
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨Z.add_mem hc (hZ m), hm⟩

/-- Upper bound for the integral fibre in a ball when `Φ` is injective and integral on integer
vectors, `Z` is finite in bounded balls, `F` enumerates the integral cell representatives,
`‖Φ s‖ ≤ ρ` on `[0,1)ʳ`, `g ∈ Z`, `u - g ∈ range Φ` and `A + ρ + ‖u‖ > 0`. -/
lemma fibre_le (hΦ : Function.Injective Φ) (hZ : ∀ m : Fin r → ℤ, Φ (fun i => (m i : ℝ)) ∈ Z)
    (F : Finset (Fin r → ℝ)) (hF : ∀ t, t ∈ F ↔ Φ t ∈ Z ∧ ∀ i, 0 ≤ t i ∧ t i < 1)
    (hfin : ∀ R, {a : E | a ∈ Z ∧ ‖a‖ ≤ R}.Finite) {ρ : ℝ}
    (hρ : ∀ s : Fin r → ℝ, (∀ i, 0 ≤ s i ∧ s i < 1) → ‖Φ s‖ ≤ ρ)
    {g u : E} (hg : g ∈ Z) (hu : u - g ∈ LinearMap.range Φ) (A : ℝ) (hA : 0 < A + ρ + ‖u‖) :
    ({a : E | a ∈ Z ∧ a - g ∈ LinearMap.range Φ ∧ ‖a‖ ≤ A}.ncard : ENNReal) ≤
      F.card * (ENNReal.ofReal ((A + ρ + ‖u‖) ^ r) * volume {t | ‖Φ t‖ ≤ 1}) := by
  obtain ⟨t₁, ht₁⟩ := hu
  rw [fibre_ncard Z Φ hΦ hZ F hF hfin hg A, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun f hf => ?_
  have hc : g + Φ f ∈ Z := Z.add_mem hg ((hF f).mp hf).1
  refine ncard_le Φ hρ (g + Φ f) (t₀ := t₁ - f) (δ := ‖u‖) ?_ hA (cell_finite Z Φ hΦ hZ hfin hc A)
  rw [map_sub, ht₁]
  exact le_of_eq (by congr 1; abel)

/-- Lower bound for the integral fibre in a ball when `Φ` is injective and integral on integer
vectors, `Z` is finite in bounded balls, `F` enumerates the integral cell representatives,
`‖Φ s‖ ≤ ρ` on `[0,1)ʳ`, `g ∈ Z`, `u - g ∈ range Φ` and `A - ρ - ‖u‖ > 0`. -/
lemma le_fibre (hΦ : Function.Injective Φ) (hZ : ∀ m : Fin r → ℤ, Φ (fun i => (m i : ℝ)) ∈ Z)
    (F : Finset (Fin r → ℝ)) (hF : ∀ t, t ∈ F ↔ Φ t ∈ Z ∧ ∀ i, 0 ≤ t i ∧ t i < 1)
    (hfin : ∀ R, {a : E | a ∈ Z ∧ ‖a‖ ≤ R}.Finite) {ρ : ℝ}
    (hρ : ∀ s : Fin r → ℝ, (∀ i, 0 ≤ s i ∧ s i < 1) → ‖Φ s‖ ≤ ρ)
    {g u : E} (hg : g ∈ Z) (hu : u - g ∈ LinearMap.range Φ) (A : ℝ) (hA : 0 < A - ρ - ‖u‖) :
    (F.card : ENNReal) * (ENNReal.ofReal ((A - ρ - ‖u‖) ^ r) * volume {t | ‖Φ t‖ ≤ 1}) ≤
      ({a : E | a ∈ Z ∧ a - g ∈ LinearMap.range Φ ∧ ‖a‖ ≤ A}.ncard : ENNReal) := by
  obtain ⟨t₁, ht₁⟩ := hu
  rw [fibre_ncard Z Φ hΦ hZ F hF hfin hg A, ← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun f hf => ?_
  have hc : g + Φ f ∈ Z := Z.add_mem hg ((hF f).mp hf).1
  refine le_ncard Φ hρ (g + Φ f) (t₀ := t₁ - f) (δ := ‖u‖) ?_ hA (cell_finite Z Φ hΦ hZ hfin hc A)
  rw [map_sub, ht₁]
  exact le_of_eq (by congr 1; abel)

end Fibre

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoCount
