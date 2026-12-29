/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.GoldenRatioEFX
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Tests for EF1, (φ − 1)-EFX and 2/(φ + 2)-GMMS allocations

* The two factors beat `1 / 2`: `1 / 2 < φ - 1` and `1 / 2 < 2 / (φ + 2)`.
* Two agents and two goods, each good worth `1` to each agent: in every allocation with the
  `(φ - 1)`-EFX property of `exists_isEF1_approxEFX_gmms`, such as the one the theorem gives, each
  agent receives exactly one good, as an agent with no good envies a bundle of two goods by more
  than the factor `φ - 1` allows.
* Three agents and two goods worth `1` each: the theorem applies with fewer goods than agents, and
  in every allocation with its `(φ - 1)`-EFX property no agent receives both goods.
* The groupwise maximin share bound is not implied by the other two properties: for three agents and
  six goods, an allocation `Xb` is EF1 and `(φ - 1)`-EFX but not `2 / (φ + 2)`-GMMS, so the
  theorem's allocation is not `Xb`.
-/

namespace MathlibExtTest.GameTheory.FairDivision.GoldenRatioEFX

open Finset MathlibExt.GameTheory.FairDivision.Indivisible
open MathlibExt.GameTheory.FairDivision.GoldenRatioEFX
open scoped goldenRatio

-- The factors beat `1 / 2`.
example : 1 / 2 < φ - 1 := by
  have h := Real.goldenRatio_sq
  have h0 := Real.goldenRatio_pos
  nlinarith [sq_nonneg (φ - 3 / 2)]

example : 1 / 2 < 2 / (φ + 2) := by
  rw [lt_div_iff₀ (by linarith [Real.goldenRatio_pos])]
  linarith [Real.goldenRatio_lt_two]

-- Every good is worth `1` to every agent.
def u (n m : ℕ) : Fin n → Fin m → ℝ := fun _ _ => 1

theorem u_nonneg (n m : ℕ) : ∀ i g, 0 ≤ u n m i g := fun _ _ => zero_le_one

-- If agent `i` receives no good while another bundle has two goods, `(φ - 1)`-EFX fails.
theorem not_efx_of_two {n m : ℕ} {X : Fin m → Fin n} {i j : Fin n} {a b : Fin m} (hab : a ≠ b)
    (ha : X a = j) (hb : X b = j) (hi : bundle X i = ∅) :
    ¬ ∀ g ∈ bundle X j, (φ - 1) * bundleValue (u n m) i ((bundle X j).erase g) ≤
      value (u n m) X i := by
  intro h
  have hmem : ∀ g, g ∈ bundle X j ↔ X g = j := fun g => by simp [bundle]
  have h1 := h a ((hmem a).2 ha)
  rw [value, hi, bundleValue_empty] at h1
  have hb' : b ∈ (bundle X j).erase a := mem_erase.2 ⟨Ne.symm hab, (hmem b).2 hb⟩
  have h2 : (1 : ℝ) ≤ bundleValue (u n m) i ((bundle X j).erase a) := by
    calc (1 : ℝ) = bundleValue (u n m) i {b} := by simp [bundleValue, u]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.2 hb')
          fun g _ _ => zero_le_one
  nlinarith [Real.one_lt_goldenRatio]

-- Two agents and two goods: in an allocation with the theorem's `(φ - 1)`-EFX property, each agent
-- receives exactly one good.
example (X : Fin 2 → Fin 2)
    (h : ∀ i j, ∀ g ∈ bundle X j, (φ - 1) * bundleValue (u 2 2) i ((bundle X j).erase g) ≤
      value (u 2 2) X i) :
    X 0 ≠ X 1 := by
  intro hX
  -- The other agent receives nothing.
  obtain ⟨k, hk⟩ : ∃ k, k ≠ X 0 := (by decide : ∀ x : Fin 2, ∃ k, k ≠ x) (X 0)
  have hempty : bundle X k = ∅ := by
    ext g
    simp only [bundle, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    intro hg
    fin_cases g
    · exact hk hg.symm
    · exact hk (hg.symm.trans hX.symm)
  exact not_efx_of_two (i := k) (j := X 0) (by decide) rfl hX.symm hempty (h k (X 0))

-- The theorem gives such an allocation.
example := exists_isEF1_approxEFX_gmms (u 2 2) (u_nonneg 2 2)

-- Three agents and two goods: in an allocation with the theorem's `(φ - 1)`-EFX property, no agent
-- receives both goods.
example (X : Fin 2 → Fin 3)
    (h : ∀ i j, ∀ g ∈ bundle X j, (φ - 1) * bundleValue (u 3 2) i ((bundle X j).erase g) ≤
      value (u 3 2) X i) :
    X 0 ≠ X 1 := by
  intro hX
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, k ≠ X 0 ∧ k ≠ X 1 :=
    (by decide : ∀ x y : Fin 3, ∃ k, k ≠ x ∧ k ≠ y) (X 0) (X 1)
  have hempty : bundle X k = ∅ := by
    ext g
    simp only [bundle, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    intro hg
    fin_cases g
    · exact hk1 hg.symm
    · exact hk2 hg.symm
  exact not_efx_of_two (i := k) (j := X 0) (by decide) rfl hX.symm hempty (h k (X 0))

-- The theorem applies with fewer goods than agents.
example := exists_isEF1_approxEFX_gmms (u 3 2) (u_nonneg 3 2)

/-! The groupwise maximin share bound is not implied by the other two properties. Agent `0` values
the six goods at `φ, 1, φ, 1, 1/2, 1/2`; agent `1` values goods `0` and `1` at `1`, agent `2`
values goods `2` and `3` at `1`, and both value the other goods at `0`. The allocation `Xb` gives
goods `4` and `5` to agent `0`, goods `0` and `1` to agent `1`, and goods `2` and `3` to agent `2`.
It is EF1 and `(φ - 1)`-EFX, but not `2 / (φ + 2)`-GMMS: agent `0` can split all the goods into
three bundles worth at least `2` each, while its own bundle is worth `1`. So the theorem's
allocation is not `Xb`. -/

noncomputable def wb : Fin 3 → Fin 6 → ℝ :=
  ![![φ, 1, φ, 1, 1 / 2, 1 / 2], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0]]

theorem wb_nonneg : ∀ i g, 0 ≤ wb i g := by
  have := Real.goldenRatio_pos
  intro i g
  fin_cases i <;> fin_cases g <;> simp [wb] <;> linarith

def Xb : Fin 6 → Fin 3 := ![1, 1, 2, 2, 0, 0]

theorem bundle_Xb_zero : bundle Xb 0 = {4, 5} := by decide

theorem bundle_Xb_one : bundle Xb 1 = {0, 1} := by decide

theorem bundle_Xb_two : bundle Xb 2 = {2, 3} := by decide

theorem value_Xb_zero : value wb Xb 0 = 1 := by
  rw [value, bundle_Xb_zero]
  simp [bundleValue, wb]
  norm_num

theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  revert j
  decide

-- `Xb` is EF1.
example : IsEF1 wb Xb := by
  have hφ := Real.goldenRatio_pos
  intro i j _
  rcases fin3_cases j with rfl | rfl | rfl
  · refine ⟨4, by rw [bundle_Xb_zero]; simp, ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [value, bundleValue, wb, bundle_Xb_zero, bundle_Xb_one, bundle_Xb_two]
  · refine ⟨0, by rw [bundle_Xb_one]; simp, ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [value, bundleValue, wb, bundle_Xb_zero, bundle_Xb_one, bundle_Xb_two]
    norm_num
  · refine ⟨2, by rw [bundle_Xb_two]; simp, ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [value, bundleValue, wb, bundle_Xb_zero, bundle_Xb_one, bundle_Xb_two]
    norm_num

-- `Xb` is `(φ - 1)`-EFX.
example : ∀ i j, ∀ g ∈ bundle Xb j,
    (φ - 1) * bundleValue wb i ((bundle Xb j).erase g) ≤ value wb Xb i := by
  have hφ := Real.goldenRatio_pos
  have h1 := Real.one_lt_goldenRatio
  have h2 := Real.goldenRatio_lt_two
  have hsq := Real.goldenRatio_sq
  intro i j g hg
  rcases fin3_cases j with rfl | rfl | rfl
  · rw [bundle_Xb_zero] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases hg with rfl | rfl <;>
      simp [value, bundleValue, wb, bundle_Xb_zero, bundle_Xb_one, bundle_Xb_two] <;> nlinarith
  · rw [bundle_Xb_one] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases hg with rfl | rfl <;>
      simp [value, bundleValue, wb, bundle_Xb_zero, bundle_Xb_one, bundle_Xb_two] <;> nlinarith
  · rw [bundle_Xb_two] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases hg with rfl | rfl <;>
      simp [value, bundleValue, wb, bundle_Xb_zero, bundle_Xb_one, bundle_Xb_two] <;> nlinarith

-- `Xb` is not `2 / (φ + 2)`-GMMS, so the theorem's allocation is not `Xb`.
theorem not_gmms_Xb : ¬ IsAlphaGMMS wb Xb (2 / (φ + 2)) := by
  intro h
  have hφ := Real.goldenRatio_pos
  have h2 := Real.goldenRatio_lt_two
  have h32 : 3 / 2 ≤ φ := by nlinarith [Real.goldenRatio_sq, sq_nonneg (φ - 3 / 2)]
  have hμ : (2 : ℝ) ≤ restrictedMaximinShare wb Xb Finset.univ ⟨0, Finset.mem_univ 0⟩ := by
    let part : Fin 6 → Fin 3 := ![0, 2, 1, 2, 0, 1]
    refine le_restrictedMaximinShare_of_forall_le wb Xb Finset.univ ⟨0, Finset.mem_univ 0⟩
      (fun g => ⟨part g.1, Finset.mem_univ _⟩) fun k => ?_
    -- Each part holds two goods worth at least `2` in total to agent `0`.
    obtain ⟨a, b, hab, hka, hkb, hval⟩ : ∃ a b : Fin 6, a ≠ b ∧ part a = k.1 ∧ part b = k.1 ∧
        2 ≤ wb 0 a + wb 0 b := by
      obtain ⟨k, hk⟩ := k
      fin_cases k
      · exact ⟨0, 4, by decide, rfl, rfl, by simp [wb]; linarith⟩
      · exact ⟨2, 5, by decide, rfl, rfl, by simp [wb]; linarith⟩
      · exact ⟨1, 3, by decide, rfl, rfl, by simp [wb]; norm_num⟩
    have hsub : ({⟨a, Finset.mem_univ _⟩, ⟨b, Finset.mem_univ _⟩} :
        Finset {g // Xb g ∈ (Finset.univ : Finset (Fin 3))}) ⊆
        bundle (fun g : {g // Xb g ∈ (Finset.univ : Finset (Fin 3))} =>
          (⟨part g.1, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin 3)))) k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · exact Subtype.ext hka
      · exact Subtype.ext hkb
    refine hval.trans (le_trans (le_of_eq ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => wb_nonneg 0 g.1))
    rw [Finset.sum_pair fun h => hab (congrArg Subtype.val h)]
  have hle := h Finset.univ ⟨0, Finset.mem_univ 0⟩
  rw [value_Xb_zero] at hle
  have : 2 / (φ + 2) * 2 ≤ 2 / (φ + 2) * restrictedMaximinShare wb Xb Finset.univ
      ⟨0, Finset.mem_univ 0⟩ := mul_le_mul_of_nonneg_left hμ (by positivity)
  have h3 : 1 < 2 / (φ + 2) * 2 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    linarith
  linarith

example : ∃ X : Fin 6 → Fin 3, IsAlphaGMMS wb X (2 / (φ + 2)) ∧ X ≠ Xb := by
  obtain ⟨X, -, -, h⟩ := exists_isEF1_approxEFX_gmms wb wb_nonneg
  exact ⟨X, h, fun hX => not_gmms_Xb (hX ▸ h)⟩

end MathlibExtTest.GameTheory.FairDivision.GoldenRatioEFX
