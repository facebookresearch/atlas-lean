/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.StarPairing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Trigonometrically convex profiles on the circle with values in a star

Let `θ ↦ (W · θ, U θ)` be a continuous `2π`-periodic map to the star with rays indexed by `B` such
that all functions `U - 2 * W b` are `ρ`-trigonometrically convex. If `U` does not vanish
identically and no ray contains the whole image, then `2 * ρ` is an integer `n ≥ 2`, and the
integral of every `W b` over a period is a multiple of `(∫ U) / n`.
-/

public section

open Set MeasureTheory Real

namespace ValueDistribution

variable {B : Type*} {ρ : ℝ} {U : ℝ → ℝ} {W : B → ℝ → ℝ}

-- On a connected set on which the height is positive, the ray does not change.
theorem eqOn_of_isPreconnected_of_isStarPoint (hU : Continuous U) (hW : ∀ b, Continuous (W b))
    (hstar : ∀ θ, IsStarPoint (W · θ) (U θ)) {S : Set ℝ} (hS : IsPreconnected S)
    (hpos : ∀ θ ∈ S, 0 < U θ) {b : B} {θ₀ : ℝ} (hθ₀ : θ₀ ∈ S) (hb : W b θ₀ = U θ₀) :
    ∀ θ ∈ S, W b θ = U θ := by
  intro θ hθ
  by_contra hne
  have h0 : W b θ = 0 := ((hstar θ).eq_or_eq_zero b).resolve_left hne
  obtain ⟨t, htS, ht1, ht2⟩ := isPreconnected_closed_iff.1 hS {θ | W b θ = U θ} {θ | W b θ = 0}
    (isClosed_eq (hW b) hU) (isClosed_eq (hW b) continuous_const)
    (fun t _ ↦ (hstar t).eq_or_eq_zero b) ⟨θ₀, hθ₀, hb⟩ ⟨θ, hθ, h0⟩
  have := hpos t htS
  simp only [mem_ofPred_eq] at ht1 ht2
  linarith

-- At a zero `α` of the height, the height is symmetric about `α`, up to distance `π / ρ`; moreover
-- the points at `α + t` and `α - t` lie on different rays, unless the height vanishes there.
theorem eq_reflection_of_eq_zero (hstar : ∀ θ, IsStarPoint (W · θ) (U θ))
    (hconv : ∀ b θ t, 0 ≤ t → ρ * t ≤ π → 2 * cos (ρ * t) * (U θ - 2 * W b θ) ≤
      (U (θ + t) - 2 * W b (θ + t)) + (U (θ - t) - 2 * W b (θ - t)))
    {α t : ℝ} (hα : U α = 0) (ht : 0 ≤ t) (hρt : ρ * t ≤ π) :
    U (α + t) = U (α - t) ∧ ∀ b, W b (α + t) = U (α + t) → W b (α - t) = 0 := by
  have hWα (b : B) : W b α = 0 := by
    have h1 := (hstar α).coord_nonneg b
    have h2 := (hstar α).coord_le b
    rw [hα] at h2
    exact le_antisymm h2 h1
  have key (b : B) : 0 ≤ (U (α + t) - 2 * W b (α + t)) + (U (α - t) - 2 * W b (α - t)) := by
    have := hconv b α t ht hρt
    rw [hα, hWα b] at this
    simpa using this
  have h1 : U (α + t) ≤ U (α - t) := by
    obtain ⟨hp, ⟨h0, -⟩ | ⟨b, hb, -⟩⟩ := hstar (α + t)
    · rw [h0]
      exact (hstar (α - t)).nonneg
    · have h2 := key b
      have h3 := (hstar (α - t)).coord_nonneg b
      simp only at hb
      linarith
  have h2 : U (α - t) ≤ U (α + t) := by
    obtain ⟨hp, ⟨h0, -⟩ | ⟨b, hb, -⟩⟩ := hstar (α - t)
    · rw [h0]
      exact (hstar (α + t)).nonneg
    · have h2 := key b
      have h3 := (hstar (α + t)).coord_nonneg b
      simp only at hb
      linarith
  have h3 := le_antisymm h1 h2
  refine ⟨h3, fun b hb ↦ ?_⟩
  have h4 := key b
  have h5 := (hstar (α - t)).coord_nonneg b
  linarith

-- If the height is positive between two consecutive zeros `α < β`, then `ρ * (β - α) = π`.
theorem mul_sub_eq_pi_of_consecutive_zeros (hU : Continuous U) (hW : ∀ b, Continuous (W b))
    (hstar : ∀ θ, IsStarPoint (W · θ) (U θ))
    (hconv : ∀ b θ t, 0 ≤ t → ρ * t ≤ π → 2 * cos (ρ * t) * (U θ - 2 * W b θ) ≤
      (U (θ + t) - 2 * W b (θ + t)) + (U (θ - t) - 2 * W b (θ - t)))
    (hρ : 0 ≤ ρ) (hlab : ∀ b, ∃ θ, W b θ ≠ U θ) {α β : ℝ} (hαβ : α < β) (hα : U α = 0)
    (hβ : U β = 0) (hpos : ∀ θ ∈ Ioo α β, 0 < U θ) :
    ρ * (β - α) = π := by
  set m := (α + β) / 2 with hm
  have hmI : m ∈ Ioo α β := ⟨by linarith, by linarith⟩
  have hUm := hpos m hmI
  -- the ray of the interval, and another ray
  obtain ⟨b, hb, hb'⟩ : ∃ b, W b m = U m ∧ ∀ c, c ≠ b → W c m = 0 := by
    obtain ⟨-, ⟨h0, -⟩ | h⟩ := hstar m
    · exact absurd h0 hUm.ne'
    · exact h
  obtain ⟨c, hcb⟩ : ∃ c, c ≠ b := by
    obtain ⟨θ, hθ⟩ := hlab b
    obtain ⟨-, ⟨h0, h0'⟩ | ⟨c, hc, -⟩⟩ := hstar θ
    · exact absurd ((h0' b).trans h0.symm) hθ
    · refine ⟨c, ?_⟩
      rintro rfl
      exact hθ hc
  have hWb : ∀ θ ∈ Icc α β, W b θ = U θ := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | h1
    · have h1 := (hstar α).coord_nonneg b
      have h2 := (hstar α).coord_le b
      rw [hα] at h2 ⊢
      exact le_antisymm h2 h1
    rcases eq_or_lt_of_le hθ.2 with rfl | h2
    · have h1 := (hstar θ).coord_nonneg b
      have h2 := (hstar θ).coord_le b
      rw [hβ] at h2 ⊢
      exact le_antisymm h2 h1
    exact eqOn_of_isPreconnected_of_isStarPoint hU hW hstar isPreconnected_Ioo hpos hmI hb θ
      ⟨h1, h2⟩
  have hWc : ∀ θ ∈ Icc α β, W c θ = 0 := by
    intro θ hθ
    rcases (hstar θ).eq_or_eq_zero c with h | h
    · obtain ⟨-, ⟨h0, h0'⟩ | ⟨d, hd, hd'⟩⟩ := hstar θ
      · exact h0' c
      · by_contra hne
        have hdc : c = d := by
          by_contra hcd
          exact hne (hd' c hcd)
        have h1 : W b θ = 0 := hd' b (fun h ↦ hcb (hdc.trans h.symm))
        rw [hWb θ hθ] at h1
        exact hne (h.trans h1)
    · exact h
  -- the functional equation about the midpoint
  have hfun (t : ℝ) (ht : 0 ≤ t) (hρt : ρ * t ≤ π) (htL : t ≤ (β - α) / 2) :
      U (m + t) + U (m - t) = 2 * cos (ρ * t) * U m := by
    have h1 : m + t ∈ Icc α β := ⟨by linarith, by linarith⟩
    have h2 : m - t ∈ Icc α β := ⟨by linarith, by linarith⟩
    have h3 := hconv b m t ht hρt
    have h4 := hconv c m t ht hρt
    rw [hWb _ h1, hWb _ h2, hb] at h3
    rw [hWc _ h1, hWc _ h2, hWc m ⟨hmI.1.le, hmI.2.le⟩] at h4
    linarith
  set l := (β - α) / 2 with hl
  have hl0 : 0 < l := by linarith
  have hml : m + l = β := by linarith
  have hml' : m - l = α := by linarith
  have hρl : ρ * l = π / 2 := by
    rcases lt_trichotomy (ρ * l) (π / 2) with h | h | h
    · have h1 := hfun l hl0.le (by linarith [pi_pos]) le_rfl
      rw [hml, hml', hα, hβ] at h1
      have h2 : 0 < cos (ρ * l) := cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], h⟩
      nlinarith
    · exact h
    · exfalso
      have hρ0 : 0 < ρ := by
        rcases hρ.eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at h
          linarith [pi_pos]
        · exact h0
      set t := min l (π / ρ) with ht
      have ht0 : 0 ≤ t := le_min hl0.le (by positivity)
      have ht1 : ρ * t ≤ π := by
        calc ρ * t ≤ ρ * (π / ρ) := mul_le_mul_of_nonneg_left (min_le_right _ _) hρ
          _ = π := by field_simp
      have ht2 : π / 2 < ρ * t := by
        rcases min_choice l (π / ρ) with h' | h' <;> rw [ht, h']
        · exact h
        · have : ρ * (π / ρ) = π := by field_simp
          linarith [pi_pos]
      have h1 := hfun t ht0 ht1 (min_le_left _ _)
      have h2 : cos (ρ * t) < 0 := cos_neg_of_pi_div_two_lt_of_lt ht2 (by linarith [pi_pos])
      have h3 := (hstar (m + t)).nonneg
      have h4 := (hstar (m - t)).nonneg
      nlinarith
  have : β - α = 2 * l := by rw [hl]; ring
  rw [this]
  linear_combination 2 * hρl

-- There are consecutive zeros `α < β` of the height with positive height in between.
theorem exists_consecutive_zeros (hU : Continuous U) (hW : ∀ b, Continuous (W b))
    (hUper : Function.Periodic U (2 * π)) (hstar : ∀ θ, IsStarPoint (W · θ) (U θ))
    (hne : ∃ θ, U θ ≠ 0) (hlab : ∀ b, ∃ θ, W b θ ≠ U θ) :
    ∃ α β, α < β ∧ U α = 0 ∧ U β = 0 ∧ ∀ θ ∈ Ioo α β, 0 < U θ := by
  obtain ⟨z, hz⟩ : ∃ z, U z = 0 := by
    by_contra! h
    obtain ⟨-, ⟨h0, -⟩ | ⟨b, hb, -⟩⟩ := hstar 0
    · exact h 0 h0
    · obtain ⟨θ, hθ⟩ := hlab b
      exact hθ (eqOn_of_isPreconnected_of_isStarPoint hU hW hstar isPreconnected_univ
        (fun θ _ ↦ lt_of_le_of_ne (hstar θ).nonneg (h θ).symm) (mem_univ 0) hb θ (mem_univ θ))
  obtain ⟨θ₀, hθ₀⟩ := hne
  have hpos₀ : 0 < U θ₀ := lt_of_le_of_ne (hstar θ₀).nonneg hθ₀.symm
  have hclosed : IsClosed {θ | U θ = 0} := isClosed_eq hU continuous_const
  have h2π : 0 < 2 * π := by positivity
  obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z₁ ≤ θ₀, U z₁ = 0 := by
    obtain ⟨n, hn⟩ := exists_nat_ge ((z - θ₀) / (2 * π))
    rw [div_le_iff₀ h2π] at hn
    exact ⟨z - n * (2 * π), by linarith, by rw [hUper.sub_nat_mul_eq]; exact hz⟩
  obtain ⟨z₂, hz₂, hz₂'⟩ : ∃ z₂ ≥ θ₀, U z₂ = 0 := by
    obtain ⟨n, hn⟩ := exists_nat_ge ((θ₀ - z) / (2 * π))
    rw [div_le_iff₀ h2π] at hn
    exact ⟨z + n * (2 * π), by linarith, by rw [hUper.nat_mul n z]; exact hz⟩
  have hK₁ : IsCompact (Icc z₁ θ₀ ∩ {θ | U θ = 0}) := isCompact_Icc.inter_right hclosed
  have hK₂ : IsCompact (Icc θ₀ z₂ ∩ {θ | U θ = 0}) := isCompact_Icc.inter_right hclosed
  have hne₁ : (Icc z₁ θ₀ ∩ {θ | U θ = 0}).Nonempty := ⟨z₁, ⟨le_rfl, hz₁⟩, hz₁'⟩
  have hne₂ : (Icc θ₀ z₂ ∩ {θ | U θ = 0}).Nonempty := ⟨z₂, ⟨hz₂, le_rfl⟩, hz₂'⟩
  have hα := hK₁.sSup_mem hne₁
  have hβ := hK₂.sInf_mem hne₂
  set α := sSup (Icc z₁ θ₀ ∩ {θ | U θ = 0})
  set β := sInf (Icc θ₀ z₂ ∩ {θ | U θ = 0})
  have hα0 : U α = 0 := hα.2
  have hβ0 : U β = 0 := hβ.2
  have hαθ : α < θ₀ := by
    refine lt_of_le_of_ne hα.1.2 fun h ↦ hθ₀ ?_
    rw [← h]
    exact hα0
  have hβθ : θ₀ < β := by
    refine lt_of_le_of_ne hβ.1.1 fun h ↦ hθ₀ ?_
    rw [h]
    exact hβ0
  refine ⟨α, β, hαθ.trans hβθ, hα0, hβ0, fun θ hθ ↦ ?_⟩
  refine lt_of_le_of_ne (hstar θ).nonneg fun h ↦ ?_
  rcases le_total θ θ₀ with hle | hle
  · have := le_csSup hK₁.bddAbove (a := θ) ⟨⟨hα.1.1.trans hθ.1.le, hle⟩, h.symm⟩
    exact absurd hθ.1 (not_lt.2 this)
  · have := csInf_le hK₂.bddBelow (a := θ) ⟨⟨hle, hθ.2.le.trans hβ.1.2⟩, h.symm⟩
    exact absurd hθ.2 (not_lt.2 this)

/-- **Profiles in a star.** Let `θ ↦ (W · θ, U θ)` be a continuous `2π`-periodic map to the star
with rays indexed by `B` such that every `U - 2 * W b` is `ρ`-trigonometrically convex, `ρ ≥ 0`. If
`U` is not identically zero and no ray contains the whole image, then `2 * ρ = n` for an integer
`n ≥ 2` and, for every `b`, `n * ∫ W b = p * ∫ U` over a period for some natural number `p`. -/
theorem exists_nat_two_mul_eq_of_trigConvex (hU : Continuous U) (hW : ∀ b, Continuous (W b))
    (hUper : Function.Periodic U (2 * π)) (hWper : ∀ b, Function.Periodic (W b) (2 * π))
    (hstar : ∀ θ, IsStarPoint (W · θ) (U θ))
    (hconv : ∀ b θ t, 0 ≤ t → ρ * t ≤ π → 2 * cos (ρ * t) * (U θ - 2 * W b θ) ≤
      (U (θ + t) - 2 * W b (θ + t)) + (U (θ - t) - 2 * W b (θ - t)))
    (hρ : 0 ≤ ρ) (hne : ∃ θ, U θ ≠ 0) (hlab : ∀ b, ∃ θ, W b θ ≠ U θ) :
    ∃ n : ℕ, 2 ≤ n ∧ 2 * ρ = n ∧
      ∀ b, ∃ p : ℕ, n * ∫ θ in 0..2 * π, W b θ = p * ∫ θ in 0..2 * π, U θ := by
  classical
  obtain ⟨α, β, hαβ, hα, hβ, hpos⟩ := exists_consecutive_zeros hU hW hUper hstar hne hlab
  have hL := mul_sub_eq_pi_of_consecutive_zeros hU hW hstar hconv hρ hlab hαβ hα hβ hpos
  set L := β - α with hLdef
  have hL0 : 0 < L := sub_pos.2 hαβ
  have hβL : β = α + L := by rw [hLdef]; ring
  set I₀ := ∫ θ in α..α + L, U θ with hI₀
  -- the intervals `[α + j L, α + (j + 1) L]`
  have hint (j : ℕ) : U (α + j * L) = 0 ∧ U (α + (j + 1 : ℕ) * L) = 0 ∧
      (∀ t ∈ Ioo 0 L, 0 < U (α + j * L + t)) ∧
      ∫ θ in (α + j * L)..(α + (j + 1 : ℕ) * L), U θ = I₀ := by
    induction j with
    | zero =>
      refine ⟨by simpa using hα, by simpa [← hβL] using hβ, fun t ht ↦ ?_, by simp [hI₀]⟩
      simpa using hpos (α + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      set α' := α + (j + 1 : ℕ) * L with hα'
      have e1 : α + j * L = α' - L := by rw [hα']; push_cast; ring
      have e2 : α + (j + 1 + 1 : ℕ) * L = α' + L := by rw [hα']; push_cast; ring
      have hrefl (t : ℝ) (ht : 0 ≤ t) (htL : t ≤ L) : U (α' + t) = U (α' - t) :=
        (eq_reflection_of_eq_zero hstar hconv h2 ht
          (hL ▸ mul_le_mul_of_nonneg_left htL hρ)).1
      refine ⟨h2, ?_, fun t ht ↦ ?_, ?_⟩
      · rw [e2, hrefl L hL0.le le_rfl, ← e1]
        exact h1
      · rw [hrefl t ht.1.le ht.2.le]
        have := h3 (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [e1] at this
        convert this using 2
        ring
      · rw [e2, ← h4, e1]
        have h5 : ∫ θ in α'..α' + L, U θ = ∫ t in (0 : ℝ)..L, U (α' + t) := by
          rw [intervalIntegral.integral_comp_add_left (fun x ↦ U x) α', add_zero]
        have h6 : ∫ θ in (α' - L)..α', U θ = ∫ t in (0 : ℝ)..L, U (α' - t) := by
          rw [intervalIntegral.integral_comp_sub_left (fun x ↦ U x) α', sub_zero]
        rw [h5, h6]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hL0.le] at ht
        exact hrefl t ht.1 ht.2
  -- the period is a multiple of `L`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * π = n * L := by
    refine ⟨⌊2 * π / L⌋₊, ?_⟩
    have h1 : (⌊2 * π / L⌋₊ : ℝ) * L ≤ 2 * π :=
      (le_div_iff₀ hL0).1 (Nat.floor_le (by positivity))
    have h2 : 2 * π < (⌊2 * π / L⌋₊ + 1) * L := (div_lt_iff₀ hL0).1 (Nat.lt_floor_add_one _)
    rcases h1.eq_or_lt with h | h
    · exact h.symm
    · exfalso
      have h3 := (hint ⌊2 * π / L⌋₊).2.2.1 (2 * π - ⌊2 * π / L⌋₊ * L) ⟨by linarith, by linarith⟩
      have h4 : α + ⌊2 * π / L⌋₊ * L + (2 * π - ⌊2 * π / L⌋₊ * L) = α + 2 * π := by ring
      rw [h4, hUper α, hα] at h3
      exact lt_irrefl _ h3
  have hnρ : 2 * ρ = n := by
    have h1 : (2 * ρ) * L = n * L := by rw [← hn]; linear_combination 2 * hL
    exact mul_right_cancel₀ hL0.ne' h1
  -- the ray is constant on each interval
  have hray (b : B) (j : ℕ) : (∀ θ ∈ Icc (α + j * L) (α + (j + 1 : ℕ) * L), W b θ = U θ) ∨
      ∀ θ ∈ Icc (α + j * L) (α + (j + 1 : ℕ) * L), W b θ = 0 := by
    obtain ⟨h1, h2, h3, -⟩ := hint j
    have e : α + (j + 1 : ℕ) * L = α + j * L + L := by push_cast; ring
    have h3' : ∀ θ ∈ Ioo (α + j * L) (α + (j + 1 : ℕ) * L), 0 < U θ := by
      intro θ hθ
      have := h3 (θ - (α + j * L)) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      simpa using this
    have hzero (θ : ℝ) (hθ : U θ = 0) : W b θ = 0 := by
      have h1 := (hstar θ).coord_nonneg b
      have h2 := (hstar θ).coord_le b
      rw [hθ] at h2
      exact le_antisymm h2 h1
    have hbd (θ : ℝ) (hθ : θ ∈ Icc (α + j * L) (α + (j + 1 : ℕ) * L)) :
        U θ = 0 ∨ θ ∈ Ioo (α + j * L) (α + (j + 1 : ℕ) * L) := by
      rcases eq_or_lt_of_le hθ.1 with h | h
      · exact .inl (h ▸ h1)
      rcases eq_or_lt_of_le hθ.2 with h' | h'
      · exact .inl (h' ▸ h2)
      · exact .inr ⟨h, h'⟩
    by_cases hex : ∃ θ₀ ∈ Ioo (α + j * L) (α + (j + 1 : ℕ) * L), W b θ₀ = U θ₀
    · obtain ⟨θ₀, hθ₀, hb⟩ := hex
      refine .inl fun θ hθ ↦ ?_
      rcases hbd θ hθ with h | h
      · rw [h, hzero θ h]
      · exact eqOn_of_isPreconnected_of_isStarPoint hU hW hstar isPreconnected_Ioo h3' hθ₀ hb θ h
    · push Not at hex
      refine .inr fun θ hθ ↦ ?_
      rcases hbd θ hθ with h | h
      · exact hzero θ h
      · exact ((hstar θ).eq_or_eq_zero b).resolve_left (hex θ h)
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [pi_ne_zero] at hn
  have hsum (g : ℝ → ℝ) (hg : Continuous g) (hgper : Function.Periodic g (2 * π)) :
      ∫ θ in 0..2 * π, g θ =
        ∑ j ∈ Finset.range n, ∫ θ in (α + j * L)..(α + (j + 1 : ℕ) * L), g θ := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ ↦ α + j * L)
      (fun j _ ↦ hg.intervalIntegrable _ _)]
    have := hgper.intervalIntegral_add_eq 0 α
    rw [zero_add] at this
    rw [this, hn]
    simp
  refine ⟨n, ?_, hnρ, fun b ↦ ?_⟩
  · -- `n ≠ 1`: neighbouring intervals lie on different rays
    by_contra! hlt
    have hn1 : n = 1 := by lia
    rw [hn1, Nat.cast_one, one_mul] at hn
    have h1 : 0 < U (α + L / 2) := by
      simpa using (hint 0).2.2.1 (L / 2) ⟨by linarith, by linarith⟩
    obtain ⟨-, ⟨h0, -⟩ | ⟨b, hb, -⟩⟩ := hstar (α + L / 2)
    · exact h1.ne' h0
    · have h2 := (eq_reflection_of_eq_zero hstar hconv hα (t := L / 2) (by linarith)
        (by nlinarith)).2 b hb
      have h3 : W b (α - L / 2) = W b (α + L / 2) := by
        rw [← hWper b (α - L / 2), hn]
        ring_nf
      simp only at hb
      rw [h3, hb] at h2
      exact h1.ne' h2
  · set p := ∑ j ∈ Finset.range n,
      if ∀ θ ∈ Icc (α + j * L) (α + (j + 1 : ℕ) * L), W b θ = U θ then 1 else 0 with hp
    refine ⟨p, ?_⟩
    have h1 : ∫ θ in 0..2 * π, U θ = n * I₀ := by
      rw [hsum U hU hUper, Finset.sum_congr rfl fun j _ ↦ (hint j).2.2.2]
      simp
    have h2 : ∫ θ in 0..2 * π, W b θ = p * I₀ := by
      rw [hsum (W b) (hW b) (hWper b), hp, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle : α + j * L ≤ α + (j + 1 : ℕ) * L := by push_cast; nlinarith
      split_ifs with h
      · rw [Nat.cast_one, one_mul, ← (hint j).2.2.2]
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le hle] at hθ
        exact h θ hθ
      · rw [Nat.cast_zero, zero_mul]
        have h' := (hray b j).resolve_left h
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0), intervalIntegral.integral_zero]
        intro θ hθ
        rw [uIcc_of_le hle] at hθ
        exact h' θ hθ
    rw [h1, h2]
    ring

end ValueDistribution
