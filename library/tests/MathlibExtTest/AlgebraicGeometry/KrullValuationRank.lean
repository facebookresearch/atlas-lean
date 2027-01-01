/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.KrullValuationRank

open MathlibExt.AlgebraicGeometry.KrullValuationRank IsLocalRing

variable {K : Type*} [Field K] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

-- For a subgroup, `Set.OrdConnected` is the usual definition of a convex (isolated) subgroup.
example (Δ : AddSubgroup Γ) :
    (Δ : Set Γ).OrdConnected ↔ ∀ γ δ : Γ, δ ∈ Δ → 0 ≤ γ → γ ≤ δ → γ ∈ Δ := by
  constructor
  · intro h γ δ hδ h0 hle
    exact h.out Δ.zero_mem hδ ⟨h0, hle⟩
  · intro h
    refine ⟨fun x hx y hy z hz => ?_⟩
    have := h (z - x) (y - x) (Δ.sub_mem hy hx) (sub_nonneg.2 hz.1) (sub_le_sub_right hz.2 x)
    simpa using Δ.add_mem this hx

-- The zero ideal has no nonzero element, so it gives the whole value group.
example (v : AddValuation K (WithTop Γ)) (A : ValuationSubring K) :
    convexSubgroupOfPrime v (⊥ : Ideal A) = Set.univ := by
  ext γ
  simp only [convexSubgroupOfPrime, idealValues, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  constructor <;> rintro ⟨x, hx, h0, -⟩ <;> exact h0 (by simp [(Ideal.mem_bot).mp hx])

-- The maximal ideal of the valuation ring gives the trivial subgroup: every positive value is
-- the value of a nonzero element of the maximal ideal.
example (v : AddValuation K (WithTop Γ)) (A : ValuationSubring K)
    (hv : ∀ γ : Γ, ∃ x : K, v x = (γ : WithTop Γ)) (hA : ∀ x : K, x ∈ A ↔ 0 ≤ v x) :
    convexSubgroupOfPrime v (maximalIdeal A) = {0} := by
  have pos (γ : Γ) (h : 0 < γ) : γ ∈ idealValues v (maximalIdeal A) := by
    obtain ⟨x, hx⟩ := hv γ
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hxA : x ∈ A := (hA x).2 (hx ▸ WithTop.coe_nonneg.2 h.le)
    refine ⟨⟨x, hxA⟩, ?_, hx0, hx⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have hinv : (0 : WithTop Γ) ≤ v ((u⁻¹ : Aˣ) : A) := (hA _).1 (Subtype.property _)
    have hmul : v x + v ((u⁻¹ : Aˣ) : A) = 0 := by
      rw [← v.map_mul, show x = ((u : A) : K) by rw [hu], ← MulMemClass.coe_mul, Units.mul_inv,
        OneMemClass.coe_one, v.map_one]
    rw [hx] at hmul
    exact absurd hmul (add_pos_of_pos_of_nonneg (WithTop.coe_pos.2 h) hinv).ne'
  ext γ
  simp only [convexSubgroupOfPrime, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy γ 0 with h | h | h
    · exact absurd (pos _ (neg_pos.2 h)) h2
    · exact h
    · exact absurd (pos _ h) h1
  · rintro rfl
    have hz : (0 : Γ) ∉ idealValues v (maximalIdeal A) := by
      rintro ⟨x, hx, h0, h⟩
      rw [mem_maximalIdeal, mem_nonunits_iff] at hx
      have hx' : v ((x : K)⁻¹) = 0 := by
        rw [AddValuation.map_inv, h]; simp
      exact hx ⟨⟨x, ⟨_, (hA _).2 hx'.ge⟩, Subtype.ext (mul_inv_cancel₀ h0),
        Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
    simpa using hz
