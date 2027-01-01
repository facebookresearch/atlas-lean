/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.SmallDisplacement

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import MathlibExt.GroupTheory.SmallCancellation.Internal.Displacement
import MathlibExt.GroupTheory.SmallCancellation.Internal.Orbits
import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.PrimitiveRoots

/-!
# Rescaled stages

This file divides the distances of a stage with gap constant `ρ` by a number `lam > 0` with
`⌈δ / lam⌉ + 1 ≤ δ`, rounding up. If also `⌈D / lam⌉ + 1 ≤ D`, the result is a stage with gap
constant `ρ lam` and the same other constants (`stage_scaled`). If `ρ (7 δ + 1) + 1 < 2 ^ (J + 1)`
and `lam ≥ KJ δ J` for some `J`, the translates of the axes of the relators of the rescaled space at
threshold `T` are `(5 T + 4)`-quasi-convex (`scaled_qconvex`), and an element outside `N⟨z⟩` that
is, modulo `N⟨z⟩`, a power of a conjugate of such a relator moves only points within `2 E + 5 T + 2`
of the axis of this conjugate by at most `E`, for every `E` (`scaled_axNear`).
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal

open SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

section Scaled
variable {z : Γ} {δ D ρ n C : ℕ} {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}

/-- The part of the quasi-convexity constant of a relator axis that depends on the gap `ρ` of the
stage, where `ρ (7 δ + 1) + 1 < 2 ^ (J + 1)`. -/
abbrev KJ (δ J : ℕ) : ℕ := 13 * ((J + 1) * ((2 * J + 1) * (7 * δ + 1))) + 50 * δ + 6

/-- If `ρ (7 δ + 1) + 1 < 2 ^ (J + 1)`, the translates of the axis of a relator element at threshold
`T` are `(5 T + KJ δ J)`-quasi-convex. -/
private theorem relSet_qconvex (hs : Stage z δ D ρ n C N S x₀) {T : ℕ} {R : Γ}
    (hR : R ∈ relSet z n N S x₀ T) (J : ℕ) (hJ : ρ * (7 * δ + 1) + 1 < 2 ^ (J + 1)) (g : Γ) :
    S.QConvex (S.act g '' S.axisOf x₀ R) (5 * T + KJ δ J) := by
  have hgap := (hs.gap R).resolve_left hR.1
  have hT := hR.2.2
  have hgap' : ∀ y : S.V, ∀ k : ℕ, k ≤ ρ * S.d y (S.act (R ^ k) y) := by
    intro y k
    have := S.gap_everywhere hgap y (k : ℤ)
    rwa [Int.natAbs_natCast, zpow_natCast] at this
  obtain ⟨J', hJ', hqc⟩ := S.orbit_qc_log R ρ hgap' x₀
  have hJJ : J' ≤ J := by
    have : 2 ^ J' < 2 ^ (J + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  have hmono : (J' + 1) * ((2 * J' + 1) * (7 * δ + 1)) ≤ (J + 1) * ((2 * J + 1) * (7 * δ + 1)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  -- the case of an increasing pair of exponents
  have key : ∀ (i : ℤ) (k : ℕ) (q : S.V), S.d (S.act g (S.act (R ^ i) x₀)) q +
      S.d q (S.act g (S.act (R ^ (i + k)) x₀)) =
      S.d (S.act g (S.act (R ^ i) x₀)) (S.act g (S.act (R ^ (i + k)) x₀)) →
      ∃ y ∈ S.act g '' S.axisOf x₀ R, S.d q y ≤ 5 * T + KJ δ J := by
    intro i k q hq
    have t1 : ∀ v : S.V, S.d (S.act g (S.act (R ^ i) x₀)) v =
        S.d x₀ (S.act (g * R ^ i)⁻¹ v) := by
      intro v
      have := S.act_iso (g * R ^ i) x₀ (S.act (g * R ^ i)⁻¹ v)
      rw [S.act_cancel_inv, S.act_mul] at this
      exact this
    have t2 : ∀ v (j : ℕ), S.d v (S.act g (S.act (R ^ (i + j)) x₀)) =
        S.d (S.act (g * R ^ i)⁻¹ v) (S.act (R ^ j) x₀) := by
      intro v j
      have := S.act_iso (g * R ^ i) (S.act (g * R ^ i)⁻¹ v) (S.act (R ^ j) x₀)
      rw [S.act_cancel_inv] at this
      rw [← this, ← S.act_mul, ← S.act_mul]
      congr 2
      rw [zpow_add, zpow_natCast, mul_assoc]
    rw [t1, t2, t1, ← S.act_mul, ← S.act_mul] at hq
    have e : (g * R ^ i)⁻¹ * g * R ^ (i + k) = R ^ k := by
      rw [zpow_add, zpow_natCast]; group
    rw [e] at hq
    obtain ⟨i', hi', hd⟩ := hqc k _ hq
    refine ⟨S.act g (S.act (R ^ (i + i')) x₀), ⟨_, ⟨i + i', rfl⟩, rfl⟩, ?_⟩
    rw [t2]
    refine le_trans hd ?_
    unfold KJ
    omega
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ _ ⟨_, ⟨b, rfl⟩, rfl⟩ q hq
  beta_reduce at hq
  rcases le_total a b with h | h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have e : b = a + k := by omega
    subst e
    exact key a k q hq
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have e : a = b + k := by omega
    subst e
    refine key b k q ?_
    have c1 := S.d_comm (S.act g (S.act (R ^ b) x₀)) q
    have c2 := S.d_comm q (S.act g (S.act (R ^ (b + (k : ℤ))) x₀))
    have c3 := S.d_comm (S.act g (S.act (R ^ b) x₀)) (S.act g (S.act (R ^ (b + (k : ℤ))) x₀))
    omega

/-- **A rescaled stage is a stage**: if `lam > 0`, `⌈δ / lam⌉ + 1 ≤ δ` and `⌈D / lam⌉ + 1 ≤ D`, then
a stage with gap constant `ρ` becomes, after division of its distances by `lam`, a stage with gap
constant `ρ lam` and the same other constants. -/
theorem stage_scaled (hs : Stage z δ D ρ n C N S x₀) (lam : ℕ) (hlam : 0 < lam)
    (hδ : (δ ⌈/⌉ lam) + 1 ≤ δ) (hD : (D ⌈/⌉ lam) + 1 ≤ D) :
    Stage z δ D (ρ * lam) n C N (S.scaled lam hlam hδ) x₀ := by
  have hd : ∀ x y : S.V, (S.scaled lam hlam hδ).d x y = (S.d x y ⌈/⌉ lam) := fun _ _ => rfl
  refine ⟨hs.normal, hs.isolated, hs.zinf, hs.triv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [← hs.zero_iff g]
    exact S.rescale_d_eq_zero lam hlam _ _
  · intro g
    rcases hs.gap g with h' | h'
    · exact Or.inl h'
    · exact Or.inr (S.rescale_gap lam hlam ρ x₀ g h')
  · intro x y g h' hxy
    apply hs.comm x y g h'
    apply GSpace.rescale_overlap lam hlam D C
    change D + C * ((S.d x (S.act g x) ⌈/⌉ lam) + (S.d y (S.act g y) ⌈/⌉ lam) +
      (S.d x (S.act h' x) ⌈/⌉ lam) + (S.d y (S.act h' y) ⌈/⌉ lam)) ≤ (S.d x y ⌈/⌉ lam) at hxy
    omega
  · intro x y g h1 h2
    have := GSpace.rescale_rot lam hlam D C _ _ _ (hs.rot x y g h1 h2)
    change (S.d x y ⌈/⌉ lam) ≤ D + C * ((S.d x (S.act g x) ⌈/⌉ lam) +
      (S.d y (S.act g y) ⌈/⌉ lam))
    omega
  · intro R
    refine (hs.proper (R * lam)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨g, ?_, rfl⟩
    have hs' := ceilDiv_spec (a := S.d x₀ (S.act g x₀)) hlam
    change (S.d x₀ (S.act g x₀) ⌈/⌉ lam) ≤ R at hg
    change S.d x₀ (S.act g x₀) ≤ R * lam
    have := Nat.mul_le_mul_left lam hg
    nlinarith
  · intro v
    obtain ⟨g, hg⟩ := hs.cocpt v
    refine ⟨g, ?_⟩
    have : (S.d v (S.act g x₀) ⌈/⌉ lam) ≤ (D ⌈/⌉ lam) := (gc_mul_ceilDiv hlam).monotone_l hg
    change (S.d v (S.act g x₀) ⌈/⌉ lam) ≤ D
    omega

/-- If `lam > 0`, `⌈δ / lam⌉ + 1 ≤ δ`, `ρ (7 δ + 1) + 1 < 2 ^ (J + 1)` and `lam ≥ KJ δ J`, the
translates of the axes of the relator elements of the rescaled space at threshold `T` are
`(5 T + 4)`-quasi-convex. -/
theorem scaled_qconvex (hs : Stage z δ D ρ n C N S x₀) (J : ℕ)
    (hJ : ρ * (7 * δ + 1) + 1 < 2 ^ (J + 1)) (lam : ℕ) (hlam : 0 < lam)
    (hδ : (δ ⌈/⌉ lam) + 1 ≤ δ) (hlamJ : KJ δ J ≤ lam) {T : ℕ} {R : Γ}
    (hR : R ∈ relSet z n N (S.scaled lam hlam hδ) x₀ T) (g : Γ) :
    (S.scaled lam hlam hδ).QConvex
      ((S.scaled lam hlam hδ).act g '' (S.scaled lam hlam hδ).axisOf x₀ R) (5 * T + 4) := by
  have hRS : R ∈ relSet z n N S x₀ (lam * T) := by
    refine ⟨hR.1, hR.2.1, ?_⟩
    have h1 := (ceilDiv_spec (a := S.d x₀ (S.act R x₀)) hlam).1
    have h2 : (S.d x₀ (S.act R x₀) ⌈/⌉ lam) ≤ T := hR.2.2
    exact le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hq := relSet_qconvex hs hRS J hJ g
  intro a ha b hb q hab
  change (S.d a q ⌈/⌉ lam) + (S.d q b ⌈/⌉ lam) = (S.d a b ⌈/⌉ lam) at hab
  have s1 := (ceilDiv_spec (a := S.d a q) hlam).1
  have s2 := (ceilDiv_spec (a := S.d q b) hlam).1
  have s3 := (ceilDiv_spec (a := S.d a b) hlam).2
  have hexc : S.d a q + S.d q b ≤ S.d a b + lam := by
    have e : lam * (S.d a q ⌈/⌉ lam) + lam * (S.d q b ⌈/⌉ lam) = lam * (S.d a b ⌈/⌉ lam) := by
      rw [← Nat.mul_add, hab]
    omega
  obtain ⟨q₁, hq1, hq2⟩ := S.d_geod a b (min (S.d a q) (S.d a b)) (min_le_right _ _)
  have hqq := S.close_of_between a b q q₁ lam 0 lam hexc (by omega) (by omega) (by omega)
  obtain ⟨y, hy, hd⟩ := hq a ha b hb q₁ (by omega)
  refine ⟨y, hy, ?_⟩
  change (S.d q y ⌈/⌉ lam) ≤ 5 * T + 4
  have t := S.d_tri q q₁ y
  refine (ceilDiv_le_iff_le_mul hlam).2 ?_
  have e : lam * (5 * T + 4) = 5 * (lam * T) + 4 * lam := by ring
  unfold KJ at hd hlamJ
  omega

/-- For a stage with `z` central, suppose `lam > 0`, `⌈δ / lam⌉ + 1 ≤ δ`,
`ρ (7 δ + 1) + 1 < 2 ^ (J + 1)` and `lam ≥ KJ δ J`. For any subset `Rel` of the relator elements of
the rescaled space at threshold `T`, `AxNear` holds with `H = 2 E + 5 T + 2` for every `E`. -/
theorem scaled_axNear (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z) (J : ℕ)
    (hJ : ρ * (7 * δ + 1) + 1 < 2 ^ (J + 1)) (lam : ℕ) (hlam : 0 < lam)
    (hδ : (δ ⌈/⌉ lam) + 1 ≤ δ) (hlamJ : KJ δ J ≤ lam) {T : ℕ} {Rel : Set Γ}
    (hRel : Rel ⊆ relSet z n N (S.scaled lam hlam hδ) x₀ T) (E : ℕ) :
    AxNear z N (S.scaled lam hlam hδ) x₀ Rel E (2 * E + 5 * T + 2) := by
  have hNz := nz_normal hz hs.normal
  intro R hR c g a p hga hg hp
  have hRr := hRel hR
  have hRS : R ∈ relSet z n N S x₀ (lam * T) := by
    refine ⟨hRr.1, hRr.2.1, ?_⟩
    have h1 := (ceilDiv_spec (a := S.d x₀ (S.act R x₀)) hlam).1
    have h2 : (S.d x₀ (S.act R x₀) ⌈/⌉ lam) ≤ T := hRr.2.2
    exact le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hq := relSet_qconvex hs hRS J hJ c
  -- `g` has linear growth
  have eg : (g : Γ ⧸ (N ⊔ zpowers z)) = ((c * R * c⁻¹ : Γ) : Γ ⧸ (N ⊔ zpowers z)) ^ a := by
    rw [← QuotientGroup.mk_zpow, conj_zpow]
    exact (QuotientGroup.eq.2 hga).symm
  have hglox : g ^ n ∉ N ⊔ zpowers z := by
    intro hgn
    have hA := (relSet_conj hs hz hRS c).1
    have h3 : (c * R * c⁻¹) ^ (a * n) ∈ N ⊔ zpowers z := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, zpow_mul, ← eg, zpow_natCast,
        ← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).2 hgn
    have h4 := lox_zpow hs hA h3
    have hn : (n : ℤ) ≠ 0 := by
      intro h0
      apply hA
      have : n = 0 := by exact_mod_cast h0
      rw [this, pow_zero]; exact one_mem _
    have ha0 : a = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · exact absurd h hn
    apply hg
    rw [← QuotientGroup.eq_one_iff, eg, ha0, zpow_zero]
  have hgap := (hs.gap g).resolve_left hglox
  have hgap' : ∀ y : S.V, ∀ k : ℕ, k ≤ ρ * S.d y (S.act (g ^ k) y) := by
    intro y k
    have := S.gap_everywhere hgap y (k : ℤ)
    rwa [Int.natAbs_natCast, zpow_natCast] at this
  have hq₀ : ∀ k : ℤ, S.act (g ^ k) (S.act c x₀) ∈ S.act c '' S.axisOf x₀ R := by
    intro k
    refine ⟨S.act (R ^ (a * k)) x₀, ⟨a * k, rfl⟩, ?_⟩
    have e1 : ((g ^ k : Γ) : Γ ⧸ (N ⊔ zpowers z)) =
        ((c * R ^ (a * k) * c⁻¹ : Γ) : Γ ⧸ (N ⊔ zpowers z)) := by
      rw [QuotientGroup.mk_zpow, eg, ← zpow_mul, ← QuotientGroup.mk_zpow, conj_zpow]
    rw [act_eq_of_mem hs (QuotientGroup.eq.1 e1.symm), ← S.act_mul, ← S.act_mul]
    congr 1; group
  obtain ⟨J', hJ', y, hy, hd⟩ := S.near_axis g ρ hgap' p _ _ hq (S.act c x₀) hq₀
  refine ⟨y, hy, ?_⟩
  have hJJ : J' ≤ J := by
    have : 2 ^ J' < 2 ^ (J + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  have h1 : S.d p (S.act g p) ≤ lam * E :=
    le_trans (ceilDiv_spec (a := S.d p (S.act g p)) hlam).1 (Nat.mul_le_mul_left _ hp)
  have h2 : J' * (7 * δ + 1) ≤ (J + 1) * ((2 * J + 1) * (7 * δ + 1)) :=
    Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  change (S.d p y ⌈/⌉ lam) ≤ 2 * E + 5 * T + 2
  refine (ceilDiv_le_iff_le_mul hlam).2 ?_
  have e : lam * (2 * E + 5 * T + 2) = 2 * (lam * E) + 5 * (lam * T) + 2 * lam := by ring
  unfold KJ at hd hlamJ
  omega

end Scaled

end MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal
