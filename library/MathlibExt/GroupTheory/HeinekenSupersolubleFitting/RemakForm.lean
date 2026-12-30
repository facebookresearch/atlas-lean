/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.LiftableQuotient
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Tactic.FieldSimp

/-!
# The alternating form on the two-generator quotient detects a generating pair
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Subgroup hiding commutator
open Key (PQ toPQ)
open scoped commutatorElement
private instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The abelian-coordinate map factored through `PQ`. -/
def ab : PQ →* Multiplicative (F × F) := QuotientGroup.lift _ abCoords (by
  intro x hx
  rw [center_P] at hx; obtain ⟨v, rfl⟩ := hx
  change (Multiplicative.ofAdd (0, red (central v.toAdd)) : Multiplicative (F × F)) = 1
  rw [red_central]; rfl)

/-- The first abelian coordinate of a central coset. -/
def b₀ (x : PQ) : F := (ab x).toAdd.1
/-- The reduced long coordinate of a central coset. -/
def t₀ (x : PQ) : F := (ab x).toAdd.2

/-- The alternating determinant on the two abelian coordinates of `PQ`. -/
def det (x y : PQ) : F := b₀ x * t₀ y - t₀ x * b₀ y

/-- The center of `PQ` is contained in its derived subgroup. -/
theorem center_le_derived : center PQ ≤ _root_.commutator PQ := by
  intro z hz
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center P) z
  have hx : x ∈ upperCentralSeries P 2 := by
    apply mem_upperCentralSeries_succ_iff.mpr
    intro y; rw [upperCentralSeries_one]
    apply (QuotientGroup.eq_one_iff _).mp
    change toPQ ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp hz _).symm
  obtain ⟨hb, _, ht⟩ := second_coords hx
  rw [← map_commutator_of_surjective (f := toPQ) (QuotientGroup.mk'_surjective _)]
  apply mem_map_of_mem; rw [← ab_kernel]
  change Multiplicative.ofAdd (x.b, red x.t) = (1 : Multiplicative (F × F))
  rw [hb, ht]; rfl

/-- Every element of `PQ` has eleventh power one. -/
theorem center_exp (x : PQ) : x ^ 11 = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center P) x
  change (toPQ x) ^ 11 = 1
  rw [← map_pow, eleventh_power]
  exact (QuotientGroup.eq_one_iff _).mpr (mem_center_iff.mpr (zP_comm _))

/-- Commuting quotient elements have zero alternating determinant. -/
theorem det_comm {x y : PQ} (hc : Commute x y) : det x y = 0 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (center P) x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (center P) y
  have he : toPQ (u * v) = toPQ (v * u) :=
    (map_mul toPQ _ _).trans (hc.eq.trans (map_mul toPQ _ _).symm)
  have hδ : (u * v)⁻¹ * (v * u) ∈ center P := (QuotientGroup.eq_one_iff _).mp (by
    change toPQ (_ * _) = 1; rw [map_mul, map_inv, he, inv_mul_cancel])
  rw [center_P] at hδ; obtain ⟨z, hz⟩ := hδ
  have h := congrArg P.d (inv_mul_eq_iff_eq_mul.mp hz.symm)
  change (product v u).d = (product (product u v) (zP z.toAdd)).d at h
  simp only [product, zP, add_zero, red_central, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  change u.b * red v.t - red u.t * v.b = 0
  linear_combination -h

private theorem ab_pow (x : PQ) (k : F) : (ab (x ^ k.val)).toAdd = (k * b₀ x, k * t₀ x) := by
  rw [map_pow]; change k.val • (ab x).toAdd = _
  apply Prod.ext
  · change k.val • b₀ x = k * b₀ x; rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  · change k.val • t₀ x = k * t₀ x; rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

private theorem ab_mul (x y : PQ) : (ab (x * y)).toAdd = (b₀ x + b₀ y, t₀ x + t₀ y) := by
    rw [map_mul]; rfl

/-- A subgroup containing a pair with nonzero determinant is the whole quotient. -/
theorem generate_of_det (K : Subgroup PQ) {x y : PQ} (hx : x ∈ K) (hy : y ∈ K)
    (hd : det x y ≠ 0) : K = ⊤ := by
  have hspan (a b : F) : ∃ z ∈ K, b₀ z = a ∧ t₀ z = b := by
    let k := (a * t₀ y-b * b₀ y)/det x y
    let l := (b * b₀ x-a * t₀ x)/det x y
    refine ⟨x ^ k.val * y ^ l.val, K.mul_mem (K.pow_mem hx _) (K.pow_mem hy _), ?_⟩
    have h₁ := ab_pow x k
    have h₂ := ab_pow y l
    have hv := ab_mul (x ^ k.val) (y ^ l.val)
    change (ab _).toAdd = _ at hv
    change ((ab _).toAdd.1 = a ∧ (ab _).toAdd.2 = b)
    rw [hv]; dsimp only [b₀, t₀, Prod.fst, Prod.snd]; rw [h₁, h₂]
    dsimp only [k, l, Prod.fst, Prod.snd]
    constructor <;> field_simp [hd] <;> dsimp [det] <;> ring
  obtain ⟨a, ha, hb, ht⟩ := hspan 2 0
  obtain ⟨b, hb', _, ht'⟩ := hspan 0 1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (center P) a
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (center P) b
  have hK := normalized_generate (u := u) (v := v) ht hb ht' (K.comap toPQ) ha hb'
  apply top_unique
  intro z _; obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (center P) z
  exact (show p ∈ K.comap toPQ from hK.symm ▸ mem_top p)

end HeinekenWitness.Remak
