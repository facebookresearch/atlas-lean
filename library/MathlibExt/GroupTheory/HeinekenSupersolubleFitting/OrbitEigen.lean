/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ActionDichotomy
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakForm

/-!
# Two elements with the same fourth-power character in one quotient factor
-/

@[expose] public section

namespace HeinekenWitness.Orbit

open Key (PQ R descend toPQ)
open Subgroup hiding commutator
open scoped commutatorElement
/-- The operator sends `x` to its fourth power modulo the derived subgroup. -/
abbrev eigen {L : Type*} [Group L] (a : MulAut L) (x : L) : Prop :=
    a x * (x ^ 4)⁻¹ ∈ _root_.commutator L
private instance p5 : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance p11 : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem standard (k : Q) (x y : PQ) (hx : eigen (descend (action k)) x) (hy :
    eigen (descend (action k)) y) :
    ⁅x, y⁆ ∈ center PQ := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (center P) x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (center P) y
  have character (t : P) (h : eigen (descend (action k)) (toPQ t)) :
      s k ^ 3 * t.b = 4 * t.b ∧ s k * red t.t = 4 * red t.t := by
    have h₀ := Group.Abelianization.commutator_le_ker Remak.ab h
    change Remak.ab (toPQ (action k t) * (toPQ t ^ 4)⁻¹) = 1 at h₀
    rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at h₀
    have h₁ := congrArg Multiplicative.toAdd h₀
    change (abCoords (action k t)).toAdd = 4 • (abCoords t).toAdd at h₁
    rw [action_coords] at h₁
    change (_, _) = (4 • t.b, 4 • red t.t) at h₁
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using Prod.mk.inj h₁
  have hdet : red v.t * u.b = red u.t * v.b := by
    obtain ⟨h₁, h₂⟩ := character u hx
    obtain ⟨h₃, h₄⟩ := character v hy
    by_cases he : s k ^ 3 = 4
    · have hn : s k ≠ 4 := by intro h; rw [h] at he; exact (by decide : (4 : F) ^ 3 ≠ 4) he
      simp [(mul_eq_mul_right_iff.mp h₂).resolve_left hn,
        (mul_eq_mul_right_iff.mp h₄).resolve_left hn]
    · simp [(mul_eq_mul_right_iff.mp h₁).resolve_left he,
        (mul_eq_mul_right_iff.mp h₃).resolve_left he]
  change ⁅toPQ u, toPQ v⁆ ∈ center PQ
  rw [← map_commutatorElement]
  apply mem_center_iff.mpr
  intro z; obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (center P) z
  apply Eq.symm; apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact mem_center_iff.mpr fun w => (commutatorElement_eq_one_iff_mul_comm.mp
    (fourfold_of_cross_eq u v t w hdet)).symm

/-- For a liftable action of order dividing five, the bracket of two eigenvalue-four classes
in the abelianization lands in the center of this (class-three) quotient. -/
theorem same_eigen (a : MulAut PQ) (ha : a ∈ descend.range) (h5 : a ^ 5 = 1) (x y : PQ)
    (hx : eigen a x) (hy : eigen a y) : ⁅x, y⁆ ∈ center PQ := by
  let f : descend.range := ⟨a, ha⟩
  have hp : IsPGroup 5 (zpowers f) := by
    rintro ⟨v, j, rfl⟩; refine ⟨1, Subtype.ext ?_⟩
    change ((f ^ j) ^ (5 ^ 1)) = _
    rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      show f ^ 5 = 1 from Subtype.ext h5, one_zpow]; rfl
  obtain ⟨Y, hY⟩ := hp.exists_le_sylow
  obtain ⟨X, hX⟩ := Key.σ_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq descend.range X Y
  have hmem := hY (mem_zpowers f)
  change f ∈ Y.toSubgroup at hmem
  rw [← hg] at hmem
  change f ∈ X.toSubgroup.map (MulAut.conj g).toMonoidHom at hmem
  rw [hX] at hmem
  obtain ⟨_, ⟨k, rfl⟩, he⟩ := hmem
  let b := descend (action k)
  have h : ∀ t : PQ, g.val (b t) = a (g.val t) := by
    intro t
    have he' := congrArg (fun z : descend.range => z.val (g.val t)) he
    change g.val (b (g.val.symm (g.val t))) = _ at he'
    rwa [g.val.symm_apply_apply] at he'
  have pull (t : PQ) (ht : eigen a t) : eigen b (g.val.symm t) := by
    have hv : b (g.val.symm t) = g.val.symm (a t) :=
      g.val.injective (by rw [h, g.val.apply_symm_apply, g.val.apply_symm_apply])
    change b _ * _ ∈ _root_.commutator PQ
    rw [hv, ← map_pow, ← map_inv, ← map_mul]
    exact (characteristic_iff_le_comap.mp inferInstance g.val.symm) ht
  have hc := standard k _ _ (pull x hx) (pull y hy)
  have hr : g.val ⁅g.val.symm x, g.val.symm y⁆ ∈ center PQ :=
    (characteristic_iff_le_comap.mp inferInstance g.val) hc
  simpa only [map_commutatorElement, g.val.apply_symm_apply] using hr

end HeinekenWitness.Orbit
