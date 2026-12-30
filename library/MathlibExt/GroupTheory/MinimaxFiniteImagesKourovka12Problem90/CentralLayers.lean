/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.AbelianLayers
public import Mathlib.GroupTheory.Nilpotent

/-! # Lifting minimaxity from the abelianization of a nilpotent group -/

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
open scoped commutatorElement

namespace MathlibExt.GroupTheory.Minimax

variable {A B C : Type} [CommGroup A] [CommGroup B] [CommGroup C]

private theorem slices (hB : IsMinimax B) (f : A →* B →* C) {F : Subgroup A} (hF : F.FG) :
    ∃ S : Subgroup C, IsMinimax S ∧ ∀ x ∈ F, ∀ y, f x y ∈ S := by
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff _).mp hF
  clear hF
  have aux : ∃ S : Subgroup C, IsMinimax S ∧ ∀ x ∈ s, ∀ y, f x y ∈ S := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨⊥, of_finite _, by simp⟩
    | @insert x s _ _ ih =>
      obtain ⟨S, hS, hs⟩ := ih
      refine ⟨(f x).range ⊔ S, sup (image hB _ (f x).rangeRestrict_surjective) hS, ?_⟩
      rintro a (rfl | ha) b
      · exact Subgroup.mem_sup_left ⟨b, rfl⟩
      · exact Subgroup.mem_sup_right (hs a ha b)
  obtain ⟨S, hS, hs⟩ := aux
  refine ⟨S, hS, fun x hx y ↦ ?_⟩
  have hle : Subgroup.closure s ≤ S.comap (f.flip y) :=
    (Subgroup.closure_le _).mpr fun a ha ↦ hs a ha y
  exact hle hx

private theorem pairing (hA : IsMinimax A) (hB : IsMinimax B) (f : A →* B →* C) :
    ∃ S : Subgroup C, IsMinimax S ∧ ∀ x y, f x y ∈ S := by
  obtain ⟨F, hF, ht, -⟩ := divisibleQuotient hA
  obtain ⟨K, hK, -, hd⟩ := divisibleQuotient hB
  obtain ⟨S, hS, hs⟩ := slices hB f hF
  obtain ⟨T, hT, hk⟩ := slices hA f.flip hK
  refine ⟨S ⊔ T, sup hS hT, ?_⟩
  intro x y
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht (QuotientGroup.mk' F x))
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
  obtain ⟨u, hu⟩ := hd n hn (QuotientGroup.mk' K y)
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K u
  have hy : (z ^ n)⁻¹ * y ∈ K := by
    apply QuotientGroup.eq.mp
    change QuotientGroup.mk' K (z ^ n) = _
    rw [map_pow]
    exact hu
  have hz := hs _ hx z
  rw [map_pow, MonoidHom.pow_apply, ← map_pow] at hz
  have he := Subgroup.mul_mem_sup hz (hk _ hy x)
  rwa [MonoidHom.flip_apply, map_mul, map_inv, mul_inv_cancel_left] at he

variable {N : Type} [Group N]

open scoped IsMulCommutative in
private theorem centralStep (D : Subgroup N) [D.Normal] (hD : D ≤ Subgroup.center N)
    (hQ : IsMinimax (N ⧸ D)) (h : IsMinimax (Group.Abelianization N))
    (L : Subgroup N) (hL : ⁅L, (⊤ : Subgroup N)⁆ = D) : IsMinimax D := by
  have hd (x : L) (y : N) : ⁅(x : N), y⁆ ∈ D := by
    rw [← hL]
    exact Subgroup.commutator_mem_commutator x.property (Subgroup.mem_top _)
  have : IsMulCommutative D := Subgroup.le_centralizer_iff_isMulCommutative.mp
    (hD.trans (Subgroup.center_le_centralizer _))
  have central (x : L) (y z : N) : z * ⁅(x : N), y⁆ = ⁅(x : N), y⁆ * z :=
    Subgroup.mem_center_iff.mp (hD (hd x y)) z
  let c : L →* N →* D := {
    toFun x := {
      toFun y := ⟨_, hd x y⟩
      map_one' := Subtype.ext (commutatorElement_one_right _)
      map_mul' y z := by
        apply Subtype.ext
        change ⁅(x : N), y * z⁆ = ⁅(x : N), y⁆ * ⁅(x : N), z⁆
        rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ y, central x z y,
          ← mul_assoc, mul_inv_cancel_right] }
    map_one' := MonoidHom.ext fun y ↦ Subtype.ext (commutatorElement_one_left y)
    map_mul' x y := by
      apply MonoidHom.ext
      intro z
      apply Subtype.ext
      change ⁅(x : N) * y, z⁆ = ⁅(x : N), z⁆ * ⁅(y : N), z⁆
      rw [commutatorElement_mul_left_eq_conj_mul, central y z x, mul_inv_cancel_right,
        central x z _] }
  let q := (QuotientGroup.mk' D).domRestrict L
  have hk : q.ker ≤ c.ker := by
    intro x hx
    apply MonoidHom.ext
    intro y
    apply Subtype.ext
    have hxd : (x : N) ∈ D := (QuotientGroup.eq_one_iff _).mp hx
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (hD hxd) y).symm
  have hcomm : IsMulCommutative (L ⧸ q.ker) := by
    apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
    rw [show q.ker = D.subgroupOf L by
      unfold q
      rw [MonoidHom.ker_domRestrict, QuotientGroup.ker_mk']]
    change commutator L ≤ D.comap L.subtype
    rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_subtype_commutator]
    exact (Subgroup.commutator_mono le_rfl le_top).trans hL.le
  have hmin := of_injective hQ (QuotientGroup.kerLift q) (QuotientGroup.kerLift_injective q)
  let b := Group.Abelianization.lift (QuotientGroup.lift q.ker c hk).flip
  obtain ⟨S, hS, hs⟩ := pairing h hmin b
  have hle : D ≤ S.map D.subtype := by
    apply hL.ge.trans
    rw [Subgroup.commutator_le]
    intro x hx y _
    exact ⟨c ⟨x, hx⟩ y, hs (Group.Abelianization.of y) (QuotientGroup.mk' q.ker ⟨x, hx⟩), rfl⟩
  have htop : S = ⊤ := by
    apply Subgroup.map_injective D.subtype_injective
    rw [Subgroup.map_top, Subgroup.subtype_range]
    exact le_antisymm (Subgroup.map_subtype_le S) hle
  rw [htop] at hS
  exact image hS (Subgroup.topEquiv (G := D)).toMonoidHom Subgroup.topEquiv.surjective

private theorem liftSeries (h : IsMinimax (Group.Abelianization N)) (n : ℕ)
    (hn : (⊤ : Subgroup N).lowerCentralSeries (n + 1) = ⊥) : IsMinimax N := by
  induction n generalizing N with
  | zero =>
    apply of_injective h Group.Abelianization.of
    rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of]
    exact hn
  | succ n ih =>
    let L := (⊤ : Subgroup N).lowerCentralSeries n
    let D := (⊤ : Subgroup N).lowerCentralSeries (n + 1)
    let q := QuotientGroup.mk' D
    have hq := QuotientGroup.mk'_surjective D
    have hd : D ≤ Subgroup.center N := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
    have hQ : IsMinimax (N ⧸ D) := by
      apply ih
      · apply image h (Group.Abelianization.map q)
        intro x
        obtain ⟨y, rfl⟩ := Group.Abelianization.surjective_of _ x
        obtain ⟨z, rfl⟩ := hq y
        exact ⟨Group.Abelianization.of z, rfl⟩
      · rw [← Subgroup.map_top_of_surjective q hq, ← Subgroup.map_lowerCentralSeries,
          Subgroup.map_eq_bot_iff, show q.ker = D from QuotientGroup.ker_mk' _]
    exact extension D (centralStep D hd hQ h L rfl) hQ

/-- A nilpotent group with minimax abelianization is minimax. -/
public theorem nilpotent [Group.IsNilpotent N] (h : IsMinimax (Group.Abelianization N)) :
    IsMinimax N := by
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup N)).mp
    inferInstance
  exact liftSeries h n <| le_bot_iff.mp <|
    ((⊤ : Subgroup N).lowerCentralSeries_antitone (Nat.le_succ n)).trans hn.le

end MathlibExt.GroupTheory.Minimax
