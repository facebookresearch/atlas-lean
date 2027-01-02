/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.SubobjectSecondIsomorphism
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Quotient coordinates for two overlapping rational planes

In `ℚ⁴`, the planes `⟨e₁,e₂⟩` and `⟨e₁,e₂+e₃⟩` meet in the `e₁` line. The third coordinate
identifies both cokernels with `ℚ`, and the second isomorphism is the identity in these coordinates.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Subobject.SecondIsomorphismTests

noncomputable section

local notation "V" => Fin 4 → ℚ
local notation "X" => ModuleCat.of ℚ V
local notation "Q" => ModuleCat.of ℚ ℚ

/-- The standard coordinate vector of `ℚ⁴` at the given index. -/
def e (i : Fin 4) : V := Pi.single i 1
private def A₀ : Submodule ℚ V := Submodule.span ℚ {e 0, e 1}
private def B₀ : Submodule ℚ V := Submodule.span ℚ {e 0, e 1 + e 2}

private def inclusion (S : Submodule ℚ V) : ModuleCat.of ℚ S ⟶ X := ModuleCat.ofHom S.subtype

private instance (S : Submodule ℚ V) : Mono (inclusion S) :=
  (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

private abbrev A : Subobject X := Subobject.mk (inclusion A₀)
private abbrev B : Subobject X := Subobject.mk (inclusion B₀)

private abbrev meetToB : (underlying.obj (A ⊓ B) : ModuleCat ℚ) ⟶ (B : ModuleCat ℚ) :=
  ofLE (A ⊓ B) B _root_.inf_le_right
private abbrev aToJoin : (A : ModuleCat ℚ) ⟶ (A ⊔ B : Subobject X) := ofLE A (A ⊔ B) le_sup_left
private def z : X ⟶ Q := ModuleCat.ofHom (LinearMap.proj (2 : Fin 4))

private theorem arrow_mem (S : Submodule ℚ V) (x : (Subobject.mk (inclusion S) : ModuleCat ℚ)) :
    (Subobject.mk (inclusion S)).arrow x ∈ S := by
  rw [← underlyingIso_hom_comp_eq_mk (inclusion S), ModuleCat.comp_apply]
  exact ((underlyingIso (inclusion S)).hom x).property

private theorem z_zero_of_mem_A {x : V} (hx : x ∈ A₀) : x 2 = 0 := by
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hx
  simp [e]

private theorem mem_A_of_mem_B_of_z_zero {x : V} (hx : x ∈ B₀) (hz : x 2 = 0) : x ∈ A₀ := by
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hx
  have ht : t = 0 := by simpa [e, Pi.single_apply] using hz
  exact Submodule.mem_span_pair.mpr ⟨s, 0, by simp [ht]⟩

private theorem z_on_A : A.arrow ≫ z = 0 := by
  apply ModuleCat.hom_ext
  ext x
  exact z_zero_of_mem_A (arrow_mem A₀ x)

private theorem meetToB_z : meetToB ≫ B.arrow ≫ z = 0 := by
  rw [← Category.assoc, ofLE_arrow, ← ofLE_arrow (Y := A) _root_.inf_le_left,
    Category.assoc, z_on_A, comp_zero]

private def leftZ : cokernel meetToB ⟶ Q := cokernel.desc meetToB (B.arrow ≫ z) meetToB_z

private def rightZ : cokernel aToJoin ⟶ Q :=
  cokernel.desc aToJoin ((A ⊔ B : Subobject X).arrow ≫ z) (by
    rw [← Category.assoc, ofLE_arrow, z_on_A])

private theorem coordinate_preserved : (infSupCokernelIso A B).hom ≫ rightZ = leftZ := by
  apply (cancel_epi (cokernel.π meetToB)).1
  simp [rightZ, leftZ]

private theorem exists_meet_lift (b : (B : ModuleCat ℚ)) (hb : (B.arrow b) 2 = 0) :
    ∃ m : (underlying.obj (A ⊓ B) : ModuleCat ℚ), meetToB m = b := by
  let a : (A : ModuleCat ℚ) := (underlyingIso (inclusion A₀)).inv
    ⟨B.arrow b, mem_A_of_mem_B_of_z_zero (arrow_mem B₀ b) hb⟩
  have ha : A.arrow a = B.arrow b := by
    rw [← ModuleCat.comp_apply, underlyingIso_arrow]
    rfl
  let f : Q ⟶ A := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ a)
  let g : Q ⟶ B := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ b)
  have h : f ≫ A.arrow = g ≫ B.arrow := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change A.arrow.hom (q • a) = B.arrow.hom (q • b)
    rw [map_smul, map_smul]
    exact congrArg (q • ·) ha
  let p := inf_isPullback A B
  refine ⟨p.lift f g h (1 : ℚ), ?_⟩
  rw [← ModuleCat.comp_apply, p.lift_snd f g h]
  exact LinearMap.toSpanSingleton_apply_one ℚ _ b

private theorem π_leftZ_apply (b : (B : ModuleCat ℚ)) :
    leftZ (cokernel.π meetToB b) = (B.arrow b) 2 := by
  rw [← ModuleCat.comp_apply, leftZ, cokernel.π_desc]
  rfl

private theorem leftZ_isIso : IsIso leftZ := by
  have hπ := (ModuleCat.epi_iff_surjective (cokernel.π meetToB)).1 inferInstance
  have : Mono leftZ := (ModuleCat.mono_iff_injective _).2 (by
    intro u v huv
    obtain ⟨b, hb⟩ := hπ (u - v)
    have hzero : (B.arrow b) 2 = 0 := by
      rw [← π_leftZ_apply, hb]
      change leftZ.hom (u - v) = 0
      rw [map_sub, sub_eq_zero]
      exact huv
    obtain ⟨m, hm⟩ := exists_meet_lift b hzero
    apply sub_eq_zero.mp
    rw [← hb, ← hm, ← ModuleCat.comp_apply, cokernel.condition]
    rfl)
  have : Epi leftZ := (ModuleCat.epi_iff_surjective _).2 (by
    intro q
    let b : (B : ModuleCat ℚ) := (underlyingIso (inclusion B₀)).inv
      ⟨q • (e 1 + e 2), B₀.smul_mem q (Submodule.subset_span (by simp))⟩
    refine ⟨cokernel.π meetToB b, ?_⟩
    rw [π_leftZ_apply, ← ModuleCat.comp_apply, underlyingIso_arrow]
    change (q • (e 1 + e 2)) 2 = q
    simp [e])
  exact isIso_of_mono_of_epi leftZ

-- The target coordinate really is the third coordinate on the join, not an abstract rank witness.
example (x : (underlying.obj (A ⊔ B) : ModuleCat ℚ)) :
    rightZ (cokernel.π aToJoin x) = ((A ⊔ B : Subobject X).arrow x) 2 := by
  rw [← ModuleCat.comp_apply, rightZ, cokernel.π_desc]
  rfl

example : IsIso rightZ := by
  have : IsIso ((infSupCokernelIso A B).hom ≫ rightZ) := coordinate_preserved ▸ leftZ_isIso
  exact IsIso.of_isIso_comp_left (infSupCokernelIso A B).hom rightZ

example : (infSupCokernelIso A B).hom =
    cokernel.map _ _ _ _ (infSupCommSq A B).w := rfl

example (b : (B : ModuleCat ℚ)) :
    rightZ ((infSupCokernelIso A B).hom (cokernel.π meetToB b)) = (B.arrow b) 2 := by
  rw [← ModuleCat.comp_apply, coordinate_preserved, π_leftZ_apply]

example : ∃ b : (B : ModuleCat ℚ), B.arrow b = e 1 + e 2 ∧
    rightZ ((infSupCokernelIso A B).hom (cokernel.π meetToB b)) = 1 := by
  let b : (B : ModuleCat ℚ) := (underlyingIso (inclusion B₀)).inv
    ⟨e 1 + e 2, Submodule.subset_span (by simp)⟩
  have hb : B.arrow b = e 1 + e 2 := by
    rw [← ModuleCat.comp_apply, underlyingIso_arrow]
    rfl
  refine ⟨b, hb, ?_⟩
  rw [← ModuleCat.comp_apply, coordinate_preserved, π_leftZ_apply, hb]
  simp [e]

example : ¬ A ≤ B := by
  intro h
  let a : (A : ModuleCat ℚ) := (underlyingIso (inclusion A₀)).inv
    ⟨e 1, Submodule.subset_span (by simp)⟩
  have ha : A.arrow a = e 1 := by
    rw [← ModuleCat.comp_apply, underlyingIso_arrow]
    rfl
  have hb := arrow_mem B₀ (ofLE A B h a)
  rw [← ModuleCat.comp_apply, ofLE_arrow, ha] at hb
  obtain ⟨s, t, ht⟩ := Submodule.mem_span_pair.mp hb
  have hy : t = 1 := by simpa [e] using congrFun ht 1
  have hz : t = 0 := by simpa [e] using congrFun ht 2
  exact one_ne_zero (hy.symm.trans hz)

example : ¬ B ≤ A := by
  intro h
  let b : (B : ModuleCat ℚ) := (underlyingIso (inclusion B₀)).inv
    ⟨e 1 + e 2, Submodule.subset_span (by simp)⟩
  have hb : B.arrow b = e 1 + e 2 := by
    rw [← ModuleCat.comp_apply, underlyingIso_arrow]
    rfl
  have ha := arrow_mem A₀ (ofLE B A h b)
  rw [← ModuleCat.comp_apply, ofLE_arrow, hb] at ha
  simpa [e] using z_zero_of_mem_A ha

example : ∃ x : (underlying.obj (A ⊓ B) : ModuleCat ℚ), (A ⊓ B : Subobject X).arrow x = e 0 := by
  let b : (B : ModuleCat ℚ) := (underlyingIso (inclusion B₀)).inv
    ⟨e 0, Submodule.subset_span (by simp)⟩
  have hb : B.arrow b = e 0 := by
    rw [← ModuleCat.comp_apply, underlyingIso_arrow]
    rfl
  obtain ⟨x, hx⟩ := exists_meet_lift b (by simp [hb, e])
  refine ⟨x, ?_⟩
  rw [← ofLE_arrow (Y := B) _root_.inf_le_right, ModuleCat.comp_apply, hx, hb]

end

end CategoryTheory.Subobject.SecondIsomorphismTests
