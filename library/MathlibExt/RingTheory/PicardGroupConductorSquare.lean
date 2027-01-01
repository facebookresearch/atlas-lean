/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_CommRing_Pic_exists_boundaryHom_conductorSquare_exact.lean`
and
`P2M/Sol/S_CommRing_Pic_exists_boundaryHom_conductorSquare_exact.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.RingTheory.PicardGroup

@[expose] public section

open TensorProduct

universe u v

namespace ConductorSquarePic


variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

private def glueSubmodule (𝔠 : Ideal B) (u : B ⧸ 𝔠) : Submodule A B where
  carrier := {x | ∃ a : A, u * Ideal.Quotient.mk 𝔠 x = Ideal.Quotient.mk 𝔠 (algebraMap A B a)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨a', ha'⟩
    exact ⟨a + a', by rw [map_add, mul_add, ha, ha', map_add, map_add]⟩
  smul_mem' := by
    rintro r x ⟨a, ha⟩
    refine ⟨r * a, ?_⟩
    rw [Algebra.smul_def, map_mul, mul_left_comm, ha, ← map_mul, ← map_mul]

variable (𝔠 : Ideal B)

private theorem mem_glueSubmodule {u : B ⧸ 𝔠} {x : B} :
    x ∈ glueSubmodule (A := A) 𝔠 u ↔
      ∃ a : A, u * Ideal.Quotient.mk 𝔠 x = Ideal.Quotient.mk 𝔠 (algebraMap A B a) :=
  Iff.rfl

private theorem mem_glueSubmodule_of_mem {u : B ⧸ 𝔠} {x : B} (hx : x ∈ 𝔠) :
    x ∈ glueSubmodule (A := A) 𝔠 u :=
  ⟨0, by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, mul_zero, map_zero, map_zero]⟩

private theorem glueSubmodule_mul_le (u v : B ⧸ 𝔠) :
    glueSubmodule (A := A) 𝔠 u * glueSubmodule 𝔠 v ≤ glueSubmodule 𝔠 (u * v) := by
  rw [Submodule.mul_le]
  rintro x ⟨a, ha⟩ y ⟨b, hb⟩
  refine ⟨a * b, ?_⟩
  rw [map_mul, mul_mul_mul_comm, ha, hb, ← map_mul, ← map_mul]

/-- Let `A` and `B` be commutative rings, let `B` be an `A`-algebra, and let `𝔠` be an ideal
of `B`. For every `u : B ⧸ 𝔠` and every unit `v` of `B ⧸ 𝔠`, the gluing submodule of `u * v`
is the product of the gluing submodules of `u` and of `v`. -/
private theorem glueSubmodule_mul (u : B ⧸ 𝔠) (v : (B ⧸ 𝔠)ˣ) :
    glueSubmodule (A := A) 𝔠 (u * v) = glueSubmodule 𝔠 u * glueSubmodule 𝔠 (v : B ⧸ 𝔠) := by
  refine le_antisymm ?_ (glueSubmodule_mul_le 𝔠 u v)
  rintro z ⟨a, ha⟩
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (↑v⁻¹ : B ⧸ 𝔠)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (v : B ⧸ 𝔠)
  have hc : x * y - 1 ∈ 𝔠 := by
    rw [← Ideal.Quotient.eq, map_mul, hx, hy, Units.inv_mul, map_one]
  have hzy : z * y - z * (x * y - 1) * y ∈ glueSubmodule (A := A) 𝔠 u := by
    refine sub_mem ⟨a, ?_⟩ (mem_glueSubmodule_of_mem 𝔠 (𝔠.mul_mem_right _ (𝔠.mul_mem_left _ hc)))
    rw [map_mul, hy, ← mul_assoc, mul_right_comm, ha]
  rw [show z = (z * y - z * (x * y - 1) * y) * x + z * (x * y - 1) * (x * y - 1) by ring]
  exact add_mem (Submodule.mul_mem_mul hzy ⟨1, by rw [hx, Units.mul_inv, map_one, map_one]⟩)
    (Submodule.mul_mem_mul (mem_glueSubmodule_of_mem 𝔠 (𝔠.mul_mem_left _ hc))
      (mem_glueSubmodule_of_mem 𝔠 hc))

section conductor

variable {𝔠}
variable (h𝔠 : ∀ b ∈ 𝔠, b ∈ Set.range (algebraMap A B))

local notation "𝔠A" => Ideal.comap (algebraMap A B) 𝔠

/-- Let `A` and `B` be commutative rings, let `B` be an `A`-algebra, and let `𝔠` be an ideal
of `B`. For every `u : B ⧸ 𝔠` and every unit `a` of `A ⧸ 𝔠.comap (algebraMap A B)`, multiplying
`u` by the image of `a` in `B ⧸ 𝔠` does not change its gluing submodule. -/
private theorem glueSubmodule_quotientMap_mul (a : (A ⧸ 𝔠A)ˣ) (u : B ⧸ 𝔠) :
    glueSubmodule (A := A) 𝔠 (Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (a : A ⧸ 𝔠A) * u) =
      glueSubmodule 𝔠 u := by
  have key (b : A ⧸ 𝔠A) (w : B ⧸ 𝔠) : glueSubmodule (A := A) 𝔠 w ≤
      glueSubmodule 𝔠 (Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl b * w) := by
    rintro x ⟨c, hc⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨b * c, by rw [mul_assoc, hc, Ideal.quotientMap_mk, ← map_mul, ← map_mul]⟩
  refine le_antisymm ((key ↑a⁻¹ _).trans_eq ?_) (key a u)
  rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

include h𝔠

private theorem exists_eq_of_mk_eq {x : B} {a : A}
    (h : Ideal.Quotient.mk 𝔠 x = Ideal.Quotient.mk 𝔠 (algebraMap A B a)) :
    ∃ a' : A, algebraMap A B a' = x := by
  rw [Ideal.Quotient.eq] at h
  obtain ⟨c, hc⟩ := h𝔠 _ h
  exact ⟨a + c, by rw [map_add, hc, add_sub_cancel]⟩

/-- Let `A` and `B` be commutative rings, let `B` be an `A`-algebra, and let `𝔠` be an ideal
of `B` all of whose elements come from `A`. For every unit `s` of `B`, the gluing submodule of
the class of `s` in `B ⧸ 𝔠` is the `A`-submodule of `B` spanned by `s⁻¹`. -/
private theorem glueSubmodule_mk (s : Bˣ) :
    glueSubmodule (A := A) 𝔠 (Ideal.Quotient.mk 𝔠 (s : B)) =
      Submodule.span A {((s⁻¹ : Bˣ) : B)} := by
  ext x
  rw [mem_glueSubmodule, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rw [← map_mul] at hc
    obtain ⟨a, ha⟩ := exists_eq_of_mk_eq h𝔠 hc
    exact ⟨a, by rw [Algebra.smul_def, ha, mul_comm, Units.inv_mul_cancel_left]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [Algebra.smul_def, ← map_mul, mul_left_comm, Units.mul_inv, mul_one]⟩

private noncomputable def glueUnits : (B ⧸ 𝔠)ˣ →* (Submodule A B)ˣ :=
  MonoidHom.toHomUnits
    { toFun u := glueSubmodule 𝔠 (u : B ⧸ 𝔠)
      map_one' := by simpa [Submodule.one_eq_span] using glueSubmodule_mk h𝔠 1
      map_mul' u v := glueSubmodule_mul 𝔠 u v }

variable [FaithfulSMul A B]

private noncomputable def boundary : (B ⧸ 𝔠)ˣ →* CommRing.Pic A :=
  (Submodule.unitsToPic A B).comp (glueUnits h𝔠)

private noncomputable def boundaryEquiv (u : (B ⧸ 𝔠)ˣ) :
    (boundary h𝔠 u : CommRing.Pic A) ≃ₗ[A] ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠)) :=
  Submodule.unitsToPicEquiv (glueUnits h𝔠 u)

private theorem boundary_eq_one_iff (u : (B ⧸ 𝔠)ˣ) :
    boundary h𝔠 u = 1 ↔
      ∃ (t : Bˣ) (a : (A ⧸ 𝔠A)ˣ),
        (u : B ⧸ 𝔠) = Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (a : A ⧸ 𝔠A) *
          Ideal.Quotient.mk 𝔠 (t : B) := by
  have hker : boundary h𝔠 u = 1 ↔
      glueUnits h𝔠 u ∈ (Units.map (Submodule.spanSingleton A).toMonoidHom).range := by
    rw [← Submodule.ker_unitsToPic A B, MonoidHom.mem_ker]; rfl
  rw [hker]
  constructor
  · rintro ⟨t, ht⟩
    have mem {s : Bˣ} {w : (B ⧸ 𝔠)ˣ}
        (h : Units.map (Submodule.spanSingleton A).toMonoidHom s = glueUnits h𝔠 w) :
        (s : B) ∈ glueSubmodule (A := A) 𝔠 (w : B ⧸ 𝔠) :=
      (congrArg Units.val h).le (Submodule.mem_span_singleton_self _)
    obtain ⟨a₀, ha₀⟩ := mem ht
    obtain ⟨a₁, ha₁⟩ := mem (s := t⁻¹) (w := u⁻¹) (by rw [map_inv, map_inv, ht])
    have hprod : Ideal.Quotient.mk (𝔠A) a₀ * Ideal.Quotient.mk (𝔠A) a₁ = 1 := by
      apply Ideal.quotientMap_injective (I := 𝔠) (f := algebraMap A B)
      rw [map_mul, map_one, Ideal.quotientMap_mk, Ideal.quotientMap_mk, ← ha₀, ← ha₁,
        mul_mul_mul_comm, Units.mul_inv, one_mul, ← map_mul, Units.mul_inv, map_one]
    refine ⟨t⁻¹, Units.mkOfMulEqOne _ _ hprod, ?_⟩
    rw [Units.val_mkOfMulEqOne, Ideal.quotientMap_mk, ← ha₀, mul_assoc, ← map_mul, Units.mul_inv,
      map_one, mul_one]
  · rintro ⟨s, a, hu⟩
    refine ⟨s⁻¹, Units.ext ?_⟩
    change Submodule.span A {((s⁻¹ : Bˣ) : B)} = glueSubmodule 𝔠 (u : B ⧸ 𝔠)
    rw [hu, glueSubmodule_quotientMap_mul, glueSubmodule_mk h𝔠]

omit [FaithfulSMul A B] in
private theorem exists_unit_eq (hinj : Function.Injective (algebraMap A B)) (t : Bˣ) (a : (A ⧸ 𝔠A)ˣ)
    (h : Ideal.Quotient.mk 𝔠 (t : B) =
      Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (a : A ⧸ 𝔠A)) :
    ∃ s : Aˣ, algebraMap A B s = t := by
  have h' : Ideal.Quotient.mk 𝔠 ((t⁻¹ : Bˣ) : B) =
      Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (↑a⁻¹ : A ⧸ 𝔠A) :=
    congrArg Units.inv (Units.ext h : Units.map (Ideal.Quotient.mk 𝔠).toMonoidHom t =
      Units.map (Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl).toMonoidHom a)
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (a : A ⧸ 𝔠A)
  obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (↑a⁻¹ : A ⧸ 𝔠A)
  rw [← ha₀, Ideal.quotientMap_mk] at h
  rw [← ha₁, Ideal.quotientMap_mk] at h'
  obtain ⟨s₀, hs₀⟩ := exists_eq_of_mk_eq h𝔠 h
  obtain ⟨s₁, hs₁⟩ := exists_eq_of_mk_eq h𝔠 h'
  exact ⟨Units.mkOfMulEqOne s₀ s₁ (hinj (by rw [map_mul, hs₀, hs₁, Units.mul_inv, map_one])), hs₀⟩

private theorem mapAlgebra_boundary (u : (B ⧸ 𝔠)ˣ) :
    CommRing.Pic.mapAlgebra A B (boundary h𝔠 u) = 1 := by
  have : boundary h𝔠 u ∈ (Submodule.unitsToPic A B).range := ⟨glueUnits h𝔠 u, rfl⟩
  rw [Submodule.range_unitsToPic] at this
  exact this

omit [FaithfulSMul A B] h𝔠 in
private noncomputable def glueValue (u : (B ⧸ 𝔠)ˣ) :
    ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠)) →ₗ[A] (A ⧸ 𝔠A) :=
  LinearMap.codRestrictOfInjective
    (LinearMap.mulLeft A (u : B ⧸ 𝔠) ∘ₗ (Ideal.Quotient.mkₐ A 𝔠).toLinearMap ∘ₗ
      (glueSubmodule 𝔠 (u : B ⧸ 𝔠)).subtype)
    (Ideal.quotientMapₐ 𝔠 (Algebra.ofId A B) le_rfl).toLinearMap Ideal.quotientMap_injective
    fun x => x.2.imp' (Ideal.Quotient.mk (𝔠A)) fun _ h => h.symm

omit [FaithfulSMul A B] h𝔠 in
private theorem quotientMap_glueValue (u : (B ⧸ 𝔠)ˣ) (x : ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠))) :
    Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (glueValue (A := A) u x) =
      (u : B ⧸ 𝔠) * Ideal.Quotient.mk 𝔠 (x : B) :=
  LinearMap.codRestrictOfInjective_comp_apply _
    (Ideal.quotientMapₐ 𝔠 (Algebra.ofId A B) le_rfl).toLinearMap _ _ x

/-- Let `A` and `B` be commutative rings, let `B` be an `A`-algebra on which `A` acts faithfully,
and let `𝔠` be an ideal of `B` all of whose elements come from `A`. For every unit `u` of
`B ⧸ 𝔠`, the base change of `glueValue u` to `A ⧸ 𝔠.comap (algebraMap A B)` is bijective. -/
private theorem bijective_liftBaseChange_glueValue (u : (B ⧸ 𝔠)ˣ) :
    Function.Bijective ((glueValue (A := A) u).liftBaseChange (A ⧸ 𝔠A)) := by
  have : Module.Invertible A ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠)) :=
    inferInstanceAs (Module.Invertible A (glueUnits h𝔠 u : Submodule A B))
  refine Module.Invertible.bijective_of_surjective fun a => ?_
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : B ⧸ 𝔠)
  have hxu : (u : B ⧸ 𝔠) * Ideal.Quotient.mk 𝔠 x = 1 := by rw [hx, Units.mul_inv]
  have hxmem : x ∈ glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) := ⟨1, by rw [hxu, map_one, map_one]⟩
  have hval : glueValue (A := A) u ⟨x, hxmem⟩ = 1 :=
    Ideal.quotientMap_injective ((quotientMap_glueValue u _).trans (hxu.trans (map_one _).symm))
  exact ⟨a ⊗ₜ ⟨x, hxmem⟩, by rw [LinearMap.liftBaseChange_tmul, hval, smul_eq_mul, mul_one]⟩

private theorem mapAlgebra_quotient_boundary (u : (B ⧸ 𝔠)ˣ) :
    CommRing.Pic.mapAlgebra A (A ⧸ 𝔠A) (boundary h𝔠 u) = 1 := by
  rw [CommRing.Pic.mapAlgebra_apply, CommRing.Pic.mk_eq_one_iff]
  exact ⟨(LinearEquiv.baseChange A (A ⧸ 𝔠A) _ _ (boundaryEquiv h𝔠 u)) ≪≫ₗ
    LinearEquiv.ofBijective _ (bijective_liftBaseChange_glueValue h𝔠 u)⟩

omit [FaithfulSMul A B] in
/-- Let `A` and `B` be commutative rings, let `B` be an `A`-algebra, and let `𝔠` be an ideal
of `B` all of whose elements come from `A`. Let `J` be a unit of the monoid of `A`-submodules
of `B` whose base change to `A ⧸ 𝔠.comap (algebraMap A B)` is isomorphic to that ring as a
module over it. Then `J` is the gluing submodule of some unit of `B ⧸ 𝔠`. -/
private theorem exists_glueSubmodule_eq (J : (Submodule A B)ˣ)
    (e : (A ⧸ 𝔠A) ⊗[A] ↥(J : Submodule A B) ≃ₗ[A ⧸ 𝔠A] (A ⧸ 𝔠A)) :
    ∃ u : (B ⧸ 𝔠)ˣ, glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) = J := by
  obtain ⟨g, hg⟩ := TensorProduct.mk_surjective A ↥(J : Submodule A B) (A ⧸ 𝔠A)
    Ideal.Quotient.mk_surjective (e.symm 1)
  have star : ∀ x ∈ (J : Submodule A B), ∃ a : A, x - algebraMap A B a * g ∈ 𝔠 := by
    intro x hx
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e (1 ⊗ₜ ⟨x, hx⟩))
    have h : ⟨x, hx⟩ - a • g ∈ LinearMap.ker (TensorProduct.mk A (A ⧸ 𝔠A) J.1 1) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hg, sub_eq_zero, ← algebraMap_smul (A ⧸ 𝔠A) a,
        ← map_smul, LinearEquiv.eq_symm_apply, smul_eq_mul, mul_one]
      exact ha.symm
    rw [LinearMap.ker_tensorProductMk] at h
    have hle : (𝔠A) • ⊤ ≤ (𝔠.restrictScalars A).comap J.1.subtype :=
      Submodule.smul_le.mpr fun c hc j _ => by
        simpa [Algebra.smul_def] using 𝔠.mul_mem_right (j : B) hc
    refine ⟨a, ?_⟩
    simpa [Algebra.smul_def] using hle h
  have hone : (1 : B) ∈ (↑J⁻¹ * ↑J : Submodule A B) := J.inv_mul ▸ Submodule.one_le.mp le_rfl
  have hunit : IsUnit (Ideal.Quotient.mk 𝔠 (g : B)) := by
    have hle : (↑J⁻¹ * ↑J : Submodule A B) ≤ ((Ideal.span {Ideal.Quotient.mk 𝔠 (g : B)}).comap
        (Ideal.Quotient.mk 𝔠)).restrictScalars A := Submodule.mul_le.mpr fun m _ n hn => by
      obtain ⟨a, ha⟩ := star n hn
      rw [Submodule.restrictScalars_mem, Ideal.mem_comap, map_mul, Ideal.Quotient.eq.mpr ha,
        map_mul, Ideal.mem_span_singleton]
      exact (dvd_mul_left _ _).mul_left _
    simpa [Ideal.mem_span_singleton, isUnit_iff_dvd_one] using hle hone
  have hcJ : ∀ c ∈ 𝔠, c ∈ (J : Submodule A B) := by
    intro c hc
    have hle : (↑J⁻¹ * ↑J : Submodule A B) ≤ J.1.comap (LinearMap.mulLeft A c) :=
      Submodule.mul_le.mpr fun m _ n hn => by
        obtain ⟨c', hc'⟩ := h𝔠 _ (𝔠.mul_mem_right m hc)
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc, ← hc', ← Algebra.smul_def]
        exact J.1.smul_mem c' hn
    simpa using hle hone
  refine ⟨hunit.unit⁻¹, ?_⟩
  ext x
  simp_rw [mem_glueSubmodule, Units.inv_mul_eq_iff_eq_mul, IsUnit.unit_spec, ← map_mul,
    mul_comm (g : B), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  refine ⟨fun ⟨a, ha⟩ => ?_, star x⟩
  rw [← sub_add_cancel x (algebraMap A B a * g), ← Algebra.smul_def]
  exact add_mem (Algebra.smul_def a (g : B) ▸ hcJ _ ha) (J.1.smul_mem a g.2)

private theorem exists_boundary_eq (P : CommRing.Pic A) (hB : CommRing.Pic.mapAlgebra A B P = 1)
    (hA : CommRing.Pic.mapAlgebra A (A ⧸ 𝔠A) P = 1) : ∃ u, boundary h𝔠 u = P := by
  obtain ⟨J, rfl⟩ : P ∈ (Submodule.unitsToPic A B).range := by
    rw [Submodule.range_unitsToPic]
    exact hB
  rw [CommRing.Pic.mapAlgebra_apply, CommRing.Pic.mk_eq_one_iff] at hA
  obtain ⟨u, hu⟩ := exists_glueSubmodule_eq h𝔠 J
    (LinearEquiv.baseChange A (A ⧸ 𝔠A) _ _ (Submodule.unitsToPicEquiv J).symm ≪≫ₗ hA.some)
  exact ⟨u, congrArg (Submodule.unitsToPic A B) (Units.ext hu)⟩

end conductor


end ConductorSquarePic

/-- Construct the conductor-square boundary map from units of `B ⧸ 𝔠` to
`Pic A`, where `A → B` is faithful and every element of `𝔠` comes from `A`.
The image of a unit is represented by the explicit gluing submodule of `B`
cut out by that unit. The kernel consists exactly of the products of a unit
from `A ⧸ 𝔠.comap (algebraMap A B)` and the image of a unit of `B`, and the
image consists exactly of the classes in `Pic A` that become trivial after
base change to both `B` and `A ⧸ 𝔠.comap (algebraMap A B)`. The last
component records that a unit of `B` whose reduction agrees with a unit
coming from `A ⧸ 𝔠.comap (algebraMap A B)` itself comes from a unit of `A`. -/
public theorem CommRing.Pic.exists_boundaryHom_conductorSquare_exact
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [FaithfulSMul A B]
    (𝔠 : Ideal B) (h𝔠 : ∀ b ∈ 𝔠, b ∈ Set.range (algebraMap A B)) :
    ∃ δ : (B ⧸ 𝔠)ˣ →* CommRing.Pic A,
      (∀ u : (B ⧸ 𝔠)ˣ, ∃ I : Submodule A B,
        (∀ x : B, x ∈ I ↔ ∃ a : A,
          (u : B ⧸ 𝔠) * Ideal.Quotient.mk 𝔠 x = Ideal.Quotient.mk 𝔠 (algebraMap A B a)) ∧
        Nonempty ((δ u : CommRing.Pic A) ≃ₗ[A] ↥I)) ∧
      (∀ u : (B ⧸ 𝔠)ˣ, δ u = 1 ↔
        ∃ (t : Bˣ) (a : (A ⧸ 𝔠.comap (algebraMap A B))ˣ),
          (u : B ⧸ 𝔠) =
            Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (a : A ⧸ 𝔠.comap (algebraMap A B)) *
              Ideal.Quotient.mk 𝔠 (t : B)) ∧
      (∀ P : CommRing.Pic A, (∃ u, δ u = P) ↔
        CommRing.Pic.mapAlgebra A B P = 1 ∧
          CommRing.Pic.mapAlgebra A (A ⧸ 𝔠.comap (algebraMap A B)) P = 1) ∧
      (∀ (t : Bˣ) (a : (A ⧸ 𝔠.comap (algebraMap A B))ˣ),
        Ideal.Quotient.mk 𝔠 (t : B) =
            Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (a : A ⧸ 𝔠.comap (algebraMap A B)) →
          ∃ s : Aˣ, algebraMap A B s = t) := by
  refine ⟨ConductorSquarePic.boundary h𝔠,
    fun u => ⟨_, fun x => Iff.rfl, ⟨ConductorSquarePic.boundaryEquiv h𝔠 u⟩⟩,
    ConductorSquarePic.boundary_eq_one_iff h𝔠, fun P => ?_,
    fun t a h => ConductorSquarePic.exists_unit_eq h𝔠
      (FaithfulSMul.algebraMap_injective A B) t a h⟩
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨ConductorSquarePic.mapAlgebra_boundary h𝔠 u,
      ConductorSquarePic.mapAlgebra_quotient_boundary h𝔠 u⟩
  · rintro ⟨hB, hA⟩
    exact ConductorSquarePic.exists_boundary_eq h𝔠 P hB hA
