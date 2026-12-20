/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration.AssociatedGradedMap
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

public import MathlibExt.LinearAlgebra.ExteriorPower.UnshuffleCoordinates

public import Mathlib.LinearAlgebra.TensorProduct.Map

public import Mathlib.Tactic.FinCases

public import Lean.Elab.Tactic.Omega

/-!+# Nonzero homology of two integer exterior-filtration layers

The integer triangular map `(x,y) ↦ (2x+y,2y)` preserves the first summand.
Its degree-one exterior map therefore preserves the native product filtration
`F¹⁰ ⊇ F¹¹ ⊇ F¹²`, whose endpoints are the whole module and zero. The map
on each adjacent-stage quotient has coordinate multiplication by two.
The off-diagonal entry is present in the filtered map and disappears on
these actual associated grades.

The two-term complexes of the stages and grades use those induced maps.
Each grade's degree-zero homology is identified with `ZMod 2` by the native
opcycles cokernel and an explicit exact, surjective reduction map. The raw
mixed unit class has readout one, is nonzero, and is killed by two in both
homology layers. No homology comparison is supplied as an input.

The first-layer mixed section is the literal exterior vector `ι₁(1,0)`.
Its native filtration representative maps to twice itself under the stage
map and under the adjacent-grade quotient. Its original homology projection
is the same nonzero class with readout one.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open exteriorPower.ProductFiltration
open scoped TensorProduct ZeroObject

namespace MathlibExtTest.TriangularGradedHomologyZModTwo

private def delta : FirstSummandMap (R := ℤ) (M := ℤ) (N := ℤ) (M' := ℤ) (N' := ℤ) where
  map :=
    { toFun := fun p => (2 * p.1 + p.2, 2 * p.2)
      map_add' := by
        intro p q
        apply Prod.ext <;> dsimp <;> ring
      map_smul' := by
        intro r p
        change (2 * (r • p.1) + r • p.2, 2 * (r • p.2)) =
          (r • (2 * p.1 + p.2), r • (2 * p.2))
        simp only [smul_eq_mul]
        apply Prod.ext <;> ring }
  first := (2 : ℤ) • LinearMap.id
  first_commutes := by
    apply LinearMap.ext
    intro x
    change (2 * x + 0, 2 * 0) = ((2 : ℤ) • x, 0)
    simp only [smul_eq_mul, add_zero, mul_zero]

private lemma first_value (x : ℤ) : delta.first x = 2 * x := by
  simp only [delta, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]

private lemma relative_value (x : ℤ) : delta.relative x = 2 * x := rfl

private abbrev E₀ := exteriorPower.zeroEquiv ℤ ℤ
private abbrev E₁ := exteriorPower.oneEquiv ℤ ℤ
private abbrev G (q : Fin 2) := associatedGraded ℤ ℤ ℤ 1 q.val

private def coordinate₀ : G 0 ≃ₗ[ℤ] ℤ :=
  (associatedGradedEquiv ℤ ℤ ℤ 1 0 (by decide)).trans
    ((TensorProduct.congr E₀ E₁).trans (TensorProduct.lid ℤ ℤ))

private def coordinate₁ : G 1 ≃ₗ[ℤ] ℤ :=
  (associatedGradedEquiv ℤ ℤ ℤ 1 1 (by decide)).trans
    ((TensorProduct.congr E₁ E₀).trans (TensorProduct.lid ℤ ℤ))

private lemma coordinate₀_mixed (x : ⋀[ℤ]^0 ℤ) (y : ⋀[ℤ]^1 ℤ) :
    coordinate₀ (mixedClass ℤ ℤ ℤ 1 0 (by decide) (x ⊗ₜ[ℤ] y)) = E₀ x * E₁ y := by
  change (TensorProduct.lid ℤ ℤ) ((TensorProduct.congr E₀ E₁)
    (associatedGradedEquiv ℤ ℤ ℤ 1 0 (by decide)
      (mixedClass ℤ ℤ ℤ 1 0 (by decide) (x ⊗ₜ[ℤ] y)))) = _
  have h : associatedGradedEquiv ℤ ℤ ℤ 1 0 (by decide)
      (mixedClass ℤ ℤ ℤ 1 0 (by decide) (x ⊗ₜ[ℤ] y)) = x ⊗ₜ[ℤ] y :=
    associatedGradedEquiv_mixedClass ℤ ℤ ℤ 1 0 (by decide) (x ⊗ₜ[ℤ] y)
  rw [h]
  exact congrArg (TensorProduct.lid ℤ ℤ)
    (TensorProduct.congr_tmul E₀ E₁ x y)

private lemma coordinate₁_mixed (x : ⋀[ℤ]^1 ℤ) (y : ⋀[ℤ]^0 ℤ) :
    coordinate₁ (mixedClass ℤ ℤ ℤ 1 1 (by decide) (x ⊗ₜ[ℤ] y)) = E₁ x * E₀ y := by
  change (TensorProduct.lid ℤ ℤ) ((TensorProduct.congr E₁ E₀)
    (associatedGradedEquiv ℤ ℤ ℤ 1 1 (by decide)
      (mixedClass ℤ ℤ ℤ 1 1 (by decide) (x ⊗ₜ[ℤ] y)))) = _
  have h : associatedGradedEquiv ℤ ℤ ℤ 1 1 (by decide)
      (mixedClass ℤ ℤ ℤ 1 1 (by decide) (x ⊗ₜ[ℤ] y)) = x ⊗ₜ[ℤ] y :=
    associatedGradedEquiv_mixedClass ℤ ℤ ℤ 1 1 (by decide) (x ⊗ₜ[ℤ] y)
  rw [h]
  exact congrArg (TensorProduct.lid ℤ ℤ)
    (TensorProduct.congr_tmul E₁ E₀ x y)

private lemma zero_map (f : ℤ →ₗ[ℤ] ℤ) (x : ⋀[ℤ]^0 ℤ) :
    E₀ (exteriorPower.map 0 f x) = E₀ x :=
  LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality f) x

private lemma one_map (f : ℤ →ₗ[ℤ] ℤ) (x : ⋀[ℤ]^1 ℤ) :
    E₁ (exteriorPower.map 1 f x) = f (E₁ x) :=
  LinearMap.congr_fun (exteriorPower.oneEquiv_naturality f) x

private lemma coordinate₀_gradeMap (z : G 0) :
    coordinate₀ (delta.gradeMap 1 0 z) = 2 * coordinate₀ z := by
  obtain ⟨t, rfl⟩ := mixedClass_surjective ℤ ℤ ℤ 1 0 (by decide) z
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, ht, hu, mul_add]
  | tmul x y =>
    let x₀ : ⋀[ℤ]^0 ℤ := x
    let y₁ : ⋀[ℤ]^1 ℤ := y
    have h := FirstSummandMap.gradeMap_mixed_tmul delta 1 0 (by decide) x₀ y₁
    calc
      coordinate₀ (delta.gradeMap 1 0
          (mixedClass ℤ ℤ ℤ 1 0 (by decide) (x₀ ⊗ₜ[ℤ] y₁))) =
          coordinate₀ (mixedClass ℤ ℤ ℤ 1 0 (by decide)
            (exteriorPower.map 0 delta.first x₀ ⊗ₜ[ℤ]
              exteriorPower.map 1 delta.relative y₁)) := congrArg coordinate₀ h
      _ = E₀ (exteriorPower.map 0 delta.first x₀) *
          E₁ (exteriorPower.map 1 delta.relative y₁) := coordinate₀_mixed _ _
      _ = E₀ x₀ * (2 * E₁ y₁) := by rw [zero_map, one_map, relative_value]
      _ = 2 * (E₀ x₀ * E₁ y₁) := by ring
      _ = 2 * coordinate₀ (mixedClass ℤ ℤ ℤ 1 0 (by decide) (x₀ ⊗ₜ[ℤ] y₁)) :=
        congrArg (fun z : ℤ => 2 * z) (coordinate₀_mixed x₀ y₁).symm

private lemma coordinate₁_gradeMap (z : G 1) :
    coordinate₁ (delta.gradeMap 1 1 z) = 2 * coordinate₁ z := by
  obtain ⟨t, rfl⟩ := mixedClass_surjective ℤ ℤ ℤ 1 1 (by decide) z
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, ht, hu, mul_add]
  | tmul x y =>
    let x₁ : ⋀[ℤ]^1 ℤ := x
    let y₀ : ⋀[ℤ]^0 ℤ := y
    have h := FirstSummandMap.gradeMap_mixed_tmul delta 1 1 (by decide) x₁ y₀
    calc
      coordinate₁ (delta.gradeMap 1 1
          (mixedClass ℤ ℤ ℤ 1 1 (by decide) (x₁ ⊗ₜ[ℤ] y₀))) =
          coordinate₁ (mixedClass ℤ ℤ ℤ 1 1 (by decide)
            (exteriorPower.map 1 delta.first x₁ ⊗ₜ[ℤ]
              exteriorPower.map 0 delta.relative y₀)) := congrArg coordinate₁ h
      _ = E₁ (exteriorPower.map 1 delta.first x₁) *
          E₀ (exteriorPower.map 0 delta.relative y₀) := coordinate₁_mixed _ _
      _ = (2 * E₁ x₁) * E₀ y₀ := by rw [one_map, zero_map, first_value]
      _ = 2 * (E₁ x₁ * E₀ y₀) := by ring
      _ = 2 * coordinate₁ (mixedClass ℤ ℤ ℤ 1 1 (by decide) (x₁ ⊗ₜ[ℤ] y₀)) :=
        congrArg (fun z : ℤ => 2 * z) (coordinate₁_mixed x₁ y₀).symm

@[implicit_reducible]
private def coordinate (q : Fin 2) : G q ≃ₗ[ℤ] ℤ :=
  Fin.cases (motive := fun q : Fin 2 => G q ≃ₗ[ℤ] ℤ) coordinate₀ (fun r : Fin 1 =>
    Fin.cases coordinate₁ (fun s : Fin 0 => Fin.elim0 s) r) q

private lemma coordinate_gradeMap (q : Fin 2) (z : G q) :
    coordinate q (delta.gradeMap 1 q.val z) = 2 * coordinate q z := by
  revert z
  refine Fin.cases (motive := fun q : Fin 2 => ∀ z : G q,
    coordinate q (delta.gradeMap 1 q.val z) = 2 * coordinate q z) ?_
    (fun r : Fin 1 => Fin.cases ?_ (fun s : Fin 0 => Fin.elim0 s) r) q
  · intro z
    exact coordinate₀_gradeMap z
  · intro z
    exact coordinate₁_gradeMap z

@[implicit_reducible]
private def mixedUnit (q : Fin 2) : G q :=
  Fin.cases (motive := fun q : Fin 2 => G q)
    (mixedClass ℤ ℤ ℤ 1 0 (by decide) (E₀.symm 1 ⊗ₜ[ℤ] E₁.symm 1))
    (fun r : Fin 1 => Fin.cases
      (mixedClass ℤ ℤ ℤ 1 1 (by decide) (E₁.symm 1 ⊗ₜ[ℤ] E₀.symm 1))
      (fun s : Fin 0 => Fin.elim0 s) r) q

private lemma coordinate_mixedUnit (q : Fin 2) : coordinate q (mixedUnit q) = 1 := by
  fin_cases q
  · change coordinate₀ (mixedClass ℤ ℤ ℤ 1 0 (by decide)
      (E₀.symm 1 ⊗ₜ[ℤ] E₁.symm 1)) = 1
    rw [coordinate₀_mixed, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_mul]
  · change coordinate₁ (mixedClass ℤ ℤ ℤ 1 1 (by decide)
      (E₁.symm 1 ⊗ₜ[ℤ] E₀.symm 1)) = 1
    rw [coordinate₁_mixed, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_mul]

private def integerReduction : ℤ →ₗ[ℤ] ZMod 2 where
  toFun z := z
  map_add' := Int.cast_add
  map_smul' := by
    intro r z
    simp only [zsmul_eq_mul, Int.cast_mul, RingHom.id_apply]
    rfl

private def reduction (q : Fin 2) : G q →ₗ[ℤ] ZMod 2 :=
  integerReduction.comp (coordinate q).toLinearMap

/-- Exactness is proved from the actual induced grade differential and reduction modulo two. -/
private lemma grade_exact (q : Fin 2) :
    Function.Exact (delta.gradeMap 1 q.val) (reduction q) := by
  apply LinearMap.exact_iff.mpr
  symm
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change (coordinate q (delta.gradeMap 1 q.val x) : ZMod 2) = 0
    rw [coordinate_gradeMap, Int.cast_mul]
    have htwo : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [htwo, zero_mul]
  · intro hz
    have hcast : (coordinate q z : ZMod 2) = 0 := hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (coordinate q z) 2).mp hcast
    refine ⟨(coordinate q).symm k, ?_⟩
    apply (coordinate q).injective
    rw [coordinate_gradeMap, LinearEquiv.apply_symm_apply]
    exact hk.symm

private lemma reduction_surjective (q : Fin 2) : Function.Surjective (reduction q) := by
  intro y
  obtain ⟨z, hz⟩ := (ZMod.intCast_surjective : Function.Surjective ((↑) : ℤ → ZMod 2)) y
  refine ⟨(coordinate q).symm z, ?_⟩
  change (coordinate q ((coordinate q).symm z) : ZMod 2) = y
  rw [LinearEquiv.apply_symm_apply]
  exact hz

@[implicit_reducible]
private def twoTerm (A : Type) [AddCommGroup A] [Module ℤ A] (d : A →ₗ[ℤ] A) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun | 0 => ModuleCat.of ℤ A | 1 => ModuleCat.of ℤ A | _ + 2 => 0)
    (fun | 0 => ModuleCat.ofHom d | _ + 1 => 0)
    (by intro n; cases n <;> exact zero_comp)

private abbrev V := ⋀[ℤ]^1 (ℤ × ℤ)
@[implicit_reducible]
private def totalComplex := twoTerm V (exteriorPower.map 1 delta.map)
@[implicit_reducible]
private def stageComplex (q : ℕ) :=
  twoTerm (filtration ℤ ℤ ℤ 1 q) (delta.stageMap 1 q)
@[implicit_reducible]
private def gradedComplex (q : Fin 2) := twoTerm (G q) (delta.gradeMap 1 q.val)

private def reductionCofork (q : Fin 2) : CokernelCofork ((gradedComplex q).d 1 0) :=
  CokernelCofork.ofπ (ModuleCat.ofHom (reduction q)) (by
    apply ModuleCat.hom_ext
    ext z
    exact (grade_exact q).apply_apply_eq_zero z)

private def reductionIsColimit (q : Fin 2) : IsColimit (reductionCofork q) :=
  ModuleCat.isColimitCokernelCofork ((gradedComplex q).d 1 0)
    (ModuleCat.ofHom (reduction q)) (grade_exact q) (reduction_surjective q)

/-- The graded homology comparison is constructed from the two actual cokernel coforks. -/
private def homologyZModIso (q : Fin 2) :
    (gradedComplex q).homology 0 ≅ ModuleCat.of ℤ (ZMod 2) :=
  ChainComplex.isoHomologyι₀ (gradedComplex q) ≪≫
    IsColimit.coconePointUniqueUpToIso
      ((gradedComplex q).opcyclesIsCokernel 1 0 (by simp))
      (reductionIsColimit q)

private lemma homologyZModIso_from_term (q : Fin 2) :
    (gradedComplex q).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ (gradedComplex q)).inv ≫
      (homologyZModIso q).hom = ModuleCat.ofHom (reduction q) := by
  let E := ChainComplex.isoHomologyι₀ (gradedComplex q)
  let U := IsColimit.coconePointUniqueUpToIso
    ((gradedComplex q).opcyclesIsCokernel 1 0 (by simp)) (reductionIsColimit q)
  have hu : (gradedComplex q).pOpcycles 0 ≫ U.hom = ModuleCat.ofHom (reduction q) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      ((gradedComplex q).opcyclesIsCokernel 1 0 (by simp))
      (reductionIsColimit q) WalkingParallelPair.one
  have hc : E.inv ≫ (E.hom ≫ U.hom) = U.hom :=
    (Category.assoc E.inv E.hom U.hom).symm.trans
      ((congrArg (fun f => f ≫ U.hom) E.inv_hom_id).trans (Category.id_comp U.hom))
  change (gradedComplex q).pOpcycles 0 ≫ E.inv ≫ (E.hom ≫ U.hom) = _
  exact (congrArg (fun f => (gradedComplex q).pOpcycles 0 ≫ f) hc).trans hu

/-- This class starts with the actual mixed unit in the native adjacent-stage quotient. -/
private def rawHomologyClass (q : Fin 2) : (gradedComplex q).homology 0 :=
  ((gradedComplex q).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ (gradedComplex q)).inv).hom
    (mixedUnit q)

private lemma rawHomologyClass_read (q : Fin 2) :
    (homologyZModIso q).hom.hom (rawHomologyClass q) = 1 := by
  have h := ConcreteCategory.congr_hom (homologyZModIso_from_term q) (mixedUnit q)
  change (homologyZModIso q).hom.hom (rawHomologyClass q) = reduction q (mixedUnit q) at h
  refine h.trans ?_
  change (coordinate q (mixedUnit q) : ZMod 2) = 1
  rw [coordinate_mixedUnit]
  rfl

private lemma rawHomologyClass_nonzero (q : Fin 2) : rawHomologyClass q ≠ 0 := by
  intro h
  have hr := rawHomologyClass_read q
  rw [h, map_zero] at hr
  norm_num at hr

private lemma rawHomologyClass_two (q : Fin 2) : (2 : ℤ) • rawHomologyClass q = 0 := by
  have hi := (ModuleCat.mono_iff_injective (homologyZModIso q).hom).mp (by infer_instance)
  apply hi
  rw [map_zsmul, rawHomologyClass_read, map_zero]
  change (2 : ZMod 2) = 0
  decide

private def rawFirstVector : V :=
  exteriorPower.ιMulti ℤ 1 (fun _ : Fin 1 => ((1 : ℤ), (0 : ℤ)))

private lemma rawFirstVector_coordinate :
    exteriorPower.oneEquiv ℤ (ℤ × ℤ) rawFirstVector = ((1 : ℤ), (0 : ℤ)) := by
  rw [rawFirstVector, exteriorPower.oneEquiv_ιMulti]

private lemma first_unit_inclusion :
    exteriorPower.map 1 (LinearMap.inl ℤ ℤ ℤ) (E₁.symm 1) = rawFirstVector := by
  apply (exteriorPower.oneEquiv ℤ (ℤ × ℤ)).injective
  have h := LinearMap.congr_fun
    (exteriorPower.oneEquiv_naturality (LinearMap.inl ℤ ℤ ℤ)) (E₁.symm 1)
  change exteriorPower.oneEquiv ℤ (ℤ × ℤ)
      (exteriorPower.map 1 (LinearMap.inl ℤ ℤ ℤ) (E₁.symm 1)) = (E₁ (E₁.symm 1), 0) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.trans rawFirstVector_coordinate.symm

private lemma zero_exterior_unit : (E₀.symm 1 : ExteriorAlgebra ℤ ℤ) = 1 := by
  have h : E₀.symm 1 = exteriorPower.ιMulti ℤ 0 (fun i : Fin 0 => Fin.elim0 i) := by
    apply E₀.injective
    rw [LinearEquiv.apply_symm_apply, exteriorPower.zeroEquiv_ιMulti]
  rw [h, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]

private abbrev mixedFirstSection := gradeSection ℤ ℤ ℤ 1 1 (by decide)
  (E₁.symm 1 ⊗ₜ[ℤ] E₀.symm 1)

/-- The actual mixed section, rather than just its grade coordinate, is the literal first vector. -/
private lemma mixed_first_section_value : (mixedFirstSection : V) = rawFirstVector := by
  apply Subtype.ext
  change (injection ℤ ℤ ℤ 1 (index 1 1 (by decide))
      (E₁.symm 1 ⊗ₜ[ℤ] E₀.symm 1) : ExteriorAlgebra ℤ (ℤ × ℤ)) =
    (rawFirstVector : ExteriorAlgebra ℤ (ℤ × ℤ))
  have h := injection_tmul_val ℤ ℤ ℤ 1 (index 1 1 (by decide)) (E₁.symm 1) (E₀.symm 1)
  have hz : ExteriorAlgebra.map (LinearMap.inr ℤ ℤ ℤ)
      (E₀.symm 1 : ExteriorAlgebra ℤ ℤ) = (1 : ExteriorAlgebra ℤ (ℤ × ℤ)) :=
    (congrArg (ExteriorAlgebra.map (LinearMap.inr ℤ ℤ ℤ)) zero_exterior_unit).trans
      (ExteriorAlgebra.map (LinearMap.inr ℤ ℤ ℤ)).map_one
  have hm : ExteriorAlgebra.map (LinearMap.inl ℤ ℤ ℤ)
        (E₁.symm 1 : ExteriorAlgebra ℤ ℤ) *
      ExteriorAlgebra.map (LinearMap.inr ℤ ℤ ℤ)
        (E₀.symm 1 : ExteriorAlgebra ℤ ℤ) =
      ExteriorAlgebra.map (LinearMap.inl ℤ ℤ ℤ)
        (E₁.symm 1 : ExteriorAlgebra ℤ ℤ) :=
    (congrArg (fun z : ExteriorAlgebra ℤ (ℤ × ℤ) =>
      ExteriorAlgebra.map (LinearMap.inl ℤ ℤ ℤ)
        (E₁.symm 1 : ExteriorAlgebra ℤ ℤ) * z) hz).trans (mul_one _)
  have hf : ExteriorAlgebra.map (LinearMap.inl ℤ ℤ ℤ)
      (E₁.symm 1 : ExteriorAlgebra ℤ ℤ) =
      (rawFirstVector : ExteriorAlgebra ℤ (ℤ × ℤ)) := by
    simpa only [exteriorPower.coe_map] using
      congrArg (fun v : V => (v : ExteriorAlgebra ℤ (ℤ × ℤ))) first_unit_inclusion
  exact h.trans (hm.trans hf)

private def rawFirstStage : filtration ℤ ℤ ℤ 1 1 :=
  ⟨rawFirstVector, by
    rw [← mixed_first_section_value]
    exact mixedFirstSection.property⟩

private lemma mixed_first_section_eq : mixedFirstSection = rawFirstStage :=
  Subtype.ext mixed_first_section_value

/-- The literal first-vector filtration class is exactly the original mixed unit in grade one. -/
private lemma raw_first_stage_quotient :
    (Submodule.Quotient.mk (p := nextStage ℤ ℤ ℤ 1 1) rawFirstStage : G 1) = mixedUnit 1 := by
  change (Submodule.Quotient.mk rawFirstStage : G 1) = Submodule.Quotient.mk mixedFirstSection
  rw [mixed_first_section_eq]

/-- The native stage differential acts on the literal first-vector representative by two. -/
private lemma raw_first_stage_map : delta.stageMap 1 1 rawFirstStage = (2 : ℤ) • rawFirstStage := by
  apply Subtype.ext
  change exteriorPower.map 1 delta.map rawFirstVector = (2 : ℤ) • rawFirstVector
  apply (exteriorPower.oneEquiv ℤ (ℤ × ℤ)).injective
  have h := LinearMap.congr_fun (exteriorPower.oneEquiv_naturality delta.map) rawFirstVector
  change exteriorPower.oneEquiv ℤ (ℤ × ℤ)
      (exteriorPower.map 1 delta.map rawFirstVector) =
    delta.map (exteriorPower.oneEquiv ℤ (ℤ × ℤ) rawFirstVector) at h
  rw [rawFirstVector_coordinate] at h
  calc
    _ = delta.map (1, 0) := h
    _ = ((2 : ℤ), (0 : ℤ)) := by norm_num [delta]
    _ = (2 : ℤ) • exteriorPower.oneEquiv ℤ (ℤ × ℤ) rawFirstVector := by
      rw [rawFirstVector_coordinate]
      norm_num [smul_eq_mul]
    _ = exteriorPower.oneEquiv ℤ (ℤ × ℤ) ((2 : ℤ) • rawFirstVector) :=
      ((exteriorPower.oneEquiv ℤ (ℤ × ℤ)).map_smul _ _).symm

/-- Quotienting the computed stage differential gives the actual grade-one differential. -/
private lemma raw_first_grade_map :
    delta.gradeMap 1 1
        (Submodule.Quotient.mk (p := nextStage ℤ ℤ ℤ 1 1) rawFirstStage : G 1) =
      (2 : ℤ) • (Submodule.Quotient.mk (p := nextStage ℤ ℤ ℤ 1 1) rawFirstStage : G 1) := by
  rw [FirstSummandMap.gradeMap_mk, raw_first_stage_map]
  exact (Submodule.mkQ (nextStage ℤ ℤ ℤ 1 1)).map_smul _ _

/-- The original first-layer homology class is the projection of the literal first-vector class. -/
private lemma raw_homology_one_from_first :
    rawHomologyClass 1 =
      ((gradedComplex 1).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ (gradedComplex 1)).inv).hom
        (Submodule.Quotient.mk (p := nextStage ℤ ℤ ℤ 1 1) rawFirstStage : G 1) := by
  rw [raw_first_stage_quotient]
  rfl

/-- The literal first vector gives the same nonzero two-torsion class and original readout one. -/
private lemma raw_first_homology_facts :
    let z :=
      ((gradedComplex 1).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ (gradedComplex 1)).inv).hom
        (Submodule.Quotient.mk (p := nextStage ℤ ℤ ℤ 1 1) rawFirstStage : G 1)
    (homologyZModIso 1).hom.hom z = 1 ∧ z ≠ 0 ∧ (2 : ℤ) • z = 0 := by
  simpa only [raw_homology_one_from_first] using
    (show (homologyZModIso 1).hom.hom (rawHomologyClass 1) = 1 ∧
      rawHomologyClass 1 ≠ 0 ∧ (2 : ℤ) • rawHomologyClass 1 = 0 from
      ⟨rawHomologyClass_read 1, rawHomologyClass_nonzero 1, rawHomologyClass_two 1⟩)

example : filtration ℤ ℤ ℤ 1 0 = ⊤ ∧ filtration ℤ ℤ ℤ 1 2 = ⊥ :=
  ⟨filtration_zero ℤ ℤ ℤ 1, filtration_eq_bot ℤ ℤ ℤ 1 2 (by decide)⟩

/-- Stage differentials are restrictions of the actual exterior map, and grade differentials
are the original adjacent-stage quotient maps. -/
example (q : Fin 2) (x : filtration ℤ ℤ ℤ 1 q.val) :
    ((show filtration ℤ ℤ ℤ 1 q.val from
        ((stageComplex q.val).d 1 0).hom x).val : V) =
      (totalComplex.d 1 0).hom (x : V) ∧
    ((gradedComplex q).d 1 0).hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (delta.stageMap 1 q.val x) := by
  constructor
  · rfl
  · exact delta.gradeMap_mk 1 q.val x

example : delta.map (0, 1) = (1, 2) ∧ delta.offDiagonal 1 = 1 := by
  constructor
  · norm_num [delta]
  · norm_num [delta, FirstSummandMap.offDiagonal]

example : coordinate 0 (delta.gradeMap 1 0 (mixedUnit 0)) = 2 ∧
    coordinate 1 (delta.gradeMap 1 1 (mixedUnit 1)) = 2 := by
  constructor
  · have h := coordinate_gradeMap (0 : Fin 2) (mixedUnit 0)
    rw [coordinate_mixedUnit, mul_one] at h
    exact h
  · have h := coordinate_gradeMap (1 : Fin 2) (mixedUnit 1)
    rw [coordinate_mixedUnit, mul_one] at h
    exact h

/-- Both actual grade complexes have homology ZMod 2, with nonzero mixed unit classes killed by two. -/
example : rawHomologyClass 0 ≠ 0 ∧ rawHomologyClass 1 ≠ 0 ∧
    (2 : ℤ) • rawHomologyClass 0 = 0 ∧ (2 : ℤ) • rawHomologyClass 1 = 0 ∧
    (homologyZModIso 0).hom.hom (rawHomologyClass 0) = 1 ∧
    (homologyZModIso 1).hom.hom (rawHomologyClass 1) = 1 :=
  ⟨rawHomologyClass_nonzero 0, rawHomologyClass_nonzero 1,
    rawHomologyClass_two 0, rawHomologyClass_two 1, rawHomologyClass_read 0, rawHomologyClass_read 1⟩

end MathlibExtTest.TriangularGradedHomologyZModTwo


namespace IntegralOneOneUnshuffle

open scoped Classical

universe uIR uIM

open exteriorPower AlgebraicTopology.EilenbergZilber
open scoped TensorProduct

private def straightShuffle : Shuffle 1 1 where
  perm := Equiv.refl (Fin 2)
  isShuffle := by
    constructor
    · intro i j hij
      have h : i = j := Subsingleton.elim _ _
      subst j
      exact False.elim ((lt_irrefl i) hij)
    · intro i j hij
      have h : i = j := Subsingleton.elim _ _
      subst j
      exact False.elim ((lt_irrefl i) hij)

private def reverseShuffle : Shuffle 1 1 where
  perm := Equiv.swap (0 : Fin 2) 1
  isShuffle := by
    constructor
    · intro i j hij
      have h : i = j := Subsingleton.elim _ _
      subst j
      exact False.elim ((lt_irrefl i) hij)
    · intro i j hij
      have h : i = j := Subsingleton.elim _ _
      subst j
      exact False.elim ((lt_irrefl i) hij)

private theorem straight_ne_reverse : straightShuffle ≠ reverseShuffle := by
  intro h
  have e := congrArg (fun s : Shuffle 1 1 => s.perm 0) h
  simp [straightShuffle, reverseShuffle] at e

private theorem shuffle_one_one_cases (s : Shuffle 1 1) :
    s = straightShuffle ∨ s = reverseShuffle := by
  by_cases h₀ : s.perm 0 = 0
  · have hn : s.perm 1 ≠ 0 := by
      intro h
      have e := s.perm.injective (h.trans h₀.symm)
      exact (by decide : (1 : Fin 2) ≠ 0) e
    have h₁ : s.perm 1 = 1 := by
      have hv := (s.perm 1).isLt
      have hz : (s.perm 1).val ≠ 0 := by
        intro h
        exact hn (Fin.ext h)
      apply Fin.ext
      change (s.perm 1).val = 1
      omega
    left
    apply Shuffle.ext
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa [straightShuffle] using h₀
    · simpa [straightShuffle] using h₁
  · have h₀' : s.perm 0 = 1 := by
      have hv := (s.perm 0).isLt
      have hz : (s.perm 0).val ≠ 0 := by
        intro h
        exact h₀ (Fin.ext h)
      apply Fin.ext
      change (s.perm 0).val = 1
      omega
    have hn : s.perm 1 ≠ 1 := by
      intro h
      have e := s.perm.injective (h.trans h₀'.symm)
      exact (by decide : (1 : Fin 2) ≠ 0) e
    have h₁ : s.perm 1 = 0 := by
      have hv := (s.perm 1).isLt
      have ho : (s.perm 1).val ≠ 1 := by
        intro h
        exact hn (Fin.ext h)
      apply Fin.ext
      change (s.perm 1).val = 0
      omega
    right
    apply Shuffle.ext
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa [reverseShuffle] using h₀'
    · simpa [reverseShuffle] using h₁

private theorem univ_shuffle_one_one : (Finset.univ : Finset (Shuffle 1 1)) =
    {straightShuffle, reverseShuffle} := by
  classical
  ext s
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact shuffle_one_one_cases s

section GenericOneOne

variable (R : Type uIR) [CommRing R]
  (M : Type uIM) [AddCommGroup M] [Module R M]

/-- The two signed shuffles give the ordinary alternating sum of the two degree-one factors.

\(\Delta_{1,1}(x\wedge y)=\iota_1(x)\otimes\iota_1(y)
-\iota_1(y)\otimes\iota_1(x)\).

Source: derived here. -/
private theorem unshuffle_one_one_ιMulti (v : Fin 2 → M) :
    unshuffle R M 1 1 (ιMulti R 2 v) =
      ιMulti R 1 (fun _ => v 0) ⊗ₜ[R] ιMulti R 1 (fun _ => v 1) -
        ιMulti R 1 (fun _ => v 1) ⊗ₜ[R] ιMulti R 1 (fun _ => v 0) := by
  classical
  have h₀₀ :
      (fun i : Fin 1 => v (straightShuffle.perm (Fin.castAdd 1 i))) =
      (fun _ : Fin 1 => v 0) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h₀₁ :
      (fun i : Fin 1 => v (straightShuffle.perm (Fin.natAdd 1 i))) =
      (fun _ : Fin 1 => v 1) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h₁₀ : (fun i : Fin 1 => v (reverseShuffle.perm (Fin.castAdd 1 i))) =
      (fun _ : Fin 1 => v 1) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [reverseShuffle]
  have h₁₁ : (fun i : Fin 1 => v (reverseShuffle.perm (Fin.natAdd 1 i))) =
      (fun _ : Fin 1 => v 0) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [reverseShuffle]
  have hs₀ : Equiv.Perm.sign straightShuffle.perm = 1 :=
    Equiv.Perm.sign_refl (α := Fin 2)
  have hs₁ : Equiv.Perm.sign reverseShuffle.perm = -1 := by
    exact Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  rw [unshuffle_apply_ιMulti_shuffles]
  rw [univ_shuffle_one_one, Finset.sum_pair straight_ne_reverse]
  rw [h₀₀, h₀₁, h₁₀, h₁₁, hs₀, hs₁, one_smul, Units.neg_smul, one_smul]
  exact (sub_eq_add_neg _ _).symm


end GenericOneOne

/-- The original two-coordinate integer module. -/
abbrev IntPair := Fin 2 → ℤ

/-- The original first coordinate vector. -/
def firstVector : IntPair := Pi.single (0 : Fin 2) 1
/-- The original second coordinate vector. -/
def secondVector : IntPair := Pi.single (1 : Fin 2) 1
/-- The original ordered pair of integer coordinate vectors. -/
def integralPair : Fin 2 → IntPair := fun i => if i = 0 then firstVector else secondVector

/-- The two independent integer coordinate vectors have the signed and ordered `(1,1)`
unshuffle image.

\(\Delta_{1,1}(e_0\wedge e_1)=e_0\otimes e_1-e_1\otimes e_0\).

Source: derived here. -/
theorem integral_one_one_signed :
    TensorProduct.map (exteriorPower.oneEquiv ℤ IntPair).toLinearMap
        (exteriorPower.oneEquiv ℤ IntPair).toLinearMap
      (exteriorPower.unshuffle ℤ IntPair 1 1 (exteriorPower.ιMulti ℤ 2 integralPair)) =
      firstVector ⊗ₜ[ℤ] secondVector - secondVector ⊗ₜ[ℤ] firstVector := by
  rw [unshuffle_one_one_ιMulti, map_sub]
  simp only [TensorProduct.map_tmul, exteriorPower.oneEquiv_ιMulti]
  simp [integralPair]

/-- The ordered tensor evaluation on the two coordinate projections reads the forward
coefficient as one.

\(E_{01}(\Delta_{1,1}(e_0\wedge e_1))=1\).

Source: derived here. -/
theorem integral_one_one_forward_coefficient :
    TensorProduct.lid ℤ ℤ (TensorProduct.map (LinearMap.proj (0 : Fin 2))
      (LinearMap.proj (1 : Fin 2))
      (TensorProduct.map (exteriorPower.oneEquiv ℤ IntPair).toLinearMap
        (exteriorPower.oneEquiv ℤ IntPair).toLinearMap
        (exteriorPower.unshuffle ℤ IntPair 1 1 (exteriorPower.ιMulti ℤ 2 integralPair)))) = 1 := by
  rw [integral_one_one_signed, map_sub, map_sub]
  norm_num [TensorProduct.map_tmul, TensorProduct.lid_tmul, firstVector, secondVector]

/-- Reversing the two coordinate projections detects the negative coefficient.

\(E_{10}(\Delta_{1,1}(e_0\wedge e_1))=-1\).

Source: derived here. -/
theorem integral_one_one_reverse_coefficient :
    TensorProduct.lid ℤ ℤ (TensorProduct.map (LinearMap.proj (1 : Fin 2))
      (LinearMap.proj (0 : Fin 2))
      (TensorProduct.map (exteriorPower.oneEquiv ℤ IntPair).toLinearMap
        (exteriorPower.oneEquiv ℤ IntPair).toLinearMap
        (exteriorPower.unshuffle ℤ IntPair 1 1 (exteriorPower.ιMulti ℤ 2 integralPair)))) = -1 := by
  rw [integral_one_one_signed, map_sub, map_sub]
  norm_num [TensorProduct.map_tmul, TensorProduct.lid_tmul, firstVector, secondVector]

end IntegralOneOneUnshuffle
