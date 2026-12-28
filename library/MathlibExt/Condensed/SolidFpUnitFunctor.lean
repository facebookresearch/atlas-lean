/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Condensed.SolidOverconvergentRHModels

/-!
# The local Frobenius coefficient-unit functor

Fix a prime `p` and an affine untilting `P` with a pseudouniformizer `π` dividing `p` in
`P.pair.plus`. Given the torsion, Frobenius, enhancement, unit-induction, compact-unit,
almost-unit, and `Fp`-scalar models, `fpUnitFunctor` sends the unique coefficient object to the
supplied almost unit. Each scalar `r` acts by `S.map r` times the identity. Since Frobenius fixes
`S.map r`, this action commutes with the linearization and lifts to the mapping fibre with zero
homotopy component.

## References

- [L. Mann, *A p-Adic 6-Functor Formalism in Rigid-Analytic Geometry*
  (Definition 3.9.21)][mann2022padicv1] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

open CategoryTheory MonoidalCategory HomologicalComplex CochainComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.IntegerDGRestriction
open MathlibExt.CategoryTheory.SemilinearDGModuleRestrictions
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.Condensed
open LocalSolidCoefficientModels SolidTorsionFrobeniusModels SolidWeakPerfectModels
open FrobeniusModuleHomModels FrobeniusCoefficientUnit SolidFpScalarModels
open SolidOverconvergentRHModels

variable (p : ℕ) [Fact p.Prime] (P : AffineUntilting p)
  (π : Pseudouniformizer p P) (h : π.element ∣ (p : P.pair.plus))
  (M : TorsionModel p P π) (F : FrobeniusModel p P π h M)
  (E : Enhancement p P π h M F) (U : UnitInductionModel p P π M)
  (A : CompactUnit p P π h M F U) (V : AlmostUnit p P π h M F U A)
  (S : FpScalarModel p P π)

set_option backward.isDefEq.respectTransparency false in
-- Keep the dependent chain maps shared rather than converting their local definitions to `have`s.
set_option cleanup.letToHave false in
set_option maxHeartbeats 8000000 in
-- Elaborating the two mapping-fibre projections unfolds both integer-restricted DG categories.
/-- The coefficient-unit functor has its actual scalar first component
and zero homotopy component. -/
public def fpUnitFunctor : UnitFunctor p P π h M F E U A V S := by
  letI phiCategory := E.category
  let K := Integers.{1}
  let R := FpFunctions p P
  let T := TorsionRing p P π
  let X := V.object
  let D := dgHomComplex (C := SourceCoefficient p P) K PUnit.unit PUnit.unit
  let unitIso := singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{1} R))
  have degreeZero (a : D.X 0) : ∃ r : R, scalarEnd R r = a :=
    ⟨unitIso.hom a, show unitIso.inv (unitIso.hom a) = a from
      congrArg (fun g : _ ⟶ (𝟙_ (Cochains R)).X 0 ↦ g a) unitIso.hom_inv_id⟩
  have offZero {n : ℤ} (hn : n ≠ 0) (a : D.X n) : a = 0 :=
    (ModuleCat.subsingleton_of_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{1} R)) n hn)).elim a 0
  -- The first component is induced from the scalar multiple of the closed identity.
  let N := (restrictCochains S.map).obj (dgHomComplex T X.module X.module)
  let scalarModule : Module R (DGHom T 0 X.module X.module) := (N.X 0).isModule
  let act : ModuleCat.of R R ⟶ N.X 0 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (DGHom T 0 X.module X.module) (dgId T X.module))
  let raw : 𝟙_ (Cochains R) ⟶ N := mkHomFromSingle act (by
    intro j hj
    obtain rfl : 0 + 1 = j := hj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change dgDifferential T 0 (S.map a • dgId T X.module) = 0
    rw [map_smul, dgDifferential_dgId, smul_zero])
  let f : D ⟶ dgHomComplex (C := Underlying p P π M) K X.module X.module :=
    { f n := integerMap S.map (raw.f n)
      comm' i j _ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        exact congrArg (fun g ↦ g.hom a) (raw.comm i j) }
  have scalar (r : R) : f.f 0 (scalarEnd R r) = S.map r • dgId T X.module := by
    change (raw.f 0) (unitIso.inv r) = _
    dsimp only [raw]
    rw [mkHomFromSingle_f]
    change act (unitIso.hom (unitIso.inv r)) = _
    rw [← ModuleCat.comp_apply, unitIso.inv_hom_id, ModuleCat.id_apply]
    rfl
  clear_value f
  -- The two ways of composing a scalar with the linearization agree.
  let d := compatibilityRight p P π h M F X X - compatibilityLeft p P π h M F X X
  have hd : f ≫ d = 0 := by
    ext n a
    by_cases hn : n = 0
    · subst n
      obtain ⟨r, rfl⟩ := degreeZero a
      let G := F.localExtension p P π
      let t := X.structureHom p P π h M F
      have fixed : coefficientFrobenius p P π h (S.map r) = S.map r :=
        DFunLike.congr_fun (frobenius_scalar_fixed p P π h S) r
      let Y : Underlying p P π M := G.obj X.module
      let Z : Underlying p P π M := X.module
      let v := S.map r • dgId T X.module
      have action : (((phiFunctor p P π h M F).map Z Z).f 0) v = S.map r • dgId T (G.obj Z) := by
        change ((G.map Z Z).f 0).hom (S.map r • dgId T X.module) = _
        rw [map_smul]
        exact (congrArg (fun g : DGHom T 0 (G.obj Z) (G.obj Z) ↦
          coefficientFrobenius p P π h (S.map r) • g) (G.identity Z)).trans
          (congrArg (fun c : T ↦ c • dgId T (G.obj Z)) fixed)
      change ((compatibilityRight p P π h M F X X).f 0) (f.f 0 (scalarEnd R r)) -
        ((compatibilityLeft p P π h M F X X).f 0) (f.f 0 (scalarEnd R r)) = 0
      rw [sub_eq_zero, scalar]
      change ((eHomWhiskerLeft (Cochains K) (ForgetEnrichment.of _ Y) t).f 0).hom
          ((((phiFunctor p P π h M F).map Z Z).f 0) v) =
        ((eHomWhiskerRight (Cochains K) t (ForgetEnrichment.of _ Z)).f 0).hom v
      rw [action, eHomWhiskerLeft_f_apply, eHomWhiskerRight_f_apply]
      have central {C : Type _} [DGCategory T C] (y z : C) (g : DGHom T 0 y z) (c : T) :
          dgComp (C := IntegerDG T C) (X := y) (Y := y) (Z := z) K (c • dgId T y) g rfl =
            dgComp (C := IntegerDG T C) (X := y) (Y := z) (Z := z) K g (c • dgId T z) rfl := by
        rw [integer_composition T C, integer_composition T C, smul_dgComp T,
          dgComp_smul T, dgId_dgComp, dgComp_dgId]
      exact central (G.obj X.module) X.module (dgClosedHom K t) (S.map r)
    · obtain rfl := offZero hn a
      exact map_zero _
  let lift := mappingCocone.lift d f 0 (by simp [hd])
  let e := E.hom_fixed X X
  let u := lift ≫ eqToHom e.symm
  have recover : u ≫ eqToHom e = lift := by simp [u]
  let fst := first p P π h M F X X
  let snd := second p P π h M F X X
  have proj₁ (n : ℤ) (a : D.X n) :
      (fst n).hom (((eqToHom e).f n) (u.f n a)) = f.f n a := by
    change (((u ≫ eqToHom e) ≫ mappingCocone.fst d).f n) a = _
    rw [recover, mappingCocone.lift_fst]
  have proj₂ (n : ℤ) (a : D.X n) : (snd n).hom (((eqToHom e).f n) (u.f n a)) = 0 := by
    change (((u ≫ eqToHom e).f n) ≫ (mappingCocone.snd d).v n (n - 1) (by omega)) a = 0
    rw [recover, mappingCocone.lift_f_snd_v]
    rfl
  clear_value u
  have extHom {n : ℤ} {a b : DGHom K n X X}
      (h₁ : (fst n).hom (((eqToHom e).f n) a) = (fst n).hom (((eqToHom e).f n) b))
      (h₂ : (snd n).hom (((eqToHom e).f n) a) = (snd n).hom (((eqToHom e).f n) b)) : a = b := by
    apply (ModuleCat.mono_iff_injective ((eqToHom e).f n)).mp inferInstance
    let liftBack := (mappingCocone.inl d).v n n (add_zero n)
    let homotopyBack := (mappingCocone.inr d).1.v (n - 1) n (by omega)
    have split (z : DGHom K n X X) : liftBack ((fst n).hom (((eqToHom e).f n) z)) +
        homotopyBack ((snd n).hom (((eqToHom e).f n) z)) = ((eqToHom e).f n) z :=
      congrArg (fun g : (mappingCocone d).X n ⟶ _ ↦ g (((eqToHom e).f n) z))
        (mappingCocone.id_X d n (n - 1) rfl)
    rw [← split a, h₁, h₂, split b]
  have scalarOne : scalarEnd R 1 = dgId (C := discreteCoefficientCategory R) R PUnit.unit := by
    rw [dgId_def]
    rfl
  have scalarMul (a b : R) : scalarEnd R (a * b) =
      dgComp (C := discreteCoefficientCategory R) R (scalarEnd R a) (scalarEnd R b) rfl := by
    have smul_id (r : R) : scalarEnd R r = r • dgId (C := discreteCoefficientCategory R) R
        PUnit.unit := by
      rw [← scalarOne]
      change unitIso.inv.hom r = r • unitIso.inv.hom 1
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [smul_id, smul_id, smul_id, smul_dgComp, dgComp_smul, dgId_dgComp, smul_smul]
  let val (r : R) := (u.f 0).hom (scalarEnd R r)
  have val₁ (r : R) : (fst 0).hom (((eqToHom e).f 0) (val r)) = S.map r • dgId T X.module :=
    (proj₁ 0 (scalarEnd R r)).trans (scalar r)
  have val₂ (r : R) : (snd 0).hom (((eqToHom e).f 0) (val r)) = 0 := proj₂ 0 (scalarEnd R r)
  have mult (r s : R) : val (r * s) = dgComp K (X := X) (Y := X) (Z := X) (val r) (val s) rfl := by
    clear_value val
    apply extHom
    · refine (val₁ (r * s)).trans <| Eq.trans ?_
        (E.composition_first X X X 0 0 0 (val r) (val s) rfl).symm
      dsimp only
      rw [val₁ r, val₁ s, integer_composition T (TorsionCategory p P π M), smul_dgComp T,
        dgComp_smul T, dgId_dgComp, smul_smul, map_mul]
    · refine (val₂ (r * s)).trans <| Eq.trans ?_
        (E.composition_second X X X 0 0 0 (val r) (val s) rfl).symm
      have zeroSum {C : Type _} [DGCategory K C] {y z : C}
          (f : DGHom K 0 y y) (g : DGHom K 0 z z) {a b : DGHom K (-1) y z}
          (ha : a = 0) (hb : b = 0) :
          0 = dgComp K a g (add_zero (-1)) + (0 : ℤ).negOnePow • dgComp K f b (zero_add (-1)) := by
        rw [ha, hb, zero_dgComp, dgComp_zero, smul_zero, add_zero]
      let firstVal (a : R) := (fst 0).hom (((eqToHom e).f 0) (val a))
      let φ := phiFunctor p P π h M F
      exact zeroSum (C := Underlying p P π M) (y := φ.obj X.module) (z := X.module)
        (φ.dgMap (X := X.module) (Y := X.module) 0 (firstVal r)) (firstVal s) (val₂ r) (val₂ s)
  have srcMul (r s : R) : dgComp (C := SourceCoefficient p P) (X := PUnit.unit) (Y := PUnit.unit)
      (Z := PUnit.unit) (p := 0) (q := 0) K (scalarEnd R r) (scalarEnd R s) rfl =
      scalarEnd R (r * s) :=
    (integer_composition R (discreteCoefficientCategory R) (X := PUnit.unit) (Y := PUnit.unit)
      (Z := PUnit.unit) (p := 0) (q := 0) _ _ rfl).trans (scalarMul r s).symm
  have srcId : dgId (C := SourceCoefficient p P) K PUnit.unit = scalarEnd R 1 :=
    (integer_identity R (discreteCoefficientCategory R) PUnit.unit).trans scalarOne.symm
  have unit : val 1 = dgId K X := by
    refine extHom ((val₁ 1).trans ?_) ((val₂ 1).trans (E.identity_second X).symm)
    rw [map_one, one_smul]
    exact (integer_identity T (TorsionCategory p P π M) X.module).symm.trans
      (E.identity_first X).symm
  refine ⟨EnrichedFunctor.ofDGMap (fun _ : SourceCoefficient p P ↦ X)
    (fun {_ _} n ↦ (u.f n).hom) ?_ ?_ ?_, fun _ ↦ rfl, ?_, ?_⟩
  · intro _ _ n a
    exact congrArg (fun g ↦ g.hom a) (u.comm n (n + 1)).symm
  · intro x
    cases x
    exact (congrArg (u.f 0).hom srcId).trans unit
  · intro x y z i j n a b hij
    cases x
    cases y
    cases z
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        obtain rfl : n = 0 := hij.symm
        obtain ⟨r, rfl⟩ := degreeZero a
        obtain ⟨s, rfl⟩ := degreeZero b
        exact (congrArg (u.f 0).hom (srcMul r s)).trans (mult r s)
      · obtain rfl := offZero hj b
        simp only [dgComp_zero, map_zero]
    · obtain rfl := offZero hi a
      simp only [zero_dgComp, map_zero]
  · intro a
    simp only [EnrichedFunctor.dgMap_apply]
    exact val₁ a
  · intro a
    simp only [EnrichedFunctor.dgMap_apply]
    exact val₂ a

end WantedExt.AlgebraicGeometry.SolidFrobeniusComparison
