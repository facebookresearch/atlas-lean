/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Condensed.FrobeniusModuleHomModels

/-!
# The DG enhancement of linearized Frobenius modules

`phiEnhancement` makes the linearized Frobenius modules `PhiObject` of a scalar-Frobenius model
into a DG category whose Hom complexes are the native fibres `mappingComplex`. In the components
`first` and `second` of these fibres, the identity is `(id, 0)`, and the composite of `(f, s)`, of
degree `i`, with `(g, t)` is `(f ≫ g, s ≫ g + (-1) ^ i • (φ f ≫ t))`, where `φ` is the DG functor
`phiFunctor`.
-/

namespace WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

open CategoryTheory CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.IntegerDGRestriction
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.Condensed
open LocalSolidCoefficientModels SolidTorsionFrobeniusModels FrobeniusModuleHomModels

universe v u w

noncomputable section

section Cocone

variable {R : Type v} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L)

/-- An element of a mapping cocone is the pair of its two components. -/
private def coconeEquiv (n : ℤ) : (mappingCocone φ).X n ≃ₗ[R] K.X n × L.X (n - 1) where
  toFun z := (((mappingCocone.fst φ).f n).hom z,
    ((mappingCocone.snd φ).v n (n - 1) (by omega)).hom z)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun x := ((mappingCocone.inl φ).v n n (add_zero n)).hom x.1 +
    ((mappingCocone.inr φ).1.v (n - 1) n (by omega)).hom x.2
  left_inv z := by
    simpa using LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (mappingCocone.id_X φ n (n - 1) (by omega))) z
  right_inv x := by
    ext <;> simp [← LinearMap.comp_apply, ← ModuleCat.hom_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The second component of the differential of a mapping cocone. -/
private theorem d_snd {n m : ℤ} (h : n + -1 = m) :
    (mappingCocone φ).d n (n + 1) ≫ (mappingCocone.snd φ).v (n + 1) n (by omega) =
      -(mappingCocone.snd φ).v n m h ≫ L.d m n - (mappingCocone.fst φ).f n ≫ φ.f n := by
  subst h
  simp [mappingCocone.snd, mappingCocone.fst, mappingCocone, Int.negOnePow_even 2 ⟨1, rfl⟩,
    Cochain.leftShift_v _ (-1) (-1) (zero_add _) (n + 1) n (by omega) n (by omega),
    Cochain.leftShift_v _ (-1) (-1) (zero_add _) n (n + -1) rfl (n + -1) (by omega),
    Cochain.leftShift_v (n := 1) _ (-1) 0 (by omega) n n (by omega) (n + -1) (by omega),
    mappingCone.d_snd_v φ (n + -1) n (by omega)]
  abel

end Cocone

section Pairs

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
  {Φ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C C} {ι : Type w} {U : ι → C}
  {a : ∀ X, DGHom R 0 (Φ.obj (U X)) (U X)} {K : ι → ι → CochainComplex (ModuleCat.{v} R) ℤ}
  {e : ∀ X Y n, (K X Y).X n ≃ₗ[R] DGHom R n (U X) (U Y) × DGHom R (n - 1) (Φ.obj (U X)) (U Y)}

variable (Φ a e) in
/-- The equivalences `e` turn the differential of the complexes `K X Y` into the differential
`(f, s) ↦ (d f, a ≫ f - Φ f ≫ a - d s)` of pairs. -/
private def IsPairDifferential : Prop :=
  ∀ X Y n z, e X Y (n + 1) (((K X Y).d n (n + 1)).hom z) =
    (dgDifferential R n (e X Y n z).1, dgComp R (a X) (e X Y n z).1 (by omega) -
      dgComp R (Φ.dgMap n (e X Y n z).1) (a Y) (by omega) -
        ((dgHomComplex R (Φ.obj (U X)) (U Y)).d (n - 1) (n + 1 - 1)).hom (e X Y n z).2)

/-- The components of the mapping cocones of the chain maps `f ↦ Φ f ≫ a - a ≫ f` are pairs with
this differential. -/
private theorem isPairDifferential_coconeEquiv
    {c : ∀ X Y, dgHomComplex R (U X) (U Y) ⟶ dgHomComplex R (Φ.obj (U X)) (U Y)}
    (hc : ∀ X Y n (f : DGHom R n (U X) (U Y)), ((c X Y).f n).hom f =
      dgComp R (Φ.dgMap n f) (a Y) (add_zero n) - dgComp R (a X) f (zero_add n)) :
    IsPairDifferential Φ a fun X Y ↦ coconeEquiv (c X Y) := by
  intro X Y n z
  -- The second component lives in degree `n + 1 - 1`, which is `n` only propositionally.
  have key (m : ℤ) (hm : n + 1 + -1 = m) :
      ((mappingCocone.snd (c X Y)).v (n + 1) m hm).hom
          (((mappingCocone (c X Y)).d n (n + 1)).hom z) =
        dgComp R (a X) (coconeEquiv (c X Y) n z).1 (by omega) -
          dgComp R (Φ.dgMap n (coconeEquiv (c X Y) n z).1) (a Y) (by omega) -
            ((dgHomComplex R (Φ.obj (U X)) (U Y)).d (n - 1) m).hom
              (coconeEquiv (c X Y) n z).2 := by
    obtain rfl : m = n := by omega
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (d_snd (c X Y) rfl)) z).trans ?_
    change -((dgHomComplex R (Φ.obj (U X)) (U Y)).d (m - 1) m).hom (coconeEquiv (c X Y) m z).2 -
      ((c X Y).f m).hom (coconeEquiv (c X Y) m z).1 = _
    rw [hc]
    abel
  exact Prod.ext (LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom ((mappingCocone.fst (c X Y)).comm n (n + 1)).symm) z) (key _ _)

/-- The Leibniz rule for the second component of a composite of pairs. -/
private theorem leibniz_snd {X Y Z X' Y' Z' : C} {p q n : ℤ} (h : p + q = n)
    (a : DGHom R 0 X' X) (b : DGHom R 0 Y' Y) (c : DGHom R 0 Z' Z)
    (f : DGHom R p X Y) (f' : DGHom R p X' Y') (s : DGHom R (p - 1) X' Y)
    (g : DGHom R q Y Z) (g' : DGHom R q Y' Z') (t : DGHom R (q - 1) Y' Z) :
    dgComp R a (dgComp R f g h) (by omega) - dgComp R (dgComp R f' g' h) c (by omega) -
        (((dgHomComplex R X' Z).d (n - 1) (n + 1 - 1)).hom (dgComp R s g (by omega)) +
          p.negOnePow • ((dgHomComplex R X' Z).d (n - 1) (n + 1 - 1)).hom
            (dgComp R f' t (by omega))) =
      dgComp R (dgComp R a f (by omega) - dgComp R f' b (by omega) -
          ((dgHomComplex R X' Y).d (p - 1) (p + 1 - 1)).hom s) g (by omega) +
        (p + 1).negOnePow • dgComp R (dgDifferential R p f') t (by omega) +
      p.negOnePow • (dgComp R s (dgDifferential R q g) (by omega) +
        p.negOnePow • dgComp R f' (dgComp R b g (by omega) - dgComp R g' c (by omega) -
          ((dgHomComplex R Y' Z).d (q - 1) (q + 1 - 1)).hom t) (by omega)) := by
  have hs : (p - 1).negOnePow = -p.negOnePow := by
    rw [← neg_neg (p - 1).negOnePow, ← Int.negOnePow_succ, sub_add_cancel]
  rw [dgHomComplex_d_dgComp R (p' := p + 1 - 1) (by omega) rfl (by omega) s g,
    dgHomComplex_d_dgComp R (q' := q + 1 - 1) rfl (by omega) (by omega) f' t,
    dgComp_assoc R f' g' c h (show q + 0 = q + 1 - 1 by omega) (by omega)]
  simp only [sub_eq_add_neg, add_dgComp, dgComp_add, neg_dgComp, dgComp_neg]
  rw [dgComp_assoc R a f g _ h (by omega),
    dgComp_assoc R f' b g _ (show 0 + q = q + 1 + -1 by omega) (by omega)]
  simp only [← sub_eq_add_neg, hs, Int.negOnePow_succ, Units.neg_smul, smul_add, smul_sub,
    smul_smul, Int.units_mul_self, one_smul]
  abel

variable (Φ e) in
/-- Composition of pairs, with the Koszul sign of the first factor. -/
private def pairComp {X Y Z : ι} {p q n : ℤ} (h : p + q = n) (f : (K X Y).X p)
    (g : (K Y Z).X q) : (K X Z).X n :=
  (e X Z n).symm (dgComp R (e X Y p f).1 (e Y Z q g).1 h,
    dgComp R (e X Y p f).2 (e Y Z q g).1 (by omega) +
      p.negOnePow • dgComp R (Φ.dgMap p (e X Y p f).1) (e Y Z q g).2 (by omega))

/-- The DG category whose Hom complexes are the complexes `K X Y` of pairs. -/
private def pairData (he : IsPairDifferential Φ a e) : DGCategoryData R ι where
  hom := K
  comp {X Y Z} p q n h := LinearMap.mk₂ R (pairComp Φ e h)
    (fun f f' g ↦ (e X Z n).injective <| Prod.ext (by simp [pairComp]) (by
      simp only [pairComp, map_add, LinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add,
        add_dgComp, smul_add]
      abel))
    (fun r f g ↦ (e X Z n).injective <| Prod.ext (by simp [pairComp])
      (by simp [pairComp, smul_comm r]))
    (fun f g g' ↦ (e X Z n).injective <| Prod.ext (by simp [pairComp]) (by
      simp only [pairComp, map_add, LinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add,
        dgComp_add, smul_add]
      abel))
    (fun r f g ↦ (e X Z n).injective <| Prod.ext (by simp [pairComp])
      (by simp [pairComp, smul_comm r]))
  id X := (e X X 0).symm (dgId R (U X), 0)
  d_comp {X Y Z p q n} h f g := by
    refine (e X Z (n + 1)).injective (Prod.ext ?_ ?_)
    · simp only [LinearMap.mk₂_apply, map_add, map_zsmul_unit, Prod.fst_add, Prod.smul_fst,
        he _ _ _ _, pairComp, LinearEquiv.apply_symm_apply]
      exact dgDifferential_dgComp R _ _ h
    · simp only [LinearMap.mk₂_apply, map_add, map_zsmul_unit, Prod.snd_add, Prod.smul_snd,
        he _ _ _ _, pairComp, LinearEquiv.apply_symm_apply, Φ.dgMap_dgComp,
        Φ.dgMap_dgDifferential]
      exact leibniz_snd h (a X) (a Y) (a Z) _ _ _ _ _ _
  comp_assoc {W X Y Z p q r pq qr n} hpq hqr h f g k := by
    subst hpq
    refine (e W Z n).injective (Prod.ext ?_ ?_)
    · simp only [LinearMap.mk₂_apply, pairComp, LinearEquiv.apply_symm_apply]
      exact dgComp_assoc R _ _ _ rfl hqr h
    · simp only [LinearMap.mk₂_apply, pairComp, LinearEquiv.apply_symm_apply, Φ.dgMap_dgComp,
        add_dgComp, dgComp_add, units_smul_dgComp, dgComp_units_smul, smul_add, smul_smul]
      rw [dgComp_assoc R _ _ _ _ hqr (by omega),
        dgComp_assoc R _ _ _ _ (show q - 1 + r = qr - 1 by omega) (by omega),
        dgComp_assoc R _ _ _ rfl (show q + (r - 1) = qr - 1 by omega) (by omega),
        Int.negOnePow_add, add_assoc]
  id_comp {X Y q} g := (e X Y q).injective <| Prod.ext (by simp [pairComp]) (by simp [pairComp])
  comp_id {X Y p} f := (e X Y p).injective <| Prod.ext (by simp [pairComp]) (by simp [pairComp])

private theorem pairData_dgId (he : IsPairDifferential Φ a e) (X : ι) :
    letI := (pairData he).toDGCategory
    e X X 0 (dgId R X) = (dgId R (U X), 0) :=
  (congrArg _ ((pairData he).dgId_toDGCategory X)).trans ((e X X 0).apply_symm_apply _)

private theorem pairData_dgComp (he : IsPairDifferential Φ a e) {X Y Z : ι} {p q n : ℤ}
    (f : (K X Y).X p) (g : (K Y Z).X q) (h : p + q = n) :
    letI := (pairData he).toDGCategory
    e X Z n (dgComp R (X := X) (Y := Y) (Z := Z) f g h) =
      (dgComp R (e X Y p f).1 (e Y Z q g).1 h, dgComp R (e X Y p f).2 (e Y Z q g).1 (by omega) +
        p.negOnePow • dgComp R (Φ.dgMap p (e X Y p f).1) (e Y Z q g).2 (by omega)) :=
  (congrArg _ ((pairData he).dgComp_toDGCategory f g h)).trans ((e X Z n).apply_symm_apply _)

end Pairs

variable (p : ℕ) [Fact p.Prime] (P : AffineUntilting p)
  (π : Pseudouniformizer p P) (h : π.element ∣ (p : P.pair.plus))

section Fibres

variable (M : TorsionModel p P π) (F : FrobeniusModel p P π h M)

/-- The linearization of a Frobenius module, as an element of the integer Hom complex. -/
private def linearization (X : PhiObject p P π h M F) :
    DGHom (C := Underlying p P π M) Integers.{1} 0
      ((phiFunctor p P π h M F).obj X.module) X.module :=
  dgClosedHom Integers.{1} (X.structureHom p P π h M F)

/-- The difference of the two compatibility maps, on homogeneous elements. -/
private theorem compatibility_apply (X Y : PhiObject p P π h M F) (n : ℤ)
    (f : DGHom (C := Underlying p P π M) Integers.{1} n X.module Y.module) :
    ((compatibilityRight p P π h M F X Y - compatibilityLeft p P π h M F X Y).f n).hom f =
      dgComp (C := Underlying p P π M) Integers.{1} ((phiFunctor p P π h M F).dgMap n f)
        (linearization p P π h M F Y) (add_zero n) -
      dgComp (C := Underlying p P π M) Integers.{1} (linearization p P π h M F X) f (zero_add n) :=
  congrArg₂ (· - ·)
    ((eHomWhiskerLeft_f_apply (C := Underlying p P π M) Integers.{1}
      (.of _ ((phiFunctor p P π h M F).obj X.module)) (Y.structureHom p P π h M F) n _).trans
      (congrArg (fun g ↦ dgComp (C := Underlying p P π M) Integers.{1} g
        (linearization p P π h M F Y) (add_zero n)) ((phiFunctor p P π h M F).dgMap_apply f).symm))
    (eHomWhiskerRight_f_apply (C := Underlying p P π M) Integers.{1} (X.structureHom p P π h M F)
      (.of _ (show Underlying p P π M from Y.module)) n f)

/-- An element of a native fibre is the pair of its components `first` and `second`. -/
private def mappingEquiv (X Y : PhiObject p P π h M F) (n : ℤ) :
    (mappingComplex p P π h M F X Y).X n ≃ₗ[Integers.{1}]
      DGHom (C := Underlying p P π M) Integers.{1} n X.module Y.module ×
        DGHom (C := Underlying p P π M) Integers.{1} (n - 1)
          ((phiFunctor p P π h M F).obj X.module) Y.module :=
  coconeEquiv (compatibilityRight p P π h M F X Y - compatibilityLeft p P π h M F X Y) n

private theorem isPairDifferential_mappingEquiv :
    IsPairDifferential (phiFunctor p P π h M F) (linearization p P π h M F)
      (mappingEquiv p P π h M F) :=
  isPairDifferential_coconeEquiv (compatibility_apply p P π h M F)

end Fibres

/-- The enhancement fixes complete native fibre Homs and every signed composition component. -/
public def phiEnhancement (M : TorsionModel p P π)
    (F : FrobeniusModel p P π h M) : Enhancement p P π h M F :=
  have he := isPairDifferential_mappingEquiv p P π h M F
  { category := (pairData he).toDGCategory
    hom_fixed := fun _ _ ↦ rfl
    identity_first := fun X ↦ congrArg Prod.fst (pairData_dgId he X)
    identity_second := fun X ↦ congrArg Prod.snd (pairData_dgId he X)
    composition_first := fun _ _ _ _ _ _ a b e ↦ congrArg Prod.fst (pairData_dgComp he a b e)
    composition_second := fun _ _ _ _ _ _ a b e ↦ congrArg Prod.snd (pairData_dgComp he a b e) }

end

end WantedExt.AlgebraicGeometry.SolidFrobeniusComparison
