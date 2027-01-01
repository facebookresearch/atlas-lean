/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGConeAnnihilation
public import MathlibExt.CategoryTheory.DGHomotopyCorepresentability
public import MathlibExt.CategoryTheory.DGPerfectExtension.LocalizedRetracts
public import MathlibExt.CategoryTheory.DGSplitCell
public import MathlibExt.Condensed.SolidOverconvergentRHModels

/-!
# The local Riemann--Hilbert functor on perfect modules

`localRHPerfect` shows that the functor of any `SolidOverconvergentRHModels.RHPModel` sends perfect
derived modules over the ring of locally constant `Fp`-valued functions to objects of the DG
enhancement of phi-modules whose underlying modules are weakly almost perfect in the sense of
`SolidWeakPerfectModels`. The hypothesis that the chart is strictly totally disconnected is part of
the statement, but the conclusion holds without it.

Scope. Let `p` be prime and let the pseudouniformizer `π` divide `p`. The result is formalized
here from the DG models and the Hom adjunction that `RHPModel` specifies. It does not construct such
a functor, nor identify it with the geometric Riemann--Hilbert functor.
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.Condensed.LocalSolidCoefficientModels
open MathlibExt.Condensed.SolidTorsionFrobeniusModels
open MathlibExt.Condensed.SolidWeakPerfectModels
open MathlibExt.Condensed.FrobeniusModuleHomModels
open MathlibExt.Condensed.FrobeniusCoefficientUnit
open MathlibExt.Condensed.SolidFpScalarModels
open MathlibExt.Condensed.SolidOverconvergentRHModels
open MathlibExt.DGSource MathlibExt.DGPerfectExtension
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.IntegerDGRestriction
open MathlibExt.CategoryTheory.DGShiftedSum MathlibExt.CategoryTheory.DGSplitCell
open MathlibExt.CategoryTheory.DGConeAnnihilation
open MathlibExt.CategoryTheory.DGHomotopyCorepresentability
open DGHomotopyCategory MonoidalCategory HomologicalComplex

set_option backward.isDefEq.respectTransparency false

section HomotopyCategories

private lemma nonempty_retract_of_obj {k : Type 1} [CommRing k] {D : Type*} [DGCategory k D]
    {Q : D → Prop} {X Y : DGFullSubcategory Q} (r : Retract (of k X.obj) (of k Y.obj)) :
    Nonempty (Retract (of k X) (of k Y)) := by
  obtain ⟨a, ha, ha'⟩ := exists_homOf_eq k r.i
  obtain ⟨b, hb, hb'⟩ := exists_homOf_eq k r.r
  have he := r.retract
  rw [← ha', ← hb', homOf_comp, ← homOf_dgId, homOf_eq_iff, dgCompZero_def] at he
  rw [mem_dgCycles] at ha hb
  refine ⟨⟨homOf k a (X := X) (Y := Y) ((mem_dgCycles k).mpr ha),
    homOf k b (X := Y) (Y := X) ((mem_dgCycles k).mpr hb), ?_⟩⟩
  rw [homOf_comp, ← homOf_dgId, homOf_eq_iff, dgCompZero_def, DGFullSubcategory.dgComp_eq,
    DGFullSubcategory.dgId_eq]
  rw [mem_dgBoundaries] at he ⊢
  exact he

private lemma nonempty_iso_of_integers {k : Type 1} [CommRing k] {C : Type*} [DGCategory k C]
    (X Y : C)
    (r : of (C := IntegerDG k C) Integers.{1} X ≅ of (C := IntegerDG k C) Integers.{1} Y) :
    Nonempty (of k X ≅ of k Y) := by
  obtain ⟨a, ha, ha'⟩ := exists_homOf_eq _ r.hom
  obtain ⟨b, hb, hb'⟩ := exists_homOf_eq _ r.inv
  have eq₁ := r.hom_inv_id
  have eq₂ := r.inv_hom_id
  rw [← ha', ← hb', homOf_comp, ← homOf_dgId, homOf_eq_iff, dgCompZero_def,
    integer_composition, integer_identity, mem_dgBoundaries] at eq₁ eq₂
  rw [mem_dgCycles, integer_differential] at ha hb
  refine ⟨⟨homOf k (X := X) (Y := Y) a ((mem_dgCycles k).mpr ha),
    homOf k (X := Y) (Y := X) b ((mem_dgCycles k).mpr hb), ?_, ?_⟩⟩ <;>
    rw [homOf_comp, ← homOf_dgId, homOf_eq_iff, dgCompZero_def, mem_dgBoundaries]
  · exact eq₁
  · exact eq₂

private lemma exists_closed_maps_of_integers {k : Type 1} [CommRing k] {C : Type*} [DGCategory k C]
    (X Y : C)
    (r : Retract (of (C := IntegerDG k C) Integers.{1} X)
      (of (C := IntegerDG k C) Integers.{1} Y)) (a : k) :
    ∃ (i : DGHom k 0 X Y) (j : DGHom k 0 Y X), dgDifferential k 0 i = 0 ∧
      dgDifferential k 0 j = 0 ∧ dgComp k i j (add_zero 0) - a • dgId k X ∈ dgBoundaries k X X := by
  obtain ⟨i, hi, hi'⟩ := exists_homOf_eq _ r.i
  obtain ⟨j, hj, hj'⟩ := exists_homOf_eq _ r.r
  have eq := r.retract
  rw [← hi', ← hj', homOf_comp, ← homOf_dgId, homOf_eq_iff, dgCompZero_def,
    integer_composition, integer_identity, mem_dgBoundaries] at eq
  rw [mem_dgCycles, integer_differential] at hi hj
  let u : DGHom k 0 X Y := i
  refine ⟨a • u, j, ?_, hj, ?_⟩
  · rw [map_smul, show dgDifferential k 0 u = 0 from hi, smul_zero]
  · rw [smul_dgComp, ← smul_sub]
    exact Submodule.smul_mem _ _ ((mem_dgBoundaries k).mpr eq)

private lemma nonempty_iso_obj {k : Type 1} [CommRing k] {C : Type*} [DGCategory k C]
    {Q : C → Prop} {X Y : DGFullSubcategory Q} (r : of k X ≅ of k Y) :
    Nonempty (of k X.obj ≅ of k Y.obj) := by
  have h := (DGFullSubcategory.inclusion k (P := Q)).mapDGHomotopyCategory.mapIso r
  rw [EnrichedFunctor.mapDGHomotopyCategory_obj_of, EnrichedFunctor.mapDGHomotopyCategory_obj_of,
    DGFullSubcategory.inclusion_obj, DGFullSubcategory.inclusion_obj] at h
  exact ⟨h⟩

end HomotopyCategories

section Source

private lemma isDiscreteRegular_coefficients (R : Type 1) [CommRing R]
    (reg : ∀ a : R, ∃ b, a * b * a = a) :
    IsDiscreteRegular Integers.{1} (IntegerDG R (discreteCoefficientCategory R)) where
  eq_zero X Y i hi a := by
    have h := isZero_single_obj_X (.up ℤ) 0 (𝟙_ (ModuleCat.{1} R)) i hi
    exact (ModuleCat.isZero_iff_subsingleton.mp h).elim a 0
  inner X Y a := by
    have e : Y = X := Subsingleton.elim (α := PUnit.{2}) Y X
    subst Y
    let u := singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{1} R))
    let c : R := u.hom a
    have ac : (show DGHom (C := discreteCoefficientCategory R) R 0 X X from a) =
        c • dgId (C := discreteCoefficientCategory R) R X := by
      let gen : DGHom (C := discreteCoefficientCategory R) R 0 X X := u.inv (1 : R)
      have hg (v : DGHom (C := discreteCoefficientCategory R) R 0 X X) :
          v = (show R from u.hom v) • gen := by
        change v = (show R from u.hom v) • u.inv.hom (1 : R)
        rw [← map_smul, smul_eq_mul, mul_one]
        change v = u.inv (u.hom v)
        rw [← ConcreteCategory.comp_apply, u.hom_inv_id, ConcreteCategory.id_apply]
      have hid : dgId (C := discreteCoefficientCategory R) R X = gen := by
        rw [dgId_def]
        change (𝟙 _ : (𝟙_ (Cochains R)) ⟶ _).f 0 _ = _
        rfl
      rw [hid]
      exact hg a
    obtain ⟨b, hb⟩ := reg c
    refine ⟨b • dgId (C := discreteCoefficientCategory R) R X, ?_⟩
    rw [integer_composition, integer_composition]
    change dgComp R (dgComp R (C := discreteCoefficientCategory R) (X := X) (Y := X) (Z := X)
      a (b • dgId R _) (zero_add 0)) a (zero_add 0) = a
    rw [ac, smul_dgComp, dgComp_smul, dgId_dgComp, smul_dgComp, smul_dgComp, dgId_dgComp,
      smul_smul, smul_smul, mul_right_comm, hb]

private lemma isDiscreteRegular_source (p : ℕ) [Fact p.Prime] (P : AffineUntilting p) :
    IsDiscreteRegular Integers.{1} (SourceCoefficient p P) := by
  apply isDiscreteRegular_coefficients (FpFunctions p P)
  intro a
  refine ⟨a ^ (p - 2), ?_⟩
  rw [mul_comm a, ← pow_succ, ← pow_succ, show p - 2 + 1 + 1 = p by
    have := (Fact.out : p.Prime).two_le; omega]
  apply ULift.ext
  let : TopologicalSpace (ZMod p) := ⊥
  apply ContinuousMap.ext
  intro x
  exact ZMod.pow_card (a.down x)

end Source

variable (p : ℕ) [Fact p.Prime] (P : AffineUntilting p)
  (π : Pseudouniformizer p P) (h : π.element ∣ (p : P.pair.plus))

-- The module represented by the unique object of the source coefficient category.
private abbrev sourceUnit : Source p P := generator (C := SourceCoefficient p P) PUnit.unit

private abbrev torsionUnit : DGDerivedModules (TorsionRing p P π)
    (discreteCoefficientCategory (TorsionRing p P π)) :=
  generator (C := discreteCoefficientCategory (TorsionRing p P π)) PUnit.unit

private lemma exists_retract_sum (X : Source p P)
    (hx : IsPerfectModule (SourceCoefficient p P) X.obj) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → ℤ) (W : Source p P),
      Nonempty (ShiftedSum Integers.{1} s (sourceUnit p P) W) ∧
      Nonempty (Retract (of Integers.{1} X) (of Integers.{1} W)) := by
  obtain ⟨T, i, r, hir⟩ := hx
  let K := Integers.{1}
  let D := SourceCoefficient p P
  have : Subsingleton D := inferInstanceAs (Subsingleton PUnit)
  let s := fun j => (T.obj.obj.X j).shift
  let T₀ : FiniteCellDG D :=
    ⟨DGTwistedObject.ofObj K T.obj.obj, DGTwistedObject.isOneSided_ofObj _⟩
  let W : Source p P := ⟨cellModule T₀, cell_cofibrant T₀⟩
  obtain ⟨t⟩ := nonempty_shiftedSum_cellModule D PUnit.unit s
  rw [shiftedCopies_shift] at t
  refine ⟨_, _, s, W, ⟨ShiftedSum.full t⟩, ?_⟩
  obtain ⟨a, b, m, hm⟩ := homotopyRetract_of_localized X ⟨cellModule T, cell_cofibrant T⟩ i r hir
  let r₁ : Retract (of K X.obj) (of K (cellModule T)) :=
    ⟨(toH0 D).map a, (toH0 D).map b, by
      rw [← Functor.map_comp]
      refine ((homOf_eq_iff K _ ((mem_dgCycles K).mpr (dgDifferential_dgId K X.obj))).mpr
        ((mem_dgBoundaries K).mpr ⟨m, ?_⟩)).trans (homOf_dgId K X.obj)
      simpa only [DGFullSubcategory.dgDifferential_eq, DGFullSubcategory.dgId_eq] using hm⟩
  obtain ⟨r₂⟩ := nonempty_retract_ofObj (isDiscreteRegular_source p P) T.obj
  have r₃ : Retract (of K (cellModule T)) (of K (cellModule T₀)) := by
    rw [cellModule_realization, cellModule_realization]
    exact r₂.map (rawCell D).mapDGHomotopyCategory
  exact nonempty_retract_of_obj (r₁.trans r₃)

variable (M : TorsionModel p P π) (F : FrobeniusModel p P π h M)
  (E : Enhancement p P π h M F) (U : UnitInductionModel p P π M)
  (A : CompactUnit p P π h M F U) (V : AlmostUnit p P π h M F U A)
  (S : FpScalarModel p P π)
  (B : UnitFunctor p P π h M F E U A V S) (R : UnitHomFunctor p P π h M F B)
  (L : RHPModel p P π h M F B R)

private def forgetPhi : letI := E.category
    EnrichedFunctor (Cochains Integers.{1}) (PhiObject p P π h M F) (Underlying p P π M) := by
  let := E.category
  let m (X Y : PhiObject p P π h M F) := eqToHom (E.hom_fixed X Y) ≫
    CochainComplex.mappingCocone.fst
      (compatibilityRight p P π h M F X Y - compatibilityLeft p P π h M F X Y)
  refine EnrichedFunctor.ofDGMap (R := Integers.{1})
    (fun X => (show Underlying p P π M from X.module))
    (fun {X Y} n => ((m X Y).f n).hom) ?_ ?_ ?_
  · intro X Y n a
    exact (ConcreteCategory.congr_hom ((m X Y).comm n (n + 1)) a).symm
  · exact E.identity_first
  · intro X Y Z i j n a b e
    exact E.composition_first X Y Z i j n a b e

private def underlyingRH : EnrichedFunctor (Cochains Integers.{1}) (Source p P)
    (Underlying p P π M) :=
  letI := E.category
  L.functor.comp _ (forgetPhi p P π h M F E)

private lemma underlyingRH_obj (X : Source p P) : letI := E.category
    (underlyingRH p P π h M F E U A V S B R L).obj X = (L.functor.obj X).module := by
  rfl

private lemma nonempty_iso_unit : letI := E.category
    Nonempty (of Integers.{1} V.object ≅ of Integers.{1} (L.functor.obj (sourceUnit p P))) := by
  let := E.category
  let x : SourceCoefficient p P := PUnit.unit
  rw [← B.object_eq x]
  exact nonempty_iso_of_quasiIso R.functor x (fun Y => by rw [R.object_eq]; rfl)
    (fun Y W b => R.components Y W 0 b (Opposite.op x)) (L.homMap (sourceUnit p P))
    (L.quasiIso (sourceUnit p P))
    (fun Y W a b => L.target_naturality (sourceUnit p P) Y W 0 0 0 a b (zero_add 0))

private lemma nonempty_iso_induce_unit :
    Nonempty ((U.induce p P π M (torsionUnit p P π)).obj ≅ unitRepresentable p P π M U) := by
  have e := extensionRepresentable U.val.extension PUnit.unit
  rw [U.val.object_eq] at e
  exact ⟨e⟩

private lemma isAlmostEquivalence_iff {X Y : RightModule (TorsionRing p P π) M.compact.objects}
    (f : X ⟶ Y) : IsAlmostEquivalence p P π M f ↔
      ∀ x, ∀ a ∈ torsionAlmostIdeal p P π M.almost, KillsCone (moduleComponent f x) a :=
  ⟨fun hf x a ha => (killsCone_iff _ a).mpr fun n => hf x n a ha,
    fun hf x n a ha => (killsCone_iff _ a).mp (hf x a ha) n⟩

private lemma exists_almostEquivalence_unit : letI := E.category
    ∃ e : (U.induce p P π M (torsionUnit p P π)).obj ⟶
        (L.functor.obj (sourceUnit p P)).module.obj, IsAlmostEquivalence p P π M e := by
  let := E.category
  obtain ⟨r₁⟩ := nonempty_iso_induce_unit p P π M U
  obtain ⟨r₂⟩ := nonempty_iso_unit p P π h M F E U A V S B R L
  obtain ⟨r₃⟩ := nonempty_iso_of_integers (k := TorsionRing p P π) V.object.module
    (L.functor.obj (sourceUnit p P)).module
    ((forgetPhi p P π h M F E).mapDGHomotopyCategory.mapIso r₂)
  obtain ⟨r₄⟩ := nonempty_iso_obj r₃
  obtain ⟨b, hb⟩ := exists_map_killsCone_one
    (D := DGCat.of (TorsionRing p P π) M.compact.objects) r₄
  refine ⟨r₁.hom ≫ V.localization ≫ b, (isAlmostEquivalence_iff p P π M _).mpr fun x c hc => ?_⟩
  rw [moduleComponent_comp, moduleComponent_comp]
  simpa only [one_mul, mul_one] using (killsCone_one_of_iso
    (D := DGCat.of (TorsionRing p P π) M.compact.objects) r₁ x).comp
    (((isAlmostEquivalence_iff p P π M _).mp V.almost_equivalence x c hc).comp (hb x))

private lemma exists_almostEquivalence_sum {ι : Type} [Fintype ι] {s : ι → ℤ} (W : Source p P)
    (w : ShiftedSum Integers.{1} s (sourceUnit p P) W)
    (T : DGDerivedModules (TorsionRing p P π) (discreteCoefficientCategory (TorsionRing p P π)))
    (t : ShiftedSum (TorsionRing p P π) s (torsionUnit p P π) T) :
    letI := E.category
    ∃ e : (U.induce p P π M T).obj ⟶ (L.functor.obj W).module.obj,
      IsAlmostEquivalence p P π M e := by
  let := E.category
  obtain ⟨e, he⟩ := exists_almostEquivalence_unit p P π h M F E U A V S B R L
  have t' : ShiftedSum (TorsionRing p P π) s (U.induce p P π M (torsionUnit p P π))
      (U.induce p P π M T) := t.map U.val.extension.functor
  have w' := w.map (underlyingRH p P π h M F E U A V S B R L)
  rw [underlyingRH_obj, underlyingRH_obj] at w'
  have w'' : ShiftedSum (TorsionRing p P π) s (L.functor.obj (sourceUnit p P)).module
      (L.functor.obj W).module := ShiftedSum.ofIntegers w'
  obtain ⟨b, hb⟩ := exists_map_killsCone
    (D := DGCat.of (TorsionRing p P π) M.compact.objects) t'.ofFull w''.ofFull e
  exact ⟨b, (isAlmostEquivalence_iff p P π M b).mpr fun x c hc =>
    hb x c ((isAlmostEquivalence_iff p P π M e).mp he x c hc)⟩

private lemma exists_perfect_almostEquivalence {ι : Type} [Fintype ι] {s : ι → ℤ} (W : Source p P)
    (w : ShiftedSum Integers.{1} s (sourceUnit p P) W) :
    letI := E.category
    ∃ N : DGDerivedModules (TorsionRing p P π) (discreteCoefficientCategory (TorsionRing p P π)),
      IsPerfectModule (discreteCoefficientCategory (TorsionRing p P π)) N.obj ∧
      ∃ e : (U.induce p P π M N).obj ⟶ (L.functor.obj W).module.obj,
        IsAlmostEquivalence p P π M e := by
  let D := discreteCoefficientCategory (TorsionRing p P π)
  let T : FiniteCellDG D := ⟨DGTwistedObject.ofObj (TorsionRing p P π)
    (shiftedCopies (k := TorsionRing p P π) (B' := D) PUnit.unit s),
    DGTwistedObject.isOneSided_ofObj _⟩
  obtain ⟨t⟩ := nonempty_shiftedSum_cellModule D PUnit.unit s
  exact ⟨⟨cellModule T, cell_cofibrant T⟩, ⟨T, 𝟙 _, 𝟙 _, Category.id_comp _⟩,
    exists_almostEquivalence_sum p P π h M F E U A V S B R L W w _ (ShiftedSum.full t)⟩

private lemma exists_closed_maps_module {X W : Source p P}
    (r : Retract (of Integers.{1} X) (of Integers.{1} W)) (a : TorsionRing p P π) :
    letI := E.category
    let X' : TorsionCategory p P π M := (L.functor.obj X).module
    let W' : TorsionCategory p P π M := (L.functor.obj W).module
    ∃ (i : DGHom (TorsionRing p P π) 0 X' W') (j : DGHom (TorsionRing p P π) 0 W' X'),
      dgDifferential (TorsionRing p P π) 0 i = 0 ∧ dgDifferential (TorsionRing p P π) 0 j = 0 ∧
      dgComp (TorsionRing p P π) i j (add_zero 0) - a • dgId (TorsionRing p P π) X' ∈
        dgBoundaries (TorsionRing p P π) X' X' := by
  let := E.category
  have rr := r.map (underlyingRH p P π h M F E U A V S B R L).mapDGHomotopyCategory
  rw [EnrichedFunctor.mapDGHomotopyCategory_obj_of, EnrichedFunctor.mapDGHomotopyCategory_obj_of,
    underlyingRH_obj, underlyingRH_obj] at rr
  exact exists_closed_maps_of_integers (k := TorsionRing p P π) (C := TorsionCategory p P π M)
    (L.functor.obj X).module (L.functor.obj W).module rr a

set_option linter.unusedVariables false in
/-- Perfect discrete local Fp modules have weakly almost perfect actual underlying phi modules. -/
@[nolint unusedArguments]
theorem localRHPerfect (hP : IsStrictlyTotallyDisconnected p P) :
    PreservesPerfect p P π h M F L := by
  let := E.category
  intro X hx
  obtain ⟨ι, ft, s, W, ⟨w⟩, ⟨r⟩⟩ := exists_retract_sum p P X hx
  obtain ⟨N, hN, e, he⟩ :=
    exists_perfect_almostEquivalence p P π h M F E U A V S B R L W w
  exact fun a _ => ⟨N, hN, (L.functor.obj W).module, e, he,
    exists_closed_maps_module p P π h M F E U A V S B R L r a⟩

end WantedExt.AlgebraicGeometry.SolidFrobeniusComparison
