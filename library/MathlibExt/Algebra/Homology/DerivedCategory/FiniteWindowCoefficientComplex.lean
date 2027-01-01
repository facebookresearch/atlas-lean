/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteWindowComparisonCanonicity
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Unbounded coefficient complexes and their actual finite windows

A coefficient module M gives the native zero-differential complex with
M in every integer degree. Native homology and localization identify
each Hⁿ with M, naturally in arbitrary module maps. The finite-window
comparison then identifies the actual degree-n window cohomology with
M and retains those same maps. This construction uses no coefficient
flatness or boundedness input and no separate homology engine.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DerivedCategory.FiniteWindow.CoefficientComplex

variable {R : Type u} [Ring R]
variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]

def complex (M : ModuleCat.{v} R) : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun _ => M) (fun _ => 0) (by intro n; simp)

theorem complex_d (M : ModuleCat.{v} R) (i j : ℤ) : (complex M).d i j = 0 := by
  simp [complex, CochainComplex.of.d] <;> rfl

/-- The original coefficient map acts in every degree of the actual native complex. -/
def complexMap {M N : ModuleCat.{v} R} (f : M ⟶ N) : complex M ⟶ complex N where
  f _ := f
  comm' i j hij := by
    simp only [complex_d]
    change f ≫ (0 : N ⟶ N) = (0 : M ⟶ M) ≫ f
    simp

@[simp]
theorem complexMap_id (M : ModuleCat.{v} R) : complexMap (𝟙 M) = 𝟙 (complex M) := by ext n; rfl

theorem complexMap_comp {M N P : ModuleCat.{v} R} (f : M ⟶ N) (g : N ⟶ P) :
    complexMap (f ≫ g) = complexMap f ≫ complexMap g := by ext n; rfl

theorem complexMap_add {M N : ModuleCat.{v} R} (f g : M ⟶ N) :
    complexMap (f + g) = complexMap f + complexMap g := by ext n; rfl

def complexHomologyIso (M : ModuleCat.{v} R) (n : ℤ) : (complex M).homology n ≅ M :=
  (ShortComplex.HomologyData.ofZeros ((complex M).sc n)
    (complex_d M _ _) (complex_d M _ _)).left.homologyIso

private theorem complexHomologyIso_naturality {M N : ModuleCat.{v} R} (f : M ⟶ N) (n : ℤ) :
    HomologicalComplex.homologyMap (complexMap f) n ≫ (complexHomologyIso N n).hom =
      (complexHomologyIso M n).hom ≫ f := by
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) (.up ℤ) n).map (complexMap f)
  let γ := ShortComplex.HomologyMapData.ofZeros φ
    (complex_d M _ _) (complex_d M _ _) (complex_d N _ _) (complex_d N _ _)
  with_unfolding_all exact γ.left.homologyMap_comm

def object (M : ModuleCat.{v} R) : DerivedCategory (ModuleCat.{v} R) := Q.obj (complex M)
def objectMap {M N : ModuleCat.{v} R} (f : M ⟶ N) : object M ⟶ object N := Q.map (complexMap f)

/-- The coefficient family is packaged through the existing native derived localization. -/
def embedding : ModuleCat.{v} R ⥤ DerivedCategory (ModuleCat.{v} R) where
  obj M := object M
  map f := objectMap f
  map_id M := by
    let q : CochainComplex (ModuleCat.{v} R) ℤ ⥤ DerivedCategory (ModuleCat.{v} R) := Q
    change q.map (complexMap (𝟙 M)) = 𝟙 (q.obj (complex M))
    exact (congrArg q.map (complexMap_id M)).trans (q.map_id (complex M))
  map_comp f g := by
    let q : CochainComplex (ModuleCat.{v} R) ℤ ⥤ DerivedCategory (ModuleCat.{v} R) := Q
    change q.map (complexMap (f ≫ g)) = q.map (complexMap f) ≫ q.map (complexMap g)
    exact (congrArg q.map (complexMap_comp f g)).trans
      (q.map_comp (complexMap f) (complexMap g))

instance embedding_additive :
    (embedding : ModuleCat.{v} R ⥤ DerivedCategory (ModuleCat.{v} R)).Additive where
  map_add {_ _ f g} := by
    change Q.map (complexMap (f + g)) = Q.map (complexMap f) + Q.map (complexMap g)
    rw [complexMap_add, Functor.map_add]

/-- Every degree of the actual unbounded object
    has the original coefficient module as cohomology. -/
def cohomologyIso (M : ModuleCat.{v} R) (n : ℤ) :
    (homologyFunctor (ModuleCat.{v} R) n).obj (object M) ≅ M :=
  (homologyFunctorFactors (ModuleCat.{v} R) n).app (complex M) ≪≫ complexHomologyIso M n

@[reassoc]
theorem cohomologyIso_naturality {M N : ModuleCat.{v} R} (f : M ⟶ N) (n : ℤ) :
    (homologyFunctor (ModuleCat.{v} R) n).map (objectMap f) ≫ (cohomologyIso N n).hom =
      (cohomologyIso M n).hom ≫ f := by
  let H := homologyFunctor (ModuleCat.{v} R) n
  let e := homologyFunctorFactors (ModuleCat.{v} R) n
  let q : Q.obj (complex M) ⟶ Q.obj (complex N) := Q.map (complexMap f)
  have hQ : H.map q ≫ e.hom.app (complex N) = e.hom.app (complex M) ≫
      HomologicalComplex.homologyMap (complexMap f) n := e.hom.naturality (complexMap f)
  have hComplex := complexHomologyIso_naturality f n
  change H.map q ≫ (e.hom.app (complex N) ≫ (complexHomologyIso N n).hom) =
    (e.hom.app (complex M) ≫ (complexHomologyIso M n).hom) ≫ f
  rw [← Category.assoc, hQ, Category.assoc, hComplex, ← Category.assoc]

def cohomologyNatIso (n : ℤ) :
    (embedding : ModuleCat.{v} R ⥤ DerivedCategory (ModuleCat.{v} R)) ⋙
       homologyFunctor (ModuleCat.{v} R) n ≅ 𝟭 (ModuleCat.{v} R) :=
  NatIso.ofComponents (fun M => cohomologyIso M n) (fun f => cohomologyIso_naturality f n)

def degreeClass (M : ModuleCat.{v} R) (n : ℤ) (x : M) :
    (homologyFunctor (ModuleCat.{v} R) n).obj (object M) :=
  (cohomologyIso M n).inv x

theorem degreeClass_coordinate (M : ModuleCat.{v} R) (n : ℤ) (x : M) :
    (cohomologyIso M n).hom (degreeClass M n x) = x :=
  congrArg (fun f : M ⟶ M => f x) (cohomologyIso M n).inv_hom_id

theorem degreeClass_eq_zero_iff (M : ModuleCat.{v} R) (n : ℤ) (x : M) :
    degreeClass M n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hv := congrArg (fun z => (cohomologyIso M n).hom z) h
    simpa only [degreeClass_coordinate, map_zero] using hv
  · intro h
    rw [degreeClass, h, map_zero]

/-- The original coefficient map computes the actual derived cohomology map. -/
theorem degreeClass_map {M N : ModuleCat.{v} R} (f : M ⟶ N) (n : ℤ) (x : M) :
    (homologyFunctor (ModuleCat.{v} R) n).map (objectMap f) (degreeClass M n x) =
      degreeClass N n (f x) := by
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (cohomologyIso N n).hom)
  have h := congrArg (fun k => k (degreeClass M n x)) (cohomologyIso_naturality f n)
  simpa only [ModuleCat.comp_apply, degreeClass_coordinate] using h

/-- A nonzero coefficient detects failure of every proposed lower cohomological bound. -/
theorem object_not_isGE (M : ModuleCat.{v} R) (x : M) (hx : x ≠ 0) (a : ℤ) :
    ¬ (object M).IsGE a := by
  intro h
  letI := h
  have hz := DerivedCategory.isZero_of_isGE (object M) a (a - 1) (by omega)
  letI := ModuleCat.subsingleton_of_isZero hz
  exact hx ((degreeClass_eq_zero_iff M (a - 1) x).mp (Subsingleton.elim _ _))

/-- A nonzero coefficient also detects failure of every upper cohomological bound. -/
theorem object_not_isLE (M : ModuleCat.{v} R) (x : M) (hx : x ≠ 0) (b : ℤ) :
    ¬ (object M).IsLE b := by
  intro h
  letI := h
  have hz := DerivedCategory.isZero_of_isLE (object M) b (b + 1) (by omega)
  letI := ModuleCat.subsingleton_of_isZero hz
  exact hx ((degreeClass_eq_zero_iff M (b + 1) x).mp (Subsingleton.elim _ _))

/-- The actual singleton-window cohomology is computed in the original coefficient coordinates. -/
def windowCohomologyIso (M : ModuleCat.{v} R) (n : ℤ) :
    (homologyFunctor (ModuleCat.{v} R) n).obj ((window n n).obj (object M)) ≅ M :=
  (comparisonIso (𝟭 (DerivedCategory (ModuleCat.{v} R))) 0 0 n n n
    (by omega) (by omega) (object M)).symm ≪≫
    cohomologyIso M n

@[reassoc]
theorem windowCohomologyIso_naturality {M N : ModuleCat.{v} R} (f : M ⟶ N) (n : ℤ) :
    (homologyFunctor (ModuleCat.{v} R) n).map ((window n n).map (objectMap f)) ≫
        (windowCohomologyIso N n).hom = (windowCohomologyIso M n).hom ≫ f := by
  let H := homologyFunctor (ModuleCat.{v} R) n
  let I := 𝟭 (DerivedCategory (ModuleCat.{v} R))
  let cM := comparisonIso I 0 0 n n n (by simp) (by simp) (object M)
  let cN := comparisonIso I 0 0 n n n (by simp) (by simp) (object N)
  let w := H.map ((window n n).map (objectMap f))
  have hWindow : H.map (objectMap f) ≫ cN.hom = cM.hom ≫ w :=
    comparisonIso_naturality I 0 0 n n n (by simp) (by simp) (objectMap f)
  change w ≫ (cN.inv ≫ (cohomologyIso N n).hom) = (cM.inv ≫ (cohomologyIso M n).hom) ≫ f
  apply (cancel_epi cM.hom).mp
  calc
    _ = (cM.hom ≫ w) ≫ cN.inv ≫ (cohomologyIso N n).hom := (Category.assoc _ _ _).symm
    _ = (H.map (objectMap f) ≫ cN.hom) ≫ cN.inv ≫ (cohomologyIso N n).hom :=
      congrArg (fun g => g ≫ cN.inv ≫ (cohomologyIso N n).hom) hWindow.symm
    _ = H.map (objectMap f) ≫ (cohomologyIso N n).hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (cohomologyIso M n).hom ≫ f := cohomologyIso_naturality f n
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc]

def windowClass (M : ModuleCat.{v} R) (n : ℤ) (x : M) :
    (homologyFunctor (ModuleCat.{v} R) n).obj ((window n n).obj (object M)) :=
  (windowCohomologyIso M n).inv x

theorem windowClass_coordinate (M : ModuleCat.{v} R) (n : ℤ) (x : M) :
    (windowCohomologyIso M n).hom (windowClass M n x) = x :=
  congrArg (fun f : M ⟶ M => f x) (windowCohomologyIso M n).inv_hom_id

theorem windowClass_eq_zero_iff (M : ModuleCat.{v} R) (n : ℤ) (x : M) :
    windowClass M n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hv := congrArg (fun z => (windowCohomologyIso M n).hom z) h
    simpa only [windowClass_coordinate, map_zero] using hv
  · intro h
    rw [windowClass, h, map_zero]

/-- The finite-window map still computes the original coefficient action. -/
theorem windowClass_map {M N : ModuleCat.{v} R} (f : M ⟶ N) (n : ℤ) (x : M) :
    (homologyFunctor (ModuleCat.{v} R) n).map ((window n n).map (objectMap f)) (windowClass M n x) =
      windowClass N n (f x) := by
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (windowCohomologyIso N n).hom)
  have h := congrArg (fun k => k (windowClass M n x)) (windowCohomologyIso_naturality f n)
  simpa only [ModuleCat.comp_apply, windowClass_coordinate] using h

end DerivedCategory.FiniteWindow.CoefficientComplex
