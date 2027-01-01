/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import MathlibExt.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
import MathlibExt.Algebra.Homology.QuasiIsoElements
import MathlibExt.AlgebraicGeometry.ClassicalTildeAffineUnit
import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalIdentitySourceTransportEquivalence
import MathlibExt.AlgebraicGeometry.GeometricPerfectSmallness
import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances
import MathlibExt.CategoryTheory.DGModuleAcyclicHom
import MathlibExt.CategoryTheory.DGModuleCofibrantHom
import MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence

/-!
# The essential image of the all-perfect-test derived Yoneda functor

Fix a proper, flat, locally finitely presented family of algebraic spaces, an affine base change
`X_T → Spec A`, and the native étale data of the source.

## Main results

The theorem `native_all_perfect_tests_yoneda_small_essential_image`, in the namespace
`WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted`: every cofibrant right DG module over
the DG category of perfect K-injective complexes on `X_T` whose cohomology at every perfect test
is `u`-small is isomorphic, in the DG homotopy category, to the replaced Yoneda module of an
object of the cofibrant replacement of the quasi-coherent DG category. (The frozen theorem states
this inclusion of small-cohomology modules into the essential image; the inherited remark in its
frozen docstring that the full module category is not reached is context rather than a separate
witness proved here.)

## Proof

* A module `M` is in the essential image exactly when there are a quasi-coherent K-injective
  complex `E` and a map from `M` to the module `P ↦ Hom(P, E)` which is a quasi-isomorphism at
  every perfect test.
* Such an `E` is built by Brown's representability argument: attach cells along a small set of
  representatives of the perfect tests, take K-injective resolutions of cones and the homotopy
  colimit of the resulting sequence, and carry the cells along on the module side. This uses
  that perfect complexes are compact against coproducts of quasi-coherent complexes and that
  quasi-coherent complexes are closed under cones, shifts and coproducts.
* Quasi-coherent sheaves on the chart site have no higher cohomology on affine charts (Cartan's
  criterion with Čech covers by affine charts); together with a finite alternating Čech
  resolution by direct images from products with an affine chart (trace-one elements for the
  free action of the symmetric group off the diagonals) this gives bounded cohomological
  dimension and compactness for perfect complexes, and left completeness extends compactness to
  unbounded quasi-coherent complexes.
* On the étale site of an affine scheme, the complexes with quasi-coherent cohomology sheaves are
  the complexes associated with complexes of modules, so the local definition of quasi-coherent
  complexes on `X_T` is a condition on cohomology sheaves.

## References

Toen--Vaquie math/0503269v5, Section3.5 pp59--61 and Remark3.30(2), the cited
compact-generation/restricted-Yoneda background; Stacks 03G8/06YY and the actual proper
small-etale source at AxiomMath/Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b. Extension to
the stated native algebraic-space source is explicit adaptation work.
-/

set_option autoImplicit false

noncomputable section

section
set_option backward.isDefEq.respectTransparency false
namespace SmallEssentialImageReduction
open CategoryTheory Opposite CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
universe v u

section

section DG

variable {k : Type u} [CommRing k]

private theorem homOf_comp_eq_id_iff {D : Type v} [DGCategory k D] {X Y : D}
    {f : DGHom k 0 X Y} {g : DGHom k 0 Y X} (hf : f ∈ dgCycles k X Y) (hg : g ∈ dgCycles k Y X) :
    DGHomotopyCategory.homOf k f hf ≫ DGHomotopyCategory.homOf k g hg = 𝟙 _ ↔
      dgCompZero k f g - dgId k X ∈ dgBoundaries k X X := by
  rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
    DGHomotopyCategory.homOf_eq_iff]

variable {C : DGCat k} {M N : RightModule k C}

/-- The closed degree-zero morphism given by a map of right DG modules. -/
private abbrev cyc (f : M ⟶ N) : DGHom k 0 M N := (DGFunctor.homEquivDGCycles k M N f).1

private theorem dgApp_cyc (f : M ⟶ N) (x : Cᵒᵖ) :
    DGFunctor.dgApp k 0 x (cyc f) = Cochain.ofHom (moduleComponent f x) := by
  rw [cyc, DGFunctor.dgApp_homEquivDGCycles_apply, ← DGNatTrans.dgApp_eq_dgClosedHom]
  exact Cochain.ext₀ _ _ fun i ↦
    (show (moduleComponent f x).f i = (f.dgApp x : Cochain _ _ 0).v i i (add_zero i)
      from rfl).symm.trans (Cochain.ofHom_v (moduleComponent f x) i).symm

private theorem nonempty_homotopy_moduleComponent {f g : M ⟶ N}
    (h : cyc f - cyc g ∈ dgBoundaries k M N) (x : Cᵒᵖ) :
    Nonempty (Homotopy (moduleComponent f x) (moduleComponent g x)) := by
  obtain ⟨s, hs⟩ := (mem_dgBoundaries k).1 h
  have e := (dgDifferential_linearHomComplex k (-1) (DGFunctor.dgApp k (-1) x s)).symm.trans
    ((DGFunctor.dgApp_dgDifferential k s x).symm.trans (congrArg (DGFunctor.dgApp k 0 x) hs))
  rw [map_sub, dgApp_cyc, dgApp_cyc] at e
  exact ⟨(Cochain.equivHomotopy _ _).symm
    ⟨DGFunctor.dgApp k (-1) x s, sub_eq_iff_eq_add.1 e.symm⟩⟩

/-- A map of right DG modules which is invertible in the homotopy category is a quasi-isomorphism
at every object. -/
private theorem quasiIso_moduleComponent (f : M ⟶ N) (g : N ⟶ M)
    (h₁ : dgCompZero k (cyc f) (cyc g) - dgId k M ∈ dgBoundaries k M M)
    (h₂ : dgCompZero k (cyc g) (cyc f) - dgId k N ∈ dgBoundaries k N N) (x : Cᵒᵖ) :
    QuasiIso (moduleComponent f x) := by
  have e₁ : cyc (f ≫ g) - cyc (𝟙 M) ∈ dgBoundaries k M M := by
    rw [cyc, cyc, DGFunctor.homEquivDGCycles_comp, DGFunctor.homEquivDGCycles_id]
    exact h₁
  have e₂ : cyc (g ≫ f) - cyc (𝟙 N) ∈ dgBoundaries k N N := by
    rw [cyc, cyc, DGFunctor.homEquivDGCycles_comp, DGFunctor.homEquivDGCycles_id]
    exact h₂
  obtain ⟨s⟩ := nonempty_homotopy_moduleComponent e₁ x
  obtain ⟨t⟩ := nonempty_homotopy_moduleComponent e₂ x
  rw [moduleComponent_comp] at s t
  have h1 : moduleComponent (𝟙 M) x = 𝟙 _ := (moduleEvaluationFunctor x).map_id M
  have h2 : moduleComponent (𝟙 N) x = 𝟙 _ := (moduleEvaluationFunctor x).map_id N
  rw [h1] at s
  rw [h2] at t
  exact (HomotopyEquiv.mk _ _ s t).quasiIso_hom

private theorem mem_dgCycles_sub (M N : DGDerivedModules k C) (a : DGHom k 0 M.obj N.obj) :
    (show DGHom k 0 M N from a) ∈ dgCycles k M N ↔ a ∈ dgCycles k M.obj N.obj := by
  rw [mem_dgCycles, mem_dgCycles]
  exact Iff.rfl

private theorem comp_sub_mem_sub (M N : DGDerivedModules k C) (a : DGHom k 0 M.obj N.obj)
    (b : DGHom k 0 N.obj M.obj) :
    dgCompZero k (show DGHom k 0 M N from a) (show DGHom k 0 N M from b) - dgId k M ∈
        dgBoundaries k M M ↔
      dgCompZero k a b - dgId k M.obj ∈ dgBoundaries k M.obj M.obj := by
  rw [mem_dgBoundaries, mem_dgBoundaries, DGFullSubcategory.dgId_eq, dgCompZero_def,
    dgCompZero_def, DGFullSubcategory.dgComp_eq]
  exact Iff.rfl

/-- Two cofibrant DG modules are isomorphic in the homotopy category of cofibrant modules exactly
when there is a map between them which is a quasi-isomorphism at every object. -/
private theorem nonempty_iso_iff (M N : DGDerivedModules k C) :
    Nonempty (DGHomotopyCategory.of k M ≅ DGHomotopyCategory.of k N) ↔
      ∃ f : M.obj ⟶ N.obj, ∀ x : Cᵒᵖ, QuasiIso (moduleComponent f x) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨a, ha, hae⟩ := DGHomotopyCategory.exists_homOf_eq k e.hom
    obtain ⟨b, hb, hbe⟩ := DGHomotopyCategory.exists_homOf_eq k e.inv
    have h₁ := (comp_sub_mem_sub M N a b).1
      ((homOf_comp_eq_id_iff ha hb).1 (by rw [hae, hbe, e.hom_inv_id]))
    have h₂ := (comp_sub_mem_sub N M b a).1
      ((homOf_comp_eq_id_iff hb ha).1 (by rw [hae, hbe, e.inv_hom_id]))
    have ha' := (mem_dgCycles_sub M N a).1 ha
    have hb' := (mem_dgCycles_sub N M b).1 hb
    let f : M.obj ⟶ N.obj := (DGFunctor.homEquivDGCycles k M.obj N.obj).symm ⟨a, ha'⟩
    let g : N.obj ⟶ M.obj := (DGFunctor.homEquivDGCycles k N.obj M.obj).symm ⟨b, hb'⟩
    have hf : cyc f = a :=
      congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _ _).apply_symm_apply _)
    have hg : cyc g = b :=
      congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _ _).apply_symm_apply _)
    refine ⟨f, quasiIso_moduleComponent f g ?_ ?_⟩
    · rw [hf, hg]
      exact h₁
    · rw [hf, hg]
      exact h₂
  · rintro ⟨f, hf⟩
    have hi := MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence.isIso_homOf_homEquivDGCycles
      M.property N.property f hf
    obtain ⟨g', h1, h2⟩ := hi
    obtain ⟨b, hb, rfl⟩ := DGHomotopyCategory.exists_homOf_eq k g'
    have h₁ := (homOf_comp_eq_id_iff _ hb).1 h1
    have h₂ := (homOf_comp_eq_id_iff hb _).1 h2
    have ha := (mem_dgCycles_sub M N _).2 (DGFunctor.homEquivDGCycles k M.obj N.obj f).2
    have hb' := (mem_dgCycles_sub N M b).2 hb
    exact ⟨⟨DGHomotopyCategory.homOf k _ ha, DGHomotopyCategory.homOf k _ hb',
      (homOf_comp_eq_id_iff ha hb').2 ((comp_sub_mem_sub M N _ b).2 h₁),
      (homOf_comp_eq_id_iff hb' ha).2 ((comp_sub_mem_sub N M b _).2 h₂)⟩⟩

end DG

end

section

section Geometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  {X : SourceSpace.{u}} {A : CommRingCat.{u}}
  {π : X.sheaf ⟶ represented.obj (Spec A)} (S : ScalarLinearitySource A π)

/-- The augmentation of the replaced Yoneda module, onto the literal all-perfect-test module. -/
private theorem exists_trivialFibration (U : RestrictionModel (perfectIntoQCoh O L J R S))
    (Q : CofibrantReplacement (qcohDGCategory O L J R S))
    (P : YonedaReplacementDiagram O L J R S U Q) (x : Q.category) :
    ∃ p : (P.functor.obj x).obj ⟶ allPerfectTestsYoneda O L J R S (Q.augmentation.obj x),
      IsModuleTrivialFibration p := by
  have e : (augmentedRestrictedYoneda O L J R S U Q).obj x =
      allPerfectTestsYoneda O L J R S (Q.augmentation.obj x) :=
    restrictedYonedaFunctor_obj O L J R S U _
  rw [← e]
  exact ⟨_, P.trivial x⟩

/-- **The small essential image statement, without the auxiliary replacement data.** -/
private theorem exists_iso_iff (U : RestrictionModel (perfectIntoQCoh O L J R S))
    (Q : CofibrantReplacement (qcohDGCategory O L J R S))
    (P : YonedaReplacementDiagram O L J R S U Q)
    (M : DGDerivedModules (LargeScalar A) (perfectDGCategory O L J R S)) :
    (∃ x : Q.category, Nonempty (DGHomotopyCategory.of (LargeScalar A) (P.functor.obj x) ≅
      DGHomotopyCategory.of (LargeScalar A) M)) ↔
    ∃ (E : qcohDGCategory O L J R S) (f : M.obj ⟶ allPerfectTestsYoneda O L J R S E),
      ∀ p : (perfectDGCategory O L J R S)ᵒᵖ, QuasiIso (moduleComponent f p) := by
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    obtain ⟨p, hp⟩ := exists_trivialFibration O L J R S U Q P x
    obtain ⟨f, hf⟩ := (nonempty_iso_iff M (P.functor.obj x)).1 ⟨e.symm⟩
    refine ⟨Q.augmentation.obj x, f ≫ p, fun y ↦ ?_⟩
    have h₁ := hf y
    have h₂ := (hp y).1
    rw [moduleComponent_comp]
    infer_instance
  · rintro ⟨E, f, hf⟩
    obtain ⟨y, rfl⟩ : ∃ y : Q.category, Q.augmentation.obj y = E := by
      obtain ⟨x, ⟨i⟩⟩ :=
        EnrichedFunctor.IsQuasiEquivalence.essentiallySurjective Q.trivialFibration.2 E
      obtain ⟨x', -, hx', -⟩ :=
        Q.trivialFibration.1.2 (DGHomotopyCategory.of (LargeScalar A) x) _ i
      exact ⟨DGHomotopyCategory.underlying (LargeScalar A) x',
        congrArg (DGHomotopyCategory.underlying (LargeScalar A)) hx'⟩
    obtain ⟨p, hp⟩ := exists_trivialFibration O L J R S U Q P y
    obtain ⟨g, hg⟩ := M.property _ _ p hp f
    refine ⟨y, ?_⟩
    obtain ⟨e⟩ := (nonempty_iso_iff M (P.functor.obj y)).2 ⟨g, fun z ↦ by
      have h₁ := (hp z).1
      have h₂ := hf z
      rw [← hg, moduleComponent_comp] at h₂
      exact quasiIso_of_comp_right _ (moduleComponent p z)⟩
    exact ⟨e.symm⟩

end Geometry

end

end SmallEssentialImageReduction

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits Opposite CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open scoped DirectSum
universe u

section Complexes
variable {k : Type (u + 1)} [CommRing k] {A : Type u}

section Graded
variable (X : A → ModuleCat.{u + 1} k)

open scoped Classical in
/-- The direct sum of a family of modules. -/
private def sumX : ModuleCat.{u + 1} k := ModuleCat.of k (⨁ a, X a)

open scoped Classical in
/-- Its inclusions. -/
private def sumXι (a : A) : X a ⟶ sumX X := ModuleCat.ofHom (DirectSum.lof k A (fun a => X a) a)

variable {X}

open scoped Classical in
/-- Maps out of a direct sum. -/
private def sumXdesc {Z : ModuleCat.{u + 1} k} (f : ∀ a, X a ⟶ Z) : sumX X ⟶ Z :=
  ModuleCat.ofHom (DirectSum.toModule k A Z (fun a => (f a).hom))

private theorem sumX_hom_ext {Z : ModuleCat.{u + 1} k} {f g : sumX X ⟶ Z}
    (h : ∀ a, sumXι X a ≫ f = sumXι X a ≫ g) : f = g := by
  classical
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro a
  apply LinearMap.ext
  intro x
  exact congrArg (fun t => ModuleCat.Hom.hom t x) (h a)

@[reassoc (attr := simp)]
private theorem sumXι_desc {Z : ModuleCat.{u + 1} k} (f : ∀ a, X a ⟶ Z) (a : A) :
    sumXι X a ≫ sumXdesc f = f a := by
  classical
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact DirectSum.toModule_lof (M := fun a => X a) k (φ := fun a => (f a).hom) a x

variable {Y Z : A → ModuleCat.{u + 1} k}

/-- The diagonal map of direct sums. -/
private def sumXmap (f : ∀ a, X a ⟶ Y a) : sumX X ⟶ sumX Y := sumXdesc fun a => f a ≫ sumXι Y a

@[reassoc (attr := simp)]
private theorem sumXι_map (f : ∀ a, X a ⟶ Y a) (a : A) :
    sumXι X a ≫ sumXmap f = f a ≫ sumXι Y a := sumXι_desc _ _

end Graded

variable (K L M : A → CochainComplex (ModuleCat.{u + 1} k) ℤ)

/-- The direct sum of a family of complexes. -/
private def sumC : CochainComplex (ModuleCat.{u + 1} k) ℤ where
  X n := sumX fun a => (K a).X n
  d i j := sumXmap fun a => (K a).d i j
  shape i j h := sumX_hom_ext fun a => by simp [(K a).shape i j h]
  d_comp_d' i j l _ _ := sumX_hom_ext fun a => by simp

variable {K L M}

@[reassoc (attr := simp)]
private theorem sumXι_d (i j : ℤ) (a : A) : sumXι (fun a => (K a).X i) a ≫ (sumC K).d i j =
    (K a).d i j ≫ sumXι (fun a => (K a).X j) a := sumXι_map _ _

variable (K) in
/-- Its inclusions. -/
private def sumCι (a : A) : K a ⟶ sumC K where
  f n := sumXι (fun a => (K a).X n) a
  comm' i j _ := sumXι_d i j a

/-- Maps out of the direct sum of complexes. -/
private def sumCdesc {T : CochainComplex (ModuleCat.{u + 1} k) ℤ} (f : ∀ a, K a ⟶ T) : sumC K ⟶ T
    where
  f n := sumXdesc fun a => (f a).f n
  comm' i j _ := sumX_hom_ext fun a => by simp

private theorem sumC_hom_ext {T : CochainComplex (ModuleCat.{u + 1} k) ℤ} {f g : sumC K ⟶ T}
    (h : ∀ a, sumCι K a ≫ f = sumCι K a ≫ g) : f = g := by
  ext1 n
  exact sumX_hom_ext fun a => congrArg (fun t => HomologicalComplex.Hom.f t n) (h a)

@[reassoc (attr := simp)]
private theorem sumCι_desc {T : CochainComplex (ModuleCat.{u + 1} k) ℤ} (f : ∀ a, K a ⟶ T) (a : A) :
    sumCι K a ≫ sumCdesc f = f a := by
  ext1 n
  exact sumXι_desc _ _

@[reassoc]
private theorem sumXι_desc_f {T : CochainComplex (ModuleCat.{u + 1} k) ℤ} (f : ∀ a, K a ⟶ T) (a : A)
    (n : ℤ) : sumXι (fun a => (K a).X n) a ≫ (sumCdesc f).f n = (f a).f n :=
  sumXι_desc _ _

variable (K) in
/-- The direct sum of complexes is their coproduct. -/
private def sumCIsColimit : IsColimit (Cofan.mk (sumC K) (sumCι K)) :=
  Cofan.IsColimit.mk _ (fun s => sumCdesc s.inj) (fun _ a => sumCι_desc _ a)
    (fun _ _ hm => sumC_hom_ext fun a => (hm a).trans (sumCι_desc _ a).symm)

/-- The diagonal cochain of direct sums. -/
private def sumCoch {n : ℤ} (f : ∀ a, Cochain (K a) (L a) n) : Cochain (sumC K) (sumC L) n :=
  Cochain.mk fun i j h => sumXmap fun a => (f a).v i j h

@[reassoc (attr := simp)]
private theorem sumXι_sumCoch {n : ℤ} (f : ∀ a, Cochain (K a) (L a) n) (i j : ℤ) (h : i + n = j)
    (a : A) :
    sumXι (fun a => (K a).X i) a ≫ (sumCoch f).v i j h =
      (f a).v i j h ≫ sumXι (fun a => (L a).X j) a := sumXι_map _ _

private theorem sumCoch_ext {T : CochainComplex (ModuleCat.{u + 1} k) ℤ} {n : ℤ}
    {f g : Cochain (sumC K) T n} (h : ∀ (a : A) (i j : ℤ) (hij : i + n = j),
      sumXι (fun a => (K a).X i) a ≫ f.v i j hij = sumXι (fun a => (K a).X i) a ≫ g.v i j hij) :
    f = g :=
  Cochain.ext _ _ fun i j hij => sumX_hom_ext fun a => h a i j hij

private theorem δ_sumCoch (n m : ℤ) (h : n + 1 = m) (f : ∀ a, Cochain (K a) (L a) n) :
    δ n m (sumCoch f) = sumCoch fun a => δ n m (f a) := by
  refine sumCoch_ext fun a i j hij => ?_
  rw [sumXι_sumCoch, δ_v n m h _ i j hij (j - 1) (i + 1) rfl rfl,
    δ_v n m h _ i j hij (j - 1) (i + 1) rfl rfl]
  simp [Preadditive.comp_add, Preadditive.add_comp, Units.smul_def]

/-- The diagonal action on direct sums, linearly in a parameter. -/
private def sumAct {V : Type (u + 1)} [AddCommGroup V] [Module k V] {n : ℤ}
    (f : ∀ a, V →ₗ[k] Cochain (K a) (L a) n) : V →ₗ[k] Cochain (sumC K) (sumC L) n where
  toFun v := sumCoch fun a => f a v
  map_add' v w := sumCoch_ext fun a i j h => by
    simp [Preadditive.comp_add, Preadditive.add_comp]
  map_smul' c v := sumCoch_ext fun a i j h => by simp

end Complexes

section Modules
variable {k : Type (u + 1)} [CommRing k] {A : Type u} {C : DGCat k}

/-- The value of a right DG module. -/
private abbrev valAt (M : RightModule k C) (x : Cᵒᵖ) : CochainComplex (ModuleCat.{u + 1} k) ℤ :=
  M.toEnrichedFunctor.obj x

variable (N : A → RightModule k C)

/-- The diagonal action on the direct sum. -/
private def sumAction {x y : Cᵒᵖ} (n : ℤ) : DGHom k n x y →ₗ[k]
    Cochain (sumC fun a => valAt (N a) x) (sumC fun a => valAt (N a) y) n :=
  sumAct fun a => (N a).toEnrichedFunctor.dgMap n

@[reassoc]
private theorem sumXι_sumAction {x y : Cᵒᵖ} {n : ℤ} (f : DGHom k n x y) (i j : ℤ) (h : i + n = j)
    (a : A) :
    sumXι (fun a => (valAt (N a) x).X i) a ≫ (sumAction N n f).v i j h =
      ((N a).toEnrichedFunctor.dgMap n f : Cochain _ _ n).v i j h ≫
        sumXι (fun a => (valAt (N a) y).X j) a := sumXι_sumCoch _ _ _ _ _

/-- The direct sum of right DG modules. -/
private def sumModule : RightModule k C := by
  refine ⟨EnrichedFunctor.ofDGMap (fun x => sumC fun a => valAt (N a) x) (sumAction N) ?_ ?_ ?_⟩
  · intro x y n f
    refine Eq.trans ?_ (dgDifferential_linearHomComplex (F := sumC fun a => valAt (N a) x)
      (G := sumC fun a => valAt (N a) y) k n (sumAction N n f)).symm
    refine Eq.trans ?_ (δ_sumCoch n (n + 1) rfl _).symm
    refine congrArg sumCoch (funext fun a => ?_)
    exact ((N a).toEnrichedFunctor.dgMap_dgDifferential f).trans
      (dgDifferential_linearHomComplex k n _)
  · intro x
    refine sumCoch_ext fun a i j h => ?_
    obtain rfl : i = j := by omega
    refine (sumXι_sumAction N _ _ _ _ _).trans ?_
    rw [(N a).toEnrichedFunctor.dgMap_dgId]
    simp only [dgId_linearHomComplex, Cochain.ofHom_v, HomologicalComplex.id_f, Category.id_comp]
    exact (Category.comp_id _).symm
  · intro x y z p q n f g h
    refine sumCoch_ext fun a i j hij => ?_
    have hj : (i + p) + q = j := by omega
    refine (sumXι_sumAction N _ _ _ _ _).trans ?_
    rw [dgComp_v k _ _ h i (i + p) j rfl hj, (N a).toEnrichedFunctor.dgMap_dgComp,
      dgComp_v k _ _ h i (i + p) j rfl hj]
    simp only [Units.smul_def, Linear.comp_smul, Linear.smul_comp]
    refine congrArg _ ?_
    refine Eq.trans ?_ (sumXι_sumAction_assoc N f i (i + p) rfl a _).symm
    exact (Category.assoc _ _ _).trans (congrArg _ (sumXι_sumAction N g (i + p) j hj a).symm)

private theorem sumModule_dgMap {x y : Cᵒᵖ} {n : ℤ} (f : DGHom k n x y) :
    (sumModule N).toEnrichedFunctor.dgMap n f = sumAction N n f := by
  unfold sumModule
  generalize_proofs
  apply EnrichedFunctor.dgMap_ofDGMap <;> assumption

variable {M M' : RightModule k C}

/-- Compatibility of a family of maps of complexes with the actions. -/
private abbrev Natural (η : ∀ x, valAt M x ⟶ valAt M' x) : Prop :=
  ∀ {x y : Cᵒᵖ} (n : ℤ) (f : DGHom k n x y) (i j : ℤ) (h : i + n = j),
    (M.toEnrichedFunctor.dgMap n f : Cochain _ _ n).v i j h ≫ (η y).f j =
      (η x).f i ≫ (M'.toEnrichedFunctor.dgMap n f : Cochain _ _ n).v i j h

/-- The map of right modules with given components. -/
private def ofComponents (η : ∀ x, valAt M x ⟶ valAt M' x) (hη : Natural (M := M) (M' := M') η) :
    M ⟶ M' := by
  refine DGNatTrans.ofDGApp (fun x ↦ Cochain.ofHom (η x)) ?_ ?_
  · intro x
    exact (mem_dgCycles k).2 (by rw [dgDifferential_linearHomComplex, δ_ofHom])
  · intro x y n a
    apply Cochain.ext
    intro i j h
    simpa only [dgComp_linearHomComplex, mul_zero, zero_mul, Int.negOnePow_zero, one_smul,
      Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v] using! hη n a i j h

private theorem component_ofComponents (η : ∀ x, valAt M x ⟶ valAt M' x)
    (hη : Natural (M := M) (M' := M') η) (x : Cᵒᵖ) :
    moduleComponent (ofComponents η hη) x = η x := by
  ext1 i
  change ((ofComponents η hη).dgApp x : Cochain _ _ 0).v i i _ = _
  unfold ofComponents
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | exact Cochain.ofHom_v (η x) i

private theorem natural_component (f : M ⟶ M') : Natural (M := M) (M' := M') (moduleComponent f)
    := by
  intro x y n a i j h
  have e := Cochain.congr_v (f.dgComp_dgMap_dgApp a) i j h
  simpa only [dgComp_linearHomComplex, mul_zero, zero_mul, Int.negOnePow_zero, one_smul,
    Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v] using! e

private theorem module_hom_ext {f g : M ⟶ M'} (h : ∀ x, moduleComponent f x = moduleComponent g x) :
    f = g := by
  refine DGNatTrans.ext_dgApp fun x => ?_
  apply Cochain.ext₀
  intro i
  exact congrArg (fun t ↦ HomologicalComplex.Hom.f t i) (h x)

private theorem natural_sumModuleι (a : A) : Natural (M := N a) (M' := sumModule N)
    (fun x => sumCι (fun a => valAt (N a) x) a) := by
  intro x y n f i j h
  rw [sumModule_dgMap]
  exact (sumXι_sumAction N f i j h a).symm

/-- The inclusions into the direct sum of modules. -/
private def sumModuleι (a : A) : N a ⟶ sumModule N :=
  ofComponents (M := N a) (M' := sumModule N) (fun x => sumCι (fun a => valAt (N a) x) a)
    (natural_sumModuleι N a)

private theorem moduleComponent_sumModuleι (a : A) (x : Cᵒᵖ) :
    moduleComponent (sumModuleι N a) x = sumCι (fun a => valAt (N a) x) a :=
  component_ofComponents _ (natural_sumModuleι N a) x

variable {N}

private theorem natural_sumModuleDesc (f : ∀ a, N a ⟶ M) : Natural (M := sumModule N) (M' := M)
    (fun x => sumCdesc (K := fun a => valAt (N a) x) fun a => moduleComponent (f a) x) := by
  intro x y n g i j h
  rw [sumModule_dgMap]
  refine sumX_hom_ext fun a => ?_
  refine (sumXι_sumAction_assoc N g i j h a _).trans ?_
  refine (congrArg _ (sumXι_desc _ a)).trans ?_
  refine Eq.trans ?_ (sumXι_desc_f_assoc (K := fun a => valAt (N a) x)
    (fun a => moduleComponent (f a) x) a i _).symm
  exact natural_component (f a) n g i j h

/-- Maps out of the direct sum of modules. -/
private def sumModuleDesc (f : ∀ a, N a ⟶ M) : sumModule N ⟶ M :=
  ofComponents (M := sumModule N) (M' := M)
    (fun x => sumCdesc (K := fun a => valAt (N a) x) fun a => moduleComponent (f a) x)
    (natural_sumModuleDesc f)

private theorem moduleComponent_sumModuleDesc (f : ∀ a, N a ⟶ M) (x : Cᵒᵖ) :
    moduleComponent (sumModuleDesc f) x =
      sumCdesc (K := fun a => valAt (N a) x) fun a => moduleComponent (f a) x :=
  component_ofComponents _ (natural_sumModuleDesc f) x

variable (N)

/-- The direct sum of modules is their coproduct. -/
private def sumModuleIsColimit : IsColimit (Cofan.mk (sumModule N) (sumModuleι N)) :=
  Cofan.IsColimit.mk _ (fun s => sumModuleDesc s.inj)
    (fun s a => module_hom_ext fun x => by
      refine (moduleComponent_comp _ _ x).trans ?_
      rw [moduleComponent_sumModuleDesc]
      refine (congrArg (· ≫ _) (moduleComponent_sumModuleι N a x)).trans ?_
      exact sumCι_desc _ a)
    (fun s m hm => module_hom_ext fun x => by
      rw [moduleComponent_sumModuleDesc]
      refine sumC_hom_ext fun a => ?_
      refine Eq.trans ?_ (sumCι_desc (K := fun a => valAt (N a) x)
        (fun a => moduleComponent (s.inj a) x) a).symm
      rw [← hm a, ← moduleComponent_sumModuleι N a x]
      exact (moduleComponent_comp _ _ x).symm)

/-- Coproducts of right DG modules exist. -/
private theorem hasCoproducts_rightModule (C : DGCat k) (A : Type u) :
    HasColimitsOfShape (Discrete A) (RightModule k C) := by
  have (N : A → RightModule k C) : HasCoproduct N := ⟨⟨⟨_, sumModuleIsColimit N⟩⟩⟩
  refine ⟨fun F => ?_⟩
  have := this fun a => F.obj ⟨a⟩
  exact hasColimit_of_iso (Discrete.natIso (fun _ => Iso.refl _) :
    F ≅ Discrete.functor (fun a => F.obj ⟨a⟩))

/-- The values of the coproduct cofan form a colimit cofan. -/
private def sumModuleEvalIsColimit (x : Cᵒᵖ) :
    IsColimit ((moduleEvaluationFunctor (k := k) (C := C) x).mapCocone
      (Cofan.mk (sumModule N) (sumModuleι N))) := by
  refine (isColimitMapCoconeCofanMkEquiv (moduleEvaluationFunctor (k := k) (C := C) x) N
    (sumModuleι N)).symm ?_
  refine (sumCIsColimit fun a => valAt (N a) x).ofIsoColimit
    (Cofan.ext (Iso.refl (sumC fun a => valAt (N a) x)) fun a => ?_)
  refine (Category.comp_id (sumCι (fun a => valAt (N a) x) a)).trans ?_
  exact (moduleComponent_sumModuleι N a x).symm

/-- Evaluation of right DG modules preserves coproducts. -/
private theorem preserves_moduleEvaluation {C : DGCat k} (x : Cᵒᵖ) (A : Type u) :
    PreservesColimitsOfShape (Discrete A) (moduleEvaluationFunctor (k := k) (C := C) x) := by
  refine ⟨fun {F} => ?_⟩
  have : PreservesColimit (Discrete.functor fun a => F.obj ⟨a⟩)
      (moduleEvaluationFunctor (k := k) (C := C) x) :=
    -- the values of the coproduct cofan form a colimit cofan
    preservesColimit_of_preserves_colimit_cocone (sumModuleIsColimit _) (sumModuleEvalIsColimit _ x)
  exact preservesColimit_of_iso_diagram _ (Discrete.natIso (fun _ => Iso.refl _) :
    Discrete.functor (fun a => F.obj ⟨a⟩) ≅ F)

end Modules

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits Opposite HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
universe u

section Complexes
variable {k : Type (u + 1)} [CommRing k] {A : Type u}

section Graded
variable (X : A → ModuleCat.{u + 1} k)

end Graded

variable (K : A → CochainComplex (ModuleCat.{u + 1} k) ℤ)

variable {K} {c : Cofan K} (hc : IsColimit c)
include hc

end Complexes

section Modules
variable {k : Type (u + 1)} [CommRing k] {A : Type u} {C : DGCat k}
private instance (A : Type u) : HasColimitsOfShape (Discrete A) (RightModule k C) :=
  hasCoproducts_rightModule C A

variable (N N' : A → RightModule k C) (x : Cᵒᵖ)

/-- The values at `x` of a coproduct of right DG modules form a coproduct. -/
private def evalCoproductIsColimit : IsColimit
    (Cofan.mk (valAt (∐ N) x) fun a => moduleComponent (Sigma.ι N a) x) :=
  have := preserves_moduleEvaluation x A
  isColimitCofanMkObjOfIsColimit (moduleEvaluationFunctor (k := k) (C := C) x) N _
    (coproductIsCoproduct N)

variable {N N'}

end Modules

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex Pretriangulated
universe v u t

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [HasDerivedCategory.{t} 𝒞]
variable {x E E' : CochainComplex 𝒞 ℤ} {n : ℤ}

/-- strict map of a cocycle -/
private def hm (z : Cocycle x E n) : x⟦-n⟧ ⟶ E := Cocycle.homOf (z.leftShift (-n) 0 (by omega))

private def th (z : Cocycle x E n) : DerivedCategory.Q.obj (x⟦-n⟧) ⟶ DerivedCategory.Q.obj E :=
  DerivedCategory.Q.map (hm z)

omit [HasDerivedCategory.{t} 𝒞] in
private theorem hm_add (z z' : Cocycle x E n) : hm (z + z') = hm z + hm z' := by
  ext i; simp [hm]

private theorem th_add (z z' : Cocycle x E n) : th (z + z') = th z + th z' := by
  rw [th, hm_add, Functor.map_add]; rfl

private def thHom : Cocycle x E n →+ (DerivedCategory.Q.obj (x⟦-n⟧) ⟶ DerivedCategory.Q.obj E) :=
  AddMonoidHom.mk' th th_add

private theorem th_sub (z z' : Cocycle x E n) : th (z - z') = th z - th z' := map_sub thHom z z'
private theorem th_zero : th (0 : Cocycle x E n) = 0 := map_zero thHom

private theorem th_postcomp (z : Cocycle x E n) (g : E ⟶ E') :
    th (z.postcomp g) = th z ≫ DerivedCategory.Q.map g := by
  rw [th, th, ← Functor.map_comp]
  congr 1
  ext i
  have k {F : CochainComplex 𝒞 ℤ} (w : Cochain x F n) :=
    w.leftShift_v (-n) 0 (by omega) i i (add_zero i) (i - n) (by omega)
  simp [hm, k]

private theorem th_eq_zero_of_boundary (z : Cocycle x E n) (m : ℤ) (y : Cochain x E m) (hm' : m +
    1 = n)
    (h : δ m n y = z.1) : th z = 0 := by
  have : Homotopy (hm z) 0 := (Cochain.equivHomotopy _ _).symm
    ⟨(-n).negOnePow • y.leftShift (-n) (-1) (by omega), by
      rw [δ_units_smul, Cochain.δ_leftShift _ (-n) (-1) 0 (by omega) n (by omega), smul_smul,
        Int.units_mul_self, one_smul, h]
      simp [hm]⟩
  rw [th, DerivedCategory.Q_map_eq_of_homotopy _ this, Functor.map_zero]

private theorem exists_th_eq [E.IsKInjective] (f : DerivedCategory.Q.obj (x⟦-n⟧) ⟶
    DerivedCategory.Q.obj E) :
    ∃ z : Cocycle x E n, th z = f := by
  obtain ⟨g, hg⟩ := (IsKInjective.Qh_map_bijective _ E).2
    ((DerivedCategory.quotientCompQhIso 𝒞).hom.app _ ≫ f ≫
      (DerivedCategory.quotientCompQhIso 𝒞).inv.app _)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨(Cocycle.ofHom g).leftUnshift n (by omega), ?_⟩
  have : hm ((Cocycle.ofHom g).leftUnshift n (by omega)) = g := by
    ext i; simp [hm]
  rw [th, this]
  have h2 := DerivedCategory.quotientCompQhIso_hom_naturality g
  rw [hg] at h2
  simpa using h2.symm

private theorem boundary_of_th_eq_zero [E.IsKInjective] (z : Cocycle x E n) (h : th z = 0) (m : ℤ)
    (hm' : m + 1 = n) : ∃ y : Cochain x E m, δ m n y = z.1 := by
  have h1 : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (hm z) = 0 := by
    apply (IsKInjective.Qh_map_bijective _ E).1
    have h2 := DerivedCategory.quotientCompQhIso_hom_naturality (hm z)
    rw [show DerivedCategory.Q.map (hm z) = 0 from h, comp_zero] at h2
    rw [Functor.map_zero]
    exact (cancel_mono ((DerivedCategory.quotientCompQhIso 𝒞).hom.app _)).1 (by rw [h2, zero_comp])
  have h3 : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (hm z) =
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map 0 := by rw [h1, Functor.map_zero]
  obtain ⟨w, hw⟩ := Cochain.equivHomotopy _ _ (HomotopyCategory.homotopyOfEq _ _ h3)
  refine ⟨(-n).negOnePow • w.leftUnshift m (by omega), ?_⟩
  rw [δ_units_smul, Cochain.δ_leftUnshift _ m (by omega) n 0 (by omega), smul_smul,
        Int.units_mul_self, one_smul]
  have : z.1 = (Cochain.ofHom (hm z)).leftUnshift n (by omega) := by simp [hm]
  rw [this, hw]; simp

/-- composite with the first projection of the cone -/
private def zfst {g : E ⟶ E'} (z : Cocycle x (mappingCone g) n) : Cocycle x E (n + 1) :=
  z.comp (mappingCone.fst g) rfl

private def sg (n : ℤ) : ℤˣ :=
  (-n * 0 + -n * (-n - 1) / 2).negOnePow * (-(n + 1) * 0 + -(n + 1) * (-(n + 1) - 1) /
      2).negOnePow * (-1)

omit [HasDerivedCategory.{t} 𝒞] in
private theorem hm_zfst {g : E ⟶ E'} (z : Cocycle x (mappingCone g) n) :
    (CategoryTheory.shiftFunctorAdd' (CochainComplex 𝒞 ℤ) (-(n + 1)) 1 (-n) (by omega)).hom.app x ≫
      (hm (zfst z))⟦(1 : ℤ)⟧' = sg n • hm z ≫ (mappingCone.triangle g).mor₃ := by
  ext i
  have k {F : CochainComplex 𝒞 ℤ} (w : Cochain x F n) :=
    w.leftShift_v (-n) 0 (by omega) i i (add_zero i) (i - n) (by omega)
  have k' {F : CochainComplex 𝒞 ℤ} (w : Cochain x F (n + 1)) :=
    w.leftShift_v (-(n + 1)) 0 (by omega) (i + 1) (i + 1) (add_zero _) (i - n) (by omega)
  have e := Cochain.comp_v z.1 (mappingCone.fst g).1 (rfl : n + 1 = n + 1) (i - n) i (i + 1) (by
      omega) rfl
  simp only [CochainComplex.shiftFunctor_obj_X', Functor.comp_obj, hm, zfst,
    HomologicalComplex.comp_f, CochainComplex.shiftFunctorAdd'_hom_app_f',
    CochainComplex.shiftFunctor_map_f', Cocycle.homOf_f, Cocycle.leftShift_coe, Cocycle.comp_coe,
    k', CochainComplex.shiftFunctor_obj_X, neg_add_rev, Int.reduceNeg, mul_zero, zero_add,
    CochainComplex.shiftFunctorObjXIso, e, Linear.comp_units_smul,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Category.id_comp, mappingCone.triangle, Triangle.mk_obj₁, sg, neg_mul, mul_neg,
    mul_one, Triangle.mk_mor₃, Units.neg_smul, HomologicalComplex.neg_f_apply,
    HomologicalComplex.units_smul_f_apply, k, Cocycle.rightShift_coe, Cocycle.coe_neg,
    Cochain.rightShift_neg, Cochain.neg_v, Preadditive.comp_neg, Linear.units_smul_comp, smul_neg,
    smul_smul, neg_neg]
  rw [mul_right_comm, Int.units_mul_self, one_mul,
    Cochain.rightShift_v _ 1 0 (zero_add 1) i i (add_zero i) (i + 1) rfl]
  simp

private theorem th_zfst {g : E ⟶ E'} (z : Cocycle x (mappingCone g) n) :
    DerivedCategory.Q.map ((CategoryTheory.shiftFunctorAdd' (CochainComplex 𝒞 ℤ) (-(n + 1)) 1 (-n)
      (by omega)).hom.app x) ≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app _ ≫
      (th (zfst z))⟦(1 : ℤ)⟧' = sg n • th z ≫
        (DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle g)).mor₃ := by
  have h1 := (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.naturality (hm (zfst z))
  have h2 := congrArg (fun f => DerivedCategory.Q.map f ≫
    (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app _) (hm_zfst z)
  simp only [Functor.map_comp, Category.assoc] at h2
  dsimp only [Functor.comp_map] at h1
  rw [h1] at h2
  refine h2.trans ?_
  rw [Units.smul_def, Functor.map_zsmul, Preadditive.zsmul_comp, ← Units.smul_def]
  simp [th]

private theorem th_zfst_eq_zero {g : E ⟶ E'} (z : Cocycle x (mappingCone g) n) (h : th z = 0) :
    th (zfst z) = 0 := by
  have h1 := th_zfst z
  rw [h, zero_comp, smul_zero, ← Category.assoc] at h1
  apply (CategoryTheory.shiftFunctor (DerivedCategory 𝒞) (1 : ℤ)).map_injective
  rw [Functor.map_zero]
  exact (cancel_epi (DerivedCategory.Q.map ((CategoryTheory.shiftFunctorAdd' (CochainComplex 𝒞 ℤ)
    (-(n + 1)) 1 (-n) (by omega)).hom.app x) ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app _)).1 (h1.trans comp_zero.symm)

private theorem exact_mid {g : E ⟶ E'} {X : DerivedCategory 𝒞} (f : X ⟶ DerivedCategory.Q.obj E')
    (h : f ≫ DerivedCategory.Q.map (mappingCone.inr g) = 0) :
    ∃ h, f = h ≫ DerivedCategory.Q.map g :=
  Triangle.coyoneda_exact₂ _ (DerivedCategory.mappingCone_triangle_distinguished g) f h

private theorem exact_right (g : E ⟶ E')
    (f : DerivedCategory.Q.obj (x⟦-n⟧) ⟶ DerivedCategory.Q.obj (mappingCone g)) :
    ∃ f' : DerivedCategory.Q.obj (x⟦-(n + 1)⟧) ⟶ DerivedCategory.Q.obj E,
      f' ≫ DerivedCategory.Q.map g = 0 ∧ ∀ z : Cocycle x (mappingCone g) n, th (zfst z) = f' →
        ∃ h, f - th z = h ≫ DerivedCategory.Q.map (mappingCone.inr g) := by
  let σ := DerivedCategory.Q.map ((CategoryTheory.shiftFunctorAdd' (CochainComplex 𝒞 ℤ)
    (-(n + 1)) 1 (-n) (by omega)).hom.app x) ≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app _
  obtain ⟨f', hf'⟩ := (CategoryTheory.shiftFunctor (DerivedCategory 𝒞) (1 : ℤ)).map_surjective
    (inv σ ≫ (sg n • f ≫ (DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle g)).mor₃))
  refine ⟨f', ?_, fun z hz => ?_⟩
  · apply (CategoryTheory.shiftFunctor (DerivedCategory 𝒞) (1 : ℤ)).map_injective
    rw [Functor.map_zero, Functor.map_comp, hf']
    have := comp_distTriang_mor_zero₃₁ _ (DerivedCategory.mappingCone_triangle_distinguished g)
    dsimp only [Functor.mapTriangle_obj, Triangle.mk_mor₁, Triangle.mk_mor₃,
      mappingCone.triangle_mor₁] at this ⊢
    rw [Category.assoc, Linear.units_smul_comp, Category.assoc, this]
    simp
  · obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₃ _
      (DerivedCategory.mappingCone_triangle_distinguished g) (f - th z) (by
        have h1 := th_zfst z
        rw [hz, hf', ← Category.assoc, IsIso.hom_inv_id_assoc σ] at h1
        rw [Preadditive.sub_comp, sub_eq_zero]
        exact (smul_left_cancel _ h1))
    exact ⟨h, hh⟩

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex Pretriangulated
open MathlibExt.DGSource
universe w v u t

section Cone
variable {k : Type w} [Ring k] {K L : CochainComplex (ModuleCat.{v} k) ℤ} (φ : K ⟶ L) (n : ℤ)

private def cfst : (mappingCone φ).X n →ₗ[k] K.X (n + 1) := ((mappingCone.fst φ).1.v n (n + 1)
    rfl).hom
private def csnd : (mappingCone φ).X n →ₗ[k] L.X n := ((mappingCone.snd φ).v n n (add_zero n)).hom
private def cinl : K.X (n + 1) →ₗ[k] (mappingCone φ).X n := ((mappingCone.inl φ).v (n + 1) n (by
    omega)).hom
private def cinr : L.X n →ₗ[k] (mappingCone φ).X n := ((mappingCone.inr φ).f n).hom

private theorem el {X Y : ModuleCat.{v} k} {f g : X ⟶ Y} (h : f = g) (x : X) : f.hom x = g.hom x
    := by rw [h]

@[simp] private theorem cfst_cinl (a) : cfst φ n (cinl φ n a) = a :=
  el (mappingCone.inl_v_fst_v φ (n + 1) n (by omega)) a
@[simp] private theorem csnd_cinl (a) : csnd φ n (cinl φ n a) = 0 :=
  el (mappingCone.inl_v_snd_v φ (n + 1) n (by omega)) a
@[simp] private theorem cfst_cinr (a) : cfst φ n (cinr φ n a) = 0 :=
  el (mappingCone.inr_f_fst_v φ n (n + 1) rfl) a
@[simp] private theorem csnd_cinr (a) : csnd φ n (cinr φ n a) = a :=
  el (mappingCone.inr_f_snd_v φ n) a
private theorem cone_eq (z) : z = cinl φ n (cfst φ n z) + cinr φ n (csnd φ n z) :=
  (el (mappingCone.id_X φ n (n + 1) rfl) z).symm
private theorem cone_ext {z z'} (h1 : cfst φ n z = cfst φ n z') (h2 : csnd φ n z = csnd φ n z') :
    z = z' := by
  rw [cone_eq φ n z, cone_eq φ n z', h1, h2]
@[simp] private theorem cfst_d (z) : cfst φ (n + 1) ((mappingCone φ).d n (n + 1) z) = - K.d (n + 1)
    (n + 1 + 1) (cfst φ n z) :=
  el (mappingCone.d_fst_v φ n (n + 1) (n + 1 + 1) rfl rfl) z
@[simp] private theorem csnd_d (z) : csnd φ (n + 1) ((mappingCone φ).d n (n + 1) z) =
    φ.f (n + 1) (cfst φ n z) + L.d n (n + 1) (csnd φ n z) :=
  el (mappingCone.d_snd_v φ n (n + 1) rfl) z
end Cone

variable {k : Type w} [Ring k]
variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear k 𝒞]
variable {x E E' : CochainComplex 𝒞 ℤ} {X Y : CochainComplex (ModuleCat.{v} k) ℤ}

/-- value of a map to a Hom complex -/
private def vl (α : X ⟶ linearHomComplex k x E) (n : ℤ) : X.X n →ₗ[k] Cochain x E n := (α.f n).hom

private theorem vl_d (α : X ⟶ linearHomComplex k x E) (n : ℤ) (z : X.X n) :
    vl α (n + 1) (X.d n (n + 1) z) = δ n (n + 1) (vl α n z) := (el (α.comm n (n + 1)) z).symm

@[simp] private theorem dd (n : ℤ) (z : X.X n) : X.d (n + 1) (n + 1 + 1) (X.d n (n + 1) z) = 0 :=
  el (X.d_comp_d n (n + 1) (n + 1 + 1)) z

private theorem fd (f : X ⟶ Y) (n : ℤ) (z : X.X n) : f.f (n + 1) (X.d n (n + 1) z) = Y.d n (n + 1)
    (f.f
    n z) :=
  (el (f.comm n (n + 1)) z).symm

private def ct (α : X ⟶ linearHomComplex k x E) (n : ℤ) (z : X.X n) (hz : X.d n (n + 1) z = 0) :
    Cocycle x E n := Cocycle.mk (vl α n z) (n + 1) rfl (by rw [← vl_d, hz, map_zero])

variable [HasDerivedCategory.{t} 𝒞]

private def tz (α : X ⟶ linearHomComplex k x E) (n : ℤ) (z : X.X n) (hz : X.d n (n + 1) z = 0) :
    DerivedCategory.Q.obj (x⟦-n⟧) ⟶ DerivedCategory.Q.obj E := th (ct α n z hz)

private theorem tz_add (α : X ⟶ linearHomComplex k x E) (n : ℤ) (z z' : X.X n) (hz : X.d n (n + 1) z
    = 0)
    (hz' : X.d n (n + 1) z' = 0) (h) : tz α n (z + z') h = tz α n z hz + tz α n z' hz' := by
  rw [tz, tz, tz, ← th_add]; congr 1; ext1; exact map_add _ _ _

private theorem tz_sub (α : X ⟶ linearHomComplex k x E) (n : ℤ) (z z' : X.X n) (hz : X.d n (n + 1) z
    = 0)
    (hz' : X.d n (n + 1) z' = 0) (h) : tz α n (z - z') h = tz α n z hz - tz α n z' hz' := by
  rw [tz, tz, tz, ← th_sub]; congr 1; ext1; exact map_sub _ _ _

private theorem tz_d (α : X ⟶ linearHomComplex k x E) (n : ℤ) (y : X.X n) (h) :
    tz α (n + 1) (X.d n (n + 1) y) h = 0 :=
  th_eq_zero_of_boundary _ n (vl α n y) rfl (vl_d α n y).symm

private theorem tz_comp (φ : X ⟶ Y) (g : E ⟶ E') (α : X ⟶ linearHomComplex k x E)
    (β : Y ⟶ linearHomComplex k x E') (hc : φ ≫ β = α ≫ linearHomComplexPostcomp k x g)
    (n : ℤ) (z : X.X n) (hz : X.d n (n + 1) z = 0) (hz') :
    tz β n (φ.f n z) hz' = tz α n z hz ≫ DerivedCategory.Q.map g := by
  rw [tz, tz, ← th_postcomp]; congr 1; ext1
  exact (el (congrArg (fun f => f.f n) hc) z).trans
    (linearHomComplexPostcomp_f_apply (R := k) x g n (vl α n z))

/-- the comparison map is bijective on cohomology -/
private structure GoodAt (α : X ⟶ linearHomComplex k x E) : Prop where
  surj : ∀ (n : ℤ) (f : DerivedCategory.Q.obj (x⟦-n⟧) ⟶ DerivedCategory.Q.obj E),
    ∃ z hz, tz α n z hz = f
  inj : ∀ (n : ℤ) z hz, tz α (n + 1) z hz = 0 → ∃ y, X.d n (n + 1) y = z

private theorem goodAt_cone (φ : X ⟶ Y) (g : E ⟶ E') (α : X ⟶ linearHomComplex k x E)
    (β : Y ⟶ linearHomComplex k x E') (hc : φ ≫ β = α ≫ linearHomComplexPostcomp k x g)
    (γ : mappingCone φ ⟶ linearHomComplex k x (mappingCone g))
    (hγ : ∀ n z, vl γ n z = (vl α (n + 1) (cfst φ n z)).comp (mappingCone.inl g) (by omega) +
      (vl β n (csnd φ n z)).comp (Cochain.ofHom (mappingCone.inr g)) (add_zero n))
    (hα : GoodAt α) (hβ : GoodAt β) : GoodAt γ := by
  have F (n : ℤ) (z : (mappingCone φ).X n) (hz : (mappingCone φ).d n (n + 1) z = 0) (hu) :
      th (zfst (ct γ n z hz)) = tz α (n + 1) (cfst φ n z) hu := by
    rw [tz]; congr 1; ext1
    change (vl γ n z).comp (mappingCone.fst g).1 rfl = vl α (n + 1) (cfst φ n z)
    rw [hγ, Cochain.add_comp]
    ext p q hpq
    rw [Cochain.add_v, Cochain.comp_v _ _ rfl p (p + n) q rfl (by omega),
      Cochain.comp_v _ _ rfl p (p + n) q rfl (by omega),
      Cochain.comp_v _ _ _ p q (p + n) hpq (by omega)]
    obtain rfl : q = p + n + 1 := by omega
    simp
  have I (n : ℤ) (z : Y.X n) (hz) (hz') : tz γ n (cinr φ n z) hz' = tz β n z hz ≫
      DerivedCategory.Q.map (mappingCone.inr g) := by
    rw [tz, tz, ← th_postcomp]; congr 1; ext1
    change vl γ n _ = (vl β n z).comp (Cochain.ofHom (mappingCone.inr g)) (add_zero n)
    rw [hγ]; simp
  constructor
  · intro n f
    obtain ⟨f', hf', H⟩ := exact_right g f
    obtain ⟨u, hu, rfl⟩ := hα.surj _ f'
    have hu' : Y.d (n + 1) (n + 1 + 1) (φ.f (n + 1) u) = 0 := by rw [← fd, hu, map_zero]
    obtain ⟨v, hv⟩ := hβ.inj n _ hu' (by rw [tz_comp φ g α β hc _ u hu, hf'])
    have hz : (mappingCone φ).d n (n + 1) (cinl φ n u - cinr φ n v) = 0 := by
      apply cone_ext <;> simp [hu, hv]
    obtain ⟨h, hh⟩ := H (ct γ n _ hz) (by
      rw [F n _ hz (by simpa using hu)]
      congr 1; simp)
    obtain ⟨w, hw, rfl⟩ := hβ.surj _ h
    have hw' : (mappingCone φ).d n (n + 1) (cinr φ n w) = 0 := by
      apply cone_ext <;> simp [hw]
    refine ⟨(cinl φ n u - cinr φ n v) + cinr φ n w, (by rw [map_add, hz, hw', add_zero]), ?_⟩
    rw [tz_add γ n _ _ hz hw', I n w hw, ← hh]
    exact add_sub_cancel _ _
  · intro n z hz h
    have hu : X.d (n + 1 + 1) (n + 1 + 1 + 1) (cfst φ (n + 1) z) = 0 := by
      have := congrArg (cfst φ _) hz
      rwa [cfst_d, map_zero, neg_eq_zero] at this
    have hv := congrArg (csnd φ _) hz
    rw [csnd_d, map_zero] at hv
    obtain ⟨s, hs⟩ := hα.inj _ _ hu (by rw [← F _ z hz]; exact th_zfst_eq_zero _ h)
    have hv' : Y.d (n + 1) (n + 1 + 1) (csnd φ (n + 1) z + φ.f (n + 1) s) = 0 := by
      rw [map_add, ← fd, hs]; exact (add_comm _ _).trans hv
    have e : cinr φ (n + 1) (csnd φ (n + 1) z + φ.f (n + 1) s) =
        z + (mappingCone φ).d n (n + 1) (cinl φ n s) := by
      apply cone_ext <;> simp [hs]
    have h1 : tz β (n + 1) _ hv' ≫ DerivedCategory.Q.map (mappingCone.inr g) = 0 := by
      rw [← I _ _ hv' (by rw [e, map_add, hz, dd, add_zero])]
      simp only [e]
      rw [tz_add γ _ _ _ hz (dd _ _), tz_d, h, add_zero]
    obtain ⟨h2, hh⟩ := exact_mid _ h1
    obtain ⟨w, hw, rfl⟩ := hα.surj _ h2
    have hw' : Y.d (n + 1) (n + 1 + 1) (φ.f (n + 1) w) = 0 := by rw [← fd, hw, map_zero]
    obtain ⟨r, hr⟩ := hβ.inj n (csnd φ (n + 1) z + φ.f (n + 1) s - φ.f (n + 1) w) (by rw [map_sub,
        hv',
        hw', sub_zero]) (by
      rw [tz_sub β _ _ _ hv' hw', hh, tz_comp φ g α β hc _ w hw, sub_self])
    refine ⟨cinl φ n (w - s) + cinr φ n r, ?_⟩
    apply cone_ext <;> simp [hs, hw, hr]

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex Pretriangulated
open MathlibExt.DGSource
universe w v u t s

section Sum
variable {k : Type w} [Ring k] {A : Type s} {X : A → CochainComplex (ModuleCat.{v} k) ℤ}
  {T : CochainComplex (ModuleCat.{v} k) ℤ} (ι : ∀ a, X a ⟶ T) (hT : IsColimit (Cofan.mk T ι))

open Classical in
private def sπ (b : A) : T ⟶ X b := Cofan.IsColimit.desc hT
  (fun a => if h : a = b then eqToHom (by rw [h]) else 0)

@[reassoc] private theorem ι_sπ_self (b : A) : ι b ≫ sπ ι hT b = 𝟙 _ := by
  classical
  have := Cofan.IsColimit.fac hT
    (fun a => if h : a = b then eqToHom (by rw [h]) else 0 : ∀ a, X a ⟶ X b) b
  exact this.trans (by simp)

@[reassoc] private theorem ι_sπ_ne (a b : A) (h : a ≠ b) : ι a ≫ sπ ι hT b = 0 := by
  classical
  have := Cofan.IsColimit.fac hT
    (fun a => if h : a = b then eqToHom (by rw [h]) else 0 : ∀ a, X a ⟶ X b) a
  exact this.trans (by simp [h])

set_option synthInstance.maxHeartbeats 400000 in
-- the coproduct and shift instances on complexes of modules are found after a long search
include hT in
private theorem sum_finite [HasColimitsOfShape (Discrete A) (ModuleCat.{v} k)] (n : ℤ) (u : T.X n) :
    ∃ s : Finset A, u = ∑ a ∈ s, (ι a).f n ((sπ ι hT a).f n u) := by
  classical
  let S : Submodule k (T.X n) :=
    { carrier := {u | ∃ s : Finset A, ∀ t : Finset A, s ⊆ t →
        u = ∑ a ∈ t, (ι a).f n ((sπ ι hT a).f n u)}
      zero_mem' := ⟨∅, fun t _ => by simp⟩
      add_mem' := by
        rintro a b ⟨s, hs⟩ ⟨s', hs'⟩
        refine ⟨s ∪ s', fun t ht => ?_⟩
        simp only [map_add, Finset.sum_add_distrib]
        rw [← hs t (Finset.union_subset_left ht), ← hs' t (Finset.union_subset_right ht)]
      smul_mem' := by
        rintro c a ⟨s, hs⟩
        refine ⟨s, fun t ht => ?_⟩
        simp only [map_smul, ← Finset.smul_sum]
        rw [← hs t ht] }
  have hS : S.mkQ = 0 := by
    have hc := isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{v} k) (.up ℤ) n) hT
    have : ModuleCat.ofHom S.mkQ = 0 := by
      refine hc.hom_ext fun ⟨a⟩ => ?_
      ext y
      change S.mkQ ((ι a).f n y) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨{a}, fun t ht => ?_⟩
      rw [Finset.sum_eq_single a]
      · exact (congrArg _ (el (congrArg (fun f => f.f n) (ι_sπ_self ι hT a)) y)).symm
      · intro b _ hb
        rw [show (sπ ι hT b).f n ((ι a).f n y) = 0 from
          el (congrArg (fun f => f.f n) (ι_sπ_ne ι hT a b hb.symm)) y, map_zero]
      · intro h; exact absurd (ht (by simp)) h
    exact congrArg ModuleCat.Hom.hom this
  obtain ⟨s, hs⟩ : u ∈ S := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hS]; rfl
  exact ⟨s, hs s le_rfl⟩
end Sum

variable {k : Type w} [Ring k]
variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear k 𝒞]
variable {x E E' : CochainComplex 𝒞 ℤ} {X Y : CochainComplex (ModuleCat.{v} k) ℤ}
variable [HasDerivedCategory.{t} 𝒞]

private theorem goodAt_sum {A : Type s} {X : A → CochainComplex (ModuleCat.{v} k) ℤ}
    [HasColimitsOfShape (Discrete A) (ModuleCat.{v} k)]
    {T : CochainComplex (ModuleCat.{v} k) ℤ} (ι : ∀ a, X a ⟶ T) (hT : IsColimit (Cofan.mk T ι))
    (K : A → CochainComplex 𝒞 ℤ) [HasCoproduct K]
    (α : ∀ a, X a ⟶ linearHomComplex k x (K a)) (β : T ⟶ linearHomComplex k x (∐ K))
    (hc : ∀ a, ι a ≫ β = α a ≫ linearHomComplexPostcomp k x (Sigma.ι K a))
    (hα : ∀ a, GoodAt (α a))
    (hK : ∀ (n : ℤ) (f : DerivedCategory.Q.obj (x⟦-n⟧) ⟶ DerivedCategory.Q.obj (∐ K)),
        ∃ (s : Finset A) (h : ∀ a, DerivedCategory.Q.obj (x⟦-n⟧) ⟶ DerivedCategory.Q.obj (K a)),
          f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a)) : GoodAt β := by
  classical
  constructor
  · intro n f
    obtain ⟨s, h, rfl⟩ := hK n f
    choose z hz hzh using fun a => (hα a).surj n (h a)
    have hz' (a) : T.d n (n + 1) ((ι a).f n (z a)) = 0 := by rw [← fd, hz, map_zero]
    induction s using Finset.induction_on with
    | empty => exact ⟨0, map_zero _, by
        rw [Finset.sum_empty, tz, ← th_zero]; congr 1; ext1; exact map_zero _⟩
    | insert a s ha ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨(ι a).f n (z a) + y, by rw [map_add, hz', hy, add_zero], ?_⟩
      rw [tz_add β n _ _ (hz' a) hy, tz_comp (ι a) _ (α a) β (hc a) n _ (hz a), hzh, hy',
        Finset.sum_insert ha]
  · intro n z hz h
    obtain ⟨s, hs⟩ := sum_finite ι hT (n + 1) z
    let π (b : A) : ∐ K ⟶ K b := Sigma.desc (fun a => if h : a = b then eqToHom (by rw [h]) else 0)
    have hπ (b : A) : sπ ι hT b ≫ α b = β ≫ linearHomComplexPostcomp k x (π b) := by
      refine Cofan.IsColimit.hom_ext hT _ _ fun a => ?_
      change ι a ≫ _ = ι a ≫ _
      rw [reassoc_of% (hc a), ← linearHomComplexPostcomp_comp]
      by_cases hab : a = b
      · subst hab
        rw [ι_sπ_self_assoc]
        simp [π]
      · rw [ι_sπ_ne_assoc _ _ _ _ hab, zero_comp]
        simp only [π, Sigma.ι_comp_desc, hab, dite_false]
        ext n y
        exact ((linearHomComplexPostcomp_f_apply (R := k) x 0 n (vl (α a) n _)).trans (by
            simp)).symm
    have hz' (a) : (X a).d (n + 1) (n + 1 + 1) ((sπ ι hT a).f (n + 1) z) = 0 := by rw [← fd, hz,
        map_zero]
    choose y hy using fun a => (hα a).inj n _ (hz' a) (by
      rw [tz_comp _ _ _ _ (hπ a) (n + 1) z hz, h, zero_comp])
    refine ⟨∑ a ∈ s, (ι a).f n (y a), ?_⟩
    rw [map_sum]
    conv_rhs => rw [hs]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← fd, hy]

/-- a K-injective target: the comparison is a quasi-isomorphism -/
private theorem quasiIso_of_goodAt [E'.IsKInjective] (α : X ⟶ linearHomComplex k x E) (hα : GoodAt
    α)
    (j : E ⟶ E') [QuasiIso j] (n : ℤ) :
    (∀ z : Cochain x E' n, δ n (n + 1) z = 0 → ∃ (y : X.X n) (m : ℤ) (r : Cochain x E' m),
      X.d n (n + 1) y = 0 ∧ m + 1 = n ∧
      z - vl (α ≫ linearHomComplexPostcomp k x j) n y = δ m n r) ∧
    (∀ (y : X.X (n + 1)) (r : Cochain x E' n), X.d (n + 1) (n + 1 + 1) y = 0 →
      vl (α ≫ linearHomComplexPostcomp k x j) (n + 1) y = δ n (n + 1) r → ∃ y', X.d n (n + 1) y' =
          y) :=
          by
  constructor
  · intro z hz
    obtain ⟨y, hy, h⟩ := hα.surj n (th (Cocycle.mk z (n + 1) rfl hz) ≫ inv (DerivedCategory.Q.map
        j))
    have h2 := tz_comp (𝟙 X) j α (α ≫ linearHomComplexPostcomp k x j) (by simp) n y hy hy
    rw [h, Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h2
    obtain ⟨r, hr⟩ := boundary_of_th_eq_zero (Cocycle.mk z (n + 1) rfl hz -
      ct (α ≫ linearHomComplexPostcomp k x j) n y hy) (by rw [th_sub]; exact sub_eq_zero.2 h2.symm)
      (n-1) (by omega)
    exact ⟨y, n-1, r, hy, by omega, hr.symm⟩
  · intro y r hy h
    refine hα.inj n y hy ?_
    have h2 := tz_comp (𝟙 X) j α (α ≫ linearHomComplexPostcomp k x j) (by simp) (n + 1) y hy hy
    rw [show tz (α ≫ linearHomComplexPostcomp k x j) (n + 1) ((𝟙 X : X ⟶ X).f (n + 1) y) hy = 0 from
      th_eq_zero_of_boundary _ n r rfl h.symm] at h2
    exact (cancel_mono (DerivedCategory.Q.map j)).1 (h2.symm.trans zero_comp.symm)

private theorem goodAt_id [E.IsKInjective] : GoodAt (𝟙 (linearHomComplex k x E)) := by
  constructor
  · intro n f
    obtain ⟨z, rfl⟩ := exists_th_eq f
    exact ⟨z.1, z.δ_eq_zero (n + 1), rfl⟩
  · intro n z hz h
    obtain ⟨y, hy⟩ := boundary_of_th_eq_zero _ h n rfl
    exact ⟨y, hy⟩

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
    MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
universe u t

section Gen
variable {k : Type u} [CommRing k] {C : DGCat k} {M N L : RightModule k C}

/-- fibre -/
private abbrev Fb (M : RightModule k C) (x : C) : Cochains k := M.toEnrichedFunctor.obj (op x)

/-- action of a homogeneous morphism `y ⟶ x` -/
private def act (M : RightModule k C) {x y : C} {q : ℤ} (a : DGHom k q y x) (i j : ℤ) (h : i + q =
    j) :
    (Fb M x).X i →ₗ[k] (Fb M y).X j :=
  ((M.toEnrichedFunctor.dgMap q (X := op x) (Y := op y) a : Cochain _ _ q).v i j h).hom

/-- component -/
private abbrev cp (f : M ⟶ N) (x : C) : Fb M x ⟶ Fb N x := moduleComponent f (op x)

private theorem cp_act (f : M ⟶ N) {x y : C} {q : ℤ} (a : DGHom k q y x) (i j : ℤ) (h : i + q = j)
    (z : (Fb M x).X i) : (cp f y).f j (act M a i j h z) = act N a i j h ((cp f x).f i z) :=
  el (moduleComponent_dgMap f (x := op x) (y := op y) a i j h) z

private theorem cp_comp (f : M ⟶ N) (g : N ⟶ L) (x : C) : cp (f ≫ g) x = cp f x ≫ cp g x :=
  moduleComponent_comp f g _

private theorem cp_id (x : C) : cp (𝟙 M) x = 𝟙 _ := (moduleEvaluationFunctor (op x)).map_id M

private theorem hom_ext_cp {f g : M ⟶ N} (h : ∀ x, cp f x = cp g x) : f = g :=
  DGNatTrans.ext_dgApp fun ⟨x⟩ => Cochain.ext₀ _ _ fun i => congrArg (fun φ => φ.f i) (h x)

/-- constructor -/
private def mkHom (f : ∀ x : C, Fb M x ⟶ Fb N x)
    (hf : ∀ (x y : C) (q : ℤ) (a : DGHom k q y x) (i j : ℤ) (h : i + q = j) (z : (Fb M x).X i),
      (f y).f j (act M a i j h z) = act N a i j h ((f x).f i z)) : M ⟶ N :=
  DGNatTrans.ofDGApp (fun x => (Cochain.ofHom (f x.unop) : DGHom k 0 _ _))
    (fun _ => (mem_dgCycles k).2 ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _)))
    (fun {x y} q a => by
      refine Cochain.ext _ _ fun i j h => ?_
      rw [dgComp_v k _ _ (add_zero q) i j j h (add_zero j),
        dgComp_v k _ _ (zero_add q) i i j (add_zero i) h]
      simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_v]
      ext z
      exact hf x.unop y.unop q a i j h z)

private theorem cp_mkHom (f : ∀ x : C, Fb M x ⟶ Fb N x) (hf : ∀ (x y : C) (q : ℤ) (a : DGHom k q y
    x)
    (i j : ℤ) (h : i + q = j) (z : (Fb M x).X i),
      (f y).f j (act M a i j h z) = act N a i j h ((f x).f i z)) (x : C) :
    cp (mkHom f hf) x = f x := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  change ((mkHom f hf).dgApp (op x) : Cochain _ _ 0).v i i _ = _
  rw [mkHom, DGNatTrans.dgApp_ofDGApp]
  · exact Cochain.ofHom_v _ _
  · intro X Y q a
    refine Cochain.ext _ _ fun i j h => ?_
    rw [dgComp_v k _ _ (add_zero q) i j j h (add_zero j),
      dgComp_v k _ _ (zero_add q) i i j (add_zero i) h]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_v]
    ext z
    exact hf X.unop Y.unop q a i j h z

private theorem act_sub (a a' : M ⟶ N) (x : C) (n) (z : (Fb M x).X n) :
    (cp a x - cp a' x).f n z = (cp a x).f n z - (cp a' x).f n z := rfl

/-- difference -/
private def subHom (f g : M ⟶ N) : M ⟶ N := mkHom (fun x => cp f x - cp g x) (by
  intro x y q a i j h z
  rw [act_sub, act_sub, cp_act, cp_act, map_sub])

private theorem cp_subHom (f g : M ⟶ N) (x : C) : cp (subHom f g) x = cp f x - cp g x := cp_mkHom
    _ _ _

/-- chain map from its components -/
private def mkMap {X Y : Cochains k} (f : ∀ n, X.X n →ₗ[k] Y.X n)
    (h : ∀ n z, f (n + 1) (X.d n (n + 1) z) = Y.d n (n + 1) (f n z)) : X ⟶ Y where
  f n := ModuleCat.ofHom (f n)
  comm' := by
    rintro i _ rfl
    ext z
    exact (h i z).symm

private theorem smul_v {F G : Cochains k} (e : ℤˣ) {i j : ℤ} (f : F.X i ⟶ G.X j) (z : F.X i) :
    (e • f).hom z = e • f.hom z := rfl

private theorem cfst_act (φ : M ⟶ N) {x y : C} {q : ℤ} (a : DGHom k q y x) (i j : ℤ) (h : i + q = j)
    (z : (Fb (coneModule φ) x).X i) :
    cfst (cp φ y) j (act (coneModule φ) a i j h z) =
      q.negOnePow • act M a (i + 1) (j + 1) (by omega) (cfst (cp φ x) i z) := by
  have e := coneModule_dgMap_v φ (op x) (op y) q i j h a
  have e2 := congrArg (fun f => f ≫ (mappingCone.fst (moduleComponent φ (op y))).1.v j (j + 1)
      rfl) e
  simp only [coneAction, Preadditive.add_comp, Category.assoc, mappingCone.inl_v_fst_v,
    mappingCone.inr_f_fst_v, comp_zero, add_zero, Category.comp_id, Linear.units_smul_comp] at e2
  exact el e2 z

private theorem csnd_act (φ : M ⟶ N) {x y : C} {q : ℤ} (a : DGHom k q y x) (i j : ℤ) (h : i + q = j)
    (z : (Fb (coneModule φ) x).X i) :
    csnd (cp φ y) j (act (coneModule φ) a i j h z) = act N a i j h (csnd (cp φ x) i z) := by
  have e := coneModule_dgMap_v φ (op x) (op y) q i j h a
  have e2 := congrArg (fun f => f ≫ (mappingCone.snd (moduleComponent φ (op y))).v j j (add_zero
      _)) e
  simp only [coneAction, Preadditive.add_comp, Category.assoc, mappingCone.inl_v_snd_v,
    mappingCone.inr_f_snd_v, comp_zero, zero_add, Category.comp_id, Linear.units_smul_comp,
    smul_zero] at e2
  exact el e2 z

/-- maps out of the cone of a map with zero composite -/
private def desc₀ (φ : M ⟶ N) (g : N ⟶ L) (h : ∀ x n z, (cp g x).f n ((cp φ x).f n z) = 0) :
    coneModule φ ⟶ L :=
  mkHom (fun x => mkMap (X := Fb (coneModule φ) x)
      (fun n => ((cp g x).f n).hom ∘ₗ csnd (cp φ x) n) (fun n z => by
        refine (congrArg ((cp g x).f (n + 1)) (csnd_d (cp φ x) n z)).trans ?_
        rw [map_add, h, zero_add, fd]; rfl)) (by
    intro x y q a i j e z
    exact (congrArg ((cp g y).f j) (csnd_act φ a i j e z)).trans (cp_act g a i j e _))

private theorem cp_desc₀ (φ : M ⟶ N) (g : N ⟶ L) (h) (x : C) (n : ℤ) (z) :
    (cp (desc₀ φ g h) x).f n z = (cp g x).f n (csnd (cp φ x) n z) := by
  rw [desc₀, cp_mkHom]; rfl

private theorem cp_incl (φ : M ⟶ N) (x : C) : cp (coneInclusion φ) x = mappingCone.inr (cp φ x) :=
    by
  ext1 i
  rw [MathlibExt.CategoryTheory.DGModuleAcyclicHom.moduleComponent_f_eq,
    MathlibExt.CategoryTheory.DGModuleAcyclicHom.coneInclusion_v]

end Gen

section AllPerfectTestsYoneda
variable {k : Type (u + 1)} [CommRing k] {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
  [Linear k 𝒞]

/-- The full DG category of the complexes satisfying `p`. -/
private abbrev fullDG (k : Type (u + 1)) [CommRing k] [Linear k 𝒞]
    (p : CochainComplex 𝒞 ℤ → Prop) : DGCat k :=
  DGCat.of k (DGFullSubcategory (C := CochainComplex 𝒞 ℤ) p)

/-- Its inclusion in the DG category of all complexes. -/
private def fullDGι (p : CochainComplex 𝒞 ℤ → Prop) :
    fullDG k p ⟶ DGCat.of k (CochainComplex 𝒞 ℤ) where
  obj K := K.obj
  map _ _ := 𝟙 _

/-- The right module `x ↦ Hom(x, E)` over the full DG category of the complexes satisfying `p`. -/
private def yon (p : CochainComplex 𝒞 ℤ → Prop) (E : CochainComplex 𝒞 ℤ) : RightModule k (fullDG k
    p) :=
  restrictModule (fullDGι p) ((dgYoneda k).obj E)

variable {p : CochainComplex 𝒞 ℤ → Prop} {E E' : CochainComplex 𝒞 ℤ}

private theorem act_yon {x y : fullDG k p} {q : ℤ} (a : DGHom k q y x) (i j : ℤ) (h : i + q = j)
    (z : Cochain x.obj E i) : (act (yon (k := k) p E) a i j h z : Cochain y.obj E j) =
      (q * i).negOnePow • Cochain.comp (a : Cochain y.obj x.obj q) z (by omega) := by
  have : act (yon (k := k) p E) a i j h z =
      dgComp k (X := y.obj) (Y := x.obj) (Z := E) (a : DGHom k q y.obj x.obj) z (by omega) := by
    have e : (fullDGι (k := k) p).dgMap q a = (a : DGHom k q y.obj x.obj) := by
      rw [EnrichedFunctor.dgMap_apply]; rfl
    have e2 := dgPrecomp_v k (C := CochainComplex 𝒞 ℤ) E (Y := x.obj) (Z := y.obj) a i j h z
    rw [← dgRepresentable_dgMap] at e2
    refine Eq.trans ?_ e2
    have e3 := EnrichedFunctor.op_dgMap (fullDGι (k := k) p) (X := op x) (Y := op y) q a
    rw [e] at e3
    have e4 := EnrichedFunctor.comp_dgMap (R := k) (F := EnrichedFunctor.op (V := Cochains k)
      (fullDGι (k := k) p)) (G := dgRepresentable k E) (X := op x) (Y := op y) (n := q) a
    exact congrArg (fun w : Cochain (dgHomComplex k x.obj E) (dgHomComplex k y.obj E) q =>
      (w.v i j h).hom z) (e4.trans (congrArg _ e3))
  rw [this, dgComp_linearHomComplex]

/-- functoriality -/
private def yonMap (p : CochainComplex 𝒞 ℤ → Prop) (g : E ⟶ E') : yon (k := k) p E ⟶ yon p E' :=
  mkHom (fun x => linearHomComplexPostcomp k x.obj g) (by
    intro x y q a i j h z
    refine (linearHomComplexPostcomp_f_apply (R := k) y.obj g j _).trans ?_
    refine Eq.trans ?_ (congrArg (act (yon p E') a i j h)
      (linearHomComplexPostcomp_f_apply (R := k) x.obj g i z)).symm
    rw [act_yon, act_yon, Cochain.units_smul_comp, Cochain.comp_assoc_of_third_is_zero_cochain])

private theorem cp_yonMap (g : E ⟶ E') (x : fullDG k p) :
    cp (yonMap (k := k) p g) x = linearHomComplexPostcomp k x.obj g := cp_mkHom _ _ _

/-- the cone comparison -/
private def coneYon {M N : RightModule k (fullDG k p)} (φ : M ⟶ N) (g : E ⟶ E') (α : M ⟶ yon p E)
    (β : N ⟶ yon p E') (hc : φ ≫ β = α ≫ yonMap p g) :
    coneModule φ ⟶ yon p (mappingCone g) :=
  mkHom (fun x => mkMap (X := Fb (coneModule φ) x) (Y := linearHomComplex k x.obj (mappingCone g))
    (fun n =>
      { toFun z := (vl (x := x.obj) (cp α x) (n + 1) (cfst (cp φ x) n z)).comp
            (mappingCone.inl g) (by omega) + (vl (x := x.obj) (cp β x) n (csnd (cp φ x) n z)).comp
            (Cochain.ofHom (mappingCone.inr g)) (add_zero n)
        map_add' := by intro z z'; simp only [map_add, Cochain.add_comp]; abel
        map_smul' := by intro c z; simp only [map_smul, Cochain.smul_comp, smul_add]; rfl })
    (by
      intro n z
      refine Eq.trans ?_ (linearHomComplex_d_hom_apply k x.obj (mappingCone g) n (n + 1) _).symm
      have h1 := el (congrArg (fun f => f.f (n + 1)) (congrArg (fun f => cp f x) hc))
        (cfst (cp φ x) n z)
      rw [cp_comp, cp_comp, cp_yonMap] at h1
      have h2 : vl (x := x.obj) (cp β x) (n + 1) ((cp φ x).f (n + 1) (cfst (cp φ x) n z)) =
        (vl (x := x.obj) (cp α x) (n + 1) (cfst (cp φ x) n z)).comp (Cochain.ofHom g)
          (add_zero _) := h1.trans (linearHomComplexPostcomp_f_apply (R := k) x.obj g (n + 1) _)
      change (vl (x := x.obj) (cp α x) (n + 1 + 1) (cfst (cp φ x) (n + 1)
          ((mappingCone (cp φ x)).d n (n + 1) z))).comp (mappingCone.inl g) _ +
        (vl (x := x.obj) (cp β x) (n + 1) (csnd (cp φ x) (n + 1)
          ((mappingCone (cp φ x)).d n (n + 1) z))).comp (Cochain.ofHom (mappingCone.inr g)) _ =
        δ n (n + 1) ((vl (x := x.obj) (cp α x) (n + 1) (cfst (cp φ x) n z)).comp
            (mappingCone.inl g) (by omega) + (vl (x := x.obj) (cp β x) n (csnd (cp φ x) n z)).comp
            (Cochain.ofHom (mappingCone.inr g)) (add_zero n))
      rw [cfst_d, csnd_d, map_neg, map_add, h2, vl_d, vl_d, δ_add, δ_comp_ofHom,
        δ_comp _ _ (by omega : n + 1 + -1 = n) (n + 1 + 1) 0 (n + 1) rfl rfl (by omega),
        mappingCone.δ_inl, Cochain.ofHom_comp]
      simp [Cochain.neg_comp, Cochain.add_comp]
      abel)) (by
    intro x y q a i j h z
    refine Eq.trans ?_ (act_yon a i j h _).symm
    change (vl (x := y.obj) (cp α y) (j + 1) (cfst (cp φ y) j
          (act (coneModule φ) a i j h z))).comp (mappingCone.inl g) (by omega : j + 1 + -1 = j) +
        (vl (x := y.obj) (cp β y) j (csnd (cp φ y) j
          (act (coneModule φ) a i j h z))).comp (Cochain.ofHom (mappingCone.inr g)) (add_zero j) =
        (q * i).negOnePow • Cochain.comp (a : Cochain y.obj x.obj q)
          ((vl (x := x.obj) (cp α x) (i + 1) (cfst (cp φ x) i z)).comp
            (mappingCone.inl g) (by omega) + (vl (x := x.obj) (cp β x) i (csnd (cp φ x) i z)).comp
            (Cochain.ofHom (mappingCone.inr g)) (add_zero i)) (by omega)
    have hA : vl (x := y.obj) (cp α y) (j + 1) (act M a (i + 1) (j + 1) (by omega) (cfst (cp φ x)
        i z)) =
        (q * (i + 1)).negOnePow • Cochain.comp (a : Cochain y.obj x.obj q)
          (vl (x := x.obj) (cp α x) (i + 1) (cfst (cp φ x) i z)) (by omega : q + (i + 1) = j + 1) :=
      (cp_act α a (i + 1) (j + 1) (by omega) _).trans (act_yon a _ _ (by omega) _)
    have hB : vl (x := y.obj) (cp β y) j (act N a i j h (csnd (cp φ x) i z)) =
        (q * i).negOnePow • Cochain.comp (a : Cochain y.obj x.obj q)
          (vl (x := x.obj) (cp β x) i (csnd (cp φ x) i z)) (by omega : q + i = j) :=
      (cp_act β a i j h _).trans (act_yon a _ _ (by omega) _)
    rw [cfst_act, csnd_act, hB, Units.smul_def, map_zsmul, ← Units.smul_def, hA, smul_smul,
      ← Int.negOnePow_add, Cochain.comp_add, smul_add, Cochain.units_smul_comp,
      Cochain.units_smul_comp, Cochain.comp_assoc_of_third_is_zero_cochain,
      Cochain.comp_assoc (a : Cochain y.obj x.obj q) _ (mappingCone.inl g)
        (by omega : q + (i + 1) = j + 1) (by omega : i + 1 + -1 = i)
        (by omega : q + (i + 1) + -1 = j)]
    congr 2
    rw [Int.negOnePow_eq_iff]
    exact ⟨q, by ring⟩)

private theorem vl_coneYon {M N : RightModule k (fullDG k p)} (φ : M ⟶ N) (g : E ⟶ E') (α : M ⟶
    yon p E)
    (β : N ⟶ yon p E') (hc : φ ≫ β = α ≫ yonMap p g) (x : fullDG k p) (n : ℤ) (z) :
    vl (x := x.obj) (cp (coneYon φ g α β hc) x) n z =
      (vl (x := x.obj) (cp α x) (n + 1) (cfst (cp φ x) n z)).comp
            (mappingCone.inl g) (by omega) + (vl (x := x.obj) (cp β x) n (csnd (cp φ x) n z)).comp
            (Cochain.ofHom (mappingCone.inr g)) (add_zero n) := by
  rw [coneYon, cp_mkHom]; rfl

/-- a map of modules which computes derived homs -/
private def GoodYon [HasDerivedCategory.{t} 𝒞] {N : RightModule k (fullDG k p)} (a : N ⟶ yon p E)
    : Prop :=
  ∀ x : fullDG k p, GoodAt (x := x.obj) (cp a x)

private theorem good_cone [HasDerivedCategory.{t} 𝒞] {M N : RightModule k (fullDG k p)} (φ : M ⟶ N)
    (g : E ⟶ E') (α : M ⟶ yon p E)
    (β : N ⟶ yon p E') (hc : φ ≫ β = α ≫ yonMap p g) (hα : GoodYon α) (hβ : GoodYon β) :
    GoodYon (coneYon φ g α β hc) := fun x => by
  have h := congrArg (fun f => cp f x) hc
  rw [cp_comp, cp_comp, cp_yonMap] at h
  exact goodAt_cone (x := x.obj) (cp φ x) g (cp α x) (cp β x) h _ (vl_coneYon φ g α β hc x)
    (hα x) (hβ x)

end AllPerfectTestsYoneda

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
    MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels MathlibExt.CategoryTheory.DGModuleAcyclicHom
universe u t

section

section Gen
variable {k : Type u} [CommRing k] {C : DGCat k} {M N L : RightModule k C}

private theorem cp_eq (f : M ⟶ N) (x : C) (n : ℤ) (z) : (cp f x).f n z =
    ((DGFunctor.dgApp k 0 (op x) (moduleCycle f) : Cochain _ _ 0).v n n (add_zero n)).hom z :=
  el (moduleComponent_f_eq f (op x) n) z

/-- components of a degree `-1` map -/
private def hc (h : DGHom k (-1) M N) (x : C) (n : ℤ) : (Fb M x).X (n + 1) →ₗ[k] (Fb N x).X n :=
  ((DGFunctor.dgApp k (-1) (op x) h : Cochain _ _ (-1)).v (n + 1) n (by omega)).hom

private theorem hc_act (h : DGHom k (-1) M N) {x y : C} {q : ℤ} (a : DGHom k q y x) (i j : ℤ)
    (e : i + q = j) (z : (Fb M x).X (i + 1)) :
    hc h y j (act M a (i + 1) (j + 1) (by omega) z) = q.negOnePow • act N a i j e (hc h x i z) := by
  have := el (natural_v h (op x) (op y) q a (i + 1) (j + 1) i j (by omega) (by omega) (by omega)
      e) z
  refine this.trans ?_
  rw [smul_v]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨-q, by ring⟩

private theorem hc_d (h : DGHom k (-1) M N) (g : M ⟶ N) (hg : dgDifferential k (-1) h =
    moduleCycle g)
    (x : C) (n : ℤ) (z : (Fb M x).X (n + 1)) :
    (cp g x).f (n + 1) z = (Fb N x).d n (n + 1) (hc h x n z) +
      hc h x (n + 1) ((Fb M x).d (n + 1) (n + 1 + 1) z) := by
  have := el (dgDifferential_v h (op x) (n + 1) (n + 1) n (n + 1 + 1) (by omega) (by omega) rfl) z
  rw [cp_eq, ← hg]
  refine this.trans ?_
  simp [hc]

/-- maps out of a cone -/
private def desc₁ (φ : M ⟶ N) (g : N ⟶ L) (h : DGHom k (-1) M L)
    (hh : dgDifferential k (-1) h = moduleCycle (φ ≫ g)) : coneModule φ ⟶ L :=
  mkHom (fun x => mkMap (X := Fb (coneModule φ) x)
      (fun n => hc h x n ∘ₗ cfst (cp φ x) n + ((cp g x).f n).hom ∘ₗ csnd (cp φ x) n) (fun n z => by
        change hc h x (n + 1) (cfst (cp φ x) (n + 1) ((mappingCone (cp φ x)).d n (n + 1) z)) +
          (cp g x).f (n + 1) (csnd (cp φ x) (n + 1) ((mappingCone (cp φ x)).d n (n + 1) z)) =
          (Fb L x).d n (n + 1) (hc h x n (cfst (cp φ x) n z) + (cp g x).f n (csnd (cp φ x) n z))
        have e := hc_d h _ hh x n (cfst (cp φ x) n z)
        rw [cp_comp] at e
        change (cp g x).f (n + 1) ((cp φ x).f (n + 1) _) = _ at e
        rw [cfst_d, csnd_d, map_add, map_add, e, fd, map_neg]
        abel)) (by
    intro x y q a i j e z
    change hc h y j (cfst (cp φ y) j (act (coneModule φ) a i j e z)) +
      (cp g y).f j (csnd (cp φ y) j (act (coneModule φ) a i j e z)) =
      act L a i j e (hc h x i (cfst (cp φ x) i z) + (cp g x).f i (csnd (cp φ x) i z))
    rw [cfst_act, csnd_act, Units.smul_def, map_zsmul, ← Units.smul_def, hc_act h a i j e,
        smul_smul,
      Int.units_mul_self, one_smul, cp_act, map_add])

private theorem cp_desc₁ (φ : M ⟶ N) (g : N ⟶ L) (h hh) (x : C) (n : ℤ) (z) :
    (cp (desc₁ φ g h hh) x).f n z = hc h x n (cfst (cp φ x) n z) +
      (cp g x).f n (csnd (cp φ x) n z) := by
  rw [desc₁, cp_mkHom]; rfl

private theorem cp_incl' (φ : M ⟶ N) (x : C) (n z) :
    (cp (coneInclusion φ) x).f n z = cinr (cp φ x) n z := by rw [cp_incl]; rfl

@[reassoc] private theorem incl_desc₁ (φ : M ⟶ N) (g : N ⟶ L) (h hh) :
    coneInclusion φ ≫ desc₁ φ g h hh = g := by
  refine hom_ext_cp fun x => ?_
  ext n z
  rw [cp_comp]
  change (cp (desc₁ φ g h hh) x).f n ((cp (coneInclusion φ) x).f n z) = _
  rw [cp_incl', cp_desc₁]
  simp

@[reassoc] private theorem incl_desc₀ (φ : M ⟶ N) (g : N ⟶ L) (h) :
    coneInclusion φ ≫ desc₀ φ g h = g := by
  refine hom_ext_cp fun x => ?_
  ext n z
  rw [cp_comp]
  change (cp (desc₀ φ g h) x).f n ((cp (coneInclusion φ) x).f n z) = _
  rw [cp_incl', cp_desc₀]
  simp

private theorem subHom_comp (f g : M ⟶ N) (h : N ⟶ L) : subHom f g ≫ h = subHom (f ≫ h) (g ≫ h) :=
    by
  refine hom_ext_cp fun x => ?_
  simp only [cp_comp, cp_subHom, Preadditive.sub_comp]

private theorem comp_subHom (f g : N ⟶ L) (h : M ⟶ N) : h ≫ subHom f g = subHom (h ≫ f) (h ≫ g) :=
    by
  refine hom_ext_cp fun x => ?_
  simp only [cp_comp, cp_subHom, Preadditive.comp_sub]

private theorem subHom_self (f : M ⟶ N) (x : C) (n z) : (cp (subHom f f) x).f n z = 0 := by
  rw [cp_subHom, sub_self]; rfl

/-- representable -/
private def rP (P : C) : RightModule k C := ⟨dgRepresentable k P⟩

/-- the identity element -/
private def idP (P : C) : (Fb (rP P) P).X 0 := dgId k P

/-- Yoneda map -/
private def yo (N : RightModule k C) (P : C) (z : (Fb N P).X 0) (hz : (Fb N P).d 0 (0 + 1) z = 0) :
    rP P ⟶ N := (dgYonedaEquiv P N.toEnrichedFunctor).symm ⟨z, hz⟩

private theorem yo_id (N : RightModule k C) (P : C) (z hz) : (cp (yo N P z hz) P).f 0 (idP P) = z :=
  (dgYonedaEquiv_apply_coe P N.toEnrichedFunctor (yo N P z hz)).symm.trans
    (congrArg Subtype.val ((dgYonedaEquiv P N.toEnrichedFunctor).apply_symm_apply ⟨z, hz⟩))

private theorem rP_ext {P : C} {f g : rP P ⟶ N} (h : (cp f P).f 0 (idP P) = (cp g P).f 0 (idP P)) :
    f = g :=
  (dgYonedaEquiv P N.toEnrichedFunctor).injective (Subtype.ext
      ((dgYonedaEquiv_apply_coe P N.toEnrichedFunctor f).trans
        (h.trans (dgYonedaEquiv_apply_coe P N.toEnrichedFunctor g).symm)))

private theorem d_idP (P : C) : (Fb (rP P) P).d 0 (0 + 1) (idP P) = 0 :=
  dgDifferential_dgId k P

/-- the homotopy given by an element of degree `-1` -/
private theorem exists_htpy (P : C) (w : (Fb M P).X (-1)) (g : rP P ⟶ M)
    (hg : (cp g P).f 0 (idP P) = (Fb M P).d (-1) 0 w) :
    ∃ h : DGHom k (-1) (rP P) M, dgDifferential k (-1) h = moduleCycle g ∧
      hc h P (-1) (idP P) = w := by
  let E := dgRepresentableHomEquiv k P M.toEnrichedFunctor (-1)
  refine ⟨E.symm w, ?_, ?_⟩
  · apply (dgRepresentableHomEquiv k P M.toEnrichedFunctor (-1 + 1)).injective
    refine (dgRepresentableHomEquiv_dgDifferential k P M.toEnrichedFunctor (E.symm w)).trans ?_
    refine (congrArg _ (E.apply_symm_apply w)).trans ?_
    refine Eq.trans ?_ (dgRepresentableHomEquiv_apply k P M.toEnrichedFunctor _).symm
    exact hg.symm.trans (cp_eq g P 0 _)
  · exact (dgRepresentableHomEquiv_apply k P M.toEnrichedFunctor (E.symm w)).symm.trans
      (E.apply_symm_apply w)

end Gen

end

section

variable {k : Type (u + 1)} [CommRing k] {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
  [Linear k 𝒞] {p : CochainComplex 𝒞 ℤ → Prop} {E E' E'' : CochainComplex 𝒞 ℤ}

@[reassoc] private theorem yonMap_comp (f : E ⟶ E') (g : E' ⟶ E'') :
    yonMap (k := k) p f ≫ yonMap p g = yonMap p (f ≫ g) := by
  refine hom_ext_cp fun x => ?_
  rw [cp_comp, cp_yonMap, cp_yonMap, cp_yonMap, linearHomComplexPostcomp_comp]

private theorem yonMap_id : yonMap (k := k) p (𝟙 E) = 𝟙 _ := by
  refine hom_ext_cp fun x => ?_
  rw [cp_yonMap, cp_id, linearHomComplexPostcomp_id]; rfl

private theorem yonMap_sub (f g : E ⟶ E') : yonMap (k := k) p (f - g) = subHom (yonMap p f)
    (yonMap p g) := by
  refine hom_ext_cp fun x => ?_
  rw [cp_subHom, cp_yonMap, cp_yonMap, cp_yonMap]
  exact ((linearHomComplexFunctor k).obj (op x.obj)).map_sub

/-- representable modules are Yoneda modules -/
private def ρ (P : fullDG k p) : rP P ⟶ yon p P.obj := mkHom (fun x => 𝟙 (linearHomComplex k x.obj
    P.obj)) (by
  intro x y q a i j h z
  refine Eq.trans ?_ (act_yon a i j h z).symm
  rw [← dgComp_linearHomComplex (R := k) (a : DGHom k q y.obj x.obj)
    (z : DGHom k i x.obj P.obj) (by omega)]
  have e2 := dgPrecomp_v k (C := fullDG k p) P (Y := x) (Z := y) a i j h z
  rw [← dgRepresentable_dgMap] at e2
  exact e2.trans (DGFullSubcategory.dgComp_eq (R := k) (P := p) (X := y) (Y := x) (Z := P) a z _))

private theorem cp_ρ (P x : fullDG k p) : cp (ρ P) x = 𝟙 (linearHomComplex k x.obj P.obj) :=
    cp_mkHom _ _ _

private theorem yon_full {P : fullDG k p} (f : rP P ⟶ yon p E) :
    ∃ c : P.obj ⟶ E, f = ρ P ≫ yonMap p c := by
  let z : Cochain P.obj E 0 := (cp f P).f 0 (idP P)
  have hz : δ 0 (0 + 1) z = 0 := by
    have := fd (cp f P) 0 (idP P)
    rw [d_idP, map_zero] at this
    exact ((linearHomComplex_d_hom_apply k P.obj E 0 (0 + 1) z).symm.trans this.symm)
  refine ⟨Cocycle.homOf (Cocycle.mk z (0 + 1) rfl hz), rP_ext ?_⟩
  rw [cp_comp, cp_ρ, cp_yonMap]
  refine Eq.trans ?_ (linearHomComplexPostcomp_f_apply (R := k) P.obj _ 0 (idP P)).symm
  have : (idP P : Cochain P.obj P.obj 0) = Cochain.ofHom (𝟙 _) :=
    (DGFullSubcategory.dgId_eq (R := k) (P := p) P).trans (dgId_linearHomComplex (R := k) P.obj)
  change z = _
  rw [this]
  simp

@[reassoc] private theorem incl_coneYon {M N : RightModule k (fullDG k p)} (φ : M ⟶ N) (g : E ⟶ E')
    (α : M ⟶ yon p E) (β : N ⟶ yon p E') (hc : φ ≫ β = α ≫ yonMap p g) :
    coneInclusion φ ≫ coneYon φ g α β hc = β ≫ yonMap p (mappingCone.inr g) := by
  refine hom_ext_cp fun x => ?_
  ext n z
  rw [cp_comp, cp_comp, cp_yonMap]
  refine Eq.trans ?_ (linearHomComplexPostcomp_f_apply (R := k) x.obj _ n _).symm
  change vl (x := x.obj) (cp (coneYon φ g α β hc) x) n ((cp (coneInclusion φ) x).f n z) = _
  rw [cp_incl', vl_coneYon]
  simp
  rfl

/-- sums -/
private def sumYon {A : Type u} (N : A → RightModule k (fullDG k p)) (K : A → CochainComplex 𝒞 ℤ)
    [HasCoproduct K] (a : ∀ i, N i ⟶ yon p (K i)) : ∐ N ⟶ yon p (∐ K) :=
  Sigma.desc (fun i => a i ≫ yonMap p (Sigma.ι K i))

variable [HasDerivedCategory.{t} 𝒞]

private theorem good_ρ (P : fullDG k p) [P.obj.IsKInjective] : GoodYon (ρ (k := k) P) := fun x => by
  rw [cp_ρ]; exact goodAt_id

private theorem good_sum (hps : ∀ (K : CochainComplex 𝒞 ℤ) (n : ℤ), p K → p (K⟦n⟧))
    {A : Type u} (N : A → RightModule k (fullDG k p)) (K : A → CochainComplex 𝒞 ℤ)
    [HasCoproduct K]
    (hc : ∀ (P : CochainComplex 𝒞 ℤ), p P →
      ∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (∐ K),
        ∃ (s : Finset A) (h : ∀ a, DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (K a)),
          f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a))
    (a : ∀ i, N i ⟶ yon p (K i)) (ha : ∀ i, GoodYon (a i)) : GoodYon (sumYon N K a) := fun x =>
  goodAt_sum (x := x.obj) (fun i => cp (Sigma.ι N i) x) (evalCoproductIsColimit N (op x)) K
    (fun i => cp (a i) x) _ (fun i => by
      rw [← cp_comp, ← cp_yonMap, ← cp_comp, sumYon, Sigma.ι_comp_desc]) (fun i => ha i x)
    (fun n f => hc _ (hps _ _ x.property) f)

variable [IsGrothendieckAbelian.{u} 𝒞]

/-- A class of complexes stable under quasi-isomorphisms, cones and small sums. -/
private structure Localizing (W : CochainComplex 𝒞 ℤ → Prop) : Prop where
  quasiIso : ∀ {K L : CochainComplex 𝒞 ℤ} (f : K ⟶ L), QuasiIso f → (W K ↔ W L)
  cone : ∀ {K L : CochainComplex 𝒞 ℤ} (f : K ⟶ L), W K → W L → W (CochainComplex.mappingCone f)
  shift : ∀ (K : CochainComplex 𝒞 ℤ) (n : ℤ), W K → W (K⟦n⟧)
  sum : ∀ (A : Type u) (K : A → CochainComplex 𝒞 ℤ), (∀ a, W (K a)) → W (∐ K)

end

section

variable {k : Type (u + 1)} [CommRing k] {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
  [Linear k 𝒞] {p W : CochainComplex 𝒞 ℤ → Prop}
variable [HasDerivedCategory.{t} 𝒞] [IsGrothendieckAbelian.{u} 𝒞]

/-- one stage of the construction -/
private structure Stage (p W : CochainComplex 𝒞 ℤ → Prop) (M : RightModule k (fullDG k p)) where
  E : CochainComplex 𝒞 ℤ
  hE : W E
  N : RightModule k (fullDG k p)
  a : N ⟶ yon p E
  ha : GoodYon a
  b : N ⟶ M

section Step
variable {M : RightModule k (fullDG k p)} (s : Stage p W M) {A : Type u} (P : A → fullDG k p)

private def NO : Option A → RightModule k (fullDG k p)
  | none => s.N
  | some i => coneModule (𝟙 (rP (P i)))

private def KO : Option A → CochainComplex 𝒞 ℤ
  | none => s.E
  | some i => mappingCone (𝟙 (P i).obj)

omit [HasDerivedCategory.{t} 𝒞] [IsGrothendieckAbelian.{u} 𝒞] in
private theorem cP_comm (P : fullDG k p) : 𝟙 (rP P) ≫ ρ P = ρ P ≫ yonMap p (𝟙 P.obj) := by
  rw [yonMap_id, Category.id_comp, Category.comp_id]

private def cP (P : fullDG k p) : coneModule (𝟙 (rP P)) ⟶ yon p (mappingCone (𝟙 P.obj)) :=
  coneYon (𝟙 _) (𝟙 _) (ρ P) (ρ P) (cP_comm P)

private def aO : ∀ o, NO s P o ⟶ yon p (KO s P o)
  | none => s.a
  | some i => cP (P i)

omit [IsGrothendieckAbelian.{u} 𝒞] in
private theorem good_aO (hp : ∀ K, p K → K.IsKInjective) (o) : GoodYon (aO s P o) := by
  cases o with
  | none => exact s.ha
  | some i =>
    have := hp _ (P i).property
    exact good_cone _ _ _ _ (cP_comm _) (good_ρ _) (good_ρ _)

variable (z : ∀ i, (Fb s.N (P i)).X 0) (hz : ∀ i, (Fb s.N (P i)).d 0 (0 + 1) (z i) = 0)

private def φA : ∐ (fun i => rP (P i)) ⟶ ∐ (NO s P) :=
  Sigma.desc fun i => subHom (yo s.N (P i) (z i) (hz i) ≫ Sigma.ι (NO s P) none)
    (coneInclusion (𝟙 (rP (P i))) ≫ Sigma.ι (NO s P) (some i))

private def cA (i : A) : (P i).obj ⟶ s.E := (yon_full (yo s.N (P i) (z i) (hz i) ≫ s.a)).choose

omit [IsGrothendieckAbelian.{u} 𝒞] in
private theorem cA_spec (i : A) : yo s.N (P i) (z i) (hz i) ≫ s.a = ρ (P i) ≫ yonMap p (cA s P z
    hz i) :=
  (yon_full (yo s.N (P i) (z i) (hz i) ≫ s.a)).choose_spec

private def gA : ∐ (fun i => (P i).obj) ⟶ ∐ (KO s P) :=
  Sigma.desc fun i => cA s P z hz i ≫ Sigma.ι (KO s P) none -
    mappingCone.inr (𝟙 (P i).obj) ≫ Sigma.ι (KO s P) (some i)

private theorem comm_A : φA s P z hz ≫ sumYon (NO s P) (KO s P) (aO s P) =
    sumYon (fun i => rP (P i)) (fun i => (P i).obj) (fun i => ρ (P i)) ≫
      yonMap p (gA s P z hz) := by
  refine Sigma.hom_ext _ _ fun i => ?_
  have h1 : Sigma.ι (NO s P) none ≫ sumYon (NO s P) (KO s P) (aO s P) =
    s.a ≫ yonMap p (Sigma.ι (KO s P) none) := Sigma.ι_comp_desc _ _
  have h2 : Sigma.ι (NO s P) (some i) ≫ sumYon (NO s P) (KO s P) (aO s P) =
    cP (P i) ≫ yonMap p (Sigma.ι (KO s P) (some i)) := Sigma.ι_comp_desc _ _
  have h3 : coneInclusion (𝟙 (rP (P i))) ≫ cP (P i) =
    ρ (P i) ≫ yonMap p (mappingCone.inr (𝟙 (P i).obj)) := incl_coneYon _ _ _ _ _
  rw [φA, Sigma.ι_comp_desc_assoc, subHom_comp, Category.assoc, Category.assoc, h1, h2,
    reassoc_of% h3, reassoc_of% (cA_spec s P z hz i), sumYon, Sigma.ι_comp_desc_assoc,
        Category.assoc,
    yonMap_comp, yonMap_comp, yonMap_comp, gA, Sigma.ι_comp_desc, yonMap_sub, comp_subHom]

variable (w : ∀ i, (Fb M (P i)).X (-1))
  (hw : ∀ i, (cp s.b (P i)).f 0 (z i) = (Fb M (P i)).d (-1) 0 (w i))

include hw in
omit [IsGrothendieckAbelian.{u} 𝒞] in
private theorem exists_kill (i : A) : ∃ κ : coneModule (𝟙 (rP (P i))) ⟶ M,
    coneInclusion (𝟙 (rP (P i))) ≫ κ = yo s.N (P i) (z i) (hz i) ≫ s.b ∧
    (cp κ (P i)).f (-1) (cinl (cp (𝟙 (rP (P i))) (P i)) (-1) (idP (P i))) = w i := by
  obtain ⟨h, hh, hh'⟩ := exists_htpy (P i) (w i) (yo s.N (P i) (z i) (hz i) ≫ s.b) (by
    rw [← hw, cp_comp]
    exact congrArg ((cp s.b (P i)).f 0) (yo_id _ _ _ _))
  refine ⟨desc₁ (𝟙 _) (yo s.N (P i) (z i) (hz i) ≫ s.b) h (by rw [hh, Category.id_comp]),
    incl_desc₁ _ _ _ _, ?_⟩
  rw [cp_desc₁, cfst_cinl, csnd_cinl, map_zero, add_zero, hh']

private theorem step (hp : ∀ K, p K → K.IsKInjective)
    (hps : ∀ (K : CochainComplex 𝒞 ℤ) (n : ℤ), p K → p (K⟦n⟧))
    (hW : Localizing.{u} W) (hpW : ∀ K, p K → W K)
    (hc : ∀ (P : CochainComplex 𝒞 ℤ), p P → ∀ (A : Type u) (K : A → CochainComplex 𝒞 ℤ),
      (∀ a, W (K a)) → ∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (∐ K),
        ∃ (s : Finset A) (h : ∀ a, DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (K a)),
          f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a))
    (hz : ∀ i, (Fb s.N (P i)).d 0 (0 + 1) (z i) = 0)
    (hw : ∀ i, (cp s.b (P i)).f 0 (z i) = (Fb M (P i)).d (-1) 0 (w i)) :
    ∃ (s' : Stage p W M) (j : s.N ⟶ s'.N) (e : s.E ⟶ s'.E), j ≫ s'.a = s.a ≫ yonMap p e ∧
      j ≫ s'.b = s.b ∧ ∀ i, ∃ t : (Fb s'.N (P i)).X (-1),
        (Fb s'.N (P i)).d (-1) 0 t = (cp j (P i)).f 0 (z i) ∧ (cp s'.b (P i)).f (-1) t = w i := by
  choose κ hκ hκ' using exists_kill s P z hz w hw
  have hKO : ∀ o, W (KO s P o) := by
    rintro (_ | i)
    · exact s.hE
    · exact hW.cone _ (hpW _ (P i).property) (hpW _ (P i).property)
  let bO : ∀ o, NO s P o ⟶ M := fun o => match o with
    | none => s.b
    | some i => κ i
  have hb1 : Sigma.ι (NO s P) none ≫ Sigma.desc bO = s.b := Sigma.ι_comp_desc _ _
  have hb2 (i) : Sigma.ι (NO s P) (some i) ≫ Sigma.desc bO = κ i := Sigma.ι_comp_desc _ _
  have h0 : φA s P z hz ≫ Sigma.desc bO = subHom (φA s P z hz ≫ Sigma.desc bO)
      (φA s P z hz ≫ Sigma.desc bO) := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [comp_subHom]
    have : Sigma.ι (fun i => rP (P i)) i ≫ φA s P z hz ≫ Sigma.desc bO =
        subHom (yo s.N (P i) (z i) (hz i) ≫ s.b) (yo s.N (P i) (z i) (hz i) ≫ s.b) := by
      rw [φA, Sigma.ι_comp_desc_assoc, subHom_comp, Category.assoc, Category.assoc, hb1, hb2, hκ]
    rw [this]
    refine hom_ext_cp fun x => ?_
    rw [cp_subHom, cp_subHom, sub_self, sub_self]
  let s' : Stage p W M :=
    { E := mappingCone (gA s P z hz)
      hE := hW.cone _ (hW.sum _ _ fun i => hpW _ (P i).property) (hW.sum _ _ hKO)
      N := coneModule (φA s P z hz)
      a := coneYon _ _ _ _ (comm_A s P z hz)
      ha := by
        refine good_cone _ _ _ _ _ (good_sum hps _ _ (fun Q hQ f => hc Q hQ _ _
          (fun i => hpW _ (P i).property) f) _ fun i => ?_)
          (good_sum hps _ _ (fun Q hQ f => hc Q hQ _ _ hKO f) _ (good_aO s P hp))
        have := hp _ (P i).property
        exact good_ρ _
      b := desc₀ (φA s P z hz) (Sigma.desc bO) (fun x n y => by
        have e := congrArg (fun f => (cp f x).f n y) h0
        rw [subHom_self, cp_comp] at e
        exact e) }
  refine ⟨s', Sigma.ι (NO s P) none ≫ coneInclusion _, Sigma.ι (KO s P) none ≫ mappingCone.inr _,
    ?_, ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · dsimp only [s']
    rw [Category.assoc, incl_coneYon, sumYon, Sigma.ι_comp_desc_assoc, Category.assoc, yonMap_comp]
    rfl
  · dsimp only [s']
    rw [Category.assoc, incl_desc₀, hb1]
  · exact cinl (cp (φA s P z hz) (P i)) (-1) ((cp (Sigma.ι (fun i => rP (P i)) i) (P i)).f 0
      (idP (P i))) + cinr (cp (φA s P z hz) (P i)) (-1) ((cp (Sigma.ι (NO s P) (some i)) (P i)).f
          (-1)
        (cinl (cp (𝟙 (rP (P i))) (P i)) (-1) (idP (P i))))
  · have hι : (cp (φA s P z hz) (P i)).f 0 ((cp (Sigma.ι (fun i => rP (P i)) i) (P i)).f 0
        (idP (P i))) = (cp (Sigma.ι (NO s P) none) (P i)).f 0 (z i) -
        (cp (Sigma.ι (NO s P) (some i)) (P i)).f 0 (cinr (cp (𝟙 (rP (P i))) (P i)) 0
          (idP (P i))) := by
      have e1 : Sigma.ι (fun i => rP (P i)) i ≫ φA s P z hz = _ := Sigma.ι_comp_desc _ _
      have e2 := congrArg (fun f => (cp f (P i)).f 0 (idP (P i))) e1
      dsimp only at e2
      rw [cp_subHom, cp_comp, cp_comp, cp_comp] at e2
      refine e2.trans ?_
      change (cp (Sigma.ι (NO s P) none) (P i)).f 0 ((cp (yo s.N (P i) (z i) (hz i)) (P i)).f 0
        (idP (P i))) - (cp (Sigma.ι (NO s P) (some i)) (P i)).f 0
          ((cp (coneInclusion (𝟙 (rP (P i)))) (P i)).f 0 (idP (P i))) = _
      rw [yo_id, cp_incl']
    have hd : (Fb (coneModule (𝟙 (rP (P i)))) (P i)).d (-1) (-1 + 1)
        (cinl (cp (𝟙 (rP (P i))) (P i)) (-1) (idP (P i))) =
        cinr (cp (𝟙 (rP (P i))) (P i)) (-1 + 1) (idP (P i)) := by
      apply cone_ext
      · refine (cfst_d _ (-1) _).trans ?_
        rw [cfst_cinl, cfst_cinr]
        exact neg_eq_zero.2 (d_idP (P i))
      · refine (csnd_d _ (-1) _).trans ?_
        rw [cfst_cinl, csnd_cinr, csnd_cinl, map_zero, add_zero]
        exact el (congrArg (fun f => f.f (-1 + 1)) (cp_id (M := rP (P i)) (P i))) (idP (P i))
    have hr : (cp (Sigma.ι (NO s P) none ≫ coneInclusion (φA s P z hz)) (P i)).f 0 (z i) =
        cinr (cp (φA s P z hz) (P i)) 0 ((cp (Sigma.ι (NO s P) none) (P i)).f 0 (z i)) := by
      rw [cp_comp]; exact cp_incl' _ _ _ _
    refine Eq.trans ?_ hr.symm
    apply cone_ext (n := -1 + 1)
    · refine (cfst_d _ (-1) _).trans ?_
      rw [map_add, cfst_cinl, cfst_cinr, add_zero]
      refine Eq.trans ?_ (cfst_cinr _ (-1 + 1) _).symm
      rw [neg_eq_zero]
      have := fd (cp (Sigma.ι (fun i => rP (P i)) i) (P i)) 0 (idP (P i))
      rw [d_idP, map_zero] at this
      exact this.symm
    · refine (csnd_d _ (-1) _).trans ?_
      rw [map_add, cfst_cinl, cfst_cinr, add_zero, map_add, csnd_cinl, csnd_cinr, zero_add]
      refine Eq.trans ?_ (csnd_cinr _ (-1 + 1) _).symm
      rw [← fd]
      exact (congrArg₂ (fun u v : (Fb (∐ NO s P) (P i)).X 0 => u + v) hι (congrArg ((cp (Sigma.ι
          (NO s P) (some i)) (P i)).f (-1 + 1))
        hd)).trans (sub_add_cancel _ _)
  · dsimp only [s']
    rw [cp_desc₀, map_add, csnd_cinl, csnd_cinr, zero_add, ← hκ' i, ← hb2 i, cp_comp]
    rfl
end Step

end

section

private theorem reps_of_small {k : Type (u + 1)} [Ring k] (X : CochainComplex (ModuleCat.{u + 1}
    k) ℤ)
    (n : ℤ)
    [Small.{u} (X.homology (n + 1))] : ∃ (A : Type u) (m : A → X.X (n + 1)),
      (∀ i, X.d (n + 1) (n + 1 + 1) (m i) = 0) ∧
      ∀ y, X.d (n + 1) (n + 1 + 1) y = 0 → ∃ i r, y = m i + X.d n (n + 1) r := by
  let S := X.sc' n (n + 1) (n + 1 + 1)
  let e : X.homology (n + 1) ≅ S.homology :=
    ShortComplex.homologyMapIso (X.isoSc' n (n + 1) (n + 1 + 1) (by simp) (by simp))
  let e' := e ≪≫ S.moduleCatHomologyIso
  have : Small.{u} S.moduleCatLeftHomologyData.H := small_of_injective (f := e'.inv)
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
  let v := (equivShrink.{u} S.moduleCatLeftHomologyData.H).symm
  let o (i) : LinearMap.ker S.g.hom := (Submodule.Quotient.mk_surjective _ (v i)).choose
  have ho (i) : Submodule.Quotient.mk (o i) = v i :=
    (Submodule.Quotient.mk_surjective _ (v i)).choose_spec
  refine ⟨_, fun i => (o i).1, fun i => (o i).2, fun y hy => ?_⟩
  let y' : LinearMap.ker S.g.hom := ⟨y, hy⟩
  obtain ⟨i, hi⟩ := v.surjective (Submodule.Quotient.mk y')
  have h2 := (Submodule.Quotient.eq _).1 (hi.symm.trans (ho i).symm)
  obtain ⟨r, hr⟩ := h2
  refine ⟨i, r, ?_⟩
  have h3 : X.d n (n + 1) r = y - (show X.X (n + 1) from (o i).1) := congrArg Subtype.val hr
  rw [h3]; exact (add_sub_cancel _ _).symm

section
variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
  [HasDerivedCategory.{t} 𝒞] [IsGrothendieckAbelian.{u} 𝒞]

omit [IsGrothendieckAbelian.{u} 𝒞] in
private theorem exists_Q_map_eq {K I : CochainComplex 𝒞 ℤ} [I.IsKInjective]
    (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj I) :
    ∃ g : K ⟶ I, DerivedCategory.Q.map g = f := by
  obtain ⟨g, hg⟩ := (IsKInjective.Qh_map_bijective _ I).2
    ((DerivedCategory.quotientCompQhIso 𝒞).hom.app _ ≫ f ≫
      (DerivedCategory.quotientCompQhIso 𝒞).inv.app _)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨g, ?_⟩
  have h2 := DerivedCategory.quotientCompQhIso_hom_naturality g
  rw [hg] at h2
  simpa using h2.symm

private theorem small_homD (K E : CochainComplex 𝒞 ℤ) :
    Small.{u} (DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj E) := by
  obtain ⟨I, i, hI, hi⟩ :=
    CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := 𝒞) E
  have h1 : Small.{u} (K ⟶ I) := small_of_injective (β := ∀ n, K.X n ⟶ I.X n)
    (f := fun f n => f.f n) (fun f g h => by ext n; exact congrFun h n)
  refine small_of_surjective (α := K ⟶ I)
    (f := fun f => DerivedCategory.Q.map f ≫ inv (DerivedCategory.Q.map i)) fun f => ?_
  obtain ⟨g, hg⟩ := exists_Q_map_eq (f ≫ DerivedCategory.Q.map i)
  exact ⟨g, by dsimp only; rw [hg, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩
end

variable {k : Type (u + 1)} [CommRing k] {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
  [Linear k 𝒞] {p W : CochainComplex 𝒞 ℤ → Prop}
variable [HasDerivedCategory.{t} 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
variable {M : RightModule k (fullDG k p)}

private theorem reps (s : Stage p W M) (P : fullDG k p) [hsm : Small.{u} ((Fb M P).homology (-1))] :
    ∃ (A : Type u) (z : A → (Fb s.N P).X 0) (w : A → (Fb M P).X (-1)),
      (∀ i, (Fb s.N P).d 0 (0 + 1) (z i) = 0) ∧
      (∀ i, (cp s.b P).f 0 (z i) = (Fb M P).d (-1) 0 (w i)) ∧
      ∀ c w', (Fb s.N P).d 0 (0 + 1) c = 0 → (cp s.b P).f 0 c = (Fb M P).d (-1) 0 w' →
        ∃ i u r, c = z i + (Fb s.N P).d (-1) 0 u ∧
          w' = w i + (cp s.b P).f (-1) u + (Fb M P).d (-2) (-1) r := by
  have : Small.{u} ((Fb M P).homology (-2 + 1)) := hsm
  obtain ⟨A₂, m, hm, hm'⟩ : ∃ (A : Type u) (m : A → (Fb M P).X (-1)),
      (∀ i, (Fb M P).d (-1) 0 (m i) = 0) ∧ ∀ y, (Fb M P).d (-1) 0 y = 0 →
        ∃ i r, y = m i + (Fb M P).d (-2) (-1) r := reps_of_small (Fb M P) (-2)
  have := small_homD (P.obj⟦-(0:ℤ)⟧) s.E
  let V := {v : (Fb s.N P).X 0 × (Fb M P).X (-1) // (Fb s.N P).d 0 (0 + 1) v.1 = 0 ∧
    (cp s.b P).f 0 v.1 = (Fb M P).d (-1) 0 v.2}
  let cl (v : V) : Shrink.{u} (DerivedCategory.Q.obj (P.obj⟦-(0:ℤ)⟧) ⟶ DerivedCategory.Q.obj s.E) :=
    equivShrink _ (tz (x := P.obj) (cp s.a P) 0 v.1.1 v.2.1)
  let q (i : Set.range cl) : V := i.2.choose
  have hq (i : Set.range cl) : cl (q i) = i := i.2.choose_spec
  refine ⟨Set.range cl × A₂, fun i => (q i.1).1.1, fun i => (q i.1).1.2 + m i.2,
    fun i => (q i.1).2.1, fun i => ?_, fun c w' hc hw' => ?_⟩
  · rw [map_add]
    refine (q i.1).2.2.trans ?_
    rw [show (Fb M P).d (-1) 0 (m i.2) = 0 from hm i.2, add_zero]
  · let v : V := ⟨(c, w'), hc, hw'⟩
    let i : Set.range cl := ⟨cl v, v, rfl⟩
    have h1 : tz (x := P.obj) (cp s.a P) 0 (q i).1.1 (q i).2.1 =
        tz (x := P.obj) (cp s.a P) 0 c hc := (equivShrink _).injective (hq i)
    obtain ⟨y, hy⟩ := (s.ha P).inj (-1) (c - (q i).1.1)
      ((map_sub ((Fb s.N P).d 0 (0 + 1)).hom c (q i).1.1).trans (by
        refine (congrArg₂ (fun u v : (Fb s.N P).X (0 + 1) => u - v) hc (q i).2.1).trans ?_
        exact sub_zero _))
      ((tz_sub (x := P.obj) (cp s.a P) 0 c (q i).1.1 hc (q i).2.1 _).trans (by rw [h1, sub_self]))
    have hy' : (Fb s.N P).d (-1) 0 y = c - (q i).1.1 := hy
    obtain ⟨i₂, r, hr⟩ := hm' (w' - (q i).1.2 - (cp s.b P).f (-1) y) (by
      have e1 := fd (cp s.b P) (-1) y
      have e2 : (cp s.b P).f 0 ((Fb s.N P).d (-1) 0 y) =
        (Fb M P).d (-1) 0 ((cp s.b P).f (-1) y) := e1
      rw [hy', map_sub, hw', (q i).2.2] at e2
      rw [map_sub, map_sub, ← e2, sub_self])
    refine ⟨(i, i₂), y, r, ?_, ?_⟩
    · rw [hy']; abel
    · have hr' : _ = m i₂ + (Fb M P).d (-2) (-1) r := hr
      dsimp only
      rw [add_right_comm _ (m i₂), add_assoc _ (m i₂), ← hr']
      abel

/-- a shifted object -/
private def shP (hps : ∀ (K : CochainComplex 𝒞 ℤ) (n : ℤ), p K → p (K⟦n⟧)) (P : fullDG k p) (n :
    ℤ) :
    fullDG k p := ⟨P.obj⟦n⟧, hps _ _ P.property⟩

/-- the cocycles that vanish in `M` are killed, and the classes in degree `-1` are hit -/
private def Kill (s s' : Stage p W M) (j : s.N ⟶ s'.N) (P : fullDG k p) : Prop :=
  ∀ c w', (Fb s.N P).d 0 (0 + 1) c = 0 → (cp s.b P).f 0 c = (Fb M P).d (-1) 0 w' →
    ∃ t, (Fb s'.N P).d (-1) 0 t = (cp j P).f 0 c ∧ ∃ r, (cp s'.b P).f (-1) t - w' =
      (Fb M P).d (-2) (-1) r

private theorem next (hp : ∀ K, p K → K.IsKInjective)
    (hps : ∀ (K : CochainComplex 𝒞 ℤ) (n : ℤ), p K → p (K⟦n⟧))
    (hW : Localizing.{u} W) (hpW : ∀ K, p K → W K)
    (hc : ∀ (P : CochainComplex 𝒞 ℤ), p P → ∀ (A : Type u) (K : A → CochainComplex 𝒞 ℤ),
      (∀ a, W (K a)) → ∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (∐ K),
        ∃ (s : Finset A) (h : ∀ a, DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (K a)),
          f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a))
    {ι : Type u} (rep : ι → fullDG k p)
    (hsmall : ∀ (x : fullDG k p) (n : ℤ), Small.{u} ((Fb M x).homology n))
    (s : Stage p W M) :
    ∃ (s' : Stage p W M) (j : s.N ⟶ s'.N) (e : s.E ⟶ s'.E), j ≫ s'.a = s.a ≫ yonMap p e ∧
      j ≫ s'.b = s.b ∧ ∀ i n, Kill s s' j (shP hps (rep i) n) := by
  have hr (v : ι × ULift.{u} ℤ) := reps s (shP hps (rep v.1) v.2.down)
  choose A z w hz hw hzw using hr
  obtain ⟨s', j, e, h1, h2, h3⟩ := step s (A := Σ v, A v)
    (fun i => shP hps (rep i.1.1) i.1.2.down) (fun i => z i.1 i.2) (fun i => w i.1 i.2)
    hp hps hW hpW hc (fun i => hz i.1 i.2) (fun i => hw i.1 i.2)
  refine ⟨s', j, e, h1, h2, fun i n c w' hc' hw' => ?_⟩
  obtain ⟨i', u, r, hu, hr⟩ := hzw (i, ⟨n⟩) c w' hc' hw'
  obtain ⟨t, ht, ht'⟩ := h3 ⟨(i, ⟨n⟩), i'⟩
  have e1 : (cp j (shP hps (rep i) n)).f 0 ((Fb s.N _).d (-1) 0 u) =
    (Fb s'.N _).d (-1) 0 ((cp j (shP hps (rep i) n)).f (-1) u) := fd (cp j _) (-1) u
  refine ⟨t + (cp j (shP hps (rep i) n)).f (-1) u, ?_, -r, ?_⟩
  · rw [map_add, hu, map_add, e1]
    exact congrArg (· + _) ht
  · have e2 : (cp s'.b (shP hps (rep i) n)).f (-1) ((cp j (shP hps (rep i) n)).f (-1) u) =
        (cp s.b (shP hps (rep i) n)).f (-1) u := by
      rw [← h2, cp_comp]; rfl
    rw [map_add, e2, hr, map_neg]
    change _ = w _ _ at ht'
    refine (congrArg (· + _ - _) ht').trans ?_
    abel

end

section

variable {k : Type (u + 1)} [CommRing k]

private theorem ab_aux {G : Type*} [AddCommGroup G] {a b c : G} (h : a - b + c = 0) : b - c = a :=
    by
  rw [sub_add_eq_add_sub, sub_eq_zero] at h
  rw [← h]; abel

section Tel
variable {C : DGCat k} (N : ℕ → RightModule k C) (J : ∀ n, N n ⟶ N (n + 1))

private abbrev NN (i : ULift.{u} ℕ) : RightModule k C := N i.down

private def shN : ∐ (NN N) ⟶ ∐ (NN N) := Sigma.desc fun i => J i.down ≫ Sigma.ι (NN N) ⟨i.down + 1⟩

private def φT : ∐ (NN N) ⟶ ∐ (NN N) := subHom (𝟙 _) (shN N J)

variable (x : C)

private abbrev iT (m : ℕ) : Fb (N m) x ⟶ Fb (∐ (NN N)) x := cp (Sigma.ι (NN N) ⟨m⟩) x

private def πT (m : ℕ) : Fb (∐ (NN N)) x ⟶ Fb (N m) x :=
  sπ (fun i => cp (Sigma.ι (NN N) i) x) (evalCoproductIsColimit (NN N) (op x)) ⟨m⟩

private theorem i_sh (m : ℕ) : iT N x m ≫ cp (shN N J) x = cp (J m) x ≫ iT N x (m + 1) := by
  rw [iT, iT, ← cp_comp, ← cp_comp, shN, Sigma.ι_comp_desc]

private theorem sh_π_zero : cp (shN N J) x ≫ πT N x 0 = 0 := by
  refine Cofan.IsColimit.hom_ext (evalCoproductIsColimit (NN N) (op x)) _ _ fun ⟨m⟩ => ?_
  change iT N x m ≫ _ = iT N x m ≫ _
  rw [reassoc_of% (i_sh N J x m), comp_zero]
  exact (congrArg (cp (J m) x ≫ ·) (ι_sπ_ne (fun i => cp (Sigma.ι (NN N) i) x)
    (evalCoproductIsColimit (NN N) (op x)) ⟨m + 1⟩ ⟨0⟩ (by simp))).trans comp_zero

private theorem sh_π_succ (r : ℕ) : cp (shN N J) x ≫ πT N x (r + 1) = πT N x r ≫ cp (J r) x := by
  refine Cofan.IsColimit.hom_ext (evalCoproductIsColimit (NN N) (op x)) _ _ fun ⟨m⟩ => ?_
  change iT N x m ≫ _ = iT N x m ≫ _
  rw [reassoc_of% (i_sh N J x m)]
  by_cases h : m = r
  · subst h
    exact (congrArg (cp (J m) x ≫ ·) (ι_sπ_self (fun i => cp (Sigma.ι (NN N) i) x)
      (evalCoproductIsColimit (NN N) (op x)) ⟨m + 1⟩)).trans ((Category.comp_id _).trans
      ((congrArg (· ≫ cp (J m) x) (ι_sπ_self (fun i => cp (Sigma.ι (NN N) i) x)
      (evalCoproductIsColimit (NN N) (op x)) ⟨m⟩)).trans (Category.id_comp _)).symm)
  · exact (congrArg (cp (J m) x ≫ ·) (ι_sπ_ne (fun i => cp (Sigma.ι (NN N) i) x)
      (evalCoproductIsColimit (NN N) (op x)) ⟨m + 1⟩ ⟨r + 1⟩ (by simpa using h))).trans
      (comp_zero.trans ((congrArg (· ≫ cp (J r) x) (ι_sπ_ne (fun i => cp (Sigma.ι (NN N) i) x)
      (evalCoproductIsColimit (NN N) (op x)) ⟨m⟩ ⟨r⟩ (by simpa using h))).trans zero_comp).symm)

private theorem φT_apply (n) (z : (Fb (∐ (NN N)) x).X n) :
    (cp (φT N J) x).f n z = z - (cp (shN N J) x).f n z := by
  rw [φT, cp_subHom, act_sub, cp_id]; rfl

private theorem raise1 (n : ℤ) (m : ℕ) (c : (Fb (N m) x).X (n + 1)) (hc : (Fb (N m) x).d (n + 1)
    (n + 1 + 1) c = 0) :
    cinr (cp (φT N J) x) (n + 1) ((iT N x m).f (n + 1) c) =
      cinr (cp (φT N J) x) (n + 1) ((iT N x (m + 1)).f (n + 1) ((cp (J m) x).f (n + 1) c)) +
      (mappingCone (cp (φT N J) x)).d n (n + 1) (cinl (cp (φT N J) x) n ((iT N x m).f (n + 1) c))
          := by
  apply cone_ext
  · rw [map_add, cfst_d, cfst_cinr, cfst_cinr, cfst_cinl, ← fd, hc, map_zero, neg_zero, add_zero]
  · rw [map_add, csnd_d, csnd_cinr, csnd_cinr, csnd_cinl, cfst_cinl, map_zero, add_zero, φT_apply]
    have : (cp (shN N J) x).f (n + 1) ((iT N x m).f (n + 1) c) =
      (iT N x (m + 1)).f (n + 1) ((cp (J m) x).f (n + 1) c) :=
      el (congrArg (fun f => f.f (n + 1)) (i_sh N J x m)) c
    rw [this]
    exact (add_sub_cancel _ _).symm

private theorem raise (n : ℤ) (m : ℕ) (r : ℕ) : ∀ (c : (Fb (N m) x).X (n + 1)),
    (Fb (N m) x).d (n + 1) (n + 1 + 1) c = 0 → ∃ c' y, (Fb (N (m+r)) x).d (n + 1) (n + 1 + 1) c' =
        0 ∧
    cinr (cp (φT N J) x) (n + 1) ((iT N x m).f (n + 1) c) =
      cinr (cp (φT N J) x) (n + 1) ((iT N x (m+r)).f (n + 1) c') +
      (mappingCone (cp (φT N J) x)).d n (n + 1) y := by
  induction r with
  | zero => intro c hc; exact ⟨c, 0, hc, by rw [map_zero, add_zero]; rfl⟩
  | succ r ih =>
    intro c hc
    obtain ⟨c', y, hc', h⟩ := ih c hc
    exact ⟨(cp (J (m+r)) x).f (n + 1) c', cinl (cp (φT N J) x) n ((iT N x (m+r)).f (n + 1) c') + y,
      (fd (cp (J (m+r)) x) (n + 1) c').symm.trans (by rw [hc', map_zero]),
      by rw [h, raise1 N J x n (m+r) c' hc', map_add, add_assoc]; rfl⟩

private theorem raise' (n : ℤ) (m m' : ℕ) (h : m ≤ m') (c : (Fb (N m) x).X (n + 1))
    (hc : (Fb (N m) x).d (n + 1) (n + 1 + 1) c = 0) : ∃ c' y, (Fb (N m') x).d (n + 1) (n + 1 + 1)
        c' = 0 ∧
    cinr (cp (φT N J) x) (n + 1) ((iT N x m).f (n + 1) c) =
      cinr (cp (φT N J) x) (n + 1) ((iT N x m').f (n + 1) c') +
      (mappingCone (cp (φT N J) x)).d n (n + 1) y := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  exact raise N J x n m r c hc

private theorem tel_surj (n : ℤ) (z : (mappingCone (cp (φT N J) x)).X (n + 1))
    (hz : (mappingCone (cp (φT N J) x)).d (n + 1) (n + 1 + 1) z = 0) :
    ∃ m c y, (Fb (N m) x).d (n + 1) (n + 1 + 1) c = 0 ∧
      z = cinr (cp (φT N J) x) (n + 1) ((iT N x m).f (n + 1) c) +
        (mappingCone (cp (φT N J) x)).d n (n + 1) y := by
  let φ := cp (φT N J) x
  let ι := fun i => cp (Sigma.ι (NN N) i) x
  have hu : (Fb (∐ (NN N)) x).d (n + 1 + 1) (n + 1 + 1 + 1) (cfst φ (n + 1) z) = 0 := by
    have := congrArg (cfst φ _) hz
    rwa [cfst_d, map_zero, neg_eq_zero] at this
  have hv := congrArg (csnd φ _) hz
  rw [csnd_d, map_zero, φT_apply] at hv
  have hπ : ∀ m, ∃ s, (Fb (N m) x).d (n + 1) (n + 1 + 1) s = (πT N x m).f (n + 1 + 1) (cfst φ (n +
      1) z) := by
    intro m
    have hv' := congrArg ((πT N x m).f (n + 1 + 1)) hv
    rw [map_add, map_sub, map_zero, fd] at hv'
    induction m with
    | zero =>
      refine ⟨-(πT N x 0).f (n + 1) (csnd φ (n + 1) z), ?_⟩
      have e : (πT N x 0).f (n + 1 + 1) ((cp (shN N J) x).f (n + 1 + 1) (cfst φ (n + 1) z)) = 0 :=
        el (congrArg (fun f => f.f (n + 1 + 1)) (sh_π_zero N J x)) _
      rw [e, sub_zero] at hv'
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hv').symm
    | succ m ih =>
      have hv2 := congrArg ((πT N x m).f (n + 1 + 1)) hv
      rw [map_add, map_sub, map_zero, fd] at hv2
      obtain ⟨s, hs⟩ := ih hv2
      refine ⟨(cp (J m) x).f (n + 1) s - (πT N x (m + 1)).f (n + 1) (csnd φ (n + 1) z), ?_⟩
      have e : (πT N x (m + 1)).f (n + 1 + 1) ((cp (shN N J) x).f (n + 1 + 1) (cfst φ (n + 1) z)) =
          (cp (J m) x).f (n + 1 + 1) ((πT N x m).f (n + 1 + 1) (cfst φ (n + 1) z)) :=
        el (congrArg (fun f => f.f (n + 1 + 1)) (sh_π_succ N J x m)) _
      rw [e] at hv'
      rw [map_sub, ← fd, hs]
      exact ab_aux hv'
  choose s hs using hπ
  obtain ⟨S, hS⟩ := sum_finite ι (evalCoproductIsColimit (NN N) (op x)) (n + 1 + 1) (cfst φ (n +
      1) z)
  let t := ∑ a ∈ S, (ι a).f (n + 1) (s a.down)
  have ht : (Fb (∐ (NN N)) x).d (n + 1) (n + 1 + 1) t = cfst φ (n + 1) z := by
    dsimp only [t]
    rw [map_sum]
    conv_rhs => rw [hS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← fd]
    exact congrArg _ (hs a.down)
  let v := csnd φ (n + 1) z + φ.f (n + 1) t
  have hzv : z = cinr φ (n + 1) v + (mappingCone φ).d n (n + 1) (-cinl φ n t) := by
    apply cone_ext
    · rw [map_add, map_neg, map_neg, cfst_d, cfst_cinr, cfst_cinl, ht, neg_neg, zero_add]
    · rw [map_add, map_neg, map_neg, csnd_d, csnd_cinr, csnd_cinl, cfst_cinl, map_zero, add_zero]
      exact (add_neg_cancel_right _ _).symm
  have hdv : (Fb (∐ (NN N)) x).d (n + 1) (n + 1 + 1) v = 0 := by
    have e := congrArg (csnd φ _) hz
    rw [csnd_d, map_zero] at e
    dsimp only [v]
    rw [map_add, ← fd, ht]; exact (add_comm _ _).trans e
  obtain ⟨S', hS'⟩ := sum_finite ι (evalCoproductIsColimit (NN N) (op x)) (n + 1) v
  have key : ∀ S' : Finset (ULift.{u} ℕ), ∃ m c y, (Fb (N m) x).d (n + 1) (n + 1 + 1) c = 0 ∧
      cinr φ (n + 1) (∑ a ∈ S', (ι a).f (n + 1) ((πT N x a.down).f (n + 1) v)) =
        cinr φ (n + 1) ((iT N x m).f (n + 1) c) + (mappingCone φ).d n (n + 1) y := by
    classical
    intro S'
    induction S' using Finset.induction_on with
    | empty => exact ⟨0, 0, 0, map_zero _, by simp⟩
    | insert a S' ha ih =>
      obtain ⟨m, c, y, hc, h⟩ := ih
      have hc1 : (Fb (N a.down) x).d (n + 1) (n + 1 + 1) ((πT N x a.down).f (n + 1) v) = 0 := by
        rw [← fd, hdv, map_zero]
      obtain ⟨c1, y1, h1, h1'⟩ := raise' N J x n m (max m a.down) (le_max_left _ _) c hc
      obtain ⟨c2, y2, h2, h2'⟩ := raise' N J x n a.down (max m a.down) (le_max_right _ _) _ hc1
      refine ⟨max m a.down, c2 + c1, y2 + (y1 + y), by rw [map_add, h1, h2, add_zero], ?_⟩
      rw [Finset.sum_insert ha, map_add, h, h1']
      refine (congrArg (· + _) h2').trans ?_
      simp only [map_add]
      abel
  obtain ⟨m, c, y, hc, h⟩ := key S'
  refine ⟨m, c, y + (-cinl φ n t), hc, ?_⟩
  rw [map_add, ← add_assoc, ← h]
  refine hzv.trans (congrArg (cinr φ (n + 1) · + _) hS')

end Tel

end

section

variable {k : Type (u + 1)} [CommRing k] {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
  [Linear k 𝒞] {p W : CochainComplex 𝒞 ℤ → Prop}
variable [HasDerivedCategory.{t} 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
variable {M : RightModule k (fullDG k p)}

/-- the initial stage -/
private theorem exists_stage (hps : ∀ (K : CochainComplex 𝒞 ℤ) (n : ℤ), p K → p (K⟦n⟧))
    (hW : Localizing.{u} W)
    (hc : ∀ (P : CochainComplex 𝒞 ℤ), p P → ∀ (A : Type u) (K : A → CochainComplex 𝒞 ℤ),
      (∀ a, W (K a)) → ∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (∐ K),
        ∃ (s : Finset A) (h : ∀ a, DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (K a)),
          f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a)) :
    Nonempty (Stage p W M) :=
  ⟨{ E := ∐ (PEmpty.elim : PEmpty.{u + 1} → CochainComplex 𝒞 ℤ)
     hE := hW.sum _ _ nofun
     N := ∐ (PEmpty.elim : PEmpty.{u + 1} → RightModule k (fullDG k p))
     a := sumYon _ _ nofun
     ha := good_sum hps _ _ (fun P hP f => hc P hP _ _ nofun f) _ nofun
     b := Sigma.desc nofun }⟩

section TelD
omit [HasDerivedCategory.{t} 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
variable (N : ℕ → RightModule k (fullDG k p)) (EE : ℕ → CochainComplex 𝒞 ℤ)
    [HasCoproduct fun i : ULift.{u} ℕ => EE i.down]
    (α : ∀ n, N n ⟶ yon p (EE n)) (β : ∀ n, N n ⟶ M)
    (J : ∀ n, N n ⟶ N (n + 1)) (e : ∀ n, EE n ⟶ EE (n + 1))

private abbrev KT (i : ULift.{u} ℕ) := EE i.down

private def shK : ∐ (KT EE) ⟶ ∐ (KT EE) := Sigma.desc fun i => e i.down ≫ Sigma.ι (KT EE) ⟨i.down
    + 1⟩

private def aT : ∐ (NN N) ⟶ yon p (∐ (KT EE)) := sumYon (NN N) (KT EE) (fun i => α i.down)

private theorem ι_aT (i : ULift.{u} ℕ) : Sigma.ι (NN N) i ≫ aT N EE α = α i.down ≫ yonMap p
    (Sigma.ι (KT EE) i) :=
  Sigma.ι_comp_desc _ _

private theorem tel_comm (hJa : ∀ n, J n ≫ α (n + 1) = α n ≫ yonMap p (e n)) :
    φT N J ≫ aT N EE α = aT N EE α ≫ yonMap p (𝟙 (∐ (KT EE)) - shK EE e) := by
  refine Sigma.hom_ext _ _ fun i => ?_
  have h1 : Sigma.ι (NN N) i ≫ shN N J ≫ aT N EE α = α i.down ≫ yonMap p
      (e i.down ≫ Sigma.ι (KT EE) ⟨i.down + 1⟩) := by
    rw [shN, Sigma.ι_comp_desc_assoc, Category.assoc, ι_aT, reassoc_of% (hJa i.down), yonMap_comp]
  have h2 : Sigma.ι (NN N) i ≫ aT N EE α ≫ yonMap p (shK EE e) = α i.down ≫ yonMap p
      (e i.down ≫ Sigma.ι (KT EE) ⟨i.down + 1⟩) := by
    rw [reassoc_of% (ι_aT N EE α i), yonMap_comp, shK, Sigma.ι_comp_desc]
  rw [φT, subHom_comp, comp_subHom, yonMap_sub, comp_subHom, comp_subHom, yonMap_id,
      Category.id_comp, Category.comp_id, h1, h2]

private def bT : ∐ (NN N) ⟶ M := Sigma.desc fun i => β i.down

private theorem ι_bT (m : ℕ) : Sigma.ι (NN N) ⟨m⟩ ≫ bT N β = β m := Sigma.ι_comp_desc _ _

private theorem φb (hJb : ∀ n, J n ≫ β (n + 1) = β n) (x : fullDG k p) (n z) :
    (cp (bT N β) x).f n ((cp (φT N J) x).f n z) = 0 := by
  have hshb : shN N J ≫ bT N β = bT N β := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [shN, Sigma.ι_comp_desc_assoc, Category.assoc, ι_bT, hJb]
    exact (ι_bT N β i.down).symm
  have e : (cp (bT N β) x).f n ((cp (shN N J) x).f n z) = (cp (bT N β) x).f n z := by
    have := el (congrArg (fun f => (cp f x).f n) hshb) z
    rw [cp_comp] at this
    exact this
  rw [φT_apply, map_sub, e, sub_self]

private def bC (hJb : ∀ n, J n ≫ β (n + 1) = β n) : coneModule (φT N J) ⟶ M :=
  desc₀ (φT N J) (bT N β) (φb N β J hJb)

private theorem bC_cinr (hJb : ∀ n, J n ≫ β (n + 1) = β n) (x) (n : ℤ) (m : ℕ) (c : (Fb (N m) x).X
    n) :
    (cp (bC N β J hJb) x).f n (cinr (cp (φT N J) x) n ((iT N x m).f n c)) = (cp (β m) x).f n c := by
  refine (cp_desc₀ _ _ _ _ _ _).trans ?_
  rw [csnd_cinr, ← ι_bT N β, cp_comp]; rfl

private theorem d_cinr_i (x : fullDG k p) (n : ℤ) (m : ℕ) (c : (Fb (N m) x).X n) :
    (mappingCone (cp (φT N J) x)).d n (n + 1) (cinr (cp (φT N J) x) n ((iT N x m).f n c)) =
      cinr (cp (φT N J) x) (n + 1) ((iT N x m).f (n + 1) ((Fb (N m) x).d n (n + 1) c)) := by
  apply cone_ext
  · rw [cfst_d, cfst_cinr, cfst_cinr, map_zero, neg_zero]
  · rw [csnd_d, csnd_cinr, csnd_cinr, cfst_cinr, map_zero, zero_add, fd]

private theorem bC_surj (hJb : ∀ n, J n ≫ β (n + 1) = β n) (P : fullDG k p)
    (hK : ∀ n c w', (Fb (N n) P).d 0 (0 + 1) c = 0 →
        (cp (β n) P).f 0 c = (Fb M P).d (-1) 0 w' →
        ∃ t, (Fb (N (n + 1)) P).d (-1) 0 t = (cp (J n) P).f 0 c ∧
          ∃ r, (cp (β (n + 1)) P).f (-1) t - w' = (Fb M P).d (-2) (-1) r)
    (w : (Fb M P).X (-1)) (hw : (Fb M P).d (-1) 0 w = 0) :
    ∃ t r, (mappingCone (cp (φT N J) P)).d (-1) 0 t = 0 ∧
      (cp (bC N β J hJb) P).f (-1) t - w = (Fb M P).d (-2) (-1) r := by
  obtain ⟨t, ht, r, hr⟩ := hK 0 0 w (map_zero _) (by rw [hw, map_zero])
  refine ⟨cinr _ (-1) ((iT N _ 1).f (-1) t), r, ?_, ?_⟩
  · refine (d_cinr_i N J _ (-1) 1 t).trans ?_
    have ht' : (Fb (N 1) P).d (-1) (-1 + 1) t = 0 := Eq.trans ht (map_zero _)
    rw [ht', map_zero, map_zero]
  · rw [bC_cinr]; exact hr

private theorem bC_inj (hJb : ∀ n, J n ≫ β (n + 1) = β n) (P : fullDG k p)
    (hK : ∀ n c w', (Fb (N n) P).d 0 (0 + 1) c = 0 →
        (cp (β n) P).f 0 c = (Fb M P).d (-1) 0 w' →
        ∃ t, (Fb (N (n + 1)) P).d (-1) 0 t = (cp (J n) P).f 0 c ∧
          ∃ r, (cp (β (n + 1)) P).f (-1) t - w' = (Fb M P).d (-2) (-1) r)
    (z : (mappingCone (cp (φT N J) P)).X (-1 + 1))
    (hz : (mappingCone (cp (φT N J) P)).d (-1 + 1) (-1 + 1 + 1) z = 0) (w : (Fb M P).X (-1))
    (hw : (cp (bC N β J hJb) P).f (-1 + 1) z = (Fb M P).d (-1) (-1 + 1) w) :
    ∃ y, (mappingCone (cp (φT N J) P)).d (-1) (-1 + 1) y = z := by
  obtain ⟨m, c, y, hc', h⟩ := tel_surj N J _ (-1) z hz
  have e1 : (cp (bC N β J hJb) P).f (-1 + 1) z = (cp (β m) P).f (-1 + 1) c +
      (Fb M _).d (-1) (-1 + 1) ((cp (bC N β J hJb) _).f (-1) y) := by
    refine (congrArg _ h).trans ((map_add ((cp (bC N β J hJb) P).f (-1 + 1)).hom _ _).trans ?_)
    exact congrArg₂ (fun u v : (Fb M P).X (-1 + 1) => u + v) (bC_cinr N β J hJb _ (-1 + 1) m c)
      (fd (cp (bC N β J hJb) P) (-1) y)
  have hw2 : (cp (β m) P).f (-1 + 1) c =
      (Fb M P).d (-1) (-1 + 1) (w - (cp (bC N β J hJb) P).f (-1) y) := by
    rw [map_sub, ← hw, e1, add_sub_cancel_right]
  obtain ⟨t, ht, r, hr⟩ := hK m c (w - (cp (bC N β J hJb) _).f (-1) y) hc' hw2
  have ht' : (Fb (N (m + 1)) P).d (-1) (-1 + 1) t = (cp (J m) _).f (-1 + 1) c := ht
  refine ⟨cinr _ (-1) ((iT N _ (m + 1)).f (-1) t) + (cinl _ (-1) ((iT N _ m).f (-1 + 1) c) + y), ?_⟩
  refine Eq.trans ?_ h.symm
  rw [raise1 N J _ (-1) m c hc', ← ht', ← d_cinr_i]
  rw [map_add, map_add, add_assoc]

end TelD

/-- the telescope as a stage -/
private def telStage (hps : ∀ (K : CochainComplex 𝒞 ℤ) (n : ℤ), p K → p (K⟦n⟧))
    (hW : Localizing.{u} W)
    (hc : ∀ (P : CochainComplex 𝒞 ℤ), p P → ∀ (A : Type u) (K : A → CochainComplex 𝒞 ℤ),
      (∀ a, W (K a)) → ∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (∐ K),
        ∃ (s : Finset A) (h : ∀ a, DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (K a)),
          f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a))
    (N : ℕ → RightModule k (fullDG k p)) (EE : ℕ → CochainComplex 𝒞 ℤ)
    (hEE : ∀ n, W (EE n)) (α : ∀ n, N n ⟶ yon p (EE n)) (hα : ∀ n, GoodYon (α n))
    (β : ∀ n, N n ⟶ M)
    (J : ∀ n, N n ⟶ N (n + 1)) (e : ∀ n, EE n ⟶ EE (n + 1))
    (hJa : ∀ n, J n ≫ α (n + 1) = α n ≫ yonMap p (e n))
    (hJb : ∀ n, J n ≫ β (n + 1) = β n) : Stage p W M where
  E := mappingCone (𝟙 (∐ (KT EE)) - shK EE e)
  hE :=
    have h : W (∐ (KT EE)) := hW.sum _ (KT EE) fun i => hEE i.down
    hW.cone (𝟙 (∐ (KT EE)) - shK EE e) h h
  N := coneModule (φT N J)
  a := coneYon _ _ _ _ (tel_comm N EE α J e hJa)
  ha :=
    have haT : GoodYon (aT N EE α) := good_sum hps (NN N) (KT EE)
      (fun P hP f => hc P hP _ (KT EE) (fun i => hEE i.down) f) _ fun i => hα i.down
    good_cone _ _ _ _ (tel_comm N EE α J e hJa) haT haT
  b := bC N β J hJb

/-- A telescope stage `s` whose map `s.b : s.N ⟶ M` is surjective on `H⁻¹` (every `(-1)`-cycle
is hit modulo a boundary) and injective on `H⁰` at every shifted representative
`shP hps (rep i) n` (upgraded to a pointwise quasi-isomorphism once `rep` covers all tests). -/
private theorem tel_total (hp : ∀ K, p K → K.IsKInjective)
    (hps : ∀ (K : CochainComplex 𝒞 ℤ) (n : ℤ), p K → p (K⟦n⟧))
    (hW : Localizing.{u} W) (hpW : ∀ K, p K → W K)
    (hc : ∀ (P : CochainComplex 𝒞 ℤ), p P → ∀ (A : Type u) (K : A → CochainComplex 𝒞 ℤ),
      (∀ a, W (K a)) → ∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (∐ K),
        ∃ (s : Finset A) (h : ∀ a, DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (K a)),
          f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a))
    {ι : Type u} (rep : ι → fullDG k p)
    (hsmall : ∀ (x : fullDG k p) (n : ℤ), Small.{u} ((Fb M x).homology n)) :
    ∃ s : Stage p W M, ∀ i n,
      (∀ w : (Fb M (shP hps (rep i) n)).X (-1), (Fb M _).d (-1) 0 w = 0 →
        ∃ t r, (Fb s.N _).d (-1) 0 t = 0 ∧ (cp s.b _).f (-1) t - w = (Fb M _).d (-2) (-1) r) ∧
      (∀ z : (Fb s.N (shP hps (rep i) n)).X 0, (Fb s.N _).d 0 (0 + 1) z = 0 → ∀ w,
        (cp s.b _).f 0 z = (Fb M _).d (-1) 0 w → ∃ y, (Fb s.N _).d (-1) 0 y = z) := by
  obtain ⟨s₀⟩ := exists_stage (M := M) hps hW hc
  choose nx jj ee h1 h2 h3 using next (M := M) hp hps hW hpW hc rep hsmall
  let S : ℕ → Stage p W M := fun n => Nat.rec s₀ (fun _ s => nx s) n
  refine ⟨telStage hps hW hc (fun n => (S n).N) (fun n => (S n).E) (fun n => (S n).hE)
    (fun n => (S n).a) (fun n => (S n).ha) (fun n => (S n).b) (fun n => jj (S n))
    (fun n => ee (S n)) (fun n => h1 (S n)) (fun n => h2 (S n)), fun i m => ⟨?_, ?_⟩⟩
  · exact bC_surj (fun n => (S n).N) (fun n => (S n).b) (fun n => jj (S n)) (fun n => h2 (S n)) _
      fun n => h3 (S n) i m
  · exact bC_inj (fun n => (S n).N) (fun n => (S n).b) (fun n => jj (S n)) (fun n => h2 (S n)) _
      fun n => h3 (S n) i m

end

section

private theorem mu {F A B : Type*} [AddCommGroup A] [AddCommGroup B] [FunLike F A B]
    [AddMonoidHomClass F A B] (f : F) (e : ℤˣ) (z : A) : f (e • z) = e • f z := by
  rw [Units.smul_def, map_zsmul, ← Units.smul_def]

section Act
variable {k : Type u} [CommRing k] {C : DGCat k} (N : RightModule k C)

private theorem act_comp {x y w : C} {q r s : ℤ} (f : DGHom k q x y) (g : DGHom k r y w) (h : q +
    r = s)
    (n l m : ℤ) (h1 : n + r = l) (h2 : l + q = m) (z : (Fb N w).X n) :
    act N (dgComp k f g h) n m (by omega) z = act N f l m h2 (act N g n l h1 z) :=
  dgMap_dgComp_v_apply w N.toEnrichedFunctor f g h z l m h1 (by omega)

private theorem act_add {x y : C} {q : ℤ} (f g : DGHom k q x y) (i j : ℤ) (h : i + q = j)
    (z : (Fb N y).X i) : act N (f + g) i j h z = act N f i j h z + act N g i j h z := by
  have : (N.toEnrichedFunctor.dgMap q (X := op y) (Y := op x) (f + g)) =
    N.toEnrichedFunctor.dgMap q (X := op y) (Y := op x) f +
      N.toEnrichedFunctor.dgMap q (X := op y) (Y := op x) g :=
    map_add (N.toEnrichedFunctor.dgMap q (X := op y) (Y := op x)) f g
  exact congrArg (fun w : Cochain (Fb N y) (Fb N x) q => (w.v i j h).hom z) this

private theorem act_units {x y : C} {q : ℤ} (e : ℤˣ) (f : DGHom k q x y) (i j : ℤ) (h : i + q = j)
    (z : (Fb N y).X i) : act N (e • f) i j h z = e • act N f i j h z := by
  have : (N.toEnrichedFunctor.dgMap q (X := op y) (Y := op x) (e • f)) =
    e • N.toEnrichedFunctor.dgMap q (X := op y) (Y := op x) f :=
    by rw [Units.smul_def, Units.smul_def]; exact map_zsmul (N.toEnrichedFunctor.dgMap q (X := op
        y) (Y := op x)) _ _
  exact congrArg (fun w : Cochain (Fb N y) (Fb N x) q => (w.v i j h).hom z) this

private theorem act_id (x : C) (i : ℤ) (z : (Fb N x).X i) : act N (dgId k x) i i (add_zero i) z =
    z := by
  have : (N.toEnrichedFunctor.dgMap 0 (X := op x) (Y := op x) (dgId k x)) =
      dgId k (Fb N x) := by
    rw [← dgId_op, N.toEnrichedFunctor.dgMap_dgId]
  have h2 := this.trans (dgId_linearHomComplex (R := k) (Fb N x))
  refine (congrArg (fun w : Cochain (Fb N x) (Fb N x) 0 => (w.v i i (add_zero i)).hom z) h2).trans
      ?_
  exact el (Cochain.ofHom_v (𝟙 (Fb N x)) i) z

private theorem act_dg {x y : C} {q : ℤ} (f : DGHom k q x y) (i j j' i' : ℤ) (h : i + (q + 1) = j')
    (h1 : i + q = j) (h2 : i + 1 = i') (z : (Fb N y).X i) :
    act N (dgDifferential k q f) i j' h z = (Fb N x).d j j' (act N f i j h1 z) +
      (q + 1).negOnePow • act N f i' j' (by omega) ((Fb N y).d i i' z) := by
  have : (N.toEnrichedFunctor.dgMap (q + 1) (X := op y) (Y := op x) (dgDifferential k q f)) =
      dgDifferential k q (N.toEnrichedFunctor.dgMap q (X := op y) (Y := op x) f) :=
    N.toEnrichedFunctor.dgMap_dgDifferential (X := op y) (Y := op x) f
  have h3 := this.trans (dgDifferential_linearHomComplex (R := k) q _)
  refine (congrArg (fun w : Cochain (Fb N y) (Fb N x) (q + 1) => (w.v i j' h).hom z) h3).trans ?_
  dsimp only
  rw [δ_v q (q + 1) rfl _ i j' h j i' (by omega) h2]
  rfl

private theorem act_closed {x y : C} {q : ℤ} (f : DGHom k q x y) (hf : dgDifferential k q f = 0)
    (i j j' i' : ℤ) (h1 : i + q = j) (hj : j + 1 = j')
    (h2 : i + 1 = i') (z : (Fb N y).X i) :
    (Fb N x).d j j' (act N f i j h1 z) =
      -((q + 1).negOnePow • act N f i' j' (by omega) ((Fb N y).d i i' z)) := by
  have h := act_dg N f i j j' i' (by omega) h1 h2 z
  have h0 : act N (0 : DGHom k (q + 1) x y) i j' (by omega) z = 0 := by
    have := act_add N (0 : DGHom k (q + 1) x y) 0 i j' (by omega) z
    rw [add_zero] at this
    simpa using this
  rw [hf, h0] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- a homotopy equivalence of degree `q` -/
private structure HE (x P : C) (q : ℤ) where
  μ : DGHom k q x P
  ν : DGHom k (-q) P x
  hμ : dgDifferential k q μ = 0
  hν : dgDifferential k (-q) ν = 0
  h : DGHom k (-1) x x
  δh : DGHom k 0 x x
  hδ : dgDifferential k (-1) h = δh
  ε : ℤˣ
  eq : dgComp k μ ν (add_neg_cancel q) = ε • (dgId k x + δh)

private theorem HE.act {x P : C} {q : ℤ} (H : HE x P q) (j l : ℤ) (hl : l + q = j + 1)
    (z : (Fb N x).X (j + 1)) (hz : (Fb N x).d (j + 1) (j + 1 + 1) z = 0) :
    z = H.ε • AllPerfectTestsYoneda.act N H.μ l (j + 1) hl (AllPerfectTestsYoneda.act N H.ν (j +
        1) l (by omega) z) -
      (Fb N x).d j (j + 1) (AllPerfectTestsYoneda.act N H.h (j + 1) j (by omega) z) := by
  have e := act_comp N H.μ H.ν (add_neg_cancel q) (j + 1) l (j + 1) (by omega) hl z
  rw [H.eq, act_units, act_add, act_id, ← H.hδ] at e
  have e2 := act_dg N H.h (j + 1) j (j + 1) (j + 1 + 1) (by omega) (by omega) rfl z
  rw [hz, map_zero, smul_zero, add_zero] at e2
  rw [← e, smul_smul, Int.units_mul_self, one_smul]
  exact eq_sub_of_add_eq (congrArg (z + ·) e2.symm)

variable {N} {M : RightModule k C}

private theorem quasiIso_of_HE (b : N ⟶ M) (x : C) (P : ℤ → C) (H : ∀ q, HE x (P q) q)
    (hs : ∀ q, ∀ w : (Fb M (P q)).X (-1), (Fb M _).d (-1) 0 w = 0 →
        ∃ t r, (Fb N _).d (-1) 0 t = 0 ∧ (cp b _).f (-1) t - w = (Fb M _).d (-2) (-1) r)
    (hi : ∀ q, ∀ z : (Fb N (P q)).X 0, (Fb N _).d 0 (0 + 1) z = 0 → ∀ w,
        (cp b _).f 0 z = (Fb M _).d (-1) 0 w → ∃ y, (Fb N _).d (-1) 0 y = z) :
    QuasiIso (cp b x) := by
  rw [quasiIso_iff]
  intro n
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j + 1 := ⟨n - 1, by omega⟩
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ j (j + 1) (j + 1 + 1) (by simp) (by simp)]
  constructor
  · intro v hv w hw
    have e := (H (j + 1)).act N j 0 (by omega) v hv
    obtain ⟨y, hy⟩ := hi (j + 1) (act N (H (j + 1)).ν (j + 1) 0 (by omega) v) (by
        rw [act_closed N _ (H (j + 1)).hν (j + 1) 0 (0 + 1) (j + 1 + 1) (by omega) rfl rfl, hv,
            map_zero,
          smul_zero, neg_zero])
      (-((-(j + 1) + 1).negOnePow • act M (H (j + 1)).ν j (-1) (by omega) w)) (by
        rw [cp_act, ← hw, map_neg, mu,
          act_closed M _ (H (j + 1)).hν j (-1) 0 (j + 1) (by omega) (by omega) rfl, smul_neg,
              neg_neg,
          smul_smul, Int.units_mul_self, one_smul])
    have e2 := act_closed N _ (H (j + 1)).hμ (-1) j (j + 1) 0 (by omega) rfl (by omega) y
    rw [hy] at e2
    refine ⟨-((H (j + 1)).ε • (j + 1 + 1).negOnePow • act N (H (j + 1)).μ (-1) j (by omega) y) -
      act N (H (j + 1)).h (j + 1) j (by omega) v, ?_⟩
    refine Eq.trans ?_ e.symm
    rw [map_sub, map_neg, mu, mu, e2, smul_neg, smul_neg, neg_neg, smul_smul ((j + 1 +
        1).negOnePow),
      Int.units_mul_self, one_smul]
  · intro v hv
    have e := (H (j + 2)).act M j (-1) (by omega) v hv
    obtain ⟨t, r, ht, hr⟩ := hs (j + 2) (act M (H (j + 2)).ν (j + 1) (-1) (by omega) v) (by
        rw [act_closed M _ (H (j + 2)).hν (j + 1) (-1) 0 (j + 1 + 1) (by omega) rfl rfl, hv,
            map_zero,
          smul_zero, neg_zero])
    have e2 := act_closed M _ (H (j + 2)).hμ (-2) j (j + 1) (-1) (by omega) rfl (by omega) r
    rw [← hr, map_sub, ← cp_act] at e2
    refine ⟨(H (j + 2)).ε • act N (H (j + 2)).μ (-1) (j + 1) (by omega) t,
      (H (j + 2)).ε • (j + 2 + 1).negOnePow • act M (H (j + 2)).μ (-2) j (by omega) r -
      act M (H (j + 2)).h (j + 1) j (by omega) v, ?_, ?_⟩
    · rw [Units.smul_def, map_zsmul, act_closed N _ (H (j + 2)).hμ (-1) (j + 1) (j + 1 + 1) 0 (by
        omega) rfl
        (by omega), ht, map_zero, smul_zero, neg_zero, smul_zero]
    · refine Eq.trans ?_ e.symm
      rw [map_sub, mu, mu, mu, e2, smul_neg, smul_smul ((j + 2 + 1).negOnePow),
        Int.units_mul_self, one_smul, smul_neg, smul_sub]
      abel
end Act

end

section

variable {k : Type (u + 1)} [CommRing k] {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
  [Linear k 𝒞] {p W : CochainComplex 𝒞 ℤ → Prop}

/-- homotopic objects and their shifts -/
private theorem exists_HE (hps : ∀ (K : CochainComplex 𝒞 ℤ) (n : ℤ), p K → p (K⟦n⟧)) (x K : fullDG
    k p)
    (e : DGHomotopyCategory.of k K ≅ DGHomotopyCategory.of k x) (q : ℤ) :
    Nonempty (HE x (shP hps K (-q)) q) := by
  obtain ⟨g, hg, hge⟩ := DGHomotopyCategory.exists_homOf_eq k e.hom
  obtain ⟨f, hf, hfe⟩ := DGHomotopyCategory.exists_homOf_eq k e.inv
  have h1 : dgCompZero k f g - dgId k x ∈ dgBoundaries k x x := by
    rw [← DGHomotopyCategory.homOf_eq_iff k (dgCompZero_mem_dgCycles k hf hg)
      ((mem_dgCycles k).mpr (dgDifferential_dgId k x)), ← DGHomotopyCategory.homOf_comp k _ _ hf hg,
      hge, hfe, e.inv_hom_id, DGHomotopyCategory.homOf_dgId]
  obtain ⟨h, hh⟩ := (mem_dgBoundaries k).1 h1
  let f' : Cochain x.obj K.obj 0 := f
  let g' : Cochain K.obj x.obj 0 := g
  have hf0 := (mem_dgCycles k).1 hf
  have hg0 := (mem_dgCycles k).1 hg
  have hf' : δ 0 1 f' = 0 := (dgDifferential_linearHomComplex (R := k) 0 f').symm.trans hf0
  have hg' : δ 0 1 g' = 0 := (dgDifferential_linearHomComplex (R := k) 0 g').symm.trans hg0
  let μ : Cochain x.obj (K.obj⟦-q⟧) q := f'.rightShift (-q) q (by omega)
  let ν : Cochain (K.obj⟦-q⟧) x.obj (-q) := g'.leftShift (-q) (-q) (by omega)
  have hμν : μ.comp ν (add_neg_cancel q) =
      ((-q) * (-q) + (-q * (-q - 1)) / 2).negOnePow • f'.comp g' (add_zero 0) := by
    ext i
    rw [Cochain.comp_v _ _ (add_neg_cancel q) i (i+q) i rfl (by omega), Cochain.units_smul_v,
      Cochain.comp_v _ _ (add_zero 0) i i i (add_zero i) (add_zero i),
      f'.rightShift_v (-q) q (by omega) i (i+q) rfl i (by omega),
      g'.leftShift_v (-q) (-q) (by omega) (i+q) i (by omega) i (by omega)]
    simp
  have hfg : (dgCompZero k f g : DGHom k 0 x x) = (f'.comp g' (add_zero 0)) := by
    rw [dgCompZero_def]
    refine (DGFullSubcategory.dgComp_eq (R := k) f g (add_zero 0)).trans ?_
    refine (dgComp_linearHomComplex (R := k) (f' : DGHom k 0 x.obj K.obj) g' (add_zero 0)).trans ?_
    simp
  refine ⟨{ μ := μ, ν := ν, hμ := ?_, hν := ?_, h := h, δh := dgCompZero k f g - dgId k x
            hδ := hh, ε := (q * -q).negOnePow * ((-q) * (-q) + (-q * (-q - 1)) / 2).negOnePow
            eq := ?_ }⟩
  · refine (dgDifferential_linearHomComplex (R := k) q μ).trans ?_
    rw [Cochain.δ_rightShift _ (-q) q (q + 1) (by omega) 1 (by omega), hf']
    simp
  · refine (dgDifferential_linearHomComplex (R := k) (-q) ν).trans ?_
    rw [Cochain.δ_leftShift _ (-q) (-q) (-q + 1) (by omega) 1 (by omega), hg']
    simp
  · refine (DGFullSubcategory.dgComp_eq (R := k) (X := x) (Y := shP hps K (-q)) (Z := x)
      μ ν (add_neg_cancel q)).trans ?_
    refine (dgComp_linearHomComplex (R := k) (μ : DGHom k q x.obj (K.obj⟦-q⟧)) ν
      (add_neg_cancel q)).trans ?_
    rw [hμν, add_sub_cancel, hfg, smul_smul]

section Lift
variable {C : DGCat k} {M N : RightModule k C}

/-- Given a pointwise quasi-isomorphism `b : N ⟶ M` with `M` cofibrant, there is a reverse
pointwise quasi-isomorphism `s : M ⟶ N` (constructed in the proof as a homotopy section of `b`).
-/
private theorem exists_section (hM : IsCofibrantModule M) (b : N ⟶ M) (hb : ∀ x, QuasiIso (cp b
    x)) :
    ∃ s : M ⟶ N, ∀ x, QuasiIso (cp s x) := by
  obtain ⟨ν, r, hν, hr⟩ := MathlibExt.CategoryTheory.DGModuleCofibrantHom.exists_dgDifferential_eq
    (l := -1) (0 : DGHom k (-1 + 1 + 1) M N) (moduleCycle (𝟙 M)) hM b (fun ⟨x⟩ => hb x) (map_zero _)
    ((dgDifferential_moduleCycle _).trans (zero_dgComp k _ _).symm)
  let s : M ⟶ N := ofCycle ν hν
  have hs : moduleCycle s = ν := moduleCycle_ofCycle _ _
  have hr' : dgDifferential k (-1) r = moduleCycle (s ≫ b) - moduleCycle (𝟙 M) := by
    rw [hr, moduleCycle_comp, hs]
  let g : M ⟶ M := ofCycle (moduleCycle (s ≫ b) - moduleCycle (𝟙 M)) (by
    rw [map_sub, dgDifferential_moduleCycle, dgDifferential_moduleCycle, sub_zero])
  have hg0 : moduleCycle g = moduleCycle (s ≫ b) - moduleCycle (𝟙 M) := moduleCycle_ofCycle _ _
  have hg : moduleCycle g = dgDifferential k (-1) r := hg0.trans hr'.symm
  have hgs (x : C) (n : ℤ) (z : (Fb M x).X n) :
      (cp g x).f n z = (cp b x).f n ((cp s x).f n z) - z := by
    have e1 := cp_eq (s ≫ b) x n z
    have e2 := cp_eq (𝟙 M) x n z
    rw [cp_comp] at e1
    rw [cp_id] at e2
    refine (cp_eq g x n z).trans ?_
    rw [hg0, map_sub]
    exact (congrArg₂ (fun u v : (Fb M x).X n => u - v) e1 e2).symm
  refine ⟨s, fun x => ?_⟩
  have key (n : ℤ) (z : (Fb M x).X (n + 1)) (hz : (Fb M x).d (n + 1) (n + 1 + 1) z = 0) :
      (cp b x).f (n + 1) ((cp s x).f (n + 1) z) - z = (Fb M x).d n (n + 1) (hc r x n z) := by
    rw [← hgs, hc_d r g hg.symm x n z, hz, map_zero, add_zero]
  rw [quasiIso_iff]
  intro n
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j + 1 := ⟨n - 1, by omega⟩
  have hbx := (HomologicalComplex.moduleCat_quasiIsoAt_iff (cp b x) j (j + 1) (j + 1 + 1) (by simp)
    (by simp)).1 ((hb x).quasiIsoAt _)
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ j (j + 1) (j + 1 + 1) (by simp) (by simp)]
  constructor
  · intro v hv w hw
    refine ⟨(cp b x).f j w - hc r x j v, ?_⟩
    rw [map_sub, ← key j v hv, ← fd, hw, sub_sub_cancel]
  · intro v hv
    have hv' : (Fb M x).d (j + 1) (j + 1 + 1) ((cp b x).f (j + 1) v) = 0 := by rw [← fd, hv,
        map_zero]
    have hv2 : (Fb N x).d (j + 1) (j + 1 + 1) ((cp s x).f (j + 1) ((cp b x).f (j + 1) v)) = 0 := by
      rw [← fd, hv', map_zero]
    obtain ⟨u, hu⟩ := hbx.1 (v - (cp s x).f (j + 1) ((cp b x).f (j + 1) v))
      (by rw [map_sub, hv, hv2, sub_zero]) (- hc r x j ((cp b x).f (j + 1) v)) (by
        rw [map_neg, ← key j _ hv', map_sub]; abel)
    exact ⟨(cp b x).f (j + 1) v, u, hv', by rw [hu]; abel⟩
end Lift

variable [IsGrothendieckAbelian.{u} 𝒞] [HasDerivedCategory.{t} 𝒞]

private theorem exists_quasiIso_yon {p W : CochainComplex 𝒞 ℤ → Prop}
    (hp : ∀ K, p K → K.IsKInjective) (hps : ∀ (K : CochainComplex 𝒞 ℤ) (n : ℤ), p K → p (K⟦n⟧))
    (hW : Localizing.{u} W) (hpW : ∀ K, p K → W K)
    (hc : ∀ (P : CochainComplex 𝒞 ℤ), p P → ∀ (A : Type u) (K : A → CochainComplex 𝒞 ℤ),
      (∀ a, W (K a)) → ∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (∐ K),
        ∃ (s : Finset A) (h : ∀ a, DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (K a)),
          f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a))
    {ι : Type u} (rep : ι → fullDG k p)
    (hrep : ∀ x : fullDG k p, ∃ i, Nonempty
      (DGHomotopyCategory.of k (rep i) ≅ DGHomotopyCategory.of k x))
    (M : RightModule k (fullDG k p)) (hM : IsCofibrantModule M)
    (hsmall : ∀ (x : fullDG k p) (n : ℤ),
      Small.{u} ((M.toEnrichedFunctor.obj (op x)).homology n)) :
    ∃ E : CochainComplex 𝒞 ℤ, E.IsKInjective ∧ W E ∧ ∃ f : M ⟶ yon p E,
      ∀ x, QuasiIso (moduleComponent f x) := by
  obtain ⟨s, hs⟩ := tel_total (M := M) hp hps hW hpW hc rep hsmall
  have hb (x) : QuasiIso (cp s.b x) := by
    obtain ⟨i, ⟨e⟩⟩ := hrep x
    exact quasiIso_of_HE s.b x (fun q => shP hps (rep i) (-q))
      (fun q => (exists_HE hps x (rep i) e q).some) (fun q => (hs i (-q)).1) (fun q => (hs i
          (-q)).2)
  obtain ⟨σ, hσ⟩ := exists_section hM s.b hb
  obtain ⟨I, i, hI, hi⟩ :=
    CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := 𝒞) s.E
  have ha (x) : QuasiIso (cp (s.a ≫ yonMap p i) x) := by
    rw [cp_comp, cp_yonMap, quasiIso_iff]
    intro n
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j + 1 := ⟨n - 1, by omega⟩
    rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ j (j + 1) (j + 1 + 1) (by simp) (by simp)]
    constructor
    · intro v hv w hw
      exact (quasiIso_of_goodAt (x := x.obj) (cp s.a x) (s.ha x) i j).2 v w hv
        (hw.symm.trans (linearHomComplex_d_hom_apply k x.obj I j (j + 1) w))
    · intro v hv
      obtain ⟨y, m, r, hy, hm, hr⟩ := (quasiIso_of_goodAt (x := x.obj) (cp s.a x) (s.ha x) i
          (j + 1)).1 v
        ((linearHomComplex_d_hom_apply k x.obj I (j + 1) (j + 1 + 1) v).symm.trans hv)
      obtain rfl : m = j := by omega
      exact ⟨y, r, hy, (congrArg (fun w : Cochain x.obj I (m + 1) =>
        vl (x := x.obj) (cp s.a x ≫ linearHomComplexPostcomp k x.obj i) (m + 1) y + w)
            ((linearHomComplex_d_hom_apply k x.obj I m (m + 1) r).trans
        hr.symm)).trans (add_sub_cancel _ _)⟩
  refine ⟨I, hI, (hW.quasiIso i hi).1 s.hE, σ ≫ s.a ≫ yonMap p i, fun ⟨x⟩ => ?_⟩
  have := hσ x
  have := ha x
  change QuasiIso (cp (σ ≫ s.a ≫ yonMap p i) x)
  rw [cp_comp]
  infer_instance

end

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
open CategoryTheory Limits DerivedCategory
universe u v w t s

variable {𝒞 : Type w} [Category.{v} 𝒞] [Abelian 𝒞]

private lemma homotopy_zero_pi {ι : Type s} [HasProductsOfShape ι 𝒞] (J : ι → CochainComplex 𝒞 ℤ)
    {A : CochainComplex 𝒞 ℤ} (f : A ⟶ ∏ᶜ J) (h : ∀ m, Nonempty (Homotopy (f ≫ Pi.π J m) 0)) :
    Nonempty (Homotopy f 0) := by
  replace h := fun m => (h m).some
  have hP : ∀ j, IsLimit (Fan.mk ((∏ᶜ J).X j) (fun m => (Pi.π J m).f j)) := fun j =>
    isLimitFanMkObjOfIsLimit (HomologicalComplex.eval 𝒞 (.up ℤ) j) J _ (productIsProduct J)
  have hext : ∀ {Z : 𝒞} (j : ℤ) (a b : Z ⟶ (∏ᶜ J).X j),
      (∀ m, a ≫ (Pi.π J m).f j = b ≫ (Pi.π J m).f j) → a = b := fun j a b hab =>
    (hP j).hom_ext (fun ⟨m⟩ => hab m)
  let H : ∀ i j, A.X i ⟶ (∏ᶜ J).X j := fun i j => (hP j).lift (Fan.mk _ (fun m => (h m).hom i j))
  have hH : ∀ i j m, H i j ≫ (Pi.π J m).f j = (h m).hom i j := fun i j m =>
    (hP j).fac (Fan.mk _ (fun m => (h m).hom i j)) ⟨m⟩
  refine ⟨{ hom := H, zero := fun i j hij => ?_, comm := fun i => ?_ }⟩
  · apply hext
    intro m
    rw [hH, (h m).zero i j hij, zero_comp]
  · apply hext
    intro m
    have h1 := (h m).comm i
    have h2 : dNext i (h m).hom = A.d i _ ≫ (h m).hom ((ComplexShape.up ℤ).next i) i := rfl
    have h3 : prevD i (h m).hom = (h m).hom i ((ComplexShape.up ℤ).prev i) ≫ (J m).d _ i := rfl
    have h4 : dNext i H = A.d i _ ≫ H ((ComplexShape.up ℤ).next i) i := rfl
    have h5 : prevD i H = H i ((ComplexShape.up ℤ).prev i) ≫ (∏ᶜ J).d _ i := rfl
    rw [h2, h3, HomologicalComplex.comp_f] at h1
    rw [h1, h4, h5]
    simp only [Preadditive.add_comp, Category.assoc, hH, ← HomologicalComplex.Hom.comm]
    rw [← Category.assoc (H i _), hH]
    simp

private lemma isKInjective_pi {ι : Type s} [HasProductsOfShape ι 𝒞] (J : ι → CochainComplex 𝒞 ℤ)
    (hJ : ∀ m, (J m).IsKInjective) : (∏ᶜ J).IsKInjective where
  nonempty_homotopy_zero f hA :=
    homotopy_zero_pi J f fun m => (hJ m).nonempty_homotopy_zero _ hA

variable [HasDerivedCategory.{t} 𝒞]

private lemma Qh_map_quotient {K L : CochainComplex 𝒞 ℤ} (g : K ⟶ L) :
    DerivedCategory.Qh.map ((HomotopyCategory.quotient 𝒞 (.up ℤ)).map g) =
      (quotientCompQhIso 𝒞).hom.app K ≫ DerivedCategory.Q.map g ≫
        (quotientCompQhIso 𝒞).inv.app L := by
  rw [← (quotientCompQhIso 𝒞).hom.naturality_assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

private lemma Q_map_surjective {K L : CochainComplex 𝒞 ℤ} [L.IsKInjective]
    (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ g : K ⟶ L, DerivedCategory.Q.map g = f := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient 𝒞 (.up ℤ)).obj K) L).surjective
    ((quotientCompQhIso 𝒞).hom.app K ≫ f ≫ (quotientCompQhIso 𝒞).inv.app L)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient 𝒞 (.up ℤ)).map_surjective g
  refine ⟨g, ?_⟩
  rw [Qh_map_quotient] at hg
  exact (cancel_mono ((quotientCompQhIso 𝒞).inv.app L)).1
    ((cancel_epi ((quotientCompQhIso 𝒞).hom.app K)).1 (by simpa only [Category.assoc] using hg))

private lemma Q_map_eq_zero_iff {K L : CochainComplex 𝒞 ℤ} [L.IsKInjective] (f : K ⟶ L) :
    DerivedCategory.Q.map f = 0 ↔ Nonempty (Homotopy f 0) := by
  constructor
  · intro h
    refine ⟨HomotopyCategory.homotopyOfEq _ _
      ((CochainComplex.IsKInjective.Qh_map_bijective _ L).injective ?_)⟩
    rw [Qh_map_quotient, Qh_map_quotient, h, Functor.map_zero]
  · rintro ⟨h⟩
    have h1 := Qh_map_quotient f
    rw [HomotopyCategory.eq_of_homotopy _ _ h, Functor.map_zero, Functor.map_zero] at h1
    have h2 := congrArg (fun z => (quotientCompQhIso 𝒞).inv.app K ≫ z ≫
      (quotientCompQhIso 𝒞).hom.app L) h1
    simpa using h2.symm

/-- Countable products exist in the derived category of a Grothendieck abelian category. -/
private theorem exists_product [IsGrothendieckAbelian.{u} 𝒞] (Y : ℕ → DerivedCategory 𝒞) :
    ∃ (T : DerivedCategory 𝒞) (p : ∀ k, T ⟶ Y k),
      (∀ (X : DerivedCategory 𝒞) (f : ∀ k, X ⟶ Y k), ∃ g : X ⟶ T, ∀ k, g ≫ p k = f k) ∧
      (∀ (X : DerivedCategory 𝒞) (g : X ⟶ T), (∀ k, g ≫ p k = 0) → g = 0) := by
  have h : ∀ k, ∃ (I : CochainComplex 𝒞 ℤ) (_ : I.IsKInjective),
      Nonempty (DerivedCategory.Q.obj I ≅ Y k) := fun k => by
    obtain ⟨I, f, hI, hf⟩ :=
      CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian.{u} 𝒞
        (DerivedCategory.Q.objPreimage (Y k))
    exact ⟨I, hI, ⟨(asIso (DerivedCategory.Q.map f)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso _⟩⟩
  choose I hI e using h
  replace e := fun k => (e k).some
  have := isKInjective_pi I hI
  refine ⟨DerivedCategory.Q.obj (∏ᶜ I), fun k => DerivedCategory.Q.map (Pi.π I k) ≫ (e k).hom,
    fun X f => ?_, fun X g hg => ?_⟩
  · let a := DerivedCategory.Q.objObjPreimageIso X
    choose φ hφ using fun k => Q_map_surjective (a.hom ≫ f k ≫ (e k).inv)
    refine ⟨a.inv ≫ DerivedCategory.Q.map (Pi.lift φ), fun k => ?_⟩
    rw [Category.assoc, ← Functor.map_comp_assoc, show Pi.lift φ ≫ Pi.π I k = φ k by simp, hφ]
    simp
  · let a := DerivedCategory.Q.objObjPreimageIso X
    obtain ⟨φ, hφ⟩ := Q_map_surjective (a.hom ≫ g)
    have h1 : DerivedCategory.Q.map φ = 0 := by
      rw [Q_map_eq_zero_iff]
      refine homotopy_zero_pi I φ fun m => ?_
      rw [← Q_map_eq_zero_iff, Functor.map_comp, hφ]
      have := hg m
      rw [← Category.assoc] at this
      rw [Category.assoc, ← cancel_mono (e m).hom, Category.assoc, this]
      simp
    rw [h1] at hφ
    simpa using hφ.symm

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
open CategoryTheory Limits DerivedCategory Pretriangulated
universe u v w t s

section

variable {𝒞 : Type w} [Category.{v} 𝒞] [Abelian 𝒞] [HasDerivedCategory.{t} 𝒞]

private abbrev tt : Triangulated.TStructure (DerivedCategory 𝒞) := DerivedCategory.TStructure.t

private lemma isIso_homology_truncLTι (X : DerivedCategory 𝒞) (n q : ℤ) (h : q < n) :
    IsIso ((homologyFunctor 𝒞 q).map ((tt.truncLTι n).app X)) := by
  have hT := tt.triangleLTGE_distinguished n X
  have h1 : Mono ((homologyFunctor 𝒞 q).map ((tt.triangleLTGE n).obj X).mor₁) := by
    rw [HomologySequence.mono_homologyMap_mor₁_iff _ hT (q - 1) q (by lia)]
    exact (isZero_of_isGE ((tt.truncGE n).obj X) n (q - 1) (by lia)).eq_of_src _ _
  have h2 : Epi ((homologyFunctor 𝒞 q).map ((tt.triangleLTGE n).obj X).mor₁) := by
    rw [HomologySequence.epi_homologyMap_mor₁_iff _ hT q]
    exact (isZero_of_isGE ((tt.truncGE n).obj X) n q (by lia)).eq_of_tgt _ _
  exact isIso_of_mono_of_epi ((homologyFunctor 𝒞 q).map ((tt.triangleLTGE n).obj X).mor₁)

private lemma isIso_homology_truncGEπ (X : DerivedCategory 𝒞) (n q : ℤ) (h : n ≤ q) :
    IsIso ((homologyFunctor 𝒞 q).map ((tt.truncGEπ n).app X)) := by
  have hT := tt.triangleLTGE_distinguished n X
  have h1 : Mono ((homologyFunctor 𝒞 q).map ((tt.triangleLTGE n).obj X).mor₂) := by
    rw [HomologySequence.mono_homologyMap_mor₂_iff _ hT q]
    exact (isZero_of_isLE ((tt.truncLT n).obj X) (n - 1) q (by lia)).eq_of_src _ _
  have h2 : Epi ((homologyFunctor 𝒞 q).map ((tt.triangleLTGE n).obj X).mor₂) := by
    rw [HomologySequence.epi_homologyMap_mor₂_iff _ hT q (q + 1) rfl]
    exact (isZero_of_isLE ((tt.truncLT n).obj X) (n - 1) (q + 1) (by lia)).eq_of_tgt _ _
  exact isIso_of_mono_of_epi ((homologyFunctor 𝒞 q).map ((tt.triangleLTGE n).obj X).mor₂)

/-- All cohomology objects lie in `Q`. -/
private abbrev Coh (Q : ObjectProperty 𝒞) (Y : DerivedCategory 𝒞) : Prop :=
  ∀ q : ℤ, Q ((homologyFunctor 𝒞 q).obj Y)

/-- `Hom(P, G[n]) = 0` for `G ∈ Q` and `n > N`. -/
private abbrev Van (Q : ObjectProperty 𝒞) (P : DerivedCategory 𝒞) (N : ℤ) : Prop :=
  ∀ G : 𝒞, Q G → ∀ n : ℤ, N < n → ∀ f : P ⟶ ((singleFunctor 𝒞 0).obj G)⟦n⟧, f = 0

/-- Shifted single objects. -/
private def singleShiftIso (G : 𝒞) (n q : ℤ) (h : n + q = 0) :
    ((singleFunctor 𝒞 0).obj G)⟦n⟧ ≅ (singleFunctor 𝒞 q).obj G :=
  ((singleFunctors 𝒞).shiftIso n q 0 h).app G

variable {Q : ObjectProperty 𝒞} [Q.IsClosedUnderIsomorphisms]

omit [Q.IsClosedUnderIsomorphisms] in
private lemma Van.single {P : DerivedCategory 𝒞} {N : ℤ} (hP : Van Q P N) {G : 𝒞} (hG : Q G) (q : ℤ)
    (h : N < -q) (f : P ⟶ (singleFunctor 𝒞 q).obj G) : f = 0 := by
  have h1 := hP G hG (-q) h (f ≫ (singleShiftIso G (-q) q (by lia)).inv)
  rw [← cancel_mono (singleShiftIso G (-q) q (by lia)).inv, h1, zero_comp]

private lemma Van.concentrated {P : DerivedCategory 𝒞} {N : ℤ} (hP : Van Q P N) (Y :
    DerivedCategory 𝒞)
    (q : ℤ) (h : N < -q) (hY : Coh Q Y) (h1 : Y.IsGE q) (h2 : Y.IsLE q) (f : P ⟶ Y) : f = 0 := by
  obtain ⟨G, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y q
  have hG : Q G := Q.prop_of_iso ((homologyFunctor 𝒞 q).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso 𝒞 q).app G) (hY q)
  rw [← cancel_mono e.hom, hP.single hG q h (f ≫ e.hom), zero_comp]

private lemma Coh.truncLT (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) {Y : DerivedCategory 𝒞} (hY : Coh Q Y) (n
    : ℤ) :
    Coh Q ((tt.truncLT n).obj Y) := fun q => by
  by_cases h : q < n
  · have := isIso_homology_truncLTι Y n q h
    exact Q.prop_of_iso (asIso ((homologyFunctor 𝒞 q).map ((tt.truncLTι n).app Y))).symm (hY q)
  · exact h0 _ (isZero_of_isLE _ (n - 1) q (by lia))

private lemma Coh.truncGE (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) {Y : DerivedCategory 𝒞} (hY : Coh Q Y) (n
    : ℤ) :
    Coh Q ((tt.truncGE n).obj Y) := fun q => by
  by_cases h : n ≤ q
  · have := isIso_homology_truncGEπ Y n q h
    exact Q.prop_of_iso (asIso ((homologyFunctor 𝒞 q).map ((tt.truncGEπ n).app Y))) (hY q)
  · exact h0 _ (isZero_of_isGE _ n q (by lia))

omit [Q.IsClosedUnderIsomorphisms] in
private lemma isLE_truncGE (Y : DerivedCategory 𝒞) (n b : ℤ) (h : Y.IsLE b) :
    ((tt.truncGE n).obj Y).IsLE b := by
  rw [isLE_iff]
  intro q hq
  by_cases h' : n ≤ q
  · have := isIso_homology_truncGEπ Y n q h'
    exact (isZero_of_isLE Y b q hq).of_iso
      (asIso ((homologyFunctor 𝒞 q).map ((tt.truncGEπ n).app Y))).symm
  · exact isZero_of_isGE _ n q (by lia)

omit [Q.IsClosedUnderIsomorphisms] in
private lemma isGE_truncLT (Y : DerivedCategory 𝒞) (n a : ℤ) (h : Y.IsGE a) :
    ((tt.truncLT n).obj Y).IsGE a := by
  rw [isGE_iff]
  intro q hq
  by_cases h' : q < n
  · have := isIso_homology_truncLTι Y n q h'
    exact (isZero_of_isGE Y a q hq).of_iso
      (asIso ((homologyFunctor 𝒞 q).map ((tt.truncLTι n).app Y)))
  · exact isZero_of_isLE _ (n - 1) q (by lia)

private lemma Van.bounded_aux (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) {P : DerivedCategory 𝒞} {N : ℤ}
    (hP : Van Q P N) (a : ℤ) (k : ℕ) : ∀ (Y : DerivedCategory 𝒞), Coh Q Y → Y.IsGE a →
      Y.IsLE (a + k - 1) → N < -(a + k - 1) → ∀ f : P ⟶ Y, f = 0 := by
  induction k with
  | zero =>
    intro Y hY h1 h2 _ f
    exact (tt.isZero Y (a + (0 : ℕ) - 1) a (by lia)).eq_of_tgt _ _
  | succ k ih =>
    intro Y hY h1 h2 h3 f
    have hT := tt.triangleLTGE_distinguished (a + k) Y
    have h4 : f ≫ ((tt.triangleLTGE (a + k)).obj Y).mor₂ = 0 :=
      hP.concentrated ((tt.truncGE (a + k)).obj Y) (a + k) (by push_cast at h3; lia)
        (hY.truncGE h0 _) inferInstance
        (isLE_truncGE Y _ _ (by push_cast at h2; rwa [← add_assoc, add_sub_cancel_right] at h2)) _
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT f h4
    have h5 := ih ((tt.truncLT (a + k)).obj Y) (hY.truncLT h0 _) (isGE_truncLT Y _ _ h1)
      inferInstance (by push_cast at h3; lia) g
    exact hg.trans ((congrArg (· ≫ _) h5).trans zero_comp)

/-- Bounded dévissage. -/
private lemma Van.bounded (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) {P : DerivedCategory 𝒞} {N : ℤ}
    (hP : Van Q P N) (Y : DerivedCategory 𝒞) (hY : Coh Q Y) (a b : ℤ) (h1 : Y.IsGE a)
    (h2 : Y.IsLE b) (h3 : N < -b) (f : P ⟶ Y) : f = 0 := by
  by_cases h : a ≤ b
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have hb : a + (k + 1 : ℕ) - 1 = b := by push_cast; lia
    exact hP.bounded_aux h0 a (k + 1) Y hY h1 (hb ▸ h2) (by lia) f
  · exact (tt.isZero Y b a (by lia)).eq_of_tgt _ _

/-- A map out of `A[-n]` to an object of `D^{≥ n}` is detected on `ℋ^n`. -/
private lemma eq_zero_of_isGE_of_homology {A : 𝒞} {n : ℤ} {Y : DerivedCategory 𝒞} (hY : Y.IsGE n)
    (f : (singleFunctor 𝒞 n).obj A ⟶ Y) (hf : (homologyFunctor 𝒞 n).map f = 0) : f = 0 := by
  have hT := tt.triangleLTGE_distinguished (n + 1) Y
  obtain ⟨g, hg⟩ : ∃ g : (singleFunctor 𝒞 n).obj A ⟶ (tt.truncLT (n + 1)).obj Y,
      f = g ≫ (tt.truncLTι (n + 1)).app Y := Triangle.coyoneda_exact₂ _ hT f
    (tt.zero_of_isLE_of_isGE _ n (n + 1) (by lia) inferInstance
      (inferInstanceAs (tt.IsGE ((tt.truncGE (n + 1)).obj Y) (n + 1))))
  have h1 : ((tt.truncLT (n + 1)).obj Y).IsGE n := isGE_truncLT Y _ _ hY
  have h2 : ((tt.truncLT (n + 1)).obj Y).IsLE n := inferInstance
  obtain ⟨G, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((tt.truncLT (n + 1)).obj Y) n
  obtain ⟨φ, hφ⟩ := (singleFunctor 𝒞 n).map_surjective (g ≫ e.hom)
  have := isIso_homology_truncLTι Y (n + 1) n (by lia)
  have h3 : (homologyFunctor 𝒞 n).map g = 0 := by
    rw [← cancel_mono ((homologyFunctor 𝒞 n).map ((tt.truncLTι (n + 1)).app Y)), zero_comp,
      ← Functor.map_comp, ← hf]
    exact congrArg _ hg.symm
  have h4 : (homologyFunctor 𝒞 n).map ((singleFunctor 𝒞 n).map φ) = 0 := by
    rw [hφ, Functor.map_comp, h3, zero_comp]
  have h5 : φ = 0 := by
    have := NatIso.naturality_1 (singleFunctorCompHomologyFunctorIso 𝒞 n) φ
    rw [Functor.comp_map, h4, zero_comp, comp_zero] at this
    exact this.symm
  have h6 : g = 0 := by
    rw [← cancel_mono e.hom, ← hφ, h5, Functor.map_zero, zero_comp]
  rw [hg, h6, zero_comp]

end

section

variable {𝒞 : Type w} [Category.{v} 𝒞] [Abelian 𝒞] [HasDerivedCategory.{t} 𝒞]

/-- A separating family without higher extensions into the objects of `Q`. -/
private structure AcyclicFamily {ι : Type s} (g : ι → 𝒞) (Q : ObjectProperty 𝒞) : Prop where
  separating : (ObjectProperty.ofObj g).IsSeparating
  vanish : ∀ (i : ι) (G : 𝒞), Q G → ∀ n : ℤ, 0 < n →
    ∀ f : (singleFunctor 𝒞 0).obj (g i) ⟶ ((singleFunctor 𝒞 0).obj G)⟦n⟧, f = 0

/-- Milnor's lemma for an eventually surjective tower of abelian groups. -/
private lemma milnor (k₀ : ℕ) : ∀ {A : ℕ → Type t} [∀ k, AddCommGroup (A k)] (τ : ∀ k, A (k + 1) →
    A k)
    (_ : ∀ k, k₀ ≤ k → Function.Surjective (τ k)) (g : ∀ k, A k),
    ∃ h : ∀ k, A k, ∀ k, h k - τ k (h (k + 1)) = g k := by
  induction k₀ with
  | zero =>
    intro A _ τ hτ g
    choose σ hσ using fun k => hτ k (Nat.zero_le k)
    let h : ∀ k, A k := fun k => Nat.rec 0 (fun k a => σ k (a - g k)) k
    refine ⟨h, fun k => ?_⟩
    have : h (k + 1) = σ k (h k - g k) := rfl
    rw [this, hσ]
    abel
  | succ k₀ ih =>
    intro A _ τ hτ g
    obtain ⟨h, hh⟩ := ih (A := fun k => A (k + 1)) (fun k => τ (k + 1))
      (fun k hk => hτ (k + 1) (by lia)) (fun k => g (k + 1))
    refine ⟨fun k => match k with
      | 0 => g 0 + τ 0 (h 0)
      | k + 1 => h k, fun k => ?_⟩
    cases k with
    | zero => simp
    | succ k => exact hh k

private lemma AcyclicFamily.van {ι : Type s} {g : ι → 𝒞} {Q : ObjectProperty 𝒞}
    (hg : AcyclicFamily g Q) (i : ι) (n : ℤ) : Van Q ((singleFunctor 𝒞 n).obj (g i)) (-n) := by
  intro G hG m hm f
  let e : ((singleFunctor 𝒞 n).obj (g i))⟦n⟧ ≅ (singleFunctor 𝒞 0).obj (g i) :=
    ((singleFunctors 𝒞).shiftIso n 0 n (add_zero n)).app (g i)
  let e' : (((singleFunctor 𝒞 0).obj G)⟦m⟧)⟦n⟧ ≅ ((singleFunctor 𝒞 0).obj G)⟦m + n⟧ :=
    (shiftFunctorAdd (DerivedCategory 𝒞) m n).symm.app _
  have h := hg.vanish i G hG (m + n) (by lia) (e.inv ≫ f⟦n⟧' ≫ e'.hom)
  apply (shiftFunctor (DerivedCategory 𝒞) n).map_injective
  rw [← cancel_epi e.inv, ← cancel_mono e'.hom, Category.assoc, h, Functor.map_zero, comp_zero,
    zero_comp]

/-- A map to the cycles of a complex gives a map from a single object realising the class. -/
private lemma exists_map_of_cycles {K : CochainComplex 𝒞 ℤ} {n : ℤ} {A : 𝒞} (z : A ⟶ K.cycles n) :
    ∃ (x : (singleFunctor 𝒞 n).obj A ⟶ DerivedCategory.Q.obj K)
      (e : A ≅ (homologyFunctor 𝒞 n).obj ((singleFunctor 𝒞 n).obj A)),
      e.hom ≫ (homologyFunctor 𝒞 n).map x =
        z ≫ K.homologyπ n ≫ (homologyFunctorFactors 𝒞 n).inv.app K := by
  let φ : (HomologicalComplex.single 𝒞 (.up ℤ) n).obj A ⟶ K :=
    HomologicalComplex.mkHomFromSingle (z ≫ K.iCycles n) (fun k _ => by simp)
  let e : A ≅ (homologyFunctor 𝒞 n).obj ((singleFunctor 𝒞 n).obj A) :=
    (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n A).symm ≪≫
      (homologyFunctorFactors 𝒞 n).symm.app _
  refine ⟨DerivedCategory.Q.map φ, e, ?_⟩
  have h1 : (homologyFunctorFactors 𝒞 n).inv.app _ ≫
      (homologyFunctor 𝒞 n).map (DerivedCategory.Q.map φ) =
      HomologicalComplex.homologyMap φ n ≫ (homologyFunctorFactors 𝒞 n).inv.app K :=
    ((homologyFunctorFactors 𝒞 n).inv.naturality φ).symm
  have h2 : (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) n A).inv ≫
      HomologicalComplex.cyclesMap φ n = z := by
    rw [← cancel_mono (K.iCycles n)]
    simp [φ]
  change ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n A).inv ≫
    (homologyFunctorFactors 𝒞 n).inv.app _) ≫
      (homologyFunctor 𝒞 n).map (DerivedCategory.Q.map φ) = _
  rw [Category.assoc, h1, ← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ_assoc,
    HomologicalComplex.homologyπ_naturality_assoc, ← h2, Category.assoc]

/-- Nonzero classes in cohomology are detected by maps from the shifted separating family. -/
private lemma AcyclicFamily.exists_lift {ι : Type s} {g : ι → 𝒞} {Q : ObjectProperty 𝒞}
    (hg : AcyclicFamily g Q) (X : DerivedCategory 𝒞) (n : ℤ) {A : 𝒞}
    (y : A ⟶ (homologyFunctor 𝒞 n).obj X) (hy : y ≠ 0) :
    ∃ (i : ι) (x : (singleFunctor 𝒞 n).obj (g i) ⟶ X) (v : g i ⟶ A)
      (e : g i ≅ (homologyFunctor 𝒞 n).obj ((singleFunctor 𝒞 n).obj (g i))),
      e.hom ≫ (homologyFunctor 𝒞 n).map x = v ≫ y ∧ v ≫ y ≠ 0 := by
  let K := DerivedCategory.Q.objPreimage X
  let a : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  let b : K.homology n ≅ (homologyFunctor 𝒞 n).obj X :=
    (homologyFunctorFactors 𝒞 n).symm.app K ≪≫ (homologyFunctor 𝒞 n).mapIso a
  obtain ⟨A', π, hπ, z, hz⟩ := surjective_up_to_refinements_of_epi (K.homologyπ n) (y ≫ b.inv)
  have h1 : π ≫ y ≠ 0 := fun h => hy (by rw [← cancel_epi π, h, comp_zero])
  have h2 : ∃ (i : ι) (v : g i ⟶ A'), v ≫ π ≫ y ≠ 0 := by
    by_contra! h
    refine h1 (hg.separating _ _ fun G hG v => ?_)
    obtain ⟨i⟩ := hG
    rw [h i v, comp_zero]
  obtain ⟨i, v, hv⟩ := h2
  obtain ⟨x, e, hx⟩ := exists_map_of_cycles (v ≫ z)
  refine ⟨i, x ≫ a.hom, v ≫ π, e, ?_, by simpa using hv⟩
  rw [Functor.map_comp, reassoc_of% hx, ← reassoc_of% hz]
  have : b.inv ≫ (homologyFunctorFactors 𝒞 n).inv.app K ≫ (homologyFunctor 𝒞 n).map a.hom = 𝟙 _ :=
    b.inv_hom_id
  rw [this, Category.comp_id, Category.assoc]

end

section

variable {𝒞 : Type w} [Category.{v} 𝒞] [Abelian 𝒞] [HasDerivedCategory.{t} 𝒞]

/-- A map from `A[-n]` into a bounded below object with cohomology in `Q` which vanishes on `ℋ^n`
is zero. -/
private lemma Van.eq_zero_of_homology {Q : ObjectProperty 𝒞} [Q.IsClosedUnderIsomorphisms]
    (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) {A : 𝒞} {n : ℤ}
    (hA : Van Q ((singleFunctor 𝒞 n).obj A) (-n)) {Y : DerivedCategory 𝒞} (hY : Coh Q Y) (a : ℤ)
    (h1 : Y.IsGE a) (f : (singleFunctor 𝒞 n).obj A ⟶ Y)
    (hf : (homologyFunctor 𝒞 n).map f = 0) : f = 0 := by
  have h2 : f ≫ (tt.truncGEπ n).app Y = 0 :=
    eq_zero_of_isGE_of_homology (inferInstanceAs (((tt.truncGE n).obj Y).IsGE n)) _
      (by rw [Functor.map_comp, hf, zero_comp])
  obtain ⟨g, hg⟩ : ∃ g : (singleFunctor 𝒞 n).obj A ⟶ (tt.truncLT n).obj Y,
      f = g ≫ (tt.truncLTι n).app Y :=
    Triangle.coyoneda_exact₂ _ (tt.triangleLTGE_distinguished n Y) f h2
  rw [hg, hA.bounded h0 _ (hY.truncLT h0 n) a (n - 1) (isGE_truncLT _ _ _ h1) inferInstance
    (by lia) g, zero_comp]

section Tower
variable (Y : DerivedCategory 𝒞)

/-- The tower of truncations. -/
private def tow (k : ℕ) : DerivedCategory 𝒞 := (tt.truncGE (-(k : ℤ))).obj Y

private def towπ (k : ℕ) : Y ⟶ tow Y k := (tt.truncGEπ (-(k : ℤ))).app Y

private def towt (k : ℕ) : tow Y (k + 1) ⟶ tow Y k :=
  (tt.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by push_cast; lia)).app Y

private lemma towπ_towt (k : ℕ) : towπ Y (k + 1) ≫ towt Y k = towπ Y k :=
  tt.π_natTransTruncGEOfLE_app _ _ _ Y

private lemma isGE_tow (k : ℕ) : (tow Y k).IsGE (-(k : ℤ)) :=
  inferInstanceAs (((tt.truncGE (-(k : ℤ))).obj Y).IsGE (-(k : ℤ)))

private lemma isIso_towπ (k : ℕ) (q : ℤ) (h : -(k : ℤ) ≤ q) :
    IsIso ((homologyFunctor 𝒞 q).map (towπ Y k)) := isIso_homology_truncGEπ Y _ q h

private lemma isIso_towt (k : ℕ) (q : ℤ) (h : -(k : ℤ) ≤ q) :
    IsIso ((homologyFunctor 𝒞 q).map (towt Y k)) := by
  have h1 := isIso_towπ Y k q h
  have h2 := isIso_towπ Y (k + 1) q (by push_cast; lia)
  rw [← towπ_towt, Functor.map_comp] at h1
  exact IsIso.of_isIso_comp_left ((homologyFunctor 𝒞 q).map (towπ Y (k + 1))) _

variable {Y} {Q : ObjectProperty 𝒞} [Q.IsClosedUnderIsomorphisms]

private lemma coh_tow (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) (hY : Coh Q Y) (k : ℕ) : Coh Q (tow Y k) :=
  hY.truncGE h0 _

/-- Maps out of `P[1]` lift along the tower in the range where `Hom(P, G[n])` vanishes. -/
private lemma Van.tow_surjective (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) (hY : Coh Q Y) {P :
    DerivedCategory 𝒞}
    {N : ℤ} (hP : Van Q P N) (k : ℕ) (hk : N < k + 1) (f : P⟦(1 : ℤ)⟧ ⟶ tow Y k) :
    ∃ g : P⟦(1 : ℤ)⟧ ⟶ tow Y (k + 1), g ≫ towt Y k = f := by
  have hZ := isGE_tow Y k
  let Z := tow Y (k + 1)
  obtain ⟨α, hα⟩ : ∃ α : (tt.truncGE (-(k : ℤ))).obj Z ⟶ tow Y k,
      (tt.truncGEπ (-(k : ℤ))).app Z ≫ α = towt Y k :=
    ⟨tt.descTruncGE (towt Y k) _, tt.π_descTruncGE _ _⟩
  have hi : IsIso α := by
    rw [isIso_iff]
    intro q
    by_cases hq : -(k : ℤ) ≤ q
    · have h1 := isIso_towt Y k q hq
      have h2 := isIso_homology_truncGEπ Z _ q hq
      rw [← hα, Functor.map_comp] at h1
      exact IsIso.of_isIso_comp_left ((homologyFunctor 𝒞 q).map ((tt.truncGEπ (-(k : ℤ))).app Z)) _
    · exact ⟨0, (isZero_of_isGE _ (-(k : ℤ)) q (by lia)).eq_of_src _ _,
        (isZero_of_isGE _ (-(k : ℤ)) q (by lia)).eq_of_src _ _⟩
  let W := (tt.truncLT (-(k : ℤ))).obj Z
  have hW : ∀ u : P ⟶ W, u = 0 := hP.bounded h0 _ ((coh_tow h0 hY (k + 1)).truncLT h0 _)
    (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ) - 1) (isGE_truncLT _ _ _ (isGE_tow Y (k + 1))) inferInstance
    (by lia)
  have hW' : ∀ u : P⟦(1 : ℤ)⟧ ⟶ W⟦(1 : ℤ)⟧, u = 0 := fun u => by
    obtain ⟨u, rfl⟩ := (shiftFunctor (DerivedCategory 𝒞) (1 : ℤ)).map_surjective u
    rw [hW u, Functor.map_zero]
  let f' : P⟦(1 : ℤ)⟧ ⟶ (tt.truncGE (-(k : ℤ))).obj Z := f ≫ inv α
  obtain ⟨g, hg⟩ : ∃ g : P⟦(1 : ℤ)⟧ ⟶ Z, f' = g ≫ (tt.truncGEπ (-(k : ℤ))).app Z :=
    Triangle.coyoneda_exact₃ _ (tt.triangleLTGE_distinguished (-(k : ℤ)) Z) f' (hW' _)
  refine ⟨g, ?_⟩
  rw [← hα, ← Category.assoc]
  change (g ≫ (tt.truncGEπ (-(k : ℤ))).app Z) ≫ α = f
  rw [← hg]
  simp [f']

/-- The homotopy limit of the tower of truncations. -/
private lemma exists_holim [IsGrothendieckAbelian.{u} 𝒞] (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) (hY : Coh
    Q Y) :
    ∃ (T : DerivedCategory 𝒞) (r : ∀ k, T ⟶ tow Y k) (φ : Y ⟶ T),
      (∀ k, r (k + 1) ≫ towt Y k = r k) ∧ (∀ k, φ ≫ r k = towπ Y k) ∧
      ∀ (P : DerivedCategory 𝒞) (N : ℤ), Van Q P N → ∀ f : P ⟶ T, (∀ k, f ≫ r k = 0) → f = 0 := by
  obtain ⟨T₀, p, hp1, hp2⟩ := exists_product.{u} (tow Y)
  obtain ⟨σ, hσ⟩ := hp1 T₀ (fun k => p k - p (k + 1) ≫ towt Y k)
  obtain ⟨T, i, δ, hT⟩ := distinguished_cocone_triangle₁ σ
  have hi : i ≫ σ = 0 := comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨c, hc⟩ := hp1 Y (towπ Y)
  obtain ⟨φ, hφ⟩ : ∃ φ : Y ⟶ T, c = φ ≫ i := Triangle.coyoneda_exact₂ _ hT c
    (hp2 _ _ fun k => by
      change (c ≫ σ) ≫ p k = 0
      rw [Category.assoc, hσ, Preadditive.comp_sub, ← Category.assoc, hc, hc, towπ_towt, sub_self])
  refine ⟨T, fun k => i ≫ p k, φ, fun k => ?_, fun k => ?_, fun P N hP f hf => ?_⟩
  · have := congrArg (· ≫ p k) hi
    simp only [Category.assoc, hσ, Preadditive.comp_sub, zero_comp] at this
    rw [Category.assoc, ← sub_eq_zero.1 this]
  · rw [← Category.assoc, ← hφ, hc]
  · have h1 : f ≫ i = 0 := hp2 _ _ fun k => by rw [Category.assoc, hf]
    obtain ⟨g, hg⟩ : ∃ g : P⟦(1 : ℤ)⟧ ⟶ T₀, f⟦(1 : ℤ)⟧' = g ≫ δ :=
      Triangle.coyoneda_exact₁ _ hT (f⟦(1 : ℤ)⟧') (by
        change f⟦(1 : ℤ)⟧' ≫ i⟦(1 : ℤ)⟧' = 0
        rw [← Functor.map_comp, h1, Functor.map_zero])
    obtain ⟨h, hh⟩ := milnor N.toNat (A := fun k => P⟦(1 : ℤ)⟧ ⟶ tow Y k)
      (fun k a => a ≫ towt Y k)
      (fun k hk a => hP.tow_surjective h0 hY k (by lia) a) (fun k => g ≫ p k)
    obtain ⟨u, hu⟩ := hp1 _ h
    have h2 : u ≫ σ = g := by
      rw [← sub_eq_zero]
      refine hp2 _ _ fun k => ?_
      rw [Preadditive.sub_comp, Category.assoc, hσ, Preadditive.comp_sub, ← Category.assoc, hu, hu,
        hh, sub_self]
    apply (shiftFunctor (DerivedCategory 𝒞) (1 : ℤ)).map_injective
    have h3 : σ ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    rw [hg, ← h2, Category.assoc, h3, comp_zero, Functor.map_zero]

end Tower

/-- `eq_zero_of_isLE` with the zero objects of `Q` made explicit. -/
private theorem eq_zero_of_isLE' [IsGrothendieckAbelian.{u} 𝒞]
    {ι : Type s} {g : ι → 𝒞} {Q : ObjectProperty 𝒞}
    [Q.IsClosedUnderIsomorphisms] (hg : AcyclicFamily g Q) (h0 : ∀ Z : 𝒞, IsZero Z → Q Z)
    (P : DerivedCategory 𝒞) (N : ℤ)
    (hP : Van Q P N) (Y : DerivedCategory 𝒞) (hY : Coh Q Y)
    (hle : Y.IsLE (-N - 1)) (f : P ⟶ Y) : f = 0 := by
  obtain ⟨T, r, φ, hr, hφ, hT⟩ := exists_holim.{u} h0 hY
  -- `r k` is injective on cohomology in the range where the tower is stationary
  have hmono : ∀ (n : ℤ) (k : ℕ), -(k : ℤ) ≤ n → Mono ((homologyFunctor 𝒞 n).map (r k)) := by
    intro n k hk
    refine Preadditive.mono_of_cancel_zero _ fun {A} y hy => ?_
    by_contra hy0
    obtain ⟨i, x, v, e, hx, hv⟩ := hg.exists_lift T n y hy0
    have hA := hg.van i n
    have h1 : x ≫ r k = 0 := by
      refine hA.eq_zero_of_homology h0 (coh_tow h0 hY k) _ (isGE_tow Y k) _ ?_
      rw [← cancel_epi e.hom, Functor.map_comp, reassoc_of% hx, hy, comp_zero, comp_zero]
    have h2 : ∀ j : ℕ, x ≫ r (k + j) = 0 := by
      intro j
      induction j with
      | zero => exact h1
      | succ j ih =>
        change x ≫ r (k + j + 1) = 0
        refine hA.eq_zero_of_homology h0 (coh_tow h0 hY (k + j + 1)) _ (isGE_tow Y (k + j + 1)) _ ?_
        have := isIso_towt Y (k + j) n (by push_cast; lia)
        rw [← cancel_mono ((homologyFunctor 𝒞 n).map (towt Y (k + j))), ← Functor.map_comp,
          Category.assoc, hr, ih, Functor.map_zero, zero_comp]
    have h3 : ∀ j : ℕ, ∀ m : ℕ, m + j = k → x ≫ r m = 0 := by
      intro j
      induction j with
      | zero => rintro m rfl; exact h1
      | succ j ih =>
        intro m hm
        rw [← hr, ← Category.assoc, ih (m + 1) (by lia), zero_comp]
    have h4 : x = 0 := hT _ _ hA x fun m => by
      rcases le_total k m with h | h
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        exact h2 j
      · exact h3 (k - m) m (by lia)
    rw [h4, Functor.map_zero, comp_zero] at hx
    exact hv hx.symm
  have hiso : IsIso φ := by
    rw [isIso_iff]
    intro n
    have h1 := hmono n n.natAbs (by lia)
    have h2 := isIso_towπ Y n.natAbs n (by lia)
    rw [← hφ, Functor.map_comp] at h2
    have h3 : Epi ((homologyFunctor 𝒞 n).map (r n.natAbs)) :=
      epi_of_epi ((homologyFunctor 𝒞 n).map φ) _
    have h4 := isIso_of_mono_of_epi ((homologyFunctor 𝒞 n).map (r n.natAbs))
    exact IsIso.of_isIso_comp_right _ ((homologyFunctor 𝒞 n).map (r n.natAbs))
  rw [← cancel_mono φ, zero_comp]
  refine hT P N hP _ fun k => ?_
  rw [Category.assoc, hφ]
  exact hP.bounded h0 _ (coh_tow h0 hY k) _ (-N - 1) (isGE_tow Y k) (isLE_truncGE Y _ _ hle)
    (by lia) _

end

section

variable {𝒞 : Type w} [Category.{v} 𝒞] [Abelian 𝒞]

section Coproducts
variable [IsGrothendieckAbelian.{u} 𝒞] {A : Type u}

private lemma exactColimits (A : Type u) : HasExactColimitsOfShape (Discrete A) 𝒞 := by
  have : HasFiniteBiproducts 𝒞 := Abelian.hasFiniteBiproducts
  exact hasExactColimitsOfShape_discrete_of_hasExactColimitsOfShape_finset_discrete _ _

/-- The coproduct of a family of short complexes. -/
@[simps]
private def coprodSES (S : A → ShortComplex (CochainComplex 𝒞 ℤ)) :
    ShortComplex (CochainComplex 𝒞 ℤ) where
  X₁ := ∐ fun a => (S a).X₁
  X₂ := ∐ fun a => (S a).X₂
  X₃ := ∐ fun a => (S a).X₃
  f := Limits.Sigma.map fun a => (S a).f
  g := Limits.Sigma.map fun a => (S a).g
  zero := by
    ext1 a
    simp

private lemma coprodSES_shortExact (S : A → ShortComplex (CochainComplex 𝒞 ℤ))
    (hS : ∀ a, (S a).ShortExact) : (coprodSES S).ShortExact := by
  have := exactColimits.{u} (𝒞 := 𝒞) A
  let SS : ShortComplex (Discrete A ⥤ CochainComplex 𝒞 ℤ) :=
    { X₁ := Discrete.functor fun a => (S a).X₁
      X₂ := Discrete.functor fun a => (S a).X₂
      X₃ := Discrete.functor fun a => (S a).X₃
      f := Discrete.natTrans fun a => (S a.as).f
      g := Discrete.natTrans fun a => (S a.as).g
      zero := by
        ext1
        ext1 a
        exact (S a.as).zero }
  have hSS : SS.ShortExact :=
    { exact := by
        rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
        intro a
        exact (((SS.map ((evaluation _ _).obj a)).exact_iff_isZero_homology).1
          (hS a.as).exact).of_iso (SS.mapHomologyIso ((evaluation _ _).obj a)).symm
      mono_f := by
        have : ∀ a, Mono (SS.f.app a) := fun a => (hS a.as).mono_f
        exact NatTrans.mono_of_mono_app _
      epi_g := by
        have : ∀ a, Epi (SS.g.app a) := fun a => (hS a.as).epi_g
        exact NatTrans.epi_of_epi_app _ }
  exact hSS.map_of_exact (colim (J := Discrete A) (C := CochainComplex 𝒞 ℤ))

private lemma quasiIso_sigmaMap {K L : A → CochainComplex 𝒞 ℤ} (φ : ∀ a, K a ⟶ L a)
    (h : ∀ a, QuasiIso (φ a)) : QuasiIso (Limits.Sigma.map φ) := by
  have := exactColimits.{u} (𝒞 := 𝒞) A
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor 𝒞 (.up ℤ) n
  have hK := isColimitCofanMkObjOfIsColimit H K _ (coproductIsCoproduct K)
  have hL := isColimitCofanMkObjOfIsColimit H L _ (coproductIsCoproduct L)
  have h1 : ∀ a, IsIso (H.map (φ a)) := fun a => by
    have := (h a).quasiIsoAt n
    exact (quasiIsoAt_iff_isIso_homologyMap (φ a) n).1 this
  have h2 : ∀ a, H.map (Sigma.ι K a) ≫ H.map (Limits.Sigma.map φ) =
      H.map (φ a) ≫ H.map (Sigma.ι L a) := fun a => by
    rw [← H.map_comp, ← H.map_comp, Limits.Sigma.ι_map]
  let ψ : H.obj (∐ L) ⟶ H.obj (∐ K) :=
    hL.desc (Cofan.mk _ fun a => inv (H.map (φ a)) ≫ H.map (Sigma.ι K a))
  have hψ : ∀ a, H.map (Sigma.ι L a) ≫ ψ = inv (H.map (φ a)) ≫ H.map (Sigma.ι K a) := fun a =>
    hL.fac (Cofan.mk _ fun a => inv (H.map (φ a)) ≫ H.map (Sigma.ι K a)) ⟨a⟩
  refine ⟨ψ, hK.hom_ext fun ⟨a⟩ => ?_, hL.hom_ext fun ⟨a⟩ => ?_⟩
  · change H.map (Sigma.ι K a) ≫ H.map (Limits.Sigma.map φ) ≫ ψ = H.map (Sigma.ι K a) ≫ 𝟙 _
    rw [← Category.assoc, h2, Category.assoc, hψ]
    simp
  · change H.map (Sigma.ι L a) ≫ ψ ≫ H.map (Limits.Sigma.map φ) = H.map (Sigma.ι L a) ≫ 𝟙 _
    rw [← Category.assoc, hψ, Category.assoc, h2]
    simp

/-- Cohomology commutes with coproducts of complexes. -/
private def homologySigmaIso (K : A → CochainComplex 𝒞 ℤ) (n : ℤ) :
    (∐ K).homology n ≅ ∐ fun a => (K a).homology n :=
  have := exactColimits.{u} (𝒞 := 𝒞) A
  PreservesCoproduct.iso (HomologicalComplex.homologyFunctor 𝒞 (.up ℤ) n) K

private lemma isZero_sigma (G : A → 𝒞) (h : ∀ a, IsZero (G a)) : IsZero (∐ G) := by
  rw [IsZero.iff_id_eq_zero]
  ext1 a
  exact (h a).eq_of_src _ _

private lemma isLE_sigma (K : A → CochainComplex 𝒞 ℤ) (n : ℤ) (h : ∀ a, (K a).IsLE n) :
    (∐ K).IsLE n := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (isZero_sigma _ fun a =>
    ((K a).exactAt_of_isLE n i hi).isZero_homology).of_iso (homologySigmaIso K i)

private lemma isGE_sigma (K : A → CochainComplex 𝒞 ℤ) (n : ℤ) (h : ∀ a, (K a).IsGE n) :
    (∐ K).IsGE n := by
  rw [CochainComplex.isGE_iff]
  intro i hi
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (isZero_sigma _ fun a =>
    ((K a).exactAt_of_isGE n i hi).isZero_homology).of_iso (homologySigmaIso K i)

end Coproducts

end

section

variable {𝒞 : Type w} [Category.{v} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞] {A : Type u}

/-- A map to a coproduct of complexes is a finite sum of maps to the summands. -/
private def FinSum {P : DerivedCategory 𝒞} (K : A → CochainComplex 𝒞 ℤ)
    (f : P ⟶ DerivedCategory.Q.obj (∐ K)) : Prop :=
  ∃ (s : Finset A) (h : ∀ a, P ⟶ DerivedCategory.Q.obj (K a)),
    f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a)

private lemma FinSum.zero {P : DerivedCategory 𝒞} (K : A → CochainComplex 𝒞 ℤ) :
    FinSum K (0 : P ⟶ DerivedCategory.Q.obj (∐ K)) := ⟨∅, fun _ => 0, by simp⟩

private lemma FinSum.add {P : DerivedCategory 𝒞} {K : A → CochainComplex 𝒞 ℤ}
    {f g : P ⟶ DerivedCategory.Q.obj (∐ K)} (hf : FinSum K f) (hg : FinSum K g) :
    FinSum K (f + g) := by
  classical
  obtain ⟨s, h, rfl⟩ := hf
  obtain ⟨s', h', rfl⟩ := hg
  refine ⟨s ∪ s', fun a => (if a ∈ s then h a else 0) + (if a ∈ s' then h' a else 0), ?_⟩
  simp only [Preadditive.add_comp, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left (fun a _ ha => by simp [ha])]
    exact Finset.sum_congr rfl fun a ha => by simp [ha]
  · rw [← Finset.sum_subset Finset.subset_union_right (fun a _ ha => by simp [ha])]
    exact Finset.sum_congr rfl fun a ha => by simp [ha]

private lemma FinSum.of_map {P : DerivedCategory 𝒞} {K L : A → CochainComplex 𝒞 ℤ}
    (φ : ∀ a, K a ⟶ L a) {f : P ⟶ DerivedCategory.Q.obj (∐ K)} (hf : FinSum K f) :
    FinSum L (f ≫ DerivedCategory.Q.map (Limits.Sigma.map φ)) := by
  obtain ⟨s, h, rfl⟩ := hf
  refine ⟨s, fun a => h a ≫ DerivedCategory.Q.map (φ a), ?_⟩
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Limits.Sigma.ι_map]

/-- `P` is compact relative to the family `K`. -/
private abbrev Cpt (P : DerivedCategory 𝒞) (K : A → CochainComplex 𝒞 ℤ) : Prop :=
  ∀ f : P ⟶ DerivedCategory.Q.obj (∐ K), FinSum K f

private lemma Cpt.of_quasiIso {P : DerivedCategory 𝒞} {K L : A → CochainComplex 𝒞 ℤ}
    (φ : ∀ a, K a ⟶ L a) (hφ : ∀ a, QuasiIso (φ a)) (h : Cpt P K) : Cpt P L := fun f => by
  have := quasiIso_sigmaMap φ hφ
  have h1 := (h (f ≫ inv (DerivedCategory.Q.map (Limits.Sigma.map φ)))).of_map φ
  simpa using h1

private lemma Cpt.of_quasiIso' {P : DerivedCategory 𝒞} {K L : A → CochainComplex 𝒞 ℤ}
    (φ : ∀ a, K a ⟶ L a) (hφ : ∀ a, QuasiIso (φ a)) (h : Cpt P L) : Cpt P K := fun f => by
  have := quasiIso_sigmaMap φ hφ
  obtain ⟨s, h, hs⟩ := h (f ≫ DerivedCategory.Q.map (Limits.Sigma.map φ))
  refine ⟨s, fun a => h a ≫ inv (DerivedCategory.Q.map (φ a)), ?_⟩
  rw [← cancel_mono (DerivedCategory.Q.map (Limits.Sigma.map φ)), hs, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Limits.Sigma.ι_map, Functor.map_comp,
    IsIso.inv_hom_id_assoc]

/-- The projection of the coproduct of short complexes to a summand. -/
private def coprodSESπ [DecidableEq A] (S : A → ShortComplex (CochainComplex 𝒞 ℤ)) (a : A) :
    coprodSES S ⟶ S a where
  τ₁ := Limits.Sigma.π (fun a => (S a).X₁) a
  τ₂ := Limits.Sigma.π (fun a => (S a).X₂) a
  τ₃ := Limits.Sigma.π (fun a => (S a).X₃) a
  comm₁₂ := by
    refine Limits.Sigma.hom_ext _ _ fun b => ?_
    change Sigma.ι (fun a => (S a).X₁) b ≫ Limits.Sigma.π (fun a => (S a).X₁) a ≫ (S a).f =
      Sigma.ι (fun a => (S a).X₁) b ≫ Limits.Sigma.map (fun a => (S a).f) ≫
        Limits.Sigma.π (fun a => (S a).X₂) a
    rw [Limits.Sigma.ι_map_assoc]
    by_cases h : b = a
    · subst h
      rw [Limits.Sigma.ι_π_eq_id_assoc, Limits.Sigma.ι_π_eq_id, Category.comp_id]
    · rw [Limits.Sigma.ι_π_of_ne_assoc _ h, Limits.Sigma.ι_π_of_ne _ h, zero_comp, comp_zero]
  comm₂₃ := by
    refine Limits.Sigma.hom_ext _ _ fun b => ?_
    change Sigma.ι (fun a => (S a).X₂) b ≫ Limits.Sigma.π (fun a => (S a).X₂) a ≫ (S a).g =
      Sigma.ι (fun a => (S a).X₂) b ≫ Limits.Sigma.map (fun a => (S a).g) ≫
        Limits.Sigma.π (fun a => (S a).X₃) a
    rw [Limits.Sigma.ι_map_assoc]
    by_cases h : b = a
    · subst h
      rw [Limits.Sigma.ι_π_eq_id_assoc, Limits.Sigma.ι_π_eq_id, Category.comp_id]
    · rw [Limits.Sigma.ι_π_of_ne_assoc _ h, Limits.Sigma.ι_π_of_ne _ h, zero_comp, comp_zero]

omit [IsGrothendieckAbelian.{u} 𝒞] in
private lemma map_g_comp_δ {S : ShortComplex (CochainComplex 𝒞 ℤ)} (hS : S.ShortExact) :
    DerivedCategory.Q.map S.g ≫ triangleOfSESδ hS = 0 :=
  comp_distTriang_mor_zero₂₃ _ (triangleOfSES_distinguished hS)

omit [IsGrothendieckAbelian.{u} 𝒞] in
/-- Lifting a finite sum along a short exact sequence which receives and projects to a family of
short exact sequences. -/
private lemma exists_lift_sum {P : DerivedCategory 𝒞} {S : A → ShortComplex (CochainComplex 𝒞 ℤ)}
    (hS : ∀ a, (S a).ShortExact) {T : ShortComplex (CochainComplex 𝒞 ℤ)} (hT : T.ShortExact)
    (i₂ : ∀ a, (S a).X₂ ⟶ T.X₂) (i₃ : ∀ a, (S a).X₃ ⟶ T.X₃) (hi : ∀ a, i₂ a ≫ T.g = (S a).g ≫ i₃ a)
    (p : ∀ a, T ⟶ S a) (hp : ∀ a, i₃ a ≫ (p a).τ₃ = 𝟙 _)
    (hp' : ∀ a b, a ≠ b → i₃ a ≫ (p b).τ₃ = 0) (f : P ⟶ DerivedCategory.Q.obj T.X₂)
    (s : Finset A) (h : ∀ a, P ⟶ DerivedCategory.Q.obj (S a).X₃)
    (hs : f ≫ DerivedCategory.Q.map T.g = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (i₃ a)) :
    ∃ (g : ∀ a, P ⟶ DerivedCategory.Q.obj (S a).X₂) (u : P ⟶ DerivedCategory.Q.obj T.X₁),
      f = u ≫ DerivedCategory.Q.map T.f + ∑ a ∈ s, g a ≫ DerivedCategory.Q.map (i₂ a) := by
  classical
  have h1 : ∀ b ∈ s, h b ≫ triangleOfSESδ (hS b) = 0 := fun b hb => by
    have h2 : (f ≫ DerivedCategory.Q.map T.g) ≫ triangleOfSESδ hT = 0 := by
      rw [Category.assoc, map_g_comp_δ hT, comp_zero]
    have h4 : (f ≫ DerivedCategory.Q.map T.g) ≫ DerivedCategory.Q.map (p b).τ₃ = h b := by
      rw [hs, Preadditive.sum_comp, Finset.sum_eq_single b]
      · rw [Category.assoc, ← Functor.map_comp, hp, CategoryTheory.Functor.map_id, Category.comp_id]
      · intro a _ hab
        rw [Category.assoc, ← Functor.map_comp, hp' a b hab, Functor.map_zero, comp_zero]
      · exact fun hb' => absurd hb hb'
    rw [← h4, Category.assoc, ← triangleOfSESδ_naturality hT (hS b) (p b), ← Category.assoc, h2,
      zero_comp]
  have h2 : ∀ b, ∃ g : P ⟶ DerivedCategory.Q.obj (S b).X₂,
      b ∈ s → h b = g ≫ DerivedCategory.Q.map (S b).g := fun b => by
    by_cases hb : b ∈ s
    · obtain ⟨g, hg⟩ : ∃ g : P ⟶ DerivedCategory.Q.obj (S b).X₂,
        h b = g ≫ DerivedCategory.Q.map (S b).g :=
        Triangle.coyoneda_exact₃ _ (triangleOfSES_distinguished (hS b)) (h b) (h1 b hb)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun hb' => absurd hb' hb⟩
  choose g hg using h2
  have h3 : (f - ∑ a ∈ s, g a ≫ DerivedCategory.Q.map (i₂ a)) ≫ DerivedCategory.Q.map T.g = 0 := by
    rw [Preadditive.sub_comp, hs, sub_eq_zero, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hg a ha, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hi]
  obtain ⟨u, hu⟩ : ∃ u : P ⟶ DerivedCategory.Q.obj T.X₁,
      f - ∑ a ∈ s, g a ≫ DerivedCategory.Q.map (i₂ a) = u ≫ DerivedCategory.Q.map T.f :=
    Triangle.coyoneda_exact₂ _ (triangleOfSES_distinguished hT) _ h3
  exact ⟨g, u, by rw [← hu, sub_add_cancel]⟩

/-- Relative compactness for the middle terms of short exact sequences. -/
private lemma Cpt.of_shortExact {P : DerivedCategory 𝒞} (S : A → ShortComplex (CochainComplex 𝒞 ℤ))
    (hS : ∀ a, (S a).ShortExact) (h₁ : Cpt P fun a => (S a).X₁) (h₃ : Cpt P fun a => (S a).X₃) :
    Cpt P fun a => (S a).X₂ := fun f => by
  classical
  obtain ⟨s, h, hs⟩ := h₃ (f ≫ DerivedCategory.Q.map (Limits.Sigma.map fun a => (S a).g))
  obtain ⟨g, u, hu⟩ := exists_lift_sum hS (coprodSES_shortExact S hS)
    (fun a => Sigma.ι (fun a => (S a).X₂) a) (fun a => Sigma.ι (fun a => (S a).X₃) a)
    (fun a => Limits.Sigma.ι_map (fun a => (S a).g) a) (coprodSESπ S)
    (fun a => Limits.Sigma.ι_π_eq_id (fun a => (S a).X₃) a)
    (fun a b hab => Limits.Sigma.ι_π_of_ne (fun a => (S a).X₃) hab) f s h hs
  have h4 : FinSum (fun a => (S a).X₂) (∑ a ∈ s, g a ≫
    DerivedCategory.Q.map (Sigma.ι (fun a => (S a).X₂) a)) := ⟨s, g, rfl⟩
  have h5 := ((h₁ u).of_map fun a => (S a).f).add h4
  exact hu.symm ▸ h5

end

section

variable {𝒞 : Type w} [Category.{v} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞]

omit [IsGrothendieckAbelian.{u} 𝒞] in
private lemma singleShiftIso_naturality {G H : 𝒞} (φ : G ⟶ H) (n q : ℤ) (h : n + q = 0) :
    ((singleFunctor 𝒞 0).map φ)⟦n⟧' ≫ (singleShiftIso H n q h).hom =
      (singleShiftIso G n q h).hom ≫ (singleFunctor 𝒞 q).map φ :=
  ((singleFunctors 𝒞).shiftIso n q 0 h).hom.naturality φ

variable {A : Type u} {Q : ObjectProperty 𝒞} {P : DerivedCategory 𝒞}

/-- Relative compactness for families of single complexes. -/
private lemma cpt_single
    (hc : ∀ (A : Type u) (G : A → 𝒞), (∀ a, Q (G a)) → ∀ (n : ℤ)
      (f : P ⟶ ((singleFunctor 𝒞 0).obj (∐ G))⟦n⟧), ∃ (s : Finset A)
        (h : ∀ a, P ⟶ ((singleFunctor 𝒞 0).obj (G a))⟦n⟧),
        f = ∑ a ∈ s, h a ≫ ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧')
    (G : A → 𝒞) (hG : ∀ a, Q (G a)) (q : ℤ) :
    Cpt P fun a => (HomologicalComplex.single 𝒞 (.up ℤ) q).obj (G a) := fun f => by
  let c := sigmaComparison (HomologicalComplex.single 𝒞 (.up ℤ) q) G
  have hc1 : IsIso c := inferInstance
  let f' : P ⟶ (singleFunctor 𝒞 q).obj (∐ G) := f ≫ DerivedCategory.Q.map c
  have hq : -q + q = 0 := by lia
  obtain ⟨s, h, hs⟩ := hc A G hG (-q) (f' ≫ (singleShiftIso (∐ G) (-q) q hq).inv)
  refine ⟨s, fun a => h a ≫ (singleShiftIso (G a) (-q) q hq).hom, ?_⟩
  rw [← cancel_mono (DerivedCategory.Q.map c)]
  change f' = _
  rw [← cancel_mono (singleShiftIso (∐ G) (-q) q hq).inv, hs, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Iso.eq_comp_inv, Category.assoc, singleShiftIso_naturality, Category.assoc, Category.assoc]
  congr 2
  rw [← Functor.map_comp]
  exact congrArg DerivedCategory.Q.map
    (ι_comp_sigmaComparison (HomologicalComplex.single 𝒞 (.up ℤ) q) G a).symm

variable [Q.IsClosedUnderIsomorphisms]

omit [IsGrothendieckAbelian.{u} 𝒞] [HasDerivedCategory.{t} 𝒞] in
private lemma homology_truncLE (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) {K : CochainComplex 𝒞 ℤ}
    (hK : ∀ n, Q (K.homology n)) (m n : ℤ) : Q ((K.truncLE m).homology n) := by
  by_cases h : n ≤ m
  · have := K.quasiIsoAt_ιTruncLE m n h
    exact Q.prop_of_iso (isoOfQuasiIsoAt (K.ιTruncLE m) n).symm (hK n)
  · exact h0 _ ((K.truncLE m).exactAt_of_isLE m n (by lia)).isZero_homology

omit [IsGrothendieckAbelian.{u} 𝒞] [HasDerivedCategory.{t} 𝒞] in
private lemma homology_truncGE (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) {K : CochainComplex 𝒞 ℤ}
    (hK : ∀ n, Q (K.homology n)) (m n : ℤ) : Q ((K.truncGE m).homology n) := by
  by_cases h : m ≤ n
  · have := K.quasiIsoAt_πTruncGE m n h
    exact Q.prop_of_iso (isoOfQuasiIsoAt (K.πTruncGE m) n) (hK n)
  · exact h0 _ ((K.truncGE m).exactAt_of_isGE m n (by lia)).isZero_homology

omit [IsGrothendieckAbelian.{u} 𝒞] [HasDerivedCategory.{t} 𝒞] [Q.IsClosedUnderIsomorphisms] in
private lemma isLE_truncGE' {K : CochainComplex 𝒞 ℤ} (m b : ℤ) (hK : K.IsLE b) :
    (K.truncGE m).IsLE b := by
  rw [CochainComplex.isLE_iff]
  intro n hn
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  by_cases h : m ≤ n
  · have := K.quasiIsoAt_πTruncGE m n h
    exact (K.exactAt_of_isLE b n hn).isZero_homology.of_iso
      (isoOfQuasiIsoAt (K.πTruncGE m) n).symm
  · exact ((K.truncGE m).exactAt_of_isGE m n (by lia)).isZero_homology

/-- Relative compactness for families of complexes concentrated in one degree. -/
private lemma cpt_concentrated
    (hc : ∀ (A : Type u) (G : A → 𝒞), (∀ a, Q (G a)) → ∀ (n : ℤ)
      (f : P ⟶ ((singleFunctor 𝒞 0).obj (∐ G))⟦n⟧), ∃ (s : Finset A)
        (h : ∀ a, P ⟶ ((singleFunctor 𝒞 0).obj (G a))⟦n⟧),
        f = ∑ a ∈ s, h a ≫ ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧')
    (h0 : ∀ Z : 𝒞, IsZero Z → Q Z) (K : A → CochainComplex 𝒞 ℤ)
    (hK : ∀ a (n : ℤ), Q ((K a).homology n)) (q : ℤ) (h1 : ∀ a, (K a).IsGE q)
    (h2 : ∀ a, (K a).IsLE q) : Cpt P K := by
  have h3 : ∀ a, ∃ (G : 𝒞), Nonempty (((K a).truncLE q).truncGE q ≅
      (HomologicalComplex.single 𝒞 (.up ℤ) q).obj G) := fun a =>
    CochainComplex.exists_iso_single _ q
  choose G hG using h3
  replace hG := fun a => (hG a).some
  have hQ : ∀ a, Q (G a) := fun a => Q.prop_of_iso
    ((HomologicalComplex.homologyFunctor 𝒞 (.up ℤ) q).mapIso (hG a) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (.up ℤ) q (G a))
    (homology_truncGE h0 (homology_truncLE h0 (hK a) q) q q)
  have h4 : Cpt P fun a => ((K a).truncLE q).truncGE q :=
    (cpt_single hc G hQ q).of_quasiIso' (fun a => (hG a).hom) (fun a => inferInstance)
  have h5 : Cpt P fun a => (K a).truncLE q :=
    h4.of_quasiIso' (fun a => ((K a).truncLE q).πTruncGE q) (fun a => by
      have : ((K a).truncLE q).IsGE q := by
        rw [CochainComplex.isGE_iff]
        intro n hn
        rw [HomologicalComplex.exactAt_iff_isZero_homology]
        have := (K a).quasiIsoAt_ιTruncLE q n (by lia)
        exact ((K a).exactAt_of_isGE q n hn).isZero_homology.of_iso
          (isoOfQuasiIsoAt ((K a).ιTruncLE q) n)
      infer_instance)
  exact h5.of_quasiIso (fun a => (K a).ιTruncLE q) (fun a => inferInstance)

omit [HasDerivedCategory.{t} 𝒞] in
private lemma homology_sigma
    (hsum : ∀ (A : Type u) (G : A → 𝒞), (∀ a, Q (G a)) → Q (∐ G))
    (K : A → CochainComplex 𝒞 ℤ) (hK : ∀ a (n : ℤ), Q ((K a).homology n)) (n : ℤ) :
    Q ((∐ K).homology n) :=
  Q.prop_of_iso (homologySigmaIso K n).symm (hsum A _ fun a => hK a n)

/-- Left completeness: maps from an object with `Hom(P, G[n]) = 0` for `G ∈ Q`, `n > N` to a
possibly unbounded object of `D^{≤ -N-1}` with cohomology in `Q` vanish. -/
private theorem eq_zero_of_isLE {ι : Type s} {g : ι → 𝒞} {Q : ObjectProperty 𝒞}
    [Q.IsClosedUnderIsomorphisms] (hg : AcyclicFamily g Q) (P : DerivedCategory 𝒞) (N : ℤ)
    (hP : ∀ G : 𝒞, Q G → ∀ n : ℤ, N < n → ∀ f : P ⟶ ((singleFunctor 𝒞 0).obj G)⟦n⟧, f = 0)
    (Y : DerivedCategory 𝒞) (hY : ∀ n : ℤ, Q ((homologyFunctor 𝒞 n).obj Y))
    (hle : Y.IsLE (-N - 1)) (f : P ⟶ Y) : f = 0 :=
  eq_zero_of_isLE'.{u} hg (fun _ hZ => Q.prop_of_iso
    ((isZero_of_isLE Y (-N - 1) (-N) (by lia)).iso hZ) (hY (-N))) P N hP Y hY hle f

/-- Compactness: a map from `P` to a coproduct of complexes with cohomology in `Q` is a finite sum
of maps to the summands. -/
private theorem exists_finset_factor {ι : Type s} {g : ι → 𝒞} {Q : ObjectProperty 𝒞}
    [Q.IsClosedUnderIsomorphisms] (hg : AcyclicFamily g Q)
    (hsum : ∀ (A : Type u) (G : A → 𝒞), (∀ a, Q (G a)) → Q (∐ G))
    (P : DerivedCategory 𝒞) (N b : ℤ) (hb : P.IsLE b)
    (hP : ∀ G : 𝒞, Q G → ∀ n : ℤ, N < n → ∀ f : P ⟶ ((singleFunctor 𝒞 0).obj G)⟦n⟧, f = 0)
    (hc : ∀ (A : Type u) (G : A → 𝒞), (∀ a, Q (G a)) → ∀ (n : ℤ)
      (f : P ⟶ ((singleFunctor 𝒞 0).obj (∐ G))⟦n⟧), ∃ (s : Finset A)
        (h : ∀ a, P ⟶ ((singleFunctor 𝒞 0).obj (G a))⟦n⟧),
        f = ∑ a ∈ s, h a ≫ ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧')
    (A : Type u) (K : A → CochainComplex 𝒞 ℤ) (hK : ∀ a (n : ℤ), Q ((K a).homology n))
    (f : P ⟶ DerivedCategory.Q.obj (∐ K)) :
    ∃ (s : Finset A) (h : ∀ a, P ⟶ DerivedCategory.Q.obj (K a)),
      f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a) := by
  have h0 : ∀ Z : 𝒞, IsZero Z → Q Z := fun Z hZ =>
    Q.prop_of_iso ((isZero_sigma (A := PEmpty.{u + 1}) (fun a => a.elim) (fun a => a.elim)).iso hZ)
      (hsum PEmpty _ fun a => a.elim)
  have hstep : ∀ (m : ℤ) (K : A → CochainComplex 𝒞 ℤ), (∀ a (n : ℤ), Q ((K a).homology n)) →
      Cpt P (fun a => (K a).truncLE m) → Cpt P (fun a => (K a).truncGE (m + 1)) → Cpt P K := by
    intro m K hK h1 h2
    exact Cpt.of_shortExact (fun a => (K a).shortComplexTruncLE m)
      (fun a => (K a).shortComplexTruncLE_shortExact m) h1
      (h2.of_quasiIso' (fun a => (K a).shortComplexTruncLEX₃ToTruncGE m (m + 1) rfl)
        (fun a => inferInstance))
  have hmain : ∀ (j : ℕ) (K : A → CochainComplex 𝒞 ℤ), (∀ a (n : ℤ), Q ((K a).homology n)) →
      (∀ a, (K a).IsLE (-N - 1 + j)) → Cpt P K := by
    intro j
    induction j with
    | zero =>
      intro K hK h1 f
      have h2 : (∐ K).IsLE (-N - 1) := isLE_sigma K _ (by simpa using h1)
      rw [eq_zero_of_isLE' hg h0 P N hP _ (fun n => Q.prop_of_iso
        ((homologyFunctorFactors 𝒞 n).symm.app (∐ K)) (homology_sigma hsum K hK n)) inferInstance f]
      exact FinSum.zero K
    | succ j ih =>
      intro K hK h1
      refine hstep (-N - 1 + j) K hK
        (ih _ (fun a => homology_truncLE h0 (hK a) _) fun a => inferInstance)
        (cpt_concentrated hc h0 _ (fun a => homology_truncGE h0 (hK a) _) (-N - 1 + j + 1)
          (fun a => inferInstance) fun a => isLE_truncGE' _ _ ?_)
      have := h1 a
      push_cast at this
      rwa [add_assoc]
  let m : ℤ := -N - 1 + (b + N + 1).toNat
  refine hstep m K hK
    (hmain (b + N + 1).toNat _ (fun a => homology_truncLE h0 (hK a) _) fun a => inferInstance)
    (fun f => ?_) f
  have h1 : (∐ fun a => (K a).truncGE (m + 1)).IsGE (m + 1) := isGE_sigma _ _ fun a => inferInstance
  rw [tt.zero_of_isLE_of_isGE f b (m + 1) (by lia) hb inferInstance]
  exact FinSum.zero _

end

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda

/-- Trace one elements for free actions, relative to an invariant idempotent. -/
private theorem exists_trace_eq {Γ : Type*} [Group Γ] [Fintype Γ] {A : Type*} [CommRing A]
    [MulSemiringAction Γ A] (e : A) (he : e * e = e) (hinv : ∀ σ : Γ, σ • e = e)
    (hfree : ∀ σ : Γ, σ ≠ 1 → e ∈ Ideal.span (Set.range fun a : A => σ • a - a)) :
    ∃ b : A, b * e = b ∧ ∑ σ : Γ, σ • b = e := by
  classical
  let R := FixedPoints.subring A Γ
  have hR : ∀ (r : R) (σ : Γ), σ • (r : A) = r := fun r σ => r.2 σ
  have : Algebra.IsInvariant R A Γ := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have : Algebra.IsIntegral R A := Algebra.IsInvariant.isIntegral R A Γ
  let J : Ideal R := Ideal.span {r | (r : A) = 1 - e ∨ ∃ a : A, (r : A) = ∑ σ : Γ, σ • (a * e)}
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨P, hP, hPm⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) m ⊥ (by
      intro x hx
      have hx0 : (x : A) = 0 := by simpa using hx
      have : x = 0 := Subtype.ext hx0
      rw [this]; exact m.zero_mem)
    obtain ⟨-, hP, hPm⟩ := And.intro hP hPm
    have hmem : ∀ r : R, r ∈ J → (r : A) ∈ P := fun r hr => by
      have h := hJm hr
      rw [← hPm] at h
      exact h
    have h1e : 1 - e ∈ P := hmem ⟨1 - e, fun σ => by rw [smul_sub, smul_one, hinv]⟩
      (Ideal.subset_span (Or.inl rfl))
    have heP : e ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 (by
      simpa using P.add_mem h1e h))
    let φ : Γ → (A →* A ⧸ P) := fun σ =>
      ((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom Γ A σ)).toMonoidHom
    have hφ : ∀ σ a, φ σ a = Ideal.Quotient.mk P (σ • a) := fun _ _ => rfl
    have hinj : Function.Injective φ := by
      intro σ τ h
      by_contra hne
      refine heP ((Ideal.span_le (I := P)).2 ?_
        (hfree (σ * τ⁻¹) (fun h => hne (mul_inv_eq_one.1 h))))
      rintro _ ⟨a, rfl⟩
      have := DFunLike.congr_fun h (τ⁻¹ • a)
      rw [hφ, hφ, Ideal.Quotient.eq, smul_smul, smul_smul, mul_inv_cancel, one_smul] at this
      exact this
    have hli := (linearIndependent_monoidHom A (A ⧸ P)).comp φ hinj
    rw [Fintype.linearIndependent_iff] at hli
    have h0 := hli (fun _ => 1) (by
      ext a
      simp only [Finset.sum_apply, Function.comp_apply, one_smul, hφ, Pi.zero_apply]
      rw [← map_sum, Ideal.Quotient.eq_zero_iff_mem]
      have hmul : (∑ σ : Γ, σ • (a * e)) = (∑ σ : Γ, σ • a) * e := by
        simp only [smul_mul', hinv, Finset.sum_mul]
      have h2 : (∑ σ : Γ, σ • a) * e ∈ P := by
        rw [← hmul]
        exact hmem ⟨∑ σ : Γ, σ • (a * e), fun τ => by
          rw [Finset.smul_sum]
          simp only [smul_smul]
          exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)⟩
          (Ideal.subset_span (Or.inr ⟨a, rfl⟩))
      exact (hP.mem_or_mem h2).resolve_right heP) 1
    exact one_ne_zero h0
  have key : ∀ r ∈ J, ∃ b : A, b * e = b ∧ ∑ σ : Γ, σ • b = r * e := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      rcases hr with hr | ⟨a, hr⟩
      · exact ⟨0, by simp, by simp [hr, sub_mul, he]⟩
      · refine ⟨a * e, by rw [mul_assoc, he], ?_⟩
        rw [hr]
        simp only [smul_mul', hinv, Finset.sum_mul, mul_assoc, he]
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, hb'⟩ := hx
      obtain ⟨c, hc, hc'⟩ := hy
      exact ⟨b + c, by rw [add_mul, hb, hc], by
        simp only [smul_add, Finset.sum_add_distrib, hb', hc', Subring.coe_add, add_mul]⟩
    | smul s x _ hx =>
      obtain ⟨b, hb, hb'⟩ := hx
      refine ⟨s * b, by rw [mul_assoc, hb], ?_⟩
      simp only [smul_mul', hR, ← Finset.mul_sum, hb', smul_eq_mul, Subring.coe_mul, mul_assoc]
  obtain ⟨b, hb, hb'⟩ := key 1 (by rw [hJ]; trivial)
  exact ⟨b, hb, by simpa using hb'⟩

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
universe u v w

open Polynomial in
/-- On a standard étale chart, the points of a geometric fibre are roots of a monic polynomial. -/
private theorem exists_card_le_of_isStandardEtale {R : Type u} {S : Type v} [CommRing R] [CommRing
    S]
    [Algebra R S] (f : S) [Algebra.IsStandardEtale R (Localization.Away f)] :
    ∃ m : ℕ, ∀ (Ω : Type w) [Field Ω] (s : Finset (S →+* Ω)), (∀ x ∈ s, x f ≠ 0) →
      (∀ x ∈ s, ∀ y ∈ s, x.comp (algebraMap R S) = y.comp (algebraMap R S)) → s.card ≤ m := by
  classical
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation
    (R := R) (S := Localization.Away f)
  refine ⟨P.f.natDegree, fun Ω _ s hs hR => ?_⟩
  obtain rfl | ⟨x₀, hx₀⟩ := s.eq_empty_or_nonempty
  · simp
  let _ : Algebra R Ω := (x₀.comp (algebraMap R S)).toAlgebra
  have hex : ∀ x ∈ s, ∃ g : Localization.Away f →ₐ[R] Ω,
      ∀ a, g (algebraMap S (Localization.Away f) a) = x a := fun x hx => by
    have hu : IsUnit (x f) := isUnit_iff_ne_zero.2 (hs x hx)
    refine ⟨⟨IsLocalization.Away.lift f hu, fun r => ?_⟩,
      fun a => IsLocalization.Away.lift_eq f hu a⟩
    rw [IsScalarTower.algebraMap_apply R S (Localization.Away f)]
    exact (IsLocalization.Away.lift_eq f hu _).trans
      (DFunLike.congr_fun (hR x hx x₀ hx₀) r)
  have : Nonempty (Localization.Away f →ₐ[R] Ω) := (hex x₀ hx₀).nonempty
  choose! g hg using hex
  calc s.card ≤ (P.f.aroots Ω).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun x => g x P.x) (fun x hx => ?_)
          fun x hx y hy h => ?_
        · simp only [Finset.mem_coe, Multiset.mem_toFinset]
          rw [mem_roots (P.monic_f.map _).ne_zero, IsRoot, eval_map_algebraMap,
            aeval_algHom_apply, P.hasMap.1, map_zero]
        · have := P.hom_ext h
          ext a
          rw [← hg x hx, ← hg y hy, this]
    _ ≤ Multiset.card (P.f.aroots Ω) := Multiset.toFinset_card_le _
    _ ≤ (P.f.map (algebraMap R Ω)).natDegree := card_roots' _
    _ ≤ P.f.natDegree := natDegree_map_le

/-- The geometric fibres of an étale algebra have bounded cardinality. -/
private theorem exists_card_le_of_etale {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] :
    ∃ m : ℕ, ∀ (Ω : Type w) [Field Ω] (s : Finset (S →+* Ω)),
      (∀ x ∈ s, ∀ y ∈ s, x.comp (algebraMap R S) = y.comp (algebraMap R S)) → s.card ≤ m := by
  classical
  have hspan : Ideal.span {f : S | Algebra.IsStandardEtale R (Localization.Away f)} = ⊤ := by
    by_contra hne
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
    have := hQ.isPrime
    obtain ⟨f, hf, h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
    exact hf (hle (Ideal.subset_span h))
  obtain ⟨T, hT, h1⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one _).1 hspan)
  have hb : ∀ f ∈ T, ∃ m : ℕ, ∀ (Ω : Type w) [Field Ω] (s : Finset (S →+* Ω)),
      (∀ x ∈ s, x f ≠ 0) →
      (∀ x ∈ s, ∀ y ∈ s, x.comp (algebraMap R S) = y.comp (algebraMap R S)) → s.card ≤ m :=
    fun f hf => by
      have : Algebra.IsStandardEtale R (Localization.Away f) := hT hf
      exact exists_card_le_of_isStandardEtale f
  choose! m hm using hb
  refine ⟨∑ f ∈ T, m f, fun Ω _ s hs => ?_⟩
  have hc : ∀ x ∈ s, ∃ f ∈ T, x f ≠ 0 := fun x _ => by
    by_contra hcon
    push Not at hcon
    have : Ideal.span (T : Set S) ≤ RingHom.ker x := Ideal.span_le.2 fun f hf => hcon f hf
    exact one_ne_zero ((map_one x).symm.trans (this h1))
  choose! c hcT hc using hc
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := T) hcT]
  refine Finset.sum_le_sum fun f hf => hm f hf Ω _ (fun x hx => ?_) fun x hx y hy => ?_
  · obtain ⟨hxs, rfl⟩ := Finset.mem_filter.1 hx
    exact hc x hxs
  · exact hs x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1

open CategoryTheory AlgebraicGeometry in
/-- The geometric fibres of an étale map of affine schemes have bounded cardinality. -/
private theorem exists_fibre_bound {Y U : Scheme.{u}} [IsAffine Y] [IsAffine U] (f : Y ⟶ U) [Etale
    f] :
    ∃ d : ℕ, ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (x : Fin (d + 1) → (Spec (CommRingCat.of Ω) ⟶ Y)), (∀ i j, x i ≫ f = x j ≫ f) →
        ∃ i j, i ≠ j ∧ x i = x j := by
  classical
  have hf : f.appTop.hom.Etale := HasRingHomProperty.appTop @Etale f inferInstance
  algebraize [f.appTop.hom]
  obtain ⟨d, hd⟩ := exists_card_le_of_etale.{u, u, u} (R := Γ(U, ⊤)) (S := Γ(Y, ⊤))
  refine ⟨d, fun Ω _ _ x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  let y : Fin (d + 1) → (Γ(Y, ⊤) →+* Ω) := fun i =>
    ((x i).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).hom
  have hy : Function.Injective y := by
    intro i j h
    by_contra hij
    refine hcon i j hij (ext_of_isAffine ?_)
    exact (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).1 (CommRingCat.hom_ext h)
  have := hd Ω (Finset.univ.image y) (by
    intro a ha b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    have h : ∀ k, (y k).comp f.appTop.hom =
        ((x k ≫ f).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).hom := fun k => by
      rw [Scheme.Hom.comp_appTop, Category.assoc]; rfl
    exact (h i).trans (by rw [hx i j]; exact (h j).symm))
  rw [Finset.card_image_of_injective _ hy] at this
  simp at this

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits Opposite DerivedCategory
universe u t

section

section Site
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {𝒯 : GrothendieckTopology 𝒮}

/-- Sections of a sheaf of modules, as an abelian group. -/
private abbrev sec {𝒪 : Sheaf 𝒯 RingCat.{u}} (G : SheafOfModules.{u} 𝒪) (V : 𝒮) :
    AddCommGrpCat.{u} :=
  G.val.presheaf.obj (op V)

/-- Restriction of sections. -/
private abbrev rest {𝒪 : Sheaf 𝒯 RingCat.{u}} (G : SheafOfModules.{u} 𝒪) {W V : 𝒮} (f : W ⟶ V) :
    sec G V ⟶ sec G W :=
  G.val.presheaf.map f.op

/-- The map on sections of a map of sheaves of modules. -/
private abbrev secMap {𝒪 : Sheaf 𝒯 RingCat.{u}} {G G' : SheafOfModules.{u} 𝒪} (φ : G ⟶ G') (V : 𝒮) :
    sec G V ⟶ sec G' V :=
  ((SheafOfModules.toSheaf 𝒪).map φ).hom.app (op V)

/-- A one-morphism cover `f : pow 0 ⟶ V` with its powers over `V` (`pow n` has `n + 1` factors). -/
private structure CechCover (𝒯 : GrothendieckTopology 𝒮) (B : Set 𝒮) (V : 𝒮) where
  pow : ℕ → 𝒮
  pow_mem : ∀ n, pow n ∈ B
  f : pow 0 ⟶ V
  cover : Sieve.generate (Presieve.singleton f) ∈ 𝒯 V
  pr : ∀ n, Fin (n + 1) → (pow n ⟶ pow 0)
  pr_zero : pr 0 0 = 𝟙 _
  pr_comp : ∀ n i j, pr n i ≫ f = pr n j ≫ f
  exists_lift : ∀ (n : ℕ) (W : 𝒮) (g : Fin (n + 1) → (W ⟶ pow 0)),
    (∀ i j, g i ≫ f = g j ≫ f) → ∃ h : W ⟶ pow n, ∀ i, h ≫ pr n i = g i
  hom_ext : ∀ (n : ℕ) (W : 𝒮) (h h' : W ⟶ pow n), (∀ i, h ≫ pr n i = h' ≫ pr n i) → h = h'

/-- The face omitting the `i`-th factor. -/
private def CechCover.face {B : Set 𝒮} {V : 𝒮} (c : CechCover 𝒯 B V) (n : ℕ) (i : Fin (n + 2)) :
    c.pow (n + 1) ⟶ c.pow n :=
  (c.exists_lift n _ (fun j => c.pr (n + 1) (i.succAbove j)) (fun _ _ => c.pr_comp _ _ _)).choose

/-- The Čech differential on sections. -/
private def CechCover.δ {B : Set 𝒮} {V : 𝒮} (c : CechCover 𝒯 B V) {𝒪 : Sheaf 𝒯 RingCat.{u}}
    (G : SheafOfModules.{u} 𝒪) (n : ℕ) (s : sec G (c.pow n)) : sec G (c.pow (n + 1)) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (rest G (c.face n i)).hom s

/-- Exactness of the augmented Čech complex `G(V) → G(pow 0) → G(pow 1) → ⋯` in degrees ≥ 0. -/
private structure CechCover.Exact {B : Set 𝒮} {V : 𝒮} (c : CechCover 𝒯 B V) {𝒪 : Sheaf 𝒯
    RingCat.{u}}
    (G : SheafOfModules.{u} 𝒪) : Prop where
  zero : ∀ s : sec G (c.pow 0), c.δ G 0 s = 0 → ∃ t : sec G V, (rest G c.f).hom t = s
  succ : ∀ (n : ℕ) (s : sec G (c.pow (n + 1))), c.δ G (n + 1) s = 0 →
    ∃ t : sec G (c.pow n), c.δ G n t = s

/-- `G` has exact Čech complexes for enough covers of the objects of `B`: sections of quotients
lift after a cover with exact Čech complex. -/
private def HasCechCovers (B : Set 𝒮) {𝒪 : Sheaf 𝒯 RingCat.{u}} (G : SheafOfModules.{u} 𝒪)
    [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}] : Prop :=
  ∀ V ∈ B, ∀ (F F' : SheafOfModules.{u} 𝒪) (φ : F ⟶ F'), Epi φ → ∀ t : sec F' V,
    ∃ c : CechCover 𝒯 B V, c.Exact G ∧
      ∃ s : sec F (c.pow 0), (secMap φ (c.pow 0)).hom s = (rest F' c.f).hom t

variable (𝒪 : Sheaf 𝒯 RingCat.{u})
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sheaf of modules freely generated by a section over `V`. -/
private def freeAt (V : 𝒮) : SheafOfModules.{u} 𝒪 :=
  (PresheafOfModules.sheafification.{u} (R := 𝒪) (𝟙 𝒪.obj)).obj
    ((PresheafOfModules.free 𝒪.obj).obj (yoneda.obj V))

end Site

end

section

variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {𝒯 : GrothendieckTopology 𝒮}
variable (𝒪 : Sheaf 𝒯 RingCat.{u})
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sheafification adjunction for modules. -/
private abbrev shAdj := PresheafOfModules.sheafificationAdjunction.{u} (R := 𝒪) (𝟙 𝒪.obj)

/-- Maps out of `freeAt V` as a bijection. -/
private def freeAtEquiv₀ (V : 𝒮) (M : SheafOfModules.{u} 𝒪) : (freeAt 𝒪 V ⟶ M) ≃ sec M V :=
  ((shAdj 𝒪).homEquiv _ M).trans (PresheafOfModules.freeYonedaEquiv
    (M := (SheafOfModules.forget.{u} 𝒪 ⋙ PresheafOfModules.restrictScalars (𝟙 𝒪.obj)).obj M))

private theorem freeAtEquiv₀_comp (V : 𝒮) {M N : SheafOfModules.{u} 𝒪} (f : freeAt 𝒪 V ⟶ M) (a : M
    ⟶ N) :
    freeAtEquiv₀ 𝒪 V N (f ≫ a) = (secMap a V).hom (freeAtEquiv₀ 𝒪 V M f) := by
  simp only [freeAtEquiv₀, Equiv.trans_apply]
  erw [(shAdj 𝒪).homEquiv_naturality_right, PresheafOfModules.freeYonedaEquiv_comp]

omit [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}] in
private theorem secMap_add {M N : SheafOfModules.{u} 𝒪} (a b : M ⟶ N) (V : 𝒮) (x : sec M V) :
    (secMap (a + b) V).hom x = (secMap a V).hom x + (secMap b V).hom x := rfl

/-- Maps out of `freeAt V` as an additive bijection. -/
private def freeAtEquiv (V : 𝒮) (M : SheafOfModules.{u} 𝒪) : (freeAt 𝒪 V ⟶ M) ≃+ sec M V :=
  { freeAtEquiv₀ 𝒪 V M with
    map_add' := fun f g => by
      have h : ∀ f : freeAt 𝒪 V ⟶ M, freeAtEquiv₀ 𝒪 V M f =
          (secMap f V).hom (freeAtEquiv₀ 𝒪 V _ (𝟙 _)) := fun f => by
        rw [← freeAtEquiv₀_comp, Category.id_comp]
      change freeAtEquiv₀ 𝒪 V M (f + g) = freeAtEquiv₀ 𝒪 V M f + freeAtEquiv₀ 𝒪 V M g
      rw [h, h f, h g, secMap_add] }

private theorem freeAtEquiv_comp (V : 𝒮) {M N : SheafOfModules.{u} 𝒪} (f : freeAt 𝒪 V ⟶ M) (a : M
    ⟶ N) :
    freeAtEquiv 𝒪 V N (f ≫ a) = (secMap a V).hom (freeAtEquiv 𝒪 V M f) :=
  freeAtEquiv₀_comp 𝒪 V f a

private theorem exists_freeAtEquiv (V : 𝒮) : ∃ e : ∀ M : SheafOfModules.{u} 𝒪, (freeAt 𝒪 V ⟶ M) ≃+
    sec M V,
    ∀ (M N : SheafOfModules.{u} 𝒪) (a : M ⟶ N) (f : freeAt 𝒪 V ⟶ M),
      e N (f ≫ a) = (secMap a V).hom (e M f) :=
  ⟨freeAtEquiv 𝒪 V, fun _ _ a f => freeAtEquiv_comp 𝒪 V f a⟩

private theorem freeObj_map_mk {R : 𝒮ᵒᵖ ⥤ RingCat.{u}} (F : 𝒮ᵒᵖ ⥤ Type u) {W V : 𝒮ᵒᵖ} (a : V ⟶ W)
    (x : F.obj V) : ((PresheafOfModules.free R).obj F).map a (ModuleCat.freeMk x) =
      (ModuleCat.freeMk (F.map a x) : (ModuleCat.free (R.obj W)).obj (F.obj W)) :=
  (NatTrans.naturality_apply (PresheafOfModules.freeAdjunctionUnit R F) a x).symm

private theorem freeYonedaEquiv_map {R : 𝒮ᵒᵖ ⥤ RingCat.{u}} (M : PresheafOfModules.{u} R) {W V : 𝒮}
    (a : W ⟶ V) (g : (PresheafOfModules.free R).obj (yoneda.obj V) ⟶ M) :
    PresheafOfModules.freeYonedaEquiv ((PresheafOfModules.free R).map (yoneda.map a) ≫ g) =
      M.presheaf.map a.op (PresheafOfModules.freeYonedaEquiv g) := by
  have h : ∀ (V : 𝒮) (g : (PresheafOfModules.free R).obj (yoneda.obj V) ⟶ M),
      PresheafOfModules.freeYonedaEquiv g = g.app (op V) (ModuleCat.freeMk (𝟙 V)) := fun _ _ => rfl
  rw [h, h]
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply g a.op (ModuleCat.freeMk (𝟙 V)))
  change (g.app (op W)) _ = (g.app (op W)) _
  congr 1
  refine (ModuleCat.free_map_apply _ _).trans ?_
  refine Eq.trans ?_ (freeObj_map_mk (yoneda.obj V) a.op (𝟙 V)).symm
  simp

end

section

variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {𝒯 : GrothendieckTopology 𝒮}

namespace CechCover
variable {B : Set 𝒮} {V : 𝒮} (c : CechCover 𝒯 B V)

private theorem face_pr (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    c.face n i ≫ c.pr n j = c.pr (n + 1) (i.succAbove j) :=
  (c.exists_lift n _ (fun j => c.pr (n + 1) (i.succAbove j))
    (fun _ _ => c.pr_comp _ _ _)).choose_spec j

/-- The simplicial structure maps. -/
private def simp (m n : ℕ) (α : Fin (m + 1) → Fin (n + 1)) : c.pow n ⟶ c.pow m :=
  (c.exists_lift m _ (fun j => c.pr n (α j)) (fun _ _ => c.pr_comp _ _ _)).choose

private theorem simp_pr (m n : ℕ) (α : Fin (m + 1) → Fin (n + 1)) (j : Fin (m + 1)) :
    c.simp m n α ≫ c.pr m j = c.pr n (α j) :=
  (c.exists_lift m _ (fun j => c.pr n (α j)) (fun _ _ => c.pr_comp _ _ _)).choose_spec j

private theorem simp_id (n : ℕ) (α : Fin (n + 1) → Fin (n + 1)) (h : ∀ i, α i = i) : c.simp n n α
    = 𝟙 _ :=
  c.hom_ext _ _ _ _ fun i => by rw [simp_pr, h, Category.id_comp]

private theorem simp_comp (m n k : ℕ) (α : Fin (m + 1) → Fin (n + 1)) (β : Fin (n + 1) → Fin (k +
    1))
    (γ : Fin (m + 1) → Fin (k + 1)) (h : ∀ i, γ i = β (α i)) :
    c.simp m k γ = c.simp n k β ≫ c.simp m n α :=
  c.hom_ext _ _ _ _ fun i => by rw [simp_pr, Category.assoc, simp_pr, simp_pr, h]

private theorem simp_face (n : ℕ) (i : Fin (n + 2)) : c.simp n (n + 1) i.succAbove = c.face n i :=
  c.hom_ext _ _ _ _ fun j => by rw [simp_pr, face_pr]

variable {𝒪 : Sheaf 𝒯 RingCat.{u}} (G : SheafOfModules.{u} 𝒪)

/-- The cosimplicial abelian group of sections. -/
private def cosimp : CosimplicialObject AddCommGrpCat.{u} where
  obj n := sec G (c.pow n.len)
  map {m n} α := rest G (c.simp m.len n.len α.toOrderHom)
  map_id n := by
    rw [c.simp_id _ _ (fun i => by simp)]
    exact G.val.presheaf.map_id _
  map_comp {m n k} α β := by
    rw [c.simp_comp _ _ _ α.toOrderHom β.toOrderHom _ (fun i => by simp)]
    exact G.val.presheaf.map_comp (c.simp m.len n.len α.toOrderHom).op
      (c.simp n.len k.len β.toOrderHom).op

/-- The Čech differential as a morphism. -/
private def δHom (n : ℕ) : sec G (c.pow n) ⟶ sec G (c.pow (n + 1)) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • rest G (c.face n i)

private theorem δHom_apply (n : ℕ) (s : sec G (c.pow n)) : (c.δHom G n).hom s = c.δ G n s := by
  let ev : (sec G (c.pow n) ⟶ sec G (c.pow (n + 1))) →+ sec G (c.pow (n + 1)) :=
    AddMonoidHom.mk' (fun f => f.hom s) (fun _ _ => rfl)
  change ev _ = _
  simp only [δHom, δ, map_sum, map_zsmul]
  rfl

private theorem δHom_comp (n : ℕ) : c.δHom G n ≫ c.δHom G (n + 1) = 0 := by
  have h := AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (c.cosimp G) n
  have h' : ∀ n,
      AlgebraicTopology.AlternatingCofaceMapComplex.objD (c.cosimp G) n = c.δHom G n := by
    intro n
    simp only [AlgebraicTopology.AlternatingCofaceMapComplex.objD, δHom]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← simp_face]
    rfl
  rwa [h', h'] at h

private theorem δ_δ (n : ℕ) (s : sec G (c.pow n)) : c.δ G (n + 1) (c.δ G n s) = 0 := by
  rw [← δHom_apply, ← δHom_apply]
  exact congrArg (fun f => f.hom s) (c.δHom_comp G n)

private theorem δ_sub (n : ℕ) (s t : sec G (c.pow n)) : c.δ G n (s - t) = c.δ G n s - c.δ G n t :=
    by
  simp only [← δHom_apply, map_sub]

variable {G} in
private theorem secMap_rest {G' : SheafOfModules.{u} 𝒪} (φ : G ⟶ G') {W V : 𝒮} (a : W ⟶ V) (s :
    sec G V) :
    (secMap φ W).hom ((rest G a).hom s) = (rest G' a).hom ((secMap φ V).hom s) :=
  congrArg (fun f => f.hom s) (((SheafOfModules.toSheaf 𝒪).map φ).hom.naturality a.op)

variable {G} in
private theorem secMap_δ {G' : SheafOfModules.{u} 𝒪} (φ : G ⟶ G') (n : ℕ) (s : sec G (c.pow n)) :
    (secMap φ _).hom (c.δ G n s) = c.δ G' n ((secMap φ _).hom s) := by
  simp only [δ, map_sum, map_zsmul, secMap_rest]

private theorem isSheafFor : Presieve.IsSheafFor (G.val.presheaf ⋙ forget _) (Presieve.singleton
    c.f) :=
  (Presieve.isSheafFor_iff_generate _).2
    (((isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf 𝒯 G.val.presheaf (forget _) G.isSheaf)) _ c.cover)

private theorem rest_injective (s t : sec G V) (h : (rest G c.f).hom s = (rest G c.f).hom t) : s =
    t := by
  refine (c.isSheafFor G).isSeparatedFor.ext ?_
  rintro _ _ ⟨⟩
  exact h

private theorem exact_zero (s : sec G (c.pow 0)) (hs : c.δ G 0 s = 0) :
    ∃ t : sec G V, (rest G c.f).hom t = s := by
  have h01 : (rest G (c.face 0 0)).hom s = (rest G (c.face 0 1)).hom s := by
    simpa [δ, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using hs
  refine (Presieve.isSheafFor_singleton.1 (c.isSheafFor G) s fun {Z} p q hpq => ?_).exists
  obtain ⟨h, hh⟩ := c.exists_lift 1 Z ![p, q] (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hpq])
  have h0 : h ≫ c.face 0 0 = q := by
    rw [← Category.comp_id (c.face 0 0), ← c.pr_zero, face_pr]
    exact hh 1
  have h1 : h ≫ c.face 0 1 = p := by
    rw [← Category.comp_id (c.face 0 1), ← c.pr_zero, face_pr]
    exact hh 0
  have key : ∀ i, (rest G (h ≫ c.face 0 i)).hom s = (rest G h).hom ((rest G (c.face 0 i)).hom s) :=
    fun i => congrArg (fun f => f.hom s) (G.val.presheaf.map_comp (c.face 0 i).op h.op)
  change (rest G p).hom s = (rest G q).hom s
  rw [← h0, ← h1, key, key, h01]

end CechCover

end

section

variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {𝒯 : GrothendieckTopology 𝒮}

namespace CechCover
variable {B : Set 𝒮} {V : 𝒮} (c : CechCover 𝒯 B V)

section Cons
variable {W : 𝒮} (σ : (W ⟶ V) → (W ⟶ c.pow 0)) (hσ : ∀ y : W ⟶ c.pow 0, σ (y ≫ c.f) ≫ c.f = y ≫ c.f)

include hσ in
private theorem exists_cons (n : ℕ) (x : W ⟶ c.pow n) : ∃ h : W ⟶ c.pow (n + 1), ∀ i,
    h ≫ c.pr (n + 1) i =
      (Fin.cons (σ ((x ≫ c.pr n 0) ≫ c.f)) (fun j => x ≫ c.pr n j) : Fin (n + 2) → _) i := by
  apply c.exists_lift
  have h : ∀ i, (Fin.cons (σ ((x ≫ c.pr n 0) ≫ c.f)) (fun j => x ≫ c.pr n j) :
      Fin (n + 2) → (W ⟶ c.pow 0)) i ≫ c.f = (x ≫ c.pr n 0) ≫ c.f := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using hσ (x ≫ c.pr n 0)
    | succ i => simp [c.pr_comp n i 0]
  exact fun i j => (h i).trans (h j).symm

/-- Insert a fixed first coordinate. -/
private def cons (n : ℕ) (x : W ⟶ c.pow n) : W ⟶ c.pow (n + 1) := (c.exists_cons σ hσ n x).choose

private theorem cons_pr_zero (n : ℕ) (x : W ⟶ c.pow n) :
    c.cons σ hσ n x ≫ c.pr (n + 1) 0 = σ ((x ≫ c.pr n 0) ≫ c.f) :=
  (c.exists_cons σ hσ n x).choose_spec 0

private theorem cons_pr_succ (n : ℕ) (x : W ⟶ c.pow n) (i : Fin (n + 1)) :
    c.cons σ hσ n x ≫ c.pr (n + 1) i.succ = x ≫ c.pr n i :=
  (c.exists_cons σ hσ n x).choose_spec i.succ

private theorem cons_face_zero (n : ℕ) (x : W ⟶ c.pow n) : c.cons σ hσ n x ≫ c.face n 0 = x :=
  c.hom_ext _ _ _ _ fun i => by
    rw [Category.assoc, face_pr, Fin.succAbove_zero, cons_pr_succ]

private theorem cons_face_succ (n : ℕ) (x : W ⟶ c.pow (n + 1)) (i : Fin (n + 2)) :
    c.cons σ hσ (n + 1) x ≫ c.face (n + 1) i.succ = c.cons σ hσ n (x ≫ c.face n i) :=
  c.hom_ext _ _ _ _ fun j => by
    rw [Category.assoc, face_pr]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.succ_succAbove_zero, cons_pr_zero, cons_pr_zero, Category.assoc x (c.face n i),
        face_pr, Category.assoc, Category.assoc, c.pr_comp]
    | succ j =>
      rw [Fin.succ_succAbove_succ, cons_pr_succ, cons_pr_succ, Category.assoc, face_pr]

end Cons

variable (R : 𝒮ᵒᵖ ⥤ RingCat.{u})

/-- The free presheaf of modules on a power. -/
private abbrev F (n : ℕ) : PresheafOfModules.{u} R := (PresheafOfModules.free R).obj (yoneda.obj
    (c.pow n))

/-- The Čech differential of free presheaves. -/
private def dP (n : ℕ) : c.F R (n + 1) ⟶ c.F R n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (PresheafOfModules.free R).map (yoneda.map (c.face n i))

/-- Evaluation of a map of presheaves of modules at an element. -/
private def evP {M N : PresheafOfModules.{u} R} {W : 𝒮ᵒᵖ} (x : M.obj W) : (M ⟶ N) →+ N.obj W :=
  AddMonoidHom.mk' (fun f => f.app W x) (fun _ _ => rfl)

private theorem dP_mk (n : ℕ) (W : 𝒮) (x : W ⟶ c.pow (n + 1)) :
    (c.dP R n).app (op W) (ModuleCat.freeMk x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (ModuleCat.freeMk (x ≫ c.face n i) :
        (ModuleCat.free (R.obj (op W))).obj (W ⟶ c.pow n)) := by
  change evP R (M := c.F R (n + 1)) (N := c.F R n) (W := op W) (ModuleCat.freeMk x) (c.dP R n) = _
  simp only [dP, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact ModuleCat.free_map_apply _ _

/-- The contraction. -/
private def hP {W : 𝒮} (σ : (W ⟶ V) → (W ⟶ c.pow 0))
    (hσ : ∀ y : W ⟶ c.pow 0, σ (y ≫ c.f) ≫ c.f = y ≫ c.f) (n : ℕ) :
    (ModuleCat.free (R.obj (op W))).obj (W ⟶ c.pow n) ⟶
      (ModuleCat.free (R.obj (op W))).obj (W ⟶ c.pow (n + 1)) :=
  ModuleCat.freeDesc (↾fun x => ModuleCat.freeMk (c.cons σ hσ n x))

private theorem hP_mk {W : 𝒮} (σ : (W ⟶ V) → (W ⟶ c.pow 0))
    (hσ : ∀ y : W ⟶ c.pow 0, σ (y ≫ c.f) ≫ c.f = y ≫ c.f) (n : ℕ) (x : W ⟶ c.pow n) :
    c.hP R σ hσ n (ModuleCat.freeMk x) = ModuleCat.freeMk (c.cons σ hσ n x) :=
  ModuleCat.freeDesc_apply _ _

/-- The differential on sections. -/
private def dW (W : 𝒮) (n : ℕ) : (ModuleCat.free (R.obj (op W))).obj (W ⟶ c.pow (n + 1)) ⟶
    (ModuleCat.free (R.obj (op W))).obj (W ⟶ c.pow n) := (c.dP R n).app (op W)

private theorem dW_mk (n : ℕ) (W : 𝒮) (x : W ⟶ c.pow (n + 1)) :
    c.dW R W n (ModuleCat.freeMk x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ModuleCat.freeMk (x ≫ c.face n i) :=
  c.dP_mk R n W x

private theorem homotopy {W : 𝒮} (σ : (W ⟶ V) → (W ⟶ c.pow 0))
    (hσ : ∀ y : W ⟶ c.pow 0, σ (y ≫ c.f) ≫ c.f = y ≫ c.f) (n : ℕ) :
    c.hP R σ hσ (n + 1) ≫ c.dW R W (n + 1) + c.dW R W n ≫ c.hP R σ hσ n =
      𝟙 ((ModuleCat.free (R.obj (op W))).obj (W ⟶ c.pow (n + 1))) := by
  apply ModuleCat.free_hom_ext
  intro x
  change c.dW R W (n + 1) (c.hP R σ hσ (n + 1) (ModuleCat.freeMk x)) +
    c.hP R σ hσ n (c.dW R W n (ModuleCat.freeMk x)) = ModuleCat.freeMk x
  rw [hP_mk, dW_mk, dW_mk, map_sum, Fin.sum_univ_succ]
  simp only [map_zsmul, hP_mk, cons_face_zero, cons_face_succ, Fin.val_succ, pow_succ, Fin.val_zero,
    pow_zero, one_smul, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
  rw [add_assoc, neg_add_cancel, add_zero]

private theorem dP_exact (n : ℕ) (W : 𝒮) (z : (c.F R (n + 1)).obj (op W))
    (hz : (c.dP R n).app (op W) z = 0) : ∃ y, (c.dP R (n + 1)).app (op W) y = z := by
  classical
  by_cases hW : Nonempty (W ⟶ c.pow 0)
  · let σ : (W ⟶ V) → (W ⟶ c.pow 0) := fun g =>
      if h : ∃ y : W ⟶ c.pow 0, y ≫ c.f = g then h.choose else hW.some
    have hσ : ∀ y : W ⟶ c.pow 0, σ (y ≫ c.f) ≫ c.f = y ≫ c.f := fun y => by
      have h : ∃ y' : W ⟶ c.pow 0, y' ≫ c.f = y ≫ c.f := ⟨y, rfl⟩
      simp only [σ, dite_eq_left h]
      exact h.choose_spec
    refine ⟨c.hP R σ hσ (n + 1) z, ?_⟩
    have h := congrArg (fun f => f.hom z) (c.homotopy (R := R) (σ := σ) (hσ := hσ) (n := n))
    change c.dW R W (n + 1) (c.hP R σ hσ (n + 1) z) + c.hP R σ hσ n (c.dW R W n z) = z at h
    have hz' : c.dW R W n z = 0 := hz
    rwa [hz', map_zero, add_zero] at h
  · have : IsEmpty (W ⟶ c.pow (n + 1)) := ⟨fun x => hW ⟨x ≫ c.pr _ 0⟩⟩
    have : z = 0 := by
      change ((W ⟶ c.pow (n + 1)) →₀ (R.obj (op W))) at z
      exact Subsingleton.elim (α := (W ⟶ c.pow (n + 1)) →₀ (R.obj (op W))) z 0
    exact ⟨0, by rw [this, map_zero]⟩

private theorem freeYonedaEquiv_dP {M : PresheafOfModules.{u} R} (n : ℕ) (φ : c.F R n ⟶ M) :
    PresheafOfModules.freeYonedaEquiv (c.dP R n ≫ φ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • M.presheaf.map (c.face n i).op
        (PresheafOfModules.freeYonedaEquiv φ) := by
  simp only [← freeYonedaEquiv_map]
  change evP R (M := c.F R (n + 1)) (N := M) (W := op (c.pow (n + 1)))
    (ModuleCat.freeMk (𝟙 _)) (c.dP R n ≫ φ) = _
  simp only [dP, Preadditive.sum_comp, Preadditive.zsmul_comp, map_sum, map_zsmul]
  rfl

private theorem exists_factor {M : PresheafOfModules.{u} R} [Injective M] (n : ℕ) (φ : c.F R (n +
    1) ⟶ M)
    (h : c.dP R (n + 1) ≫ φ = 0) : ∃ ψ : c.F R n ⟶ M, c.dP R n ≫ ψ = φ := by
  let S : ShortComplex (PresheafOfModules.{u} R) :=
    ShortComplex.mk (kernel.ι (c.dP R n)) (c.dP R n) (kernel.condition _)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  have h0 : S.f ≫ φ = 0 := by
    ext W x
    obtain ⟨W⟩ := W
    obtain ⟨y, hy⟩ := c.dP_exact R n W ((kernel.ι (c.dP R n)).app (op W) x)
      (congrArg (fun f => f.app (op W) x) (kernel.condition (c.dP R n)))
    change φ.app (op W) ((kernel.ι (c.dP R n)).app (op W) x) = 0
    rw [← hy]
    exact congrArg (fun f => f.app (op W) y) h
  exact ⟨hS.descToInjective φ h0, hS.comp_descToInjective φ h0⟩

variable {R}
variable {𝒪 : Sheaf 𝒯 RingCat.{u}}
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Injective sheaves of modules have exact Čech complexes. -/
private theorem exact_injective (I : SheafOfModules.{u} 𝒪) [Injective I] : c.Exact I where
  zero := c.exact_zero I
  succ n s hs := by
    let M := (SheafOfModules.forget.{u} 𝒪 ⋙ PresheafOfModules.restrictScalars (𝟙 𝒪.obj)).obj I
    have : Injective M := Injective.injective_of_adjoint (shAdj 𝒪) I
    let φ : c.F 𝒪.obj (n + 1) ⟶ M := PresheafOfModules.freeYonedaEquiv.symm s
    have h : c.dP 𝒪.obj (n + 1) ≫ φ = 0 := by
      apply PresheafOfModules.freeYonedaEquiv.injective
      rw [freeYonedaEquiv_dP, Equiv.apply_symm_apply]
      exact hs
    obtain ⟨ψ, hψ⟩ := c.exists_factor 𝒪.obj n φ h
    refine ⟨PresheafOfModules.freeYonedaEquiv ψ, ?_⟩
    have := congrArg PresheafOfModules.freeYonedaEquiv hψ
    rw [freeYonedaEquiv_dP, Equiv.apply_symm_apply] at this
    exact this

end CechCover

end

section

variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {𝒯 : GrothendieckTopology 𝒮}

private theorem CechCover.δ_rest {B : Set 𝒮} {V : 𝒮} (c : CechCover 𝒯 B V) {𝒪 : Sheaf 𝒯 RingCat.{u}}
    (G : SheafOfModules.{u} 𝒪) (t : sec G V) : c.δ G 0 ((rest G c.f).hom t) = 0 := by
  have h : c.face 0 0 ≫ c.f = c.face 0 1 ≫ c.f := by
    rw [← Category.comp_id (c.face 0 0), ← Category.comp_id (c.face 0 1), ← c.pr_zero, c.face_pr,
      c.face_pr]
    exact c.pr_comp _ _ _
  have key : ∀ i, (rest G (c.face 0 i ≫ c.f)).hom t =
      (rest G (c.face 0 i)).hom ((rest G c.f).hom t) :=
    fun i => congrArg (fun f => f.hom t) (G.val.presheaf.map_comp c.f.op (c.face 0 i).op)
  simp only [CechCover.δ, ← key, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_smul, neg_smul, h, Fin.isValue, Nat.reduceAdd]
  exact add_neg_cancel _

variable {𝒪 : Sheaf 𝒯 RingCat.{u}}
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

private theorem secMap_injective {M N : SheafOfModules.{u} 𝒪} (φ : M ⟶ N) [Mono φ] (V : 𝒮) (s s' :
    sec M V)
    (h : (secMap φ V).hom s = (secMap φ V).hom s') : s = s' := by
  obtain ⟨f, rfl⟩ := (freeAtEquiv 𝒪 V M).surjective s
  obtain ⟨f', rfl⟩ := (freeAtEquiv 𝒪 V M).surjective s'
  rw [← freeAtEquiv_comp, ← freeAtEquiv_comp] at h
  rw [(cancel_mono φ).1 ((freeAtEquiv 𝒪 V N).injective h)]

private theorem secMap_exact {S : ShortComplex (SheafOfModules.{u} 𝒪)} (hS : S.ShortExact) (V : 𝒮)
    (s : sec S.X₂ V) (h : (secMap S.g V).hom s = 0) :
    ∃ r : sec S.X₁ V, (secMap S.f V).hom r = s := by
  have := hS.mono_f
  obtain ⟨f, rfl⟩ := (freeAtEquiv 𝒪 V S.X₂).surjective s
  rw [← freeAtEquiv_comp] at h
  have h0 : f ≫ S.g = 0 := (freeAtEquiv 𝒪 V S.X₃).injective (h.trans (map_zero _).symm)
  exact ⟨freeAtEquiv 𝒪 V S.X₁ (hS.exact.lift f h0), by rw [← freeAtEquiv_comp, hS.exact.lift_f]⟩

private theorem secMap_comp_zero {S : ShortComplex (SheafOfModules.{u} 𝒪)} (V : 𝒮) (s : sec S.X₁
    V) :
    (secMap S.g V).hom ((secMap S.f V).hom s) = 0 := by
  obtain ⟨f, rfl⟩ := (freeAtEquiv 𝒪 V S.X₁).surjective s
  rw [← freeAtEquiv_comp, ← freeAtEquiv_comp, Category.assoc, S.zero, comp_zero, map_zero]

section Step
variable {B : Set 𝒮} {S : ShortComplex (SheafOfModules.{u} 𝒪)} (hS : S.ShortExact)
include hS

/-- Correct a cochain of the middle term whose image in the quotient is a cocycle. -/
private theorem exists_correct {V : 𝒮} (c : CechCover 𝒯 B V) (hc : c.Exact S.X₁) (n : ℕ)
    (s : sec S.X₂ (c.pow n)) (hs : c.δ S.X₃ n ((secMap S.g _).hom s) = 0) :
    ∃ s' : sec S.X₂ (c.pow n), c.δ S.X₂ n s' = 0 ∧
      (secMap S.g _).hom s' = (secMap S.g _).hom s := by
  have := hS.mono_f
  rw [← c.secMap_δ] at hs
  obtain ⟨w, hw⟩ := secMap_exact hS _ _ hs
  have hw0 : c.δ S.X₁ (n + 1) w = 0 := by
    apply secMap_injective S.f
    rw [c.secMap_δ, hw, c.δ_δ, map_zero]
  obtain ⟨v, hv⟩ := hc.succ n w hw0
  refine ⟨s - (secMap S.f _).hom v, ?_, ?_⟩
  · rw [c.δ_sub, ← c.secMap_δ, hv, hw, sub_self]
  · rw [map_sub, secMap_comp_zero, sub_zero]

private theorem secMap_surjective (hG : HasCechCovers B S.X₁) {V : 𝒮} (hV : V ∈ B) (t : sec S.X₃
    V) :
    ∃ s : sec S.X₂ V, (secMap S.g V).hom s = t := by
  obtain ⟨c, hc, s, hs⟩ := hG V hV _ _ S.g hS.epi_g t
  obtain ⟨s', h0, h1⟩ := exists_correct hS c hc 0 s (by rw [hs, c.δ_rest])
  obtain ⟨r, hr⟩ := c.exact_zero S.X₂ s' h0
  refine ⟨r, c.rest_injective S.X₃ _ _ ?_⟩
  rw [← CechCover.secMap_rest, hr, h1, hs]

private theorem hasCechCovers_quotient [Injective S.X₂] (hG : HasCechCovers B S.X₁) :
    HasCechCovers B S.X₃ := by
  intro V hV F F' φ hφ t
  obtain ⟨c, hc, hs⟩ := hG V hV F F' φ hφ t
  refine ⟨c, ⟨c.exact_zero _, fun n q hq => ?_⟩, hs⟩
  obtain ⟨i, rfl⟩ := secMap_surjective hS hG (c.pow_mem _) q
  obtain ⟨i', h0, h1⟩ := exists_correct hS c hc _ i hq
  obtain ⟨j, hj⟩ := (c.exact_injective S.X₂).succ n i' h0
  exact ⟨(secMap S.g _).hom j, by rw [← c.secMap_δ, hj, h1]⟩

end Step

open Abelian in
private theorem ext_eq_zero [EnoughInjectives (SheafOfModules.{u} 𝒪)] [HasExt.{t}
    (SheafOfModules.{u} 𝒪)]
    {B : Set 𝒮} (n : ℕ) : ∀ {G : SheafOfModules.{u} 𝒪} (_ : HasCechCovers B G) {V : 𝒮} (_ : V ∈ B)
      (x : Ext.{t} (freeAt 𝒪 V) G (n + 1)), x = 0 := by
  induction n with
  | zero =>
    intro G hG V hV x
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι G))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under G))
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS (n₁ := 0 + 1) x
      (Ext.eq_zero_of_injective _) rfl
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨s, hs⟩ := secMap_surjective hS hG hV (freeAtEquiv 𝒪 V _ g)
    obtain ⟨f, rfl⟩ := (freeAtEquiv 𝒪 V _).surjective s
    rw [← freeAtEquiv_comp] at hs
    rw [← (freeAtEquiv 𝒪 V _).injective hs, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    intro G hG V hV x
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι G))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under G))
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS (n₁ := n + 1 + 1) x
      (Ext.eq_zero_of_injective _) rfl
    rw [ih (hasCechCovers_quotient hS hG) hV y, Ext.zero_comp]

variable (𝒪) in
/-- **Cartan's criterion.** -/
private theorem cartan [IsGrothendieckAbelian.{u} (SheafOfModules.{u} 𝒪)]
    [HasDerivedCategory.{t} (SheafOfModules.{u} 𝒪)] {B : Set 𝒮} {G : SheafOfModules.{u} 𝒪}
    (hG : HasCechCovers B G) {V : 𝒮} (hV : V ∈ B) (n : ℤ) (hn : 0 < n)
    (f : (singleFunctor (SheafOfModules.{u} 𝒪) 0).obj (freeAt 𝒪 V) ⟶
      ((singleFunctor (SheafOfModules.{u} 𝒪) 0).obj G)⟦n⟧) : f = 0 := by
  have := hasExt_of_hasDerivedCategory.{t} (SheafOfModules.{u} 𝒪)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by lia⟩
  obtain ⟨x, rfl⟩ := (Abelian.Ext.homEquiv.{t} (X := freeAt 𝒪 V) (Y := G) (n := m + 1)).surjective f
  rw [ext_eq_zero m hG hV x]
  exact Abelian.Ext.zero_hom _ _ _

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits Opposite
universe u

section JSections
open AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

/-- Base change along `ρ` of a semilinear map, for modules over commutative rings. -/
private def IsBC {A B : CommRingCat.{u}} (ρ : A ⟶ B) {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (φ : M ⟶ (ModuleCat.restrictScalars ρ.hom).obj N) : Prop :=
  IsIso (((ModuleCat.extendRestrictScalarsAdj ρ.hom).homEquiv M N).symm φ)

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}

/-- Sections over an étale scheme, as a module over its global functions. -/
private def etSec {S : Scheme.{u}} (F : EtaleModules O S) (U : S.Etale) : ModuleCat.{u} Γ(U.left,
    ⊤) :=
  F.val.obj (op U)

/-- Restriction of sections along a map of étale schemes, as a semilinear map. -/
private def etRest {S : Scheme.{u}} (F : EtaleModules O S) {U V : S.Etale} (a : U ⟶ V) :
    etSec F V ⟶ (ModuleCat.restrictScalars (Scheme.Γ.map a.left.op).hom).obj (etSec F U) :=
  F.val.map a.op

end JSections

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
open CategoryTheory
universe u

/-- Base change along `ρ` of a semilinear map, by the universal property. -/
private def SBC {R S : Type u} [CommRing R] [CommRing S] (ρ : R →+* S) {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] (f : M →ₛₗ[ρ] N) : Prop :=
  ∀ (Q : Type u) [AddCommGroup Q] [Module S Q] (g : M →ₛₗ[ρ] Q),
    ∃! h : N →ₗ[S] Q, ∀ m, h (f m) = g m

namespace SBC

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {ρ : R →+* S} {σ : S →+* T}
  {τ : R →+* T} {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module S N] [Module T P]

/-- Extension to maps semilinear over a further ring map. -/
private theorem lift {f : M →ₛₗ[ρ] N} (hf : SBC ρ f) (hστ : ∀ r, σ (ρ r) = τ r) (g : M → P)
    (ha : ∀ x y, g (x + y) = g x + g y) (hs : ∀ r x, g (r • x) = τ r • g x) :
    ∃ h : N →ₛₗ[σ] P, ∀ m, h (f m) = g m := by
  let : Module S P := Module.compHom P σ
  obtain ⟨h, hh, -⟩ := hf P
    { toFun := g, map_add' := ha, map_smul' := fun r x => (hs r x).trans (by
        rw [← hστ]; rfl) }
  exact ⟨{ toFun := h, map_add' := h.map_add, map_smul' := fun s x => h.map_smul s x }, hh⟩

private theorem ext {f : M →ₛₗ[ρ] N} (hf : SBC ρ f) (h h' : N → P)
    (ha : ∀ x y, h (x + y) = h x + h y) (hs : ∀ r x, h (r • x) = σ r • h x)
    (ha' : ∀ x y, h' (x + y) = h' x + h' y) (hs' : ∀ r x, h' (r • x) = σ r • h' x)
    (e : ∀ m, h (f m) = h' (f m)) : h = h' := by
  let : Module S P := Module.compHom P σ
  have H := hf P
    { toFun := fun m => h (f m)
      map_add' := fun x y => by rw [map_add, ha]
      map_smul' := fun r x => by rw [f.map_smulₛₗ, hs]; rfl }
  have := H.unique (y₁ := { toFun := h, map_add' := ha, map_smul' := hs })
    (y₂ := { toFun := h', map_add' := ha', map_smul' := hs' }) (fun m => rfl)
    (fun m => (e m).symm)
  exact congrArg (fun k : N →ₗ[S] P => (k : N → P)) this

private theorem comp {f : M →ₛₗ[ρ] N} (hf : SBC ρ f) {g : N →ₛₗ[σ] P} (hg : SBC σ g)
    (hστ : ∀ r, σ (ρ r) = τ r) (k : M →ₛₗ[τ] P) (hk : ∀ m, k m = g (f m)) : SBC τ k := by
  intro Q _ _ q
  obtain ⟨h, hh⟩ := hf.lift hστ q q.map_add q.map_smulₛₗ
  obtain ⟨h', hh', -⟩ := hg Q h
  refine ⟨h', fun m => by simp only [hk, hh', hh], fun h'' H => ?_⟩
  refine (hg Q h).unique (fun n => ?_) hh'
  refine congrFun (hf.ext (σ := σ) (fun n => h'' (g n)) h ?_ ?_ h.map_add h.map_smulₛₗ ?_) n
  · intro x y; simp
  · intro r x; simp
  · intro m; simp only [← hk, H, hh]

private theorem of_comp {f : M →ₛₗ[ρ] N} (hf : SBC ρ f) {g : N →ₛₗ[σ] P}
    (hστ : ∀ r, σ (ρ r) = τ r) (k : M →ₛₗ[τ] P) (hk : ∀ m, k m = g (f m)) (h : SBC τ k) :
    SBC σ g := by
  intro Q _ _ q
  obtain ⟨h', hh', hu⟩ := h Q
    { toFun := fun m => q (f m)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [f.map_smulₛₗ, q.map_smulₛₗ, hστ] }
  refine ⟨h', fun n => ?_, fun h'' H => ?_⟩
  · refine congrFun (hf.ext (σ := σ) (fun n => h' (g n)) q ?_ ?_ q.map_add q.map_smulₛₗ ?_) n
    · intro x y; simp
    · intro r x; simp
    · intro m; simp only [← hk, hh']; rfl
  · exact hu h'' fun m => by simp only [hk, H]; rfl

private theorem of_bijective (f : M →ₛₗ[ρ] N) (hρ : Function.Bijective ρ) (hf : Function.Bijective
    f) :
    SBC ρ f := by
  intro Q _ _ q
  let e := Equiv.ofBijective f hf
  have he : ∀ n, f (e.symm n) = n := e.apply_symm_apply
  have he' : ∀ m, e.symm (f m) = m := e.symm_apply_apply
  refine ⟨{ toFun := fun n => q (e.symm n), map_add' := fun x y => ?_, map_smul' := fun s x => ?_ },
    fun m => congrArg q (he' m), fun h H => ?_⟩
  · rw [← map_add q]
    exact congrArg q (hf.1 (by rw [map_add f, he, he, he]))
  · obtain ⟨r, rfl⟩ := hρ.2 s
    rw [RingHom.id_apply, ← q.map_smulₛₗ]
    exact congrArg q (hf.1 (by rw [f.map_smulₛₗ, he, he]))
  · ext n
    exact (congrArg h (he n)).symm.trans (H _)

end SBC

/-- The semilinear map of a map to a restriction of scalars. -/
private def toSL {A B : CommRingCat.{u}} (ρ : A ⟶ B) {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (φ : M ⟶ (ModuleCat.restrictScalars ρ.hom).obj N) : M →ₛₗ[ρ.hom] N where
  toFun m := φ.hom m
  map_add' := φ.hom.map_add
  map_smul' := φ.hom.map_smul

private theorem isBC_iff {A B : CommRingCat.{u}} (ρ : A ⟶ B) {M : ModuleCat.{u} A} {N :
    ModuleCat.{u} B}
    (φ : M ⟶ (ModuleCat.restrictScalars ρ.hom).obj N) : IsBC ρ φ ↔ SBC ρ.hom (toSL ρ φ) := by
  let adj := ModuleCat.extendRestrictScalarsAdj ρ.hom
  let ψ := (adj.homEquiv M N).symm φ
  have hψ : ∀ (Q : ModuleCat.{u} B) (g : N ⟶ Q),
      adj.homEquiv M Q (ψ ≫ g) = φ ≫ (ModuleCat.restrictScalars ρ.hom).map g := fun Q g => by
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  have key : IsIso ψ ↔ ∀ Q : ModuleCat.{u} B, Function.Bijective (fun g : N ⟶ Q => ψ ≫ g) := by
    constructor
    · intro _ Q
      exact ⟨fun a b h => (cancel_epi ψ).1 h, fun g => ⟨inv ψ ≫ g, by simp⟩⟩
    · intro h
      obtain ⟨g, hg⟩ := (h _).2 (𝟙 _)
      exact ⟨g, hg, (h _).1 (by simp only at hg ⊢; rw [reassoc_of% hg, Category.comp_id])⟩
  change IsIso ψ ↔ _
  rw [key]
  have key2 : ∀ Q : ModuleCat.{u} B, Function.Bijective (fun g : N ⟶ Q => ψ ≫ g) ↔
      Function.Bijective (fun g : N ⟶ Q => φ ≫ (ModuleCat.restrictScalars ρ.hom).map g) := by
    intro Q
    rw [← Function.Bijective.of_comp_iff' (adj.homEquiv M Q).bijective]
    simp only [Function.comp_def, hψ]
  simp only [key2]
  constructor
  · intro h Q _ _ g
    let g' : M ⟶ (ModuleCat.restrictScalars ρ.hom).obj (ModuleCat.of B Q) :=
      ModuleCat.ofHom (Y := (ModuleCat.restrictScalars ρ.hom).obj (ModuleCat.of B Q))
        { toFun := g, map_add' := g.map_add, map_smul' := g.map_smulₛₗ }
    obtain ⟨k, hk⟩ := (h (ModuleCat.of B Q)).2 g'
    refine ⟨k.hom, fun m => congrArg (fun t => t.hom m) hk, fun k' hk' => ?_⟩
    have : ModuleCat.ofHom k' = k := (h (ModuleCat.of B Q)).1 (by
      refine Eq.trans ?_ hk.symm
      ext m
      exact hk' m)
    exact congrArg ModuleCat.Hom.hom this
  · intro h Q
    constructor
    · intro a b hab
      apply ModuleCat.hom_ext
      refine (h Q (toSL ρ (φ ≫ (ModuleCat.restrictScalars ρ.hom).map b))).unique ?_ ?_
      · intro m; exact congrArg (fun t => t.hom m) hab
      · intro m; rfl
    · intro g
      obtain ⟨k, hk, -⟩ := h Q (toSL ρ g)
      refine ⟨ModuleCat.ofHom k, ?_⟩
      ext m
      exact hk m

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
universe u

/-- Global sections of the pullback unit are semilinear. -/
private def unitSL {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules) :
    Γ(N, ⊤) →ₛₗ[f.appTop.hom] Γ((Scheme.Modules.pullback f).obj N, ⊤) where
  toFun x := (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app ⊤).hom x
  map_add' x y := map_add _ x y
  map_smul' r x := Scheme.Modules.Hom.app_smul
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) (U := ⊤) r x

/-- The unit map of a module. -/
private def tensorSL {R S : CommRingCat.{u}} (g : R ⟶ S) (M : ModuleCat.{u} R) :
    M →ₛₗ[g.hom] (ModuleCat.extendScalars g.hom).obj M :=
  toSL g ((ModuleCat.extendRestrictScalarsAdj g.hom).unit.app M)

private theorem sbc_tensorSL {R S : CommRingCat.{u}} (g : R ⟶ S) (M : ModuleCat.{u} R) :
    SBC g.hom (tensorSL g M) := by
  rw [tensorSL, ← isBC_iff, IsBC, Adjunction.homEquiv_counit]
  simp only [Adjunction.left_triangle_components]
  infer_instance

/-- `isoTop` as a semilinear map. -/
private def topSL {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    M →ₛₗ[(Scheme.ΓSpecIso R).inv.hom] Γ(tilde M, ⊤) where
  toFun x := (tilde.isoTop M).hom.hom x
  map_add' x y := map_add _ x y
  map_smul' r x := by
    refine ((tilde.isoTop M).hom.hom.map_smul r x).trans ?_
    rfl

private theorem bij_ΓSpecIso_inv (R : CommRingCat.{u}) :
    Function.Bijective (Scheme.ΓSpecIso R).inv.hom :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv

private theorem sbc_topSL {R : CommRingCat.{u}} (M : ModuleCat.{u} R) : SBC _ (topSL M) :=
  SBC.of_bijective _ (bij_ΓSpecIso_inv R) (ConcreteCategory.bijective_of_isIso (tilde.isoTop M).hom)

private theorem sbc_unitSL_tilde {R S : CommRingCat.{u}} (g : R ⟶ S) (M : ModuleCat.{u} R) :
    SBC (Spec.map g).appTop.hom (unitSL (Spec.map g) (tilde M)) := by
  let T := classical_tilde_affine_pullback_source R S g
  let P := (ModuleCat.extendScalars g.hom).obj M
  let e : Γ((Scheme.Modules.pullback (Spec.map g)).obj (tilde M), ⊤) ≅ Γ(tilde P, ⊤) :=
    { hom := (T.iso.hom.app M).app ⊤
      inv := (T.iso.inv.app M).app ⊤
      hom_inv_id := by
        rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app]; rfl
      inv_hom_id := by
        rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id_app]; rfl }
  -- the composite `M → S ⊗ M ≃ Γ(tilde P) ≃ Γ(pullback)`
  let j : P →ₛₗ[(Scheme.ΓSpecIso S).inv.hom]
      Γ((Scheme.Modules.pullback (Spec.map g)).obj (tilde M), ⊤) :=
    { toFun := fun x => ((T.iso.inv.app M).app ⊤).hom (topSL P x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by
        rw [(topSL P).map_smulₛₗ]
        exact Scheme.Modules.Hom.app_smul (T.iso.inv.app M) _ _ }
  have hj : SBC _ j := SBC.of_bijective _ (bij_ΓSpecIso_inv S)
    ((ConcreteCategory.bijective_of_isIso e.inv).comp
      (ConcreteCategory.bijective_of_isIso (tilde.isoTop P).hom))
  let τ : R →+* Γ(Spec S, ⊤) := (Scheme.ΓSpecIso S).inv.hom.comp g.hom
  have hτ : ∀ r, (Spec.map g).appTop.hom ((Scheme.ΓSpecIso R).inv.hom r) = τ r := fun r =>
    (congrArg (fun t => t.hom r) (Scheme.ΓSpecIso_inv_naturality g)).symm
  let k : M →ₛₗ[τ] Γ((Scheme.Modules.pullback (Spec.map g)).obj (tilde M), ⊤) :=
    { toFun := fun x => j (tensorSL g M x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [(tensorSL g M).map_smulₛₗ, j.map_smulₛₗ]; rfl }
  refine (sbc_topSL M).of_comp hτ k (fun m => ?_)
    ((sbc_tensorSL g M).comp hj (fun _ => rfl) k fun _ => rfl)
  have h := T.unit_eq M m
  change j ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map g.hom).hom m) = _
  rw [← h]
  change ((T.iso.inv.app M).app ⊤).hom ((tilde.isoTop P).hom.hom ((tilde.isoTop P).inv.hom _)) = _
  rw [Iso.inv_hom_id_apply]
  exact ConcreteCategory.congr_hom e.hom_inv_id _

private theorem unitSL_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) {N N' : Y.Modules} (a : N ⟶ N')
    (x : Γ(N, ⊤)) : unitSL f N' ((a.app ⊤).hom x) =
      (((Scheme.Modules.pullback f).map a).app ⊤).hom (unitSL f N x) :=
  congrArg (fun t => (Scheme.Modules.Hom.app t ⊤).hom x)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a)

/-- An isomorphism of modules on a scheme gives a base change map over the identity. -/
private def appSL {X : Scheme.{u}} {N N' : X.Modules} (a : N ⟶ N') :
    Γ(N, ⊤) →ₛₗ[RingHom.id Γ(X, ⊤)] Γ(N', ⊤) where
  toFun := (a.app ⊤).hom
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul a

private theorem sbc_appSL {X : Scheme.{u}} {N N' : X.Modules} (a : N ⟶ N') [IsIso a] :
    SBC _ (appSL a) :=
  SBC.of_bijective _ Function.bijective_id (ConcreteCategory.bijective_of_isIso (a.app ⊤))

private theorem sbc_unitSL {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) (N : (Spec R).Modules)
    [N.IsQuasicoherent] : SBC f.appTop.hom (unitSL f N) := by
  obtain ⟨g, rfl⟩ := Spec.map_surjective f
  let M := moduleSpecΓFunctor.obj N
  let a : tilde M ⟶ N := N.fromTildeΓ
  have : IsIso a := inferInstance
  let k : Γ(tilde M, ⊤) →ₛₗ[(Spec.map g).appTop.hom]
      Γ((Scheme.Modules.pullback (Spec.map g)).obj N, ⊤) :=
    { toFun := fun x => appSL ((Scheme.Modules.pullback (Spec.map g)).map a)
        (unitSL (Spec.map g) (tilde M) x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [(unitSL _ _).map_smulₛₗ, (appSL _).map_smulₛₗ]; rfl }
  exact (sbc_appSL a).of_comp (fun _ => rfl) k (fun m => (unitSL_naturality _ a m).symm)
    ((sbc_unitSL_tilde g M).comp (sbc_appSL _) (fun _ => rfl) k fun _ => rfl)

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
universe u

section

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}

/-- Restriction of sections as a semilinear map. -/
private def restSL {S : Scheme.{u}} (F : EtaleModules O S) {U V : S.Etale} (a : U ⟶ V) :
    etSec F V →ₛₗ[(Scheme.Γ.map a.left.op).hom] etSec F U :=
  toSL (Scheme.Γ.map a.left.op) (etRest F a)

private theorem isBC_etRest_iff {S : Scheme.{u}} (F : EtaleModules O S) {U V : S.Etale} (a : U ⟶
    V) :
    IsBC (Scheme.Γ.map a.left.op) (etRest F a) ↔ SBC _ (restSL F a) := isBC_iff _ _

private theorem restSL_comp {S : Scheme.{u}} (F : EtaleModules O S) {U V W : S.Etale} (a : U ⟶ V)
    (b : V ⟶ W) (x : etSec F W) : restSL F (a ≫ b) x = restSL F a (restSL F b x) :=
  congrArg (fun t => t.hom x) (F.val.presheaf.map_comp b.op a.op)

private theorem Γ_map_comp {S : Scheme.{u}} {U V W : S.Etale} (a : U ⟶ V) (b : V ⟶ W)
    (r : Scheme.Γ.obj (op W.left)) :
    (Scheme.Γ.map a.left.op).hom ((Scheme.Γ.map b.left.op).hom r) =
      (Scheme.Γ.map (a ≫ b).left.op).hom r :=
  (congrArg (fun t => t.hom r) (Scheme.Γ.map_comp b.left.op a.left.op)).symm

private theorem sbc_restSL_comp {S : Scheme.{u}} (F : EtaleModules O S) {U V W : S.Etale} (a : U ⟶
    V)
    (b : V ⟶ W) (ha : SBC _ (restSL F a)) (hb : SBC _ (restSL F b)) :
    SBC _ (restSL F (a ≫ b)) :=
  hb.comp ha (Γ_map_comp a b) _ (restSL_comp F a b)

private theorem sbc_restSL_iso {S : Scheme.{u}} (F : EtaleModules O S) {U V : S.Etale} (a : U ⟶ V)
    [IsIso a] : SBC _ (restSL F a) := by
  refine SBC.of_bijective _ ?_ ?_
  · have : IsIso a.left := inferInstance
    exact ConcreteCategory.bijective_of_isIso (Scheme.Γ.map a.left.op)
  · exact ConcreteCategory.bijective_of_isIso (F.val.presheaf.map a.op)

/-- Sections of associated sheaves, compared with the pullback unit. -/
private theorem sbc_restSL_functor {B : CommRingCat.{u}} (J : AffineEtaleModuleSource O B)
    (M : ModuleCat.{u} B) {U V : (Spec B).Etale} (a : U ⟶ V)
    (h : SBC _ (unitSL a.left ((Scheme.Modules.pullback V.hom).obj ((tilde.functor B).obj M)))) :
    SBC _ (restSL (J.functor.obj M) a) := by
  let tst (W : (Spec B).Etale) : etSec (J.functor.obj M) W →ₛₗ[RingHom.id Γ(W.left, ⊤)]
      Γ((Scheme.Modules.pullback W.hom).obj ((tilde.functor B).obj M), ⊤) :=
    { toFun := fun x => ((J.testIso W).hom.app M).hom x
      map_add' := map_add _
      map_smul' := fun r x => ((J.testIso W).hom.app M).hom.map_smul r x }
  have htst (W) : SBC _ (tst W) := SBC.of_bijective _ Function.bijective_id
    (ConcreteCategory.bijective_of_isIso ((J.testIso W).hom.app M))
  let cmp := (Scheme.Modules.pullbackComp a.left V.hom ≪≫
    Scheme.Modules.pullbackCongr (show a.left ≫ V.hom = U.hom from by cat_disch)).hom.app
      ((tilde.functor B).obj M)
  have hcmp : SBC _ (appSL cmp) := sbc_appSL cmp
  let un := unitSL a.left ((Scheme.Modules.pullback V.hom).obj ((tilde.functor B).obj M))
  have hr (x : etSec (J.functor.obj M) V) :
      tst U (restSL (J.functor.obj M) a x) = appSL cmp (un (tst V x)) :=
    congrArg (fun t => t.hom x) (J.testRestriction M a)
  let ti : Γ((Scheme.Modules.pullback U.hom).obj ((tilde.functor B).obj M), ⊤)
      →ₛₗ[RingHom.id Γ(U.left, ⊤)] etSec (J.functor.obj M) U :=
    { toFun := fun x => ((J.testIso U).inv.app M).hom x
      map_add' := map_add _
      map_smul' := fun r x => ((J.testIso U).inv.app M).hom.map_smul r x }
  have hti : SBC _ ti := SBC.of_bijective _ Function.bijective_id
    (ConcreteCategory.bijective_of_isIso ((J.testIso U).inv.app M))
  have hr' (x : etSec (J.functor.obj M) V) :
      restSL (J.functor.obj M) a x = ti (appSL cmp (un (tst V x))) := by
    rw [← hr]
    exact (congrArg (fun t => t.hom (restSL (J.functor.obj M) a x))
      ((J.testIso U).hom_inv_id_app M)).symm
  let k₁ : etSec (J.functor.obj M) V →ₛₗ[a.left.appTop.hom] _ :=
    { toFun := fun x => un (tst V x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [(tst V).map_smulₛₗ, un.map_smulₛₗ]; rfl }
  let k₂ : etSec (J.functor.obj M) V →ₛₗ[a.left.appTop.hom] _ :=
    { toFun := fun x => appSL cmp (k₁ x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [k₁.map_smulₛₗ, (appSL cmp).map_smulₛₗ]; rfl }
  have h₁ : SBC _ k₁ := (htst V).comp h (fun _ => rfl) k₁ fun _ => rfl
  have h₂ : SBC _ k₂ := h₁.comp hcmp (fun _ => rfl) k₂ fun _ => rfl
  exact h₂.comp hti (fun _ => rfl) _ hr'

end

section

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}

/-- The spectrum of the global sections of an affine étale scheme. -/
private def specEt {S : Scheme.{u}} (U : S.Etale) [IsAffine U.left] : S.Etale :=
  MorphismProperty.Over.mk ⊤ (U.left.isoSpec.inv ≫ U.hom)
    (MorphismProperty.comp_mem _ _ _ inferInstance U.prop)

/-- An affine étale scheme is isomorphic to its spectrum. -/
private def specEtIso {S : Scheme.{u}} (U : S.Etale) [IsAffine U.left] : U ≅ specEt U :=
  MorphismProperty.Over.isoMk U.left.isoSpec (by simp [specEt])

private theorem sbc_spec {B R S : CommRingCat.{u}} (J : AffineEtaleModuleSource O B)
    (M : ModuleCat.{u} B) (p : Spec S ⟶ Spec B) (q : Spec R ⟶ Spec B) (hp : Etale p) (hq : Etale q)
    (a : (MorphismProperty.Over.mk ⊤ p hp : (Spec B).Etale) ⟶ MorphismProperty.Over.mk ⊤ q hq) :
    SBC _ (restSL (J.functor.obj M) a) := by
  apply sbc_restSL_functor
  have : ((Scheme.Modules.pullback q).obj ((tilde.functor B).obj M)).IsQuasicoherent := by
    obtain ⟨g, rfl⟩ := Spec.map_surjective q
    let e := (classical_tilde_affine_pullback_source B R g).iso.app M
    exact (SheafOfModules.isQuasicoherent.{u} (Spec R).ringCatSheaf).prop_of_iso e.symm
      (inferInstanceAs (tilde ((ModuleCat.extendScalars g.hom).obj M)).IsQuasicoherent)
  exact sbc_unitSL a.left ((Scheme.Modules.pullback q).obj ((tilde.functor B).obj M))

private theorem sbc_restSL_associated {B : CommRingCat.{u}} (J : AffineEtaleModuleSource O B)
    (M : ModuleCat.{u} B) {U V : (Spec B).Etale} [IsAffine U.left] [IsAffine V.left] (a : U ⟶ V) :
    SBC _ (restSL (J.functor.obj M) a) := by
  let F := J.functor.obj M
  have h₁ : SBC _ (restSL F ((specEtIso U).inv ≫ a ≫ (specEtIso V).hom)) :=
    sbc_spec J M _ _ _ _ _
  have h₂ := sbc_restSL_comp F _ _ (sbc_restSL_iso F (specEtIso U).hom)
    (sbc_restSL_comp F _ _ h₁ (sbc_restSL_iso F (specEtIso V).inv))
  have e : (specEtIso U).hom ≫ ((specEtIso U).inv ≫ a ≫ (specEtIso V).hom) ≫
    (specEtIso V).inv = a := by simp
  rwa [e] at h₂

/-- Sections of the associated sheaves satisfy base change on affine étale schemes. -/
private theorem isBC_associated' {B : CommRingCat.{u}} (J : AffineEtaleModuleSource O B)
    (M : ModuleCat.{u} B) {U V : (Spec B).Etale} [IsAffine U.left] [IsAffine V.left] (a : U ⟶ V) :
    IsBC (Scheme.Γ.map a.left.op) (etRest (J.functor.obj M) a) :=
  (isBC_etRest_iff _ a).2 (sbc_restSL_associated J M a)

end

section

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}

/-- All restriction maps between affine étale schemes are base changes. -/
private def BCAll {S : Scheme.{u}} (F : EtaleModules O S) : Prop :=
  ∀ {U V : S.Etale} [IsAffine U.left] [IsAffine V.left] (a : U ⟶ V), SBC _ (restSL F a)

/-- The extension to an affine étale scheme of a map of global sections. -/
private theorem exists_ext {S : Scheme.{u}} {F G : EtaleModules O S} (hF : BCAll F) {W : S.Etale}
    [IsAffine W.left] (e : etSec F W →ₗ[Γ(W.left, ⊤)] etSec G W) {U : S.Etale} [IsAffine U.left]
    (t : U ⟶ W) : ∃ h : etSec F U →ₗ[Γ(U.left, ⊤)] etSec G U,
      ∀ m, h (restSL F t m) = restSL G t (e m) :=
  (hF t).lift (σ := RingHom.id _) (τ := (Scheme.Γ.map t.left.op).hom) (fun _ => rfl)
    (fun m => restSL G t (e m)) (fun x y => by rw [map_add, map_add])
    (fun r x => by
      rw [show e (r • x) = r • e x from e.map_smul r x, (restSL G t).map_smulₛₗ])

private theorem ext_natural {S : Scheme.{u}} {F G : EtaleModules O S} (hF : BCAll F) {W : S.Etale}
    [IsAffine W.left] (e : etSec F W →ₗ[Γ(W.left, ⊤)] etSec G W)
    {U V : S.Etale} [IsAffine U.left] [IsAffine V.left] (a : U ⟶ V) (tU : U ⟶ W) (tV : V ⟶ W)
    (ha : a ≫ tV = tU) (hU : etSec F U →ₗ[Γ(U.left, ⊤)] etSec G U)
    (hhU : ∀ m, hU (restSL F tU m) = restSL G tU (e m))
    (hV : etSec F V →ₗ[Γ(V.left, ⊤)] etSec G V)
    (hhV : ∀ m, hV (restSL F tV m) = restSL G tV (e m)) (x : etSec F V) :
    hU (restSL F a x) = restSL G a (hV x) := by
  subst ha
  refine congrFun ((hF tV).ext (σ := (Scheme.Γ.map a.left.op).hom) (fun x => hU (restSL F a x))
    (fun x => restSL G a (hV x)) ?_ ?_ ?_ ?_ ?_) x
  · intro x y; rw [map_add, map_add]
  · intro r x; rw [(restSL F a).map_smulₛₗ]; exact hU.map_smul _ _
  · intro x y; rw [map_add, map_add]
  · intro r x
    rw [show hV (r • x) = r • hV x from hV.map_smul r x, (restSL G a).map_smulₛₗ]
  · intro m; rw [← restSL_comp, hhU, hhV, restSL_comp]

private instance {S : Scheme.{u}} (X : S.AffineEtale) : IsAffine ((Scheme.AffineEtale.Spec S).obj
    X).left :=
  inferInstanceAs (IsAffine (Spec _))

end

section

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}

/-- The terminal étale scheme. -/
private def topEt (B : CommRingCat.{u}) : (Spec B).Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 (Spec B)) (MorphismProperty.id_mem _ _)

private instance (B : CommRingCat.{u}) : IsAffine (topEt B).left := inferInstanceAs (IsAffine
    (Spec B))

/-- The identity is terminal. -/
private def topEtTerminal (B : CommRingCat.{u}) : IsTerminal (topEt B) :=
  IsTerminal.ofUniqueHom (fun U => MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom))
    (fun U f => MorphismProperty.Over.Hom.ext
      ((Category.comp_id (Y := Spec B) f.left).symm.trans (MorphismProperty.Over.w f)))

/-- Global sections of a sheaf of modules on the étale site of `Spec B`, over `B`. -/
private def gm {B : CommRingCat.{u}} (F : EtaleModules O (Spec B)) : ModuleCat.{u} B :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso B).inv.hom).obj (etSec F (topEt B))

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
universe u t

/-- A site over schemes that behaves like a small étale site. -/
private structure EtaleSite {𝒮 : Type (u + 1)} [Category.{u} 𝒮] (sch : 𝒮 ⥤ Scheme.{u})
    (𝒯 : GrothendieckTopology 𝒮) : Prop where
  etale : ∀ {V W : 𝒮} (f : W ⟶ V), Etale (sch.map f)
  faithful : ∀ {V W : 𝒮} (f g : W ⟶ V), sch.map f = sch.map g → f = g
  full : ∀ {V W W' : 𝒮} (f : W' ⟶ V) (g : W ⟶ V) (h : sch.obj W ⟶ sch.obj W'),
    h ≫ sch.map f = sch.map g → ∃ k : W ⟶ W', k ≫ f = g ∧ sch.map k = h
  lift : ∀ (V : 𝒮) (Z : Scheme.{u}) (z : Z ⟶ sch.obj V), Etale z →
    ∃ (V' : 𝒮) (e : sch.obj V' ≅ Z) (p : V' ⟶ V), sch.map p = e.hom ≫ z ∧
      ∀ (W : 𝒮) (g : W ⟶ V) (h : sch.obj W ⟶ Z), h ≫ z = sch.map g →
        ∃! k : W ⟶ V', k ≫ p = g ∧ sch.map k ≫ e.hom = h
  cover : ∀ (V : 𝒮) (S : Sieve V), S ∈ 𝒯 V ↔
    ∀ x : sch.obj V, ∃ (W : 𝒮) (f : W ⟶ V), S f ∧ x ∈ Set.range (sch.map f)

private theorem hasCoproduct_gab {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
    [IsGrothendieckAbelian.{u} 𝒞] {I : Type u} (K : I → 𝒞) : HasCoproduct K := inferInstance

section General
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] (sch : 𝒮 ⥤ Scheme.{u})
  {𝒯 : GrothendieckTopology 𝒮}
  (h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u}))

/-- The structure sheaf. -/
private abbrev strSheaf : Sheaf 𝒯 RingCat.{u} := ⟨_, h𝒪⟩

/-- The affine objects. -/
private def affs : Set 𝒮 := {V | IsAffine (sch.obj V)}

variable {sch h𝒪}

/-- Sections as a module over the global functions. -/
private def msec (G : SheafOfModules.{u} (strSheaf sch h𝒪)) (V : 𝒮) : ModuleCat.{u} Γ(sch.obj V,
    ⊤) :=
  G.val.obj (op V)

/-- Restriction of sections as a semilinear map. -/
private def mrest (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W V : 𝒮} (f : W ⟶ V) :
    msec G V ⟶ (ModuleCat.restrictScalars (Scheme.Γ.map (sch.map f).op).hom).obj (msec G W) :=
  G.val.map f.op

/-- Quasi-coherence, through base change of sections between affine objects. -/
private def BC : ObjectProperty (SheafOfModules.{u} (strSheaf sch h𝒪)) := fun G =>
  ∀ {V W : 𝒮} (_ : V ∈ affs sch) (_ : W ∈ affs sch) (f : W ⟶ V),
    IsBC (Scheme.Γ.map (sch.map f).op) (mrest G f)

variable [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

private theorem hasCoproduct_sheaf [IsGrothendieckAbelian.{u} (SheafOfModules.{u} (strSheaf sch
    h𝒪))]
    {I : Type u} (G : I → SheafOfModules.{u} (strSheaf sch h𝒪)) : HasCoproduct G :=
  hasCoproduct_gab G

attribute [local instance high] hasCoproduct_sheaf

/-- The closure properties of quasi-coherent sheaves. -/
private structure QCClosure (𝒬 : ObjectProperty (SheafOfModules.{u} (strSheaf sch h𝒪))) : Prop where
  iso : 𝒬.IsClosedUnderIsomorphisms
  ker : ∀ {F G : SheafOfModules.{u} (strSheaf sch h𝒪)} (f : F ⟶ G), 𝒬 F → 𝒬 G → 𝒬 (kernel f)
  coker : ∀ {F G : SheafOfModules.{u} (strSheaf sch h𝒪)} (f : F ⟶ G), 𝒬 F → 𝒬 G → 𝒬 (cokernel f)
  ext : ∀ (S : ShortComplex (SheafOfModules.{u} (strSheaf sch h𝒪))), S.ShortExact →
    𝒬 S.X₁ → 𝒬 S.X₃ → 𝒬 S.X₂

end General

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u t

/-- Check covering sieves in the small étale site pointwise. -/
private theorem mem_smallEtale_iff {S : Scheme.{u}} (V : S.Etale) (T : Sieve V) :
    T ∈ S.smallEtaleTopology V ↔
      ∀ x : V.left, ∃ (W : S.Etale) (f : W ⟶ V), T f ∧ x ∈ Set.range f.left := by
  have h : T = Sieve.ofArrows (fun i : (Σ W : S.Etale, {f : W ⟶ V // T f}) => i.1)
      (fun i => i.2.1) := by
    apply le_antisymm
    · intro W f hf
      exact Sieve.ofArrows_mk _ _ (⟨W, f, hf⟩ : Σ W : S.Etale, {f : W ⟶ V // T f})
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro W _ ⟨i⟩
      exact i.2.2
  conv_lhs => rw [h, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  rw [Set.eq_univ_iff_forall]
  refine forall_congr' fun x => ?_
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨W, f, hf⟩, hx⟩
    exact ⟨W, f, hf, hx⟩
  · rintro ⟨W, f, hf, hx⟩
    exact ⟨⟨W, f, hf⟩, hx⟩

private theorem etaleSite_scheme (S : Scheme.{u}) :
    EtaleSite (Scheme.Etale.forget S ⋙ Over.forget S) S.smallEtaleTopology where
  etale {V W} f := by
    have hV : Etale V.hom := V.prop
    have hW : Etale W.hom := W.prop
    have h : f.left ≫ V.hom = W.hom := MorphismProperty.Over.w f
    have : Etale (f.left ≫ V.hom) := h ▸ hW
    exact Etale.of_comp f.left V.hom
  lift V Z z hz := by
    have hV : Etale V.hom := V.prop
    refine ⟨MorphismProperty.Over.mk ⊤ (z ≫ V.hom) (by infer_instance), Iso.refl _,
      MorphismProperty.Over.homMk z rfl, (Category.id_comp z).symm, ?_⟩
    intro W g h hh
    have hh' : h ≫ z = g.left := hh
    refine ⟨MorphismProperty.Over.homMk h ?_, ⟨?_, ?_⟩, ?_⟩
    · have := MorphismProperty.Over.w g
      change h ≫ z ≫ V.hom = W.hom
      rw [← Category.assoc, hh', this]
    · apply MorphismProperty.Over.Hom.ext
      exact hh
    · exact Category.comp_id h
    · rintro k ⟨-, hk⟩
      apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id _).symm.trans hk
  cover V T := mem_smallEtale_iff V T
  faithful f g h := by
    apply MorphismProperty.Over.Hom.ext
    exact h
  full {V W W'} f g h hh := by
    have hh' : h ≫ f.left = g.left := hh
    refine ⟨MorphismProperty.Over.homMk h ?_, ?_, rfl⟩
    · have := MorphismProperty.Over.w g
      have h2 := MorphismProperty.Over.w f
      change h ≫ W'.hom = W.hom
      rw [← h2, ← Category.assoc, hh', this]
    · apply MorphismProperty.Over.Hom.ext
      exact hh

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open scoped _root_.TensorProduct
universe u t

/-- The tensor form of base change. -/
private theorem IsBC.exists_tensor {A B : CommRingCat.{u}} {ρ : A ⟶ B} {M : ModuleCat.{u} A}
    {N : ModuleCat.{u} B} {φ : M ⟶ (ModuleCat.restrictScalars ρ.hom).obj N} (h : IsBC ρ φ) :
    letI := ρ.hom.toAlgebra
    ∃ Ψ : B ⊗[A] M →+ N, Function.Bijective Ψ ∧
      ∀ (b : B) (m : M), Ψ (b ⊗ₜ m) = b • (φ.hom m : N) := by
  let := ρ.hom.toAlgebra
  let ψ := ((ModuleCat.extendRestrictScalarsAdj ρ.hom).homEquiv M N).symm φ
  have hψ : IsIso ψ := h
  have h1 : ∀ m : M, ψ.hom ((1 : B) ⊗ₜ[A] m) = φ.hom m := fun m => by
    have := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (f := ρ.hom) ψ m
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨ψ.hom.toAddMonoidHom, ?_, fun b m => ?_⟩
  · exact ConcreteCategory.bijective_of_isIso ψ
  · rw [← h1]
    refine Eq.trans ?_ (ψ.hom.map_smul b ((1 : B) ⊗ₜ[A] m))
    refine congrArg ψ.hom ?_
    change _ = (b * 1) ⊗ₜ[A] m
    rw [mul_one]

/-- Base change over a pushout square of rings. -/
private theorem exists_tensor_of_pushout {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D] [Algebra A D]
    [IsScalarTower A B D] [IsScalarTower A C D] [Algebra.IsPushout A B C D] {M N : Type u}
    [AddCommGroup M] [Module A M] [Module C M] [IsScalarTower A C M] [AddCommGroup N] [Module D N]
    (φ : M → N) (Ψ : D ⊗[C] M →+ N) (hΨ : Function.Bijective Ψ)
    (hφ : ∀ d m, Ψ (d ⊗ₜ m) = d • φ m) :
    ∃ Φ : B ⊗[A] M →+ N, Function.Bijective Φ ∧
      ∀ (b : B) (m : M), Φ (b ⊗ₜ m) = algebraMap B D b • φ m := by
  let e := (Algebra.IsPushout.cancelBaseChange A B C D M).symm
  refine ⟨Ψ.comp e.toLinearMap.toAddMonoidHom, hΨ.comp e.bijective, fun b m => ?_⟩
  rw [← hφ]
  exact congrArg Ψ (Algebra.IsPushout.cancelBaseChange_symm_tmul A B C D M b m)

/-- Exactness from a contraction after faithfully flat base change. -/
private theorem exists_eq_of_contraction {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] {M₁ M₂ M₃ N₁ N₂ N₃ : Type u} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [Module A M₁] [Module A M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    [AddCommGroup N₃] (d₁ : M₁ →ₗ[A] M₂) (d₂ : M₂ → M₃)
    (Φ₁ : B ⊗[A] M₁ →+ N₁) (Φ₂ : B ⊗[A] M₂ →+ N₂) (φ₃ : M₃ → N₃) (h0 : φ₃ 0 = 0)
    (h₁ : Function.Surjective Φ₁) (h₂ : Function.Injective Φ₂) (D₁ : N₁ →+ N₂) (D₂ : N₂ → N₃)
    (c₁ : ∀ b m, D₁ (Φ₁ (b ⊗ₜ m)) = Φ₂ (b ⊗ₜ d₁ m)) (c₂ : ∀ m, D₂ (Φ₂ (1 ⊗ₜ m)) = φ₃ (d₂ m))
    (σ : N₂ → N₁) (hσ : ∀ y, D₂ y = 0 → D₁ (σ y) = y) (s : M₂) (hs : d₂ s = 0) :
    ∃ t, d₁ t = s := by
  have hc : ∀ w, D₁ (Φ₁ w) = Φ₂ (d₁.lTensor B w) := by
    intro w
    induction w with
    | tmul b m => simpa using c₁ b m
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨w, hw⟩ := h₁ (σ (Φ₂ (1 ⊗ₜ s)))
  have h3 : d₁.lTensor B w = 1 ⊗ₜ s := by
    apply h₂
    rw [← hc, hw]
    exact hσ _ (by rw [c₂, hs, h0])
  have h4 : (1 : B) ⊗ₜ[A] (LinearMap.range d₁).mkQ s = 0 := by
    have : (LinearMap.range d₁).mkQ.lTensor B (d₁.lTensor B w) = 0 := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.range_mkQ_comp,
        LinearMap.lTensor_zero, LinearMap.zero_apply]
    rw [h3] at this
    exact this
  have h5 := Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B)
    (M₂ ⧸ LinearMap.range d₁) (a₁ := (LinearMap.range d₁).mkQ s) (a₂ := 0) (by simpa using h4)
  exact (Submodule.Quotient.mk_eq_zero _).1 h5

section

namespace CechCover
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {𝒯 : GrothendieckTopology 𝒮} {B : Set 𝒮} {V : 𝒮}
  (c : CechCover 𝒯 B V)

private theorem exists_dup (n : ℕ) : ∃ h : c.pow n ⟶ c.pow (n + 1),
    h ≫ c.pr (n + 1) 0 = c.pr n 0 ∧ ∀ j : Fin (n + 1), h ≫ c.pr (n + 1) j.succ = c.pr n j := by
  obtain ⟨h, hh⟩ := c.exists_lift (n + 1) (c.pow n) (Fin.cases (c.pr n 0) (c.pr n)) (by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      exact c.pr_comp _ _ _)
  exact ⟨h, hh 0, fun j => hh j.succ⟩

/-- Repeat the first factor. -/
private def dup (n : ℕ) : c.pow n ⟶ c.pow (n + 1) := (c.exists_dup n).choose

private theorem dup_pr_zero (n : ℕ) : c.dup n ≫ c.pr (n + 1) 0 = c.pr n 0 := (c.exists_dup
    n).choose_spec.1

private theorem dup_pr_succ (n : ℕ) (j : Fin (n + 1)) : c.dup n ≫ c.pr (n + 1) j.succ = c.pr n j :=
  (c.exists_dup n).choose_spec.2 j

private theorem face_succ_face_zero (n : ℕ) (i : Fin (n + 2)) :
    c.face (n + 1) i.succ ≫ c.face n 0 = c.face (n + 1) 0 ≫ c.face n i := by
  apply c.hom_ext
  intro j
  simp only [Category.assoc, face_pr, Fin.zero_succAbove, Fin.succ_succAbove_succ]

private theorem face_succ_pr_zero (n : ℕ) (i : Fin (n + 1)) :
    c.face n i.succ ≫ c.pr n 0 = c.pr (n + 1) 0 := by
  rw [face_pr, Fin.succ_succAbove_zero]

private theorem dup_face_one (n : ℕ) : c.dup n ≫ c.face n (Fin.succ 0) = 𝟙 _ := by
  apply c.hom_ext
  intro j
  rw [Category.assoc, face_pr, Category.id_comp]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.succ_succAbove_zero, dup_pr_zero]
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.2; omega⟩
    rw [Fin.succ_succAbove_succ, Fin.zero_succAbove, dup_pr_succ]

private theorem dup_face_succ_succ (n : ℕ) (i : Fin (n + 1)) :
    c.dup (n + 1) ≫ c.face (n + 1) i.succ.succ = c.face n i.succ ≫ c.dup n := by
  apply c.hom_ext
  intro j
  rw [Category.assoc, Category.assoc, face_pr]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.succ_succAbove_zero, dup_pr_zero, dup_pr_zero, face_pr, Fin.succ_succAbove_zero]
  · rw [Fin.succ_succAbove_succ, dup_pr_succ, dup_pr_succ, face_pr]

variable {𝒪 : Sheaf 𝒯 RingCat.{u}} (G : SheafOfModules.{u} 𝒪)

private theorem rest_comp {U W V : 𝒮} (f : U ⟶ W) (g : W ⟶ V) (s : sec G V) :
    (rest G f).hom ((rest G g).hom s) = (rest G (f ≫ g)).hom s := by
  have := G.val.presheaf.map_comp g.op f.op
  exact (congrArg (fun k => k.hom s) this).symm

private theorem rest_id {V : 𝒮} (s : sec G V) : (rest G (𝟙 V)).hom s = s :=
  congrArg (fun k => k.hom s) (G.val.presheaf.map_id (op V))

/-- The part of the Čech differential which keeps the first factor. -/
private def tail (n : ℕ) : sec G (c.pow n) →+ sec G (c.pow (n + 1)) :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (rest G (c.face n i.succ)).hom

private theorem tail_apply (n : ℕ) (s : sec G (c.pow n)) :
    c.tail G n s = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (rest G (c.face n i.succ)).hom s := by
  rw [tail, AddMonoidHom.finsetSum_apply]
  rfl

private theorem tail_dup (n : ℕ) (y : sec G (c.pow (n + 1))) (hy : c.tail G (n + 1) y = 0) :
    c.tail G n ((rest G (c.dup n)).hom y) = y := by
  have h := congrArg (rest G (c.dup (n + 1))).hom hy
  rw [map_zero, tail_apply, map_sum, Fin.sum_univ_succ] at h
  simp only [map_zsmul, rest_comp, dup_face_one, rest_id, dup_face_succ_succ, Fin.val_zero,
    pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, map_neg,
    Finset.sum_neg_distrib] at h
  rw [tail_apply]
  simp only [rest_comp]
  exact (add_neg_eq_zero.1 h).symm

end CechCover

end

section

variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}}
  {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}

/-- Restriction of sections as an additive map between the modules of sections. -/
private def mres (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W V : 𝒮} (f : W ⟶ V) :
    msec G V →+ msec G W := (rest G f).hom

private theorem mres_smul (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W V : 𝒮} (f : W ⟶ V)
    (a : Γ(sch.obj V, ⊤)) (s : msec G V) :
    mres G f (a • s) = (sch.map f).appTop.hom a • mres G f s :=
  (mrest G f).hom.map_smul a s

private theorem mres_comp (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {U W V : 𝒮} (f : U ⟶ W) (g :
    W ⟶ V)
    (s : msec G V) : mres G f (mres G g s) = mres G (f ≫ g) s := CechCover.rest_comp G f g s

private theorem appTop_comp {U W V : 𝒮} (f : U ⟶ W) (g : W ⟶ V) (a : Γ(sch.obj V, ⊤)) :
    (sch.map f).appTop.hom ((sch.map g).appTop.hom a) = (sch.map (f ≫ g)).appTop.hom a := by
  rw [sch.map_comp, Scheme.Hom.comp_appTop]
  rfl

/-- Sections over `Q` as a module over the global functions of `V`. -/
private abbrev modOver (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {Q V : 𝒮} (q : Q ⟶ V) :
    Module Γ(sch.obj V, ⊤) (msec G Q) := Module.compHom _ (sch.map q).appTop.hom

/-- Base change of sections over a cartesian square of affine objects. -/
private theorem exists_tensor_square {G : SheafOfModules.{u} (strSheaf sch h𝒪)} (hG : BC G)
    {V W Q P : 𝒮} (hV : V ∈ affs sch) (hW : W ∈ affs sch) (hQ : Q ∈ affs sch) (hP : P ∈ affs sch)
    (f : W ⟶ V) (q : Q ⟶ V) (a : P ⟶ W) (b : P ⟶ Q)
    (sq : IsPullback (sch.map a) (sch.map b) (sch.map f) (sch.map q)) :
    letI := (sch.map f).appTop.hom.toAlgebra
    letI := modOver G q
    ∃ Φ : Γ(sch.obj W, ⊤) ⊗[Γ(sch.obj V, ⊤)] msec G Q →+ msec G P, Function.Bijective Φ ∧
      ∀ (r : Γ(sch.obj W, ⊤)) (m : msec G Q),
        Φ (r ⊗ₜ m) = (sch.map a).appTop.hom r • mres G b m := by
  have : IsAffine (sch.obj V) := hV
  have : IsAffine (sch.obj W) := hW
  have : IsAffine (sch.obj Q) := hQ
  let := (sch.map f).appTop.hom.toAlgebra
  let := modOver G q
  let := (sch.map q).appTop.hom.toAlgebra
  let := (sch.map a).appTop.hom.toAlgebra
  let := (sch.map b).appTop.hom.toAlgebra
  let := (sch.map (a ≫ f)).appTop.hom.toAlgebra
  have w' : sch.map (a ≫ f) = sch.map (b ≫ q) := by rw [sch.map_comp, sch.map_comp, sq.w]
  have : IsScalarTower Γ(sch.obj V, ⊤) Γ(sch.obj W, ⊤) Γ(sch.obj P, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun x => (appTop_comp a f x).symm
  have : IsScalarTower Γ(sch.obj V, ⊤) Γ(sch.obj Q, ⊤) Γ(sch.obj P, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      refine Eq.trans ?_ (appTop_comp b q x).symm
      exact congrArg (fun k => k.appTop.hom x) w'
  have : IsScalarTower Γ(sch.obj V, ⊤) Γ(sch.obj Q, ⊤) (msec G Q) :=
    ⟨fun x y z => mul_smul ((sch.map q).appTop.hom x) y z⟩
  have : Algebra.IsPushout Γ(sch.obj V, ⊤) Γ(sch.obj W, ⊤) Γ(sch.obj Q, ⊤) Γ(sch.obj P, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.1 (isPushout_appTop_of_isPullback sq)
  have hb : IsBC (A := Γ(sch.obj Q, ⊤)) (B := Γ(sch.obj P, ⊤)) (sch.map b).appTop (mrest G b) :=
    hG hQ hP b
  obtain ⟨Ψ, hΨ, h⟩ := hb.exists_tensor
  exact exists_tensor_of_pushout (fun m => mres G b m) Ψ hΨ h

end

section

variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}}
  {𝒯 : GrothendieckTopology 𝒮}

private theorem EtaleSite.exists_lift_square (h : EtaleSite sch 𝒯) {V W Q P T : 𝒮} {f : W ⟶ V} {q
    : Q ⟶ V}
    {a : P ⟶ W} {b : P ⟶ Q} (sq : IsPullback (sch.map a) (sch.map b) (sch.map f) (sch.map q))
    (x : T ⟶ W) (y : T ⟶ Q) (hxy : x ≫ f = y ≫ q) : ∃ k : T ⟶ P, k ≫ a = x ∧ k ≫ b = y := by
  have w : sch.map x ≫ sch.map f = sch.map y ≫ sch.map q := by
    rw [← sch.map_comp, hxy, sch.map_comp]
  obtain ⟨k, hk, hk'⟩ := h.full a x (sq.lift _ _ w) (sq.lift_fst _ _ w)
  refine ⟨k, hk, h.faithful _ _ ?_⟩
  rw [sch.map_comp, hk', sq.lift_snd]

private theorem EtaleSite.exists_square (h : EtaleSite sch 𝒯) {V W Q : 𝒮} (hV : V ∈ affs sch)
    (hW : W ∈ affs sch) (hQ : Q ∈ affs sch) (f : W ⟶ V) (q : Q ⟶ V) :
    ∃ (P : 𝒮) (_ : P ∈ affs sch) (a : P ⟶ W) (b : P ⟶ Q), a ≫ f = b ≫ q ∧
      IsPullback (sch.map a) (sch.map b) (sch.map f) (sch.map q) := by
  have : IsAffine (sch.obj V) := hV
  have : IsAffine (sch.obj W) := hW
  have : IsAffine (sch.obj Q) := hQ
  have := h.etale f
  have := h.etale q
  obtain ⟨P, e, a, ha, -⟩ := h.lift W (pullback (sch.map f) (sch.map q)) (pullback.fst _ _)
    inferInstance
  obtain ⟨b, hb, hb'⟩ := h.full q (a ≫ f) (e.hom ≫ pullback.snd _ _) (by
    rw [sch.map_comp, ha, Category.assoc, Category.assoc, pullback.condition])
  refine ⟨P, ?_, a, b, hb.symm, ?_⟩
  · exact IsAffine.of_isIso e.hom
  · exact IsPullback.of_iso_pullback ⟨by rw [← sch.map_comp, ← sch.map_comp, hb]⟩ e ha.symm hb'.symm

private theorem CechCover.isPullback_face (h : EtaleSite sch 𝒯) {V : 𝒮} (hV : V ∈ affs sch)
    (c : CechCover 𝒯 (affs sch) V) (n : ℕ) :
    IsPullback (sch.map (c.pr (n + 1) 0)) (sch.map (c.face n 0)) (sch.map c.f)
      (sch.map (c.pr n 0 ≫ c.f)) := by
  obtain ⟨P, -, a, b, w, sq⟩ := h.exists_square hV (c.pow_mem 0) (c.pow_mem n) c.f (c.pr n 0 ≫ c.f)
  have w' : ∀ i, a ≫ c.f = (b ≫ c.pr n i) ≫ c.f := fun i => by
    rw [Category.assoc, w, c.pr_comp n i 0]
  obtain ⟨k, hk⟩ := c.exists_lift (n + 1) P (Fin.cases a fun i => b ≫ c.pr n i) (by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · exact w' j
    · exact (w' i).symm
    · exact (w' i).symm.trans (w' j))
  have hk0 : k ≫ c.pr (n + 1) 0 = a := hk 0
  have hk1 : k ≫ c.face n 0 = b := by
    apply c.hom_ext
    intro j
    rw [Category.assoc, c.face_pr, Fin.zero_succAbove]
    exact hk j.succ
  obtain ⟨l, hl0, hl1⟩ := h.exists_lift_square sq (c.pr (n + 1) 0) (c.face n 0) (by
    rw [← Category.assoc, c.face_pr]
    exact c.pr_comp _ _ _)
  let e : P ≅ c.pow (n + 1) :=
    { hom := k
      inv := l
      hom_inv_id := by
        apply h.faithful
        apply sq.hom_ext
        · rw [← sch.map_comp, ← sch.map_comp, Category.assoc, hl0, hk0, Category.id_comp]
        · rw [← sch.map_comp, ← sch.map_comp, Category.assoc, hl1, hk1, Category.id_comp]
      inv_hom_id := by
        apply c.hom_ext
        intro j
        rw [Category.assoc, Category.id_comp]
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [hk0, hl0]
        · have : k ≫ c.pr (n + 1) i.succ = b ≫ c.pr n i := hk i.succ
          rw [this, ← Category.assoc, hl1, c.face_pr, Fin.zero_succAbove] }
  refine sq.of_iso (sch.mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, ← sch.map_comp]
    exact congrArg sch.map hk0.symm
  · rw [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, ← sch.map_comp]
    exact congrArg sch.map hk1.symm
  · simp
  · simp

private theorem CechCover.surjective (h : EtaleSite sch 𝒯) {V : 𝒮} (c : CechCover 𝒯 (affs sch) V) :
    Function.Surjective (sch.map c.f) := by
  intro x
  obtain ⟨W, f, hf, y, hy⟩ := (h.cover V _).1 c.cover x
  obtain ⟨Z, a, b, ⟨⟩, rfl⟩ := hf
  exact ⟨sch.map a y, by rw [← hy, sch.map_comp]; rfl⟩

private theorem CechCover.faithfullyFlat (h : EtaleSite sch 𝒯) {V : 𝒮} (hV : V ∈ affs sch)
    (c : CechCover 𝒯 (affs sch) V) :
    letI := (sch.map c.f).appTop.hom.toAlgebra
    Module.FaithfullyFlat Γ(sch.obj V, ⊤) Γ(sch.obj (c.pow 0), ⊤) := by
  have : IsAffine (sch.obj V) := hV
  have : IsAffine (sch.obj (c.pow 0)) := c.pow_mem 0
  have := h.etale c.f
  let := (sch.map c.f).appTop.hom.toAlgebra
  have hf : (sch.map c.f).appTop.hom.Flat :=
    (HasRingHomProperty.iff_of_isAffine (P := @Flat)).1 inferInstance
  have : Module.Flat Γ(sch.obj V, ⊤) Γ(sch.obj (c.pow 0), ⊤) := hf
  apply Module.FaithfullyFlat.of_comap_surjective
  have hs : Surjective (Spec.map (sch.map c.f).appTop) := by
    have hs : Surjective (sch.map c.f) := ⟨c.surjective h⟩
    have := Scheme.isoSpec_hom_naturality (sch.map c.f)
    have h2 : Spec.map (sch.map c.f).appTop =
        (sch.obj (c.pow 0)).isoSpec.inv ≫ sch.map c.f ≫ (sch.obj V).isoSpec.hom := by
      rw [← this, Iso.inv_hom_id_assoc]
    rw [h2]
    infer_instance
  exact hs.surj

end

section

variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}}
  {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}

namespace CechCover
variable {B : Set 𝒮} {V : 𝒮} (c : CechCover 𝒯 B V) (G : SheafOfModules.{u} (strSheaf sch h𝒪))

/-- The differential on modules of sections. -/
private def mδ (n : ℕ) (s : msec G (c.pow n)) : msec G (c.pow (n + 1)) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • mres G (c.face n i) s

/-- The tail differential on modules of sections. -/
private def mtail (n : ℕ) : msec G (c.pow n) →+ msec G (c.pow (n + 1)) := c.tail G n

private theorem mtail_apply (n : ℕ) (s : msec G (c.pow n)) :
    c.mtail G n s = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • mres G (c.face n i.succ) s :=
  c.tail_apply G n s

private theorem mtail_smul (n : ℕ) (r : Γ(sch.obj (c.pow 0), ⊤)) (x : msec G (c.pow n)) :
    c.mtail G (n + 1) ((sch.map (c.pr (n + 1) 0)).appTop.hom r • mres G (c.face n 0) x) =
      (sch.map (c.pr (n + 2) 0)).appTop.hom r • mres G (c.face (n + 1) 0) (c.mδ G n x) := by
  rw [mtail_apply, mδ, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mres_smul, appTop_comp, face_succ_pr_zero, mres_comp, face_succ_face_zero, map_zsmul,
    mres_comp, smul_comm]

private theorem mδ_smul {X : 𝒮} (q : ∀ n, c.pow n ⟶ X) (hq : ∀ n i, c.face n i ≫ q n = q (n + 1))
    (n : ℕ) (r : Γ(sch.obj X, ⊤)) (x : msec G (c.pow n)) :
    c.mδ G n ((sch.map (q n)).appTop.hom r • x) =
      (sch.map (q (n + 1))).appTop.hom r • c.mδ G n x := by
  rw [mδ, mδ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mres_smul, appTop_comp, hq, smul_comm]

private theorem mδ_add (n : ℕ) (x y : msec G (c.pow n)) :
    c.mδ G n (x + y) = c.mδ G n x + c.mδ G n y := by
  simp only [mδ, map_add, smul_add, Finset.sum_add_distrib]

end CechCover

/-- Čech exactness of quasi-coherent sheaves for covers of affine objects by affine objects. -/
private theorem CechCover.exact_of_BC (h : EtaleSite sch 𝒯) {V : 𝒮} (hV : V ∈ affs sch)
    (c : CechCover 𝒯 (affs sch) V) {G : SheafOfModules.{u} (strSheaf sch h𝒪)} (hG : BC G) :
    c.Exact G := by
  let A := Γ(sch.obj V, ⊤)
  let B := Γ(sch.obj (c.pow 0), ⊤)
  let : Algebra Γ(sch.obj V, ⊤) Γ(sch.obj (c.pow 0), ⊤) := (sch.map c.f).appTop.hom.toAlgebra
  have := c.faithfullyFlat h hV
  have hq : ∀ n i, c.face n i ≫ c.pr n 0 ≫ c.f = c.pr (n + 1) 0 ≫ c.f := fun n i => by
    rw [← Category.assoc, c.face_pr]
    exact c.pr_comp _ _ _
  have hsq := fun n => exists_tensor_square hG hV (c.pow_mem 0) (c.pow_mem n) (c.pow_mem (n + 1))
    c.f (c.pr n 0 ≫ c.f) (c.pr (n + 1) 0) (c.face n 0) (c.isPullback_face h hV n)
  constructor
  · intro s hs
    let : Module Γ(sch.obj V, ⊤) (msec G V) := modOver G (𝟙 V)
    let : Module Γ(sch.obj V, ⊤) (msec G (c.pow 0)) := modOver G (c.pr 0 0 ≫ c.f)
    obtain ⟨Φ₁, h₁, e₁⟩ := exists_tensor_square hG hV (c.pow_mem 0) hV (c.pow_mem 0) c.f (𝟙 V)
      (𝟙 _) c.f (by
        rw [sch.map_id, sch.map_id]
        exact IsPullback.of_horiz_isIso ⟨by simp⟩)
    obtain ⟨Φ₂, h₂, e₂⟩ := hsq 0
    let d₁ : msec G V →ₗ[Γ(sch.obj V, ⊤)] msec G (c.pow 0) :=
      { toFun := mres G c.f
        map_add' := map_add _
        map_smul' := fun r x => by
          refine (mres_smul G c.f ((sch.map (𝟙 V)).appTop.hom r) x).trans ?_
          rw [appTop_comp, Category.comp_id]
          change _ = (sch.map (c.pr 0 0 ≫ c.f)).appTop.hom r • mres G c.f x
          rw [c.pr_zero, Category.id_comp] }
    have hf1 : c.face 0 (Fin.succ 0) = c.pr 1 0 := by
      have := c.face_succ_pr_zero 0 0
      rwa [c.pr_zero, Category.comp_id] at this
    obtain ⟨t, ht⟩ := exists_eq_of_contraction (B := Γ(sch.obj (c.pow 0), ⊤)) d₁ (c.mδ G 0)
      Φ₁ Φ₂ (mres G (c.face 1 0)) (map_zero _) h₁.2 h₂.1 (c.mtail G 0) (c.mtail G 1) (by
        intro b m
        rw [e₁, e₂, mtail_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, mres_smul,
          appTop_comp, mres_comp, Category.comp_id, hf1]
        change _ = _ • mres G (c.face 0 0) (mres G c.f m)
        rw [mres_comp]
        have : c.face 0 0 ≫ c.f = c.pr 1 0 ≫ c.f := by
          have := hq 0 0
          rwa [c.pr_zero, Category.id_comp] at this
        rw [this]) (by
        intro m
        rw [e₂, c.mtail_smul G 0, map_one, one_smul])
      (mres G (c.dup 0)) (fun y hy => c.tail_dup G 0 y hy) s hs
    exact ⟨t, ht⟩
  · intro n s hs
    let : Module Γ(sch.obj V, ⊤) (msec G (c.pow n)) := modOver G (c.pr n 0 ≫ c.f)
    let : Module Γ(sch.obj V, ⊤) (msec G (c.pow (n + 1))) := modOver G (c.pr (n + 1) 0 ≫ c.f)
    obtain ⟨Φ₁, h₁, e₁⟩ := hsq n
    obtain ⟨Φ₂, h₂, e₂⟩ := hsq (n + 1)
    let d₁ : msec G (c.pow n) →ₗ[Γ(sch.obj V, ⊤)] msec G (c.pow (n + 1)) :=
      { toFun := c.mδ G n
        map_add' := c.mδ_add G n
        map_smul' := fun r x => c.mδ_smul G (fun n => c.pr n 0 ≫ c.f) hq n r x }
    obtain ⟨t, ht⟩ := exists_eq_of_contraction (B := Γ(sch.obj (c.pow 0), ⊤)) d₁ (c.mδ G (n + 1))
      Φ₁ Φ₂ (mres G (c.face (n + 2) 0)) (map_zero _) h₁.2 h₂.1 (c.mtail G (n + 1))
      (c.mtail G (n + 2)) (by
        intro b m
        rw [e₁, e₂, c.mtail_smul G n]
        rfl) (by
        intro m
        rw [e₂, c.mtail_smul G (n + 1), map_one, one_smul])
      (mres G (c.dup (n + 1))) (fun y hy => c.tail_dup G (n + 1) y hy) s hs
    exact ⟨t, ht⟩

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u t

section

section Site
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {𝒯 : GrothendieckTopology 𝒮} {𝒪 : Sheaf 𝒯 RingCat.{u}}

/-- Epimorphisms of sheaves of modules are locally surjective. -/
private theorem exists_local_lift [HasSheafify 𝒯 AddCommGrpCat.{u}]
    [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}] {F F' : SheafOfModules.{u} 𝒪} (φ : F ⟶ F')
    [Epi φ] {V : 𝒮} (t : sec F' V) : ∃ S ∈ 𝒯 V, ∀ (W : 𝒮) (f : W ⟶ V), S f →
      ∃ s : sec F W, (secMap φ W).hom s = (rest F' f).hom t := by
  let R := SheafOfModules.forget.{u} 𝒪 ⋙ PresheafOfModules.restrictScalars (𝟙 𝒪.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (R := 𝒪) (𝟙 𝒪.obj)
  let S := ShortComplex.mk (R.map φ) (cokernel.π (R.map φ)) (cokernel.condition _)
  have hS : S.Exact := ShortComplex.exact_cokernel _
  let u := cokernel.π (R.map φ) ≫ adj.unit.app (cokernel (R.map φ))
  have hu : u = 0 := by
    have h1 : R.map φ ≫ u = 0 := by
      rw [← Category.assoc, cokernel.condition, zero_comp]
    obtain ⟨k, hk⟩ := R.map_surjective u
    have h2 : φ ≫ k = φ ≫ 0 := by
      apply R.map_injective
      rw [R.map_comp, hk, h1, comp_zero, R.map_zero]
    rw [← hk, (cancel_epi φ).1 h2, R.map_zero]
  let T := PresheafOfModules.toPresheaf 𝒪.obj
  have hinj : Presheaf.IsLocallyInjective 𝒯 (T.map (adj.unit.app (cokernel (R.map φ)))) := by
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact (GrothendieckTopology.W_toSheafify 𝒯 _).isLocallyInjective
  let c : (T.obj (cokernel (R.map φ))).obj (op V) :=
    ((T.map (cokernel.π (R.map φ))).app (op V)).hom t
  have hc : ((T.map (adj.unit.app (cokernel (R.map φ)))).app (op V)).hom c = 0 := by
    have := congrArg (fun k => ((T.map k).app (op V)).hom t) hu
    exact this
  refine ⟨_, Presheaf.equalizerSieve_mem 𝒯 (T.map (adj.unit.app (cokernel (R.map φ)))) c 0
    (hc.trans (map_zero _).symm), fun W f hf => ?_⟩
  have h3 : ((T.map (cokernel.π (R.map φ))).app (op W)).hom ((rest F' f).hom t) = 0 := by
    have h4 : ((T.obj (cokernel (R.map φ))).map f.op).hom c = 0 := by
      have h5 : ((T.obj (cokernel (R.map φ))).map f.op).hom c =
        ((T.obj (cokernel (R.map φ))).map f.op).hom 0 := hf
      rw [h5, map_zero]
    refine Eq.trans ?_ h4
    exact congrArg (fun k => k.hom t) ((T.map (cokernel.π (R.map φ))).naturality f.op)
  have hS' := hS.map (PresheafOfModules.evaluation 𝒪.obj (op W))
  exact (ShortComplex.moduleCat_exact_iff _).1 hS' _ h3

/-- An element as a map from the free abelian group on one generator. -/
private def elHom {M : AddCommGrpCat.{u}} (m : M) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ M :=
  AddCommGrpCat.ofHom ((zmultiplesHom M m).comp AddEquiv.ulift.toAddMonoidHom)

private theorem elHom_one {M : AddCommGrpCat.{u}} (m : M) : (elHom m).hom ⟨1⟩ = m :=
  one_zsmul m

private theorem elHom_ext {M : AddCommGrpCat.{u}} (f g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ M)
    (h : f.hom ⟨1⟩ = g.hom ⟨1⟩) : f = g := by
  ext ⟨n⟩
  have e : (⟨n⟩ : ULift.{u} ℤ) = n • ⟨1⟩ := by
    ext
    simp
  change f.hom ⟨n⟩ = g.hom ⟨n⟩
  rw [e, map_zsmul, map_zsmul, h]

/-- Sections are determined on a covering family. -/
private theorem sec_ext (G : SheafOfModules.{u} 𝒪) {I : Type*} {V : 𝒮} {W : I → 𝒮} (f : ∀ i, W i ⟶
    V)
    (hf : Sieve.ofArrows _ f ∈ 𝒯 V) (s t : sec G V)
    (h : ∀ i, (rest G (f i)).hom s = (rest G (f i)).hom t) : s = t := by
  have := G.isSheaf.hom_ext_ofArrows f hf (x := elHom s) (y := elHom t) (fun i => by
    apply elHom_ext
    change (rest G (f i)).hom ((elHom s).hom ⟨1⟩) = (rest G (f i)).hom ((elHom t).hom ⟨1⟩)
    rw [elHom_one, elHom_one, h])
  rw [← elHom_one s, this, elHom_one]

/-- Compatible sections on a covering family glue. -/
private theorem sec_glue (G : SheafOfModules.{u} 𝒪) {I : Type*} {V : 𝒮} {W : I → 𝒮} (f : ∀ i, W i
    ⟶ V)
    (hf : Sieve.ofArrows _ f ∈ 𝒯 V) (s : ∀ i, sec G (W i))
    (h : ∀ (T : 𝒮) (i j : I) (a : T ⟶ W i) (b : T ⟶ W j), a ≫ f i = b ≫ f j →
      (rest G a).hom (s i) = (rest G b).hom (s j)) :
    ∃ t : sec G V, ∀ i, (rest G (f i)).hom t = s i := by
  obtain ⟨g, hg, -⟩ := G.isSheaf.existsUnique_amalgamation_ofArrows f hf (fun i => elHom (s i))
    (fun T i j a b w => by
      apply elHom_ext
      change (rest G a).hom ((elHom (s i)).hom ⟨1⟩) = (rest G b).hom ((elHom (s j)).hom ⟨1⟩)
      rw [elHom_one, elHom_one, h _ _ _ _ _ w])
  refine ⟨g.hom ⟨1⟩, fun i => ?_⟩
  rw [← elHom_one (s i), ← hg i]
  rfl

end Site

end

section

variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}}
  {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}

private theorem EtaleSite.ofArrows_mem (h : EtaleSite sch 𝒯) {I : Type*} {V : 𝒮} {W : I → 𝒮}
    (f : ∀ i, W i ⟶ V) (hf : ∀ x : sch.obj V, ∃ i, x ∈ Set.range (sch.map (f i))) :
    Sieve.ofArrows _ f ∈ 𝒯 V := by
  rw [h.cover]
  intro x
  obtain ⟨i, hi⟩ := hf x
  exact ⟨W i, f i, Sieve.ofArrows_mk _ _ i, hi⟩

/-- Covering sieves contain enough maps from affine objects. -/
private theorem EtaleSite.exists_affine (h : EtaleSite sch 𝒯) {V : 𝒮} {S : Sieve V} (hS : S ∈ 𝒯 V)
    (x : sch.obj V) : ∃ (W : 𝒮) (_ : W ∈ affs sch) (f : W ⟶ V), S f ∧
      x ∈ Set.range (sch.map f) := by
  obtain ⟨W, f, hf, y, rfl⟩ := (h.cover V S).1 hS x
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) (by simp)
  obtain ⟨W', e, p, hp, -⟩ := h.lift W U.toScheme U.ι inferInstance
  refine ⟨W', ?_, p ≫ f, S.downward_closed hf p, e.inv ⟨y, hy⟩, ?_⟩
  · have : IsAffine U.toScheme := hU
    exact IsAffine.of_isIso e.hom
  · have h1 : e.inv ≫ sch.map (p ≫ f) = U.ι ≫ sch.map f := by
      rw [sch.map_comp, hp, Category.assoc, Iso.inv_hom_id_assoc]
    have h2 := congrArg (fun k : U.toScheme ⟶ sch.obj V => k ⟨y, hy⟩) h1
    exact h2

/-- The affine objects separate sheaves of modules, once maps out of `freeAt V` are sections. -/
private theorem separating_affs_aux [HasSheafify 𝒯 AddCommGrpCat.{u}]
    [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}] (h : EtaleSite sch 𝒯)
    (hfree : ∀ V : 𝒮, ∃ e : ∀ M : SheafOfModules.{u} (strSheaf sch h𝒪),
        (freeAt (strSheaf sch h𝒪) V ⟶ M) ≃+ sec M V,
      ∀ (M N : SheafOfModules.{u} (strSheaf sch h𝒪)) (a : M ⟶ N)
        (f : freeAt (strSheaf sch h𝒪) V ⟶ M), e N (f ≫ a) = (secMap a V).hom (e M f)) :
    (ObjectProperty.ofObj (fun V : affs sch => freeAt (strSheaf sch h𝒪) V.1)).IsSeparating := by
  intro M N a b hab
  have ha : ∀ V ∈ affs sch, ∀ s : sec M V, (secMap a V).hom s = (secMap b V).hom s := by
    intro V hV s
    obtain ⟨e, he⟩ := hfree V
    obtain ⟨f, rfl⟩ := (e M).surjective s
    rw [← he, ← he, hab _ ⟨(⟨V, hV⟩ : affs sch)⟩ f]
  apply (SheafOfModules.toSheaf (strSheaf sch h𝒪)).map_injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  obtain ⟨V⟩ := V
  ext s
  choose W hW f _ hf using h.exists_affine (𝒯.top_mem V)
  refine sec_ext N f (h.ofArrows_mem f fun x => ⟨x, hf x⟩) _ _ fun x => ?_
  have hn : ∀ c : M ⟶ N, (rest N (f x)).hom ((secMap c V).hom s) =
      (secMap c (W x)).hom ((rest M (f x)).hom s) := fun c =>
    (congrArg (fun k => k.hom s)
      ((((SheafOfModules.toSheaf _).map c).hom).naturality (f x).op)).symm
  exact (hn a).trans ((ha _ (hW x) _).trans (hn b).symm)

/-- The affine objects separate sheaves of modules. -/
private theorem separating_affs [HasSheafify 𝒯 AddCommGrpCat.{u}]
    [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}] (h : EtaleSite sch 𝒯) :
    (ObjectProperty.ofObj (fun V : affs sch => freeAt (strSheaf sch h𝒪) V.1)).IsSeparating :=
  separating_affs_aux h (exists_freeAtEquiv _)

/-- Fibre powers of a map of affine objects. -/
private structure FibPow (sch : 𝒮 ⥤ Scheme.{u}) {V V₀ : 𝒮} (f : V₀ ⟶ V) (n : ℕ) where
  obj : 𝒮
  mem : obj ∈ affs sch
  pr : Fin (n + 1) → (obj ⟶ V₀)
  pr_comp : ∀ i j, pr i ≫ f = pr j ≫ f
  exists_lift : ∀ (W : 𝒮) (g : Fin (n + 1) → (W ⟶ V₀)),
    (∀ i j, g i ≫ f = g j ≫ f) → ∃ h : W ⟶ obj, ∀ i, h ≫ pr i = g i
  hom_ext : ∀ (W : 𝒮) (h h' : W ⟶ obj), (∀ i, h ≫ pr i = h' ≫ pr i) → h = h'

/-- The first fibre power. -/
private def FibPow.zero {V V₀ : 𝒮} (hV₀ : V₀ ∈ affs sch) (f : V₀ ⟶ V) : FibPow sch f 0 where
  obj := V₀
  mem := hV₀
  pr _ := 𝟙 _
  pr_comp _ _ := rfl
  exists_lift W g _ := ⟨g 0, fun i => by
    rw [Category.comp_id, show i = 0 from Fin.fin_one_eq_zero i]⟩
  hom_ext W h h' H := by simpa using H 0

private theorem FibPow.exists (h : EtaleSite sch 𝒯) {V V₀ : 𝒮} (hV : V ∈ affs sch) (hV₀ : V₀ ∈
    affs sch)
    (f : V₀ ⟶ V) (n : ℕ) : Nonempty (FibPow sch f n) := by
  induction n with
  | zero => exact ⟨.zero hV₀ f⟩
  | succ n ih =>
    obtain ⟨P⟩ := ih
    obtain ⟨Q, hQ, a, b, w, sq⟩ := h.exists_square hV hV₀ P.mem f (P.pr 0 ≫ f)
    have w' : ∀ i, a ≫ f = (b ≫ P.pr i) ≫ f := fun i => by
      rw [Category.assoc, w, P.pr_comp i 0]
    refine ⟨⟨Q, hQ, Fin.cases a fun i => b ≫ P.pr i, ?_, ?_, ?_⟩⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · exact w' j
      · exact (w' i).symm
      · exact (w' i).symm.trans (w' j)
    · intro W g hg
      obtain ⟨l, hl⟩ := P.exists_lift W (fun i => g i.succ) (fun i j => hg _ _)
      obtain ⟨k, hk, hk'⟩ := h.exists_lift_square sq (g 0) l (by
        rw [← Category.assoc, hl]
        exact hg _ _)
      refine ⟨k, fun i => ?_⟩
      refine Fin.cases hk (fun i => ?_) i
      change k ≫ b ≫ P.pr i = _
      rw [← Category.assoc, hk', hl]
    · intro W k k' H
      apply h.faithful
      apply sq.hom_ext
      · rw [← sch.map_comp, ← sch.map_comp]
        exact congrArg sch.map (H 0)
      · rw [← sch.map_comp, ← sch.map_comp]
        refine congrArg sch.map (P.hom_ext _ _ _ fun i => ?_)
        rw [Category.assoc, Category.assoc]
        exact H i.succ

/-- A choice of the fibre powers with the prescribed first one. -/
private def fibPow (h : EtaleSite sch 𝒯) {V V₀ : 𝒮} (hV : V ∈ affs sch) (hV₀ : V₀ ∈ affs sch)
    (f : V₀ ⟶ V) : ∀ n, FibPow sch f n
  | 0 => .zero hV₀ f
  | n + 1 => (FibPow.exists h hV hV₀ f (n + 1)).some

/-- The Čech cover of a covering map of affine objects. -/
private def cechCover (h : EtaleSite sch 𝒯) {V V₀ : 𝒮} (hV : V ∈ affs sch) (hV₀ : V₀ ∈ affs sch)
    (f : V₀ ⟶ V) (hf : Sieve.generate (Presieve.singleton f) ∈ 𝒯 V) :
    CechCover 𝒯 (affs sch) V where
  pow n := (fibPow h hV hV₀ f n).obj
  pow_mem n := (fibPow h hV hV₀ f n).mem
  f := f
  cover := hf
  pr n := (fibPow h hV hV₀ f n).pr
  pr_zero := rfl
  pr_comp n := (fibPow h hV hV₀ f n).pr_comp
  exists_lift n := (fibPow h hV hV₀ f n).exists_lift
  hom_ext n := (fibPow h hV hV₀ f n).hom_ext

/-- A covering sieve of an affine object is refined by finitely many affine objects, and these are
the pieces of a one-morphism affine cover over which compatible sections glue freely. -/
private theorem EtaleSite.exists_cover (h : EtaleSite sch 𝒯) {V : 𝒮} (hV : V ∈ affs sch) {S :
    Sieve V}
    (hS : S ∈ 𝒯 V) : ∃ (V₀ : 𝒮) (_ : V₀ ∈ affs sch) (f : V₀ ⟶ V)
      (_ : Sieve.generate (Presieve.singleton f) ∈ 𝒯 V) (I : Type u) (W : I → 𝒮)
      (j : ∀ i, W i ⟶ V₀), Sieve.ofArrows _ j ∈ 𝒯 V₀ ∧ (∀ i, S (j i ≫ f)) ∧
        ∀ (T : 𝒮) (i i' : I) (a : T ⟶ W i) (b : T ⟶ W i'), a ≫ j i = b ≫ j i' →
          (⟨i, a⟩ : Σ i, T ⟶ W i) = ⟨i', b⟩ ∨ IsEmpty (sch.obj T) := by
  have : IsAffine (sch.obj V) := hV
  choose W hW g hg hgx using h.exists_affine hS
  have he := fun x => h.etale (g x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : sch.obj V => Set.range (sch.map (g x)))
    (fun x => (sch.map (g x)).isOpenMap.isOpen_range)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hgx x⟩)
  have : ∀ i : t, IsAffine (sch.obj (W i)) := fun i => hW i
  let ι := fun i : t => Sigma.ι (fun i : t => sch.obj (W i)) i
  let z : (∐ fun i : t => sch.obj (W i)) ⟶ sch.obj V := Sigma.desc fun i => sch.map (g i)
  have hz : Etale z := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun i => he i
  have hιz : ∀ i, ι i ≫ z = sch.map (g i) := fun i => Sigma.ι_comp_desc _ _
  obtain ⟨V₀, e, f, hf, -⟩ := h.lift V _ z hz
  choose j hj hj' using fun i : t => h.full f (g i) (ι i ≫ e.inv) (by
    rw [hf, Category.assoc, Iso.inv_hom_id_assoc, hιz])
  have hj2 : ∀ i, sch.map (j i) ≫ e.hom = ι i := fun i => by
    rw [hj', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨V₀, IsAffine.of_isIso e.hom, f, ?_, t, fun i => W i, j, ?_, ?_, ?_⟩
  · rw [h.cover]
    intro x
    obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    refine ⟨V₀, f, Sieve.le_generate _ _ _ (Presieve.singleton_self f), sch.map (j ⟨i, hi⟩) y, ?_⟩
    have := congrArg (fun k => sch.map k y) (hj ⟨i, hi⟩)
    simp only [sch.map_comp] at this
    exact this.trans hy
  · apply h.ofArrows_mem
    intro x
    obtain ⟨i, y, hy⟩ : ∃ i y, ι i y = e.hom x := by
      obtain ⟨i, y, hy⟩ := (sigmaOpenCover fun i : t => sch.obj (W i)).exists_eq (e.hom x)
      exact ⟨i, y, hy⟩
    refine ⟨i, y, ?_⟩
    have h1 : sch.map (j i) y = e.inv (ι i y) := by rw [hj']; rfl
    rw [h1, hy, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  · intro i
    rw [hj]
    exact hg i
  · intro T i i' a b hab
    have h1 : sch.map a ≫ ι i = sch.map b ≫ ι i' := by
      rw [← hj2, ← hj2, ← Category.assoc, ← Category.assoc, ← sch.map_comp, ← sch.map_comp, hab]
    by_cases hi : i = i'
    · subst hi
      refine .inl ?_
      have : a = b := h.faithful _ _ ((cancel_mono (ι i)).1 h1)
      rw [this]
    · exact .inr (isEmpty_of_commSq_sigmaι_of_ne ⟨h1⟩ hi)

/-- Quasi-coherent sheaves have exact Čech complexes for enough affine covers. -/
private theorem hasCechCovers_of_BC [HasSheafify 𝒯 AddCommGrpCat.{u}]
    [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}] (h : EtaleSite sch 𝒯)
    {G : SheafOfModules.{u} (strSheaf sch h𝒪)} (hG : BC G) : HasCechCovers (affs sch) G := by
  intro V hV F F' φ _ t
  obtain ⟨S, hS, hs⟩ := exists_local_lift φ t
  obtain ⟨V₀, hV₀, f, hf, I, W, j, hj, hjf, hd⟩ := h.exists_cover hV hS
  refine ⟨cechCover h hV hV₀ f hf, CechCover.exact_of_BC h hV _ hG, ?_⟩
  choose s hs using fun i => hs (W i) (j i ≫ f) (hjf i)
  obtain ⟨r, hr⟩ := sec_glue F j hj s (by
    intro T i i' a b hab
    obtain h1 | h1 := hd T i i' a b hab
    · cases h1
      rfl
    · exact sec_ext F (I := PEmpty.{1}) (W := fun i => i.elim) (fun i => i.elim)
        (h.ofArrows_mem _ fun x => h1.elim x) _ _ fun i => i.elim)
  refine ⟨r, sec_ext F' j hj _ _ fun i => ?_⟩
  refine Eq.trans ?_ (CechCover.rest_comp F' (j i) f t).symm
  rw [← hs i, ← hr i]
  exact (congrArg (fun k => k.hom r)
    ((((SheafOfModules.toSheaf _).map φ).hom).naturality (j i).op)).symm

end

section

section
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}}

/-- The conditions of `EtaleSite` which do not mention the topology. -/
private structure PreEtaleSite (sch : 𝒮 ⥤ Scheme.{u}) : Prop where
  etale : ∀ {V W : 𝒮} (f : W ⟶ V), Etale (sch.map f)
  faithful : ∀ {V W : 𝒮} (f g : W ⟶ V), sch.map f = sch.map g → f = g
  full : ∀ {V W W' : 𝒮} (f : W' ⟶ V) (g : W ⟶ V) (h : sch.obj W ⟶ sch.obj W'),
    h ≫ sch.map f = sch.map g → ∃ k : W ⟶ W', k ≫ f = g ∧ sch.map k = h
  lift : ∀ (V : 𝒮) (Z : Scheme.{u}) (z : Z ⟶ sch.obj V), Etale z →
    ∃ (V' : 𝒮) (e : sch.obj V' ≅ Z) (p : V' ⟶ V), sch.map p = e.hom ≫ z

namespace PreEtaleSite
variable (h : PreEtaleSite sch)
include h

private theorem exists_square {V W Q : 𝒮} (f : W ⟶ V) (q : Q ⟶ V) :
    ∃ (P : 𝒮) (a : P ⟶ W) (b : P ⟶ Q), a ≫ f = b ≫ q ∧
      IsPullback (sch.map a) (sch.map b) (sch.map f) (sch.map q) := by
  have := h.etale f
  have := h.etale q
  obtain ⟨P, e, a, ha⟩ := h.lift W (pullback (sch.map f) (sch.map q)) (pullback.fst _ _)
    inferInstance
  obtain ⟨b, hb, hb'⟩ := h.full q (a ≫ f) (e.hom ≫ pullback.snd _ _) (by
    rw [sch.map_comp, ha, Category.assoc, Category.assoc, pullback.condition])
  exact ⟨P, a, b, hb.symm,
    IsPullback.of_iso_pullback ⟨by rw [← sch.map_comp, ← sch.map_comp, hb]⟩ e ha.symm hb'.symm⟩

/-- The topology of jointly surjective families. -/
private def topology : GrothendieckTopology 𝒮 where
  sieves V := {S | ∀ x : sch.obj V, ∃ (W : 𝒮) (f : W ⟶ V), S f ∧ x ∈ Set.range (sch.map f)}
  top_mem' V x := ⟨V, 𝟙 V, trivial, x, by rw [sch.map_id]; rfl⟩
  pullback_stable' V W S g hS x := by
    obtain ⟨T, f, hf, y, hy⟩ := hS (sch.map g x)
    obtain ⟨P, a, b, w, sq⟩ := h.exists_square g f
    obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := sch.map g)
      (g := sch.map f) x y hy.symm
    refine ⟨P, a, ?_, sq.isoPullback.inv p, ?_⟩
    · change S (a ≫ g)
      rw [w]
      exact S.downward_closed hf b
    · rw [← hp, ← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst]
  transitive' V S hS R hR x := by
    obtain ⟨T, f, hf, y, rfl⟩ := hS x
    obtain ⟨T', g, hg, z, rfl⟩ := hR hf y
    exact ⟨T', g ≫ f, hg, z, by rw [sch.map_comp]; rfl⟩

private theorem mem_topology {V : 𝒮} (S : Sieve V) : S ∈ h.topology V ↔
    ∀ x : sch.obj V, ∃ (W : 𝒮) (f : W ⟶ V), S f ∧ x ∈ Set.range (sch.map f) := Iff.rfl

private theorem isContinuous : sch.IsContinuous h.topology Scheme.etaleTopology.{u} := by
  apply Functor.isContinuous_of_coverPreserving
  · constructor
    intro ℱ Z T x hx Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ w
    obtain ⟨P, a, b, w', sq⟩ := h.exists_square g₁ g₂
    have e₁ : f₁ = sq.lift f₁ f₂ w ≫ sch.map a := (sq.lift_fst _ _ _).symm
    have e₂ : f₂ = sq.lift f₁ f₂ w ≫ sch.map b := (sq.lift_snd _ _ _).symm
    have hc : ℱ.obj.map (sch.map a).op (x g₁ hg₁) = ℱ.obj.map (sch.map b).op (x g₂ hg₂) :=
      hx a b hg₁ hg₂ w'
    generalize sq.lift f₁ f₂ w = l at e₁ e₂
    subst e₁ e₂
    have hm : ∀ {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C) (s : ℱ.obj.obj (op C)),
        ℱ.obj.map (p ≫ q).op s = ℱ.obj.map p.op (ℱ.obj.map q.op s) := fun p q s => by
      rw [op_comp, ℱ.obj.map_comp]
      rfl
    exact (hm _ _ _).trans ((congrArg (ℱ.obj.map l.op) hc).trans (hm _ _ _).symm)
  · constructor
    intro V S hS
    choose W f hf hx using hS
    rw [Scheme.mem_grothendieckTopology_iff]
    refine ⟨Scheme.Cover.mkOfCovers (P := @Etale) (sch.obj V) (fun x => sch.obj (W x))
      (fun x => sch.map (f x)) (fun x => ⟨x, hx x⟩) (fun x => h.etale _), ?_⟩
    rintro _ _ ⟨x⟩
    exact Sieve.image_mem_functorPushforward sch S (hf x)

private theorem etaleSite : EtaleSite sch (sch.inducedTopology Scheme.etaleTopology.{u}) where
  etale := h.etale
  faithful := h.faithful
  full := h.full
  lift V Z z hz := by
    obtain ⟨V', e, p, hp⟩ := h.lift V Z z hz
    refine ⟨V', e, p, hp, fun W g k hk => ?_⟩
    obtain ⟨l, hl, hl'⟩ := h.full p g (k ≫ e.inv) (by
      rw [hp, Category.assoc, Iso.inv_hom_id_assoc, hk])
    refine ⟨l, ⟨hl, by rw [hl', Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩, ?_⟩
    rintro l' ⟨-, hl2⟩
    apply h.faithful
    rw [hl', ← hl2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  cover V S := by
    constructor
    · intro hS x
      have h1 := (CoverPreserving.of_isContinuous sch (sch.inducedTopology Scheme.etaleTopology.{u})
        Scheme.etaleTopology.{u}).cover_preserve hS
      rw [Scheme.mem_grothendieckTopology_iff] at h1
      obtain ⟨𝒰, h𝒰⟩ := h1
      obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
      obtain ⟨W, f, a, hf, ha⟩ := h𝒰 _ _ (Presieve.ofArrows.mk i)
      exact ⟨W, f, hf, a y, by rw [ha]; rfl⟩
    · intro hS
      exact Functor.le_inducedTopology_iff.2 h.isContinuous V hS

end PreEtaleSite
end

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
universe u t

private theorem SchemeFibreModel.isPullback {F : FppfSheaf.{u}} {U V : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P : SchemeFibreModel a b) :
    IsPullback (represented.map P.fst) (represented.map P.snd) a b := by
  have := P.comparison_iso
  exact IsPullback.of_iso_pullback ⟨P.commutes⟩ (asIso P.comparison) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

private theorem SchemeFibreModel.hom_ext' {F : FppfSheaf.{u}} {U V : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P : SchemeFibreModel a b)
    {T : Scheme.{u}} {k l : T ⟶ P.scheme} (h₁ : k ≫ P.fst = l ≫ P.fst)
    (h₂ : k ≫ P.snd = l ≫ P.snd) : k = l := by
  apply represented.map_injective
  apply (SchemeFibreModel.isPullback P).hom_ext
  · rw [← Functor.map_comp, ← Functor.map_comp, h₁]
  · rw [← Functor.map_comp, ← Functor.map_comp, h₂]

private theorem SchemeFibreModel.exists_lift {F : FppfSheaf.{u}} {U V : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P : SchemeFibreModel a b)
    {T : Scheme.{u}} (x : T ⟶ U) (y : T ⟶ V)
    (w : represented.map x ≫ a = represented.map y ≫ b) :
    ∃ k : T ⟶ P.scheme, k ≫ P.fst = x ∧ k ≫ P.snd = y := by
  obtain ⟨k, hk⟩ := represented.map_surjective ((SchemeFibreModel.isPullback P).lift _ _ w)
  refine ⟨k, ?_, ?_⟩ <;> apply represented.map_injective <;> rw [Functor.map_comp, hk]
  · exact (SchemeFibreModel.isPullback P).lift_fst _ _ _
  · exact (SchemeFibreModel.isPullback P).lift_snd _ _ _

private instance represented_preservesPullbacks :
    PreservesLimitsOfShape WalkingCospan represented.{u} := by
  have : PreservesLimitsOfShape WalkingCospan (represented.{u} ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      (yoneda (C := Scheme.{u}) ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1, u}))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf _ _)

/-- An étale map followed by a representably étale map is representably étale. -/
private theorem isRepresentablyEtale_comp {X : SourceSpace.{u}} {V Z : Scheme.{u}} (z : Z ⟶ V)
    [Etale z]
    {a : represented.obj V ⟶ X.sheaf} (ha : IsRepresentablyEtale a) :
    IsRepresentablyEtale (represented.map z ≫ a) := by
  intro T b
  obtain ⟨P, hP⟩ := ha T b
  have sq := ((IsPullback.of_hasPullback z P.fst).map represented).paste_vert
    (SchemeFibreModel.isPullback P)
  rw [← Functor.map_comp] at sq
  refine ⟨{ scheme := pullback z P.fst
            fst := pullback.fst _ _
            snd := pullback.snd _ _ ≫ P.snd
            commutes := sq.w
            comparison_iso := ?_ }, inferInstance⟩
  have : sq.isoPullback.hom = SchemeFibreSquare.comparison
      { scheme := pullback z P.fst
        fst := pullback.fst _ _
        snd := pullback.snd _ _ ≫ P.snd
        commutes := sq.w } := by
    apply pullback.hom_ext
    · rw [sq.isoPullback_hom_fst]
      exact (pullback.lift_fst _ _ _).symm
    · rw [sq.isoPullback_hom_snd]
      exact (pullback.lift_snd _ _ _).symm
  rw [← this]
  infer_instance

private theorem chart_etale {X : SourceSpace.{u}} {V W : EtaleChart X} (f : W ⟶ V) : Etale
    f.schemeMap := by
  obtain ⟨P, hP⟩ := V.etale V.scheme V.map
  obtain ⟨Q, hQ⟩ := W.etale V.scheme V.map
  obtain ⟨m, hm₁, hm₂⟩ := SchemeFibreModel.exists_lift P (Q.fst ≫ f.schemeMap) Q.snd (by
    rw [Functor.map_comp, Category.assoc, f.commutes, Q.commutes])
  obtain ⟨g, hg₁, hg₂⟩ := SchemeFibreModel.exists_lift Q (𝟙 _) f.schemeMap (by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, f.commutes])
  obtain ⟨d, hd₁, hd₂⟩ := SchemeFibreModel.exists_lift P (𝟙 _) (𝟙 _) rfl
  have hm : Etale m := by
    have : Etale (m ≫ P.snd) := hm₂ ▸ hQ
    exact Etale.of_comp m P.snd
  have w : g ≫ m = f.schemeMap ≫ d := by
    apply SchemeFibreModel.hom_ext' P
    · rw [Category.assoc, Category.assoc, hm₁, hd₁, ← Category.assoc, hg₁, Category.id_comp,
        Category.comp_id]
    · rw [Category.assoc, Category.assoc, hm₂, hd₂, hg₂, Category.comp_id]
  have key : ∀ {T : Scheme.{u}} (x : T ⟶ Q.scheme) (y : T ⟶ V.scheme), x ≫ m = y ≫ d →
      x ≫ Q.fst ≫ f.schemeMap = y ∧ x ≫ Q.snd = y := by
    intro T x y hxy
    constructor
    · rw [← hm₁, ← Category.assoc, hxy, Category.assoc, hd₁, Category.comp_id]
    · rw [← hm₂, ← Category.assoc, hxy, Category.assoc, hd₂, Category.comp_id]
  have sq : IsPullback g f.schemeMap m d := by
    refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => s.fst ≫ Q.fst) (fun s => ?_) (fun s => ?_)
      (fun s l h₁ h₂ => ?_)⟩⟩
    · obtain ⟨k₁, k₂⟩ := key _ _ s.condition
      apply SchemeFibreModel.hom_ext' Q
      · rw [Category.assoc, hg₁, Category.comp_id]
      · rw [Category.assoc, hg₂, k₂, Category.assoc, k₁]
    · rw [Category.assoc]
      exact (key _ _ s.condition).1
    · rw [← h₁, Category.assoc, hg₁, Category.comp_id]
  exact MorphismProperty.of_isPullback (P := @Etale) sq hm

private theorem preEtaleSite_space (X : SourceSpace.{u}) : PreEtaleSite (chartForget X) where
  etale f := chart_etale f
  faithful f g h := by
    rcases f with ⟨_, _⟩
    rcases g with ⟨_, _⟩
    have h' : _ = _ := h
    dsimp only [chartForget] at h'
    subst h'
    rfl
  full {V W W'} f g h hh := by
    have hh' : h ≫ f.schemeMap = g.schemeMap := hh
    have hc : represented.map h ≫ W'.map = W.map := by
      rw [← f.commutes, ← Category.assoc, ← Functor.map_comp, hh', g.commutes]
    refine ⟨⟨h, hc⟩, ?_, rfl⟩
    rcases f with ⟨_, _⟩
    rcases g with ⟨_, _⟩
    dsimp only at hh'
    subst hh'
    rfl
  lift V Z z hz := by
    have hz' : Etale (Y := V.scheme) z := hz
    exact ⟨⟨Z, represented.map (Y := V.scheme) z ≫ V.map, isRepresentablyEtale_comp _ V.etale⟩,
      Iso.refl _, ⟨z, rfl⟩, (Category.id_comp z).symm⟩

/-- The chart site of an algebraic space behaves like a small étale site. -/
private theorem etaleSite_space (X : SourceSpace.{u}) : EtaleSite (chartForget X)
    (smallEtaleTopology X) :=
  (preEtaleSite_space X).etaleSite

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u

section General
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}}
  {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

end General

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u v w t

section Abstract
variable {𝒜 : Type w} [Category.{v} 𝒜]

private theorem qcoh_isIso_of_cofan {I : Type t} {X X' : I → 𝒜} {c : Cofan X} {c' : Cofan X'}
    (hc : IsColimit c) (hc' : IsColimit c') (α : ∀ i, X i ⟶ X' i) (hα : ∀ i, IsIso (α i))
    (e : c.pt ⟶ c'.pt) (h : ∀ i, c.inj i ≫ e = α i ≫ c'.inj i) : IsIso e := by
  refine ⟨Cofan.IsColimit.desc hc' (fun i => inv (α i) ≫ c.inj i), ?_, ?_⟩
  · refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    rw [← Category.assoc, h, Category.assoc, Cofan.IsColimit.fac, IsIso.hom_inv_id_assoc,
      Category.comp_id]
  · refine Cofan.IsColimit.hom_ext hc' _ _ fun i => ?_
    rw [← Category.assoc, Cofan.IsColimit.fac, Category.assoc, h, IsIso.inv_hom_id_assoc,
      Category.comp_id]

variable [Abelian 𝒜]

private theorem qcoh_isIso₁ {S₁ S₂ : ShortComplex 𝒜} (φ : S₁ ⟶ S₂) (h₁ : S₁.Exact) (m₁ : Mono S₁.f)
    (m₂ : Mono S₂.f) (i₂ : IsIso φ.τ₂) (i₃ : Mono φ.τ₃) : IsIso φ.τ₁ := by
  have h0 : (S₂.f ≫ inv φ.τ₂) ≫ S₁.g = 0 := by
    rw [← cancel_mono φ.τ₃, Category.assoc, Category.assoc, ← φ.comm₂₃,
      IsIso.inv_hom_id_assoc, S₂.zero, zero_comp]
  refine ⟨h₁.lift _ h0, ?_, ?_⟩
  · rw [← cancel_mono S₁.f, Category.assoc, h₁.lift_f, ← Category.assoc, φ.comm₁₂,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono S₂.f, Category.assoc, φ.comm₁₂, ← Category.assoc, h₁.lift_f,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem qcoh_isIso₃ {S₁ S₂ : ShortComplex 𝒜} (φ : S₁ ⟶ S₂) (h₂ : S₂.Exact) (m₁ : Epi S₁.g)
    (m₂ : Epi S₂.g) (i₂ : IsIso φ.τ₂) (i₁ : Epi φ.τ₁) : IsIso φ.τ₃ := by
  have h0 : S₂.f ≫ (inv φ.τ₂ ≫ S₁.g) = 0 := by
    rw [← cancel_epi φ.τ₁, ← Category.assoc, φ.comm₁₂, Category.assoc,
      IsIso.hom_inv_id_assoc, S₁.zero, comp_zero]
  refine ⟨h₂.desc _ h0, ?_, ?_⟩
  · rw [← cancel_epi S₁.g, ← Category.assoc, ← φ.comm₂₃, Category.assoc, h₂.g_desc,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi S₂.g, ← Category.assoc, h₂.g_desc, Category.assoc, ← φ.comm₂₃,
      IsIso.inv_hom_id_assoc, Category.comp_id]

end Abstract

section BaseChange
variable {A B : CommRingCat.{u}} (ρ : A ⟶ B)

/-- The linear map attached to a semilinear map. -/
private def bcMap {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (φ : M ⟶ (ModuleCat.restrictScalars ρ.hom).obj N) :
    (ModuleCat.extendScalars ρ.hom).obj M ⟶ N :=
  ((ModuleCat.extendRestrictScalarsAdj ρ.hom).homEquiv M N).symm φ

private theorem bcMap_nat {M M' : ModuleCat.{u} A} {N N' : ModuleCat.{u} B}
    (φ : M ⟶ (ModuleCat.restrictScalars ρ.hom).obj N)
    (φ' : M' ⟶ (ModuleCat.restrictScalars ρ.hom).obj N') (a : M ⟶ M') (b : N ⟶ N')
    (h : φ ≫ (ModuleCat.restrictScalars ρ.hom).map b = a ≫ φ') :
    (ModuleCat.extendScalars ρ.hom).map a ≫ bcMap ρ φ' = bcMap ρ φ ≫ b := by
  unfold bcMap
  rw [← Adjunction.homEquiv_naturality_left_symm, ← h,
    Adjunction.homEquiv_naturality_right_symm]

variable {ρ}

/-- A semilinear map of short complexes. -/
private structure SemiSC (ρ : A ⟶ B) (S : ShortComplex (ModuleCat.{u} A))
    (S' : ShortComplex (ModuleCat.{u} B)) where
  φ₁ : S.X₁ ⟶ (ModuleCat.restrictScalars ρ.hom).obj S'.X₁
  φ₂ : S.X₂ ⟶ (ModuleCat.restrictScalars ρ.hom).obj S'.X₂
  φ₃ : S.X₃ ⟶ (ModuleCat.restrictScalars ρ.hom).obj S'.X₃
  h₁ : φ₁ ≫ (ModuleCat.restrictScalars ρ.hom).map S'.f = S.f ≫ φ₂
  h₂ : φ₂ ≫ (ModuleCat.restrictScalars ρ.hom).map S'.g = S.g ≫ φ₃

variable {S : ShortComplex (ModuleCat.{u} A)} {S' : ShortComplex (ModuleCat.{u} B)}

/-- The map of short complexes attached to a semilinear map. -/
private def SemiSC.hom (φ : SemiSC ρ S S') : S.map (ModuleCat.extendScalars ρ.hom) ⟶ S' where
  τ₁ := bcMap ρ φ.φ₁
  τ₂ := bcMap ρ φ.φ₂
  τ₃ := bcMap ρ φ.φ₃
  comm₁₂ := (bcMap_nat ρ _ _ _ _ φ.h₁).symm
  comm₂₃ := (bcMap_nat ρ _ _ _ _ φ.h₂).symm

private theorem qcoh_exact_extend {S : ShortComplex (ModuleCat.{u} A)} (hρ : ρ.hom.Flat) (h :
    S.Exact) :
    (S.map (ModuleCat.extendScalars.{u, u, u} ρ.hom)).Exact := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  have : (ModuleCat.extendScalars.{u, u, u} ρ.hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ.hom).isLeftAdjoint
  have : PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} ρ.hom) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _
  exact h.map _

private theorem SemiSC.bc₁ (φ : SemiSC ρ S S') (hρ : ρ.hom.Flat) (h : S.Exact) (m : Mono S.f)
    (m' : Mono S'.f) (i₂ : IsBC ρ φ.φ₂) (i₃ : IsBC ρ φ.φ₃) : IsBC ρ φ.φ₁ := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  have i₂' : IsIso (φ.hom.τ₂) := i₂
  have i₃' : IsIso (φ.hom.τ₃) := i₃
  have : (ModuleCat.extendScalars.{u, u, u} ρ.hom).PreservesMonomorphisms :=
    preservesMonomorphisms_of_preservesLimitsOfShape _
  exact qcoh_isIso₁ φ.hom (qcoh_exact_extend hρ h)
    (inferInstanceAs (Mono ((ModuleCat.extendScalars ρ.hom).map S.f))) m' i₂' inferInstance

private theorem SemiSC.bc₃ (φ : SemiSC ρ S S') (h : S'.Exact) (m : Epi S.g)
    (m' : Epi S'.g) (i₁ : IsBC ρ φ.φ₁) (i₂ : IsBC ρ φ.φ₂) : IsBC ρ φ.φ₃ := by
  have : (ModuleCat.extendScalars.{u, u, u} ρ.hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ.hom).isLeftAdjoint
  have i₂' : IsIso (φ.hom.τ₂) := i₂
  have i₃' : IsIso (φ.hom.τ₁) := i₁
  exact qcoh_isIso₃ φ.hom h
    (inferInstanceAs (Epi ((ModuleCat.extendScalars ρ.hom).map S.g))) m' i₂' inferInstance

private theorem SemiSC.bc₂ (φ : SemiSC ρ S S') (hρ : ρ.hom.Flat) (h : S.ShortExact) (h' :
    S'.ShortExact)
    (i₁ : IsBC ρ φ.φ₁) (i₃ : IsBC ρ φ.φ₃) : IsBC ρ φ.φ₂ := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  have : (ModuleCat.extendScalars.{u, u, u} ρ.hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ.hom).isLeftAdjoint
  have i₂' : IsIso (φ.hom.τ₁) := i₁
  have i₃' : IsIso (φ.hom.τ₃) := i₃
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ.hom (h.map_of_exact _) h'

/-- Base change commutes with direct sums. -/
private theorem isBC_cofan {I : Type t} {X : I → ModuleCat.{u} A} {X' : I → ModuleCat.{u} B}
    {c : Cofan X} {c' : Cofan X'} (hc : IsColimit c) (hc' : IsColimit c')
    (φ : ∀ i, X i ⟶ (ModuleCat.restrictScalars ρ.hom).obj (X' i))
    (e : c.pt ⟶ (ModuleCat.restrictScalars ρ.hom).obj c'.pt)
    (h : ∀ i, φ i ≫ (ModuleCat.restrictScalars ρ.hom).map (c'.inj i) = c.inj i ≫ e)
    (hφ : ∀ i, IsBC ρ (φ i)) : IsBC ρ e := by
  have : (ModuleCat.extendScalars.{u, u, u} ρ.hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ.hom).isLeftAdjoint
  exact qcoh_isIso_of_cofan (isColimitCofanMkObjOfIsColimit (ModuleCat.extendScalars ρ.hom) _ c.inj
    (hc.ofIsoColimit (Cofan.ext (Iso.refl _) (fun _ => Category.comp_id _)))) hc'
    (fun i => bcMap ρ (φ i)) hφ (bcMap ρ e)
    (fun i => bcMap_nat ρ _ _ _ _ (h i))

end BaseChange

end AllPerfectTestsYoneda

end

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u

section

variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}}
  {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}

variable (sch h𝒪) in
/-- Sections over `V` as a functor to modules. -/
private def mev (V : 𝒮) : SheafOfModules.{u} (strSheaf sch h𝒪) ⥤ ModuleCat.{u} Γ(sch.obj V, ⊤) :=
  SheafOfModules.evaluation (strSheaf sch h𝒪) (op V)

private theorem mrest_nat {G G' : SheafOfModules.{u} (strSheaf sch h𝒪)} (φ : G ⟶ G') {W V : 𝒮}
    (f : W ⟶ V) :
    mrest G f ≫ (ModuleCat.restrictScalars (Scheme.Γ.map (sch.map f).op).hom).map
      ((mev sch h𝒪 W).map φ) = (mev sch h𝒪 V).map φ ≫ mrest G' f :=
  φ.val.naturality f.op

private theorem flat_restr {W V : 𝒮} (hV : V ∈ affs sch) (hW : W ∈ affs sch) (f : W ⟶ V)
    (h : Etale (sch.map f)) : (Scheme.Γ.map (sch.map f).op).hom.Flat := by
  have : IsAffine (sch.obj V) := hV
  have : IsAffine (sch.obj W) := hW
  exact (sch.map f).flat_appTop

variable [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

private instance (V : 𝒮) : (mev sch h𝒪 V).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Restriction as a semilinear map of short complexes of sections. -/
private def restSemi (S : ShortComplex (SheafOfModules.{u} (strSheaf sch h𝒪))) {W V : 𝒮} (f : W ⟶
    V) :
    SemiSC (A := Γ(sch.obj V, ⊤)) (B := Γ(sch.obj W, ⊤)) (Scheme.Γ.map (sch.map f).op)
      (S.map (mev sch h𝒪 V)) (S.map (mev sch h𝒪 W)) where
  φ₁ := mrest S.X₁ f
  φ₂ := mrest S.X₂ f
  φ₃ := mrest S.X₃ f
  h₁ := mrest_nat S.f f
  h₂ := mrest_nat S.g f

private instance (V : 𝒮) : PreservesFiniteLimits (mev sch h𝒪 V) :=
  SheafOfModules.Finite.evaluationPreservesFiniteLimits (R := strSheaf sch h𝒪) (op V)

private theorem mev_mono (V : 𝒮) {F G : SheafOfModules.{u} (strSheaf sch h𝒪)} (φ : F ⟶ G) [Mono φ] :
    Mono ((mev sch h𝒪 V).map φ) := inferInstance

private theorem mev_exact (V : 𝒮) {S : ShortComplex (SheafOfModules.{u} (strSheaf sch h𝒪))}
    (h : S.Exact) (m : Mono S.f) : (S.map (mev sch h𝒪 V)).Exact :=
  h.map_of_mono_of_preservesKernel _ m inferInstance

open DerivedCategory in
private theorem qcoh_secMap_surjective {𝒪 : Sheaf 𝒯 RingCat.{u}}
    [IsGrothendieckAbelian.{u} (SheafOfModules.{u} 𝒪)] {B : Set 𝒮}
    {S : ShortComplex (SheafOfModules.{u} 𝒪)} (hS : S.ShortExact) (hG : HasCechCovers B S.X₁)
    {V : 𝒮} (hV : V ∈ B) (t : sec S.X₃ V) : ∃ s : sec S.X₂ V, (secMap S.g V).hom s = t := by
  let _ := HasDerivedCategory.standard (SheafOfModules.{u} 𝒪)
  obtain ⟨e, he⟩ := exists_freeAtEquiv 𝒪 V
  obtain ⟨f, rfl⟩ := (e _).surjective t
  have h0 : (singleFunctor (SheafOfModules.{u} 𝒪) 0).map f ≫ hS.singleδ = 0 :=
    cartan 𝒪 hG hV 1 one_pos _
  obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished
    ((singleFunctor (SheafOfModules.{u} 𝒪) 0).map f) h0
  obtain ⟨g, rfl⟩ := (singleFunctor (SheafOfModules.{u} 𝒪) 0).map_surjective g
  refine ⟨e _ g, ?_⟩
  rw [← he]
  congr 1
  apply (singleFunctor (SheafOfModules.{u} 𝒪) 0).map_injective
  rw [Functor.map_comp]
  exact hg.symm

variable [IsGrothendieckAbelian.{u} (SheafOfModules.{u} (strSheaf sch h𝒪))]

private theorem mev_epi (h : EtaleSite sch 𝒯) {S : ShortComplex (SheafOfModules.{u} (strSheaf sch
    h𝒪))}
    (hS : S.ShortExact) (hG : BC S.X₁) {V : 𝒮} (hV : V ∈ affs sch) :
    Epi ((mev sch h𝒪 V).map S.g) := by
  rw [ModuleCat.epi_iff_surjective]
  exact fun t => qcoh_secMap_surjective hS (hasCechCovers_of_BC h hG) hV t

private theorem BC_iso (h : EtaleSite sch 𝒯) {F G : SheafOfModules.{u} (strSheaf sch h𝒪)} (e : F ≅
    G)
    (hF : BC F) : BC G := by
  intro V W hV hW f
  have h1 : IsIso (bcMap (Scheme.Γ.map (sch.map f).op) (mrest F f)) := hF hV hW f
  have h2 := bcMap_nat (Scheme.Γ.map (sch.map f).op) _ _ _ _ (mrest_nat e.hom f)
  have h3 : IsIso (bcMap (Scheme.Γ.map (sch.map f).op) (mrest F f) ≫ (mev sch h𝒪 W).map e.hom) :=
    inferInstance
  rw [← h2] at h3
  exact IsIso.of_isIso_comp_left ((ModuleCat.extendScalars _).map ((mev sch h𝒪 V).map e.hom))
    (bcMap (Scheme.Γ.map (sch.map f).op) (mrest G f))

private theorem BC₁ (h : EtaleSite sch 𝒯) {S : ShortComplex (SheafOfModules.{u} (strSheaf sch h𝒪))}
    (hS : S.Exact) (m : Mono S.f) (h₂ : BC S.X₂) (h₃ : BC S.X₃) : BC S.X₁ := by
  intro V W hV hW f
  exact (restSemi S f).bc₁ (flat_restr hV hW f (h.etale f)) (mev_exact V hS m) (mev_mono V S.f)
    (mev_mono W S.f) (h₂ hV hW f) (h₃ hV hW f)

private theorem BC₃ (h : EtaleSite sch 𝒯) {S : ShortComplex (SheafOfModules.{u} (strSheaf sch h𝒪))}
    (hS : S.ShortExact) (h₁ : BC S.X₁) (h₂ : BC S.X₂) : BC S.X₃ := by
  intro V W hV hW f
  exact (restSemi S f).bc₃ (mev_exact W hS.exact hS.mono_f) (mev_epi h hS h₁ hV)
    (mev_epi h hS h₁ hW) (h₁ hV hW f) (h₂ hV hW f)

private theorem mev_shortExact (h : EtaleSite sch 𝒯)
    {S : ShortComplex (SheafOfModules.{u} (strSheaf sch h𝒪))}
    (hS : S.ShortExact) (hG : BC S.X₁) {V : 𝒮} (hV : V ∈ affs sch) :
    (S.map (mev sch h𝒪 V)).ShortExact where
  exact := mev_exact V hS.exact hS.mono_f
  mono_f := have := hS.mono_f; mev_mono V S.f
  epi_g := mev_epi h hS hG hV

private theorem BC₂ (h : EtaleSite sch 𝒯) {S : ShortComplex (SheafOfModules.{u} (strSheaf sch h𝒪))}
    (hS : S.ShortExact) (h₁ : BC S.X₁) (h₃ : BC S.X₃) : BC S.X₂ := by
  intro V W hV hW f
  exact (restSemi S f).bc₂ (flat_restr hV hW f (h.etale f)) (mev_shortExact h hS h₁ hV)
    (mev_shortExact h hS h₁ hW) (h₁ hV hW f) (h₃ hV hW f)

private theorem qcClosure_BC (h : EtaleSite sch 𝒯) : QCClosure (BC (sch := sch) (h𝒪 := h𝒪)) where
  iso := ⟨fun e hF => BC_iso h e hF⟩
  ker {F G} f hF hG := BC₁ h (S := ShortComplex.mk _ _ (kernel.condition f))
    (ShortComplex.exact_kernel f) (inferInstanceAs (Mono (kernel.ι f))) hF hG
  coker {F G} f hF hG := by
    have hK : BC (kernel f) := BC₁ h (S := ShortComplex.mk _ _ (kernel.condition f))
      (ShortComplex.exact_kernel f) (inferInstanceAs (Mono (kernel.ι f))) hF hG
    have h0 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
      rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, kernel.condition,
        zero_comp]
    have hS₁ : (ShortComplex.mk _ _ h0).ShortExact :=
      { exact := by
          let φ : ShortComplex.mk _ _ h0 ⟶ ShortComplex.mk _ _ (kernel.condition f) :=
            { τ₁ := 𝟙 _
              τ₂ := 𝟙 _
              τ₃ := Abelian.image.ι f
              comm₁₂ := by simp
              comm₂₃ := (Category.id_comp _).trans (Abelian.image.fac f).symm }
          have h1 : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
          have h2 : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
          have h3 : Mono φ.τ₃ := inferInstanceAs (Mono (Abelian.image.ι f))
          exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
            (ShortComplex.exact_kernel f)
        mono_f := inferInstanceAs (Mono (kernel.ι f))
        epi_g := inferInstanceAs (Epi (Abelian.factorThruImage f)) }
    have hI : BC (Abelian.image f) := BC₃ h hS₁ hK hF
    have hS₂ : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
        (kernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_kernel _
        mono_f := inferInstanceAs (Mono (kernel.ι _))
        epi_g := inferInstanceAs (Epi (cokernel.π f)) }
    intro V W hV hW a
    exact BC₃ h hS₂ hI hG hV hW a
  ext S hS h₁ h₃ := BC₂ h hS h₁ h₃

end

section

/-- Elements of a direct sum of modules are finite sums. -/
private theorem qcoh_exists_sum {R : Type u} [Ring R] {I : Type u} {X : I → ModuleCat.{u} R} {c :
    Cofan X}
    (hc : IsColimit c) (x : c.pt) :
    ∃ (T : Finset I) (r : ∀ i, X i), x = ∑ i ∈ T, (c.inj i).hom (r i) := by
  classical
  let N : Submodule R c.pt := ⨆ i, LinearMap.range (c.inj i).hom
  have h0 : ModuleCat.ofHom N.mkQ = 0 := by
    refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    ext y
    exact (Submodule.Quotient.mk_eq_zero N).2 (le_iSup (fun i => LinearMap.range (c.inj i).hom) i
      ⟨y, rfl⟩)
  have hx : x ∈ N := (Submodule.Quotient.mk_eq_zero N).1
    (congrArg (fun f : c.pt ⟶ ModuleCat.of R (c.pt ⧸ N) => f.hom x) h0)
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx
  choose r hr using hf
  exact ⟨f.support, r, Finset.sum_congr rfl fun i _ => (hr i).symm⟩

section Site
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {𝒯 : GrothendieckTopology 𝒮}
  {𝒪 : Sheaf 𝒯 RingCat.{u}}
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {I : Type u} (G : I → SheafOfModules.{u} 𝒪) [HasCoproduct G]

variable (𝒪) in
/-- The inclusion of sheaves of modules in presheaves of modules, as a right adjoint. -/
private abbrev gfR : SheafOfModules.{u} 𝒪 ⥤ PresheafOfModules.{u} 𝒪.obj :=
  SheafOfModules.forget 𝒪 ⋙ PresheafOfModules.restrictScalars (𝟙 𝒪.obj)

variable (𝒪) in
/-- The sheafification adjunction. -/
private abbrev gfAdj : PresheafOfModules.sheafification.{u} (R := 𝒪) (𝟙 𝒪.obj) ⊣ gfR 𝒪 :=
  PresheafOfModules.sheafificationAdjunction (𝟙 𝒪.obj)

/-- The comparison from the presheaf coproduct. -/
private def gfψ : (∐ fun i => (gfR 𝒪).obj (G i)) ⟶ (gfR 𝒪).obj (∐ G) :=
  Sigma.desc fun i => (gfR 𝒪).map (Sigma.ι G i)

private theorem gfψ_ι (i : I) : Sigma.ι (fun i => (gfR 𝒪).obj (G i)) i ≫ gfψ G =
    (gfR 𝒪).map (Sigma.ι G i) := by
  unfold gfψ
  exact Sigma.ι_comp_desc _ _

private theorem gfψ_isIso : IsIso (((gfAdj 𝒪).homEquiv _ _).symm (gfψ G)) := by
  refine qcoh_isIso_of_cofan (isColimitCofanMkObjOfIsColimit
    (PresheafOfModules.sheafification.{u} (R := 𝒪) (𝟙 𝒪.obj)) _ _
    (coproductIsCoproduct fun i => (gfR 𝒪).obj (G i))) (coproductIsCoproduct G)
    (fun i => (gfAdj 𝒪).counit.app (G i)) (fun i => inferInstance) _ fun i => ?_
  change (PresheafOfModules.sheafification.{u} (R := 𝒪) (𝟙 𝒪.obj)).map (Sigma.ι _ i) ≫ _ =
    _ ≫ Sigma.ι G i
  rw [← Adjunction.homEquiv_naturality_left_symm, gfψ_ι]
  exact ((gfAdj 𝒪).homEquiv_counit _ _ _).trans ((gfAdj 𝒪).counit.naturality _)

private theorem gfψ_locallySurjective :
    Presheaf.IsLocallySurjective 𝒯 ((PresheafOfModules.toPresheaf _).map (gfψ G)) := by
  have h := gfψ_isIso G
  have h1 : gfψ G = (gfAdj 𝒪).unit.app _ ≫
      (gfR 𝒪).map (((gfAdj 𝒪).homEquiv _ _).symm (gfψ G)) :=
    (((gfAdj 𝒪).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)).symm
  rw [h1, Functor.map_comp]
  have h2 : Presheaf.IsLocallySurjective 𝒯 ((PresheafOfModules.toPresheaf _).map
      ((gfAdj 𝒪).unit.app (∐ fun i => (gfR 𝒪).obj (G i)))) := by
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact (GrothendieckTopology.W_toSheafify 𝒯 _).isLocallySurjective
  exact Presheaf.isLocallySurjective_comp _ _ _

/-- Sections of a coproduct are locally finite sums of sections of the summands. -/
private theorem qcoh_locally_sum {V : 𝒮} (s : sec (∐ G) V) : ∃ S ∈ 𝒯 V, ∀ (W : 𝒮) (f : W ⟶ V), S f →
    ∃ (T : Finset I) (r : ∀ i, sec (G i) W),
      (rest (∐ G) f).hom s = ∑ i ∈ T, (secMap (Sigma.ι G i) W).hom (r i) := by
  have h := gfψ_locallySurjective G
  refine ⟨_, Presheaf.imageSieve_mem 𝒯 ((PresheafOfModules.toPresheaf _).map (gfψ G))
    (U := op V) s, ?_⟩
  rintro W f ⟨t, ht⟩
  obtain ⟨T, r, hr⟩ := qcoh_exists_sum (isColimitCofanMkObjOfIsColimit
    (PresheafOfModules.evaluation _ (op W)) _ _
    (coproductIsCoproduct fun i => (gfR 𝒪).obj (G i))) t
  refine ⟨T, r, ht.symm.trans ?_⟩
  rw [hr]
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  have h3 : (gfR 𝒪).map (Sigma.ι G i) = Sigma.ι (fun i => (gfR 𝒪).obj (G i)) i ≫ gfψ G :=
    (gfψ_ι G i).symm
  exact (congrArg (fun φ => (((PresheafOfModules.toPresheaf _).map φ).app (op W)).hom (r i))
    h3).symm

end Site

end

end AllPerfectTestsYoneda

end

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u v w

section Modules
variable {R : Type u} [Ring R] {I : Type u} {X : I → ModuleCat.{u} R} {P : ModuleCat.{u} R}
  (a : ∀ i, X i ⟶ P) (p : ∀ i, P ⟶ X i) (h1 : ∀ i, a i ≫ p i = 𝟙 _)
  (h2 : ∀ i j, i ≠ j → a i ≫ p j = 0)
include h1 h2

open Classical in
private theorem qcoh_proj_sum (T : Finset I) (r : ∀ i, X i) (i : I) :
    (p i).hom (∑ j ∈ T, (a j).hom (r j)) = if i ∈ T then r i else 0 := by
  rw [map_sum]
  have h : ∀ j, (p i).hom ((a j).hom (r j)) = if i = j then r i else 0 := by
    intro j
    split_ifs with hij
    · subst hij
      exact congrArg (fun f : X i ⟶ X i => f.hom (r i)) (h1 i)
    · exact congrArg (fun f : X j ⟶ X i => f.hom (r j)) (h2 j i (Ne.symm hij))
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_ite_eq]

private theorem qcoh_reproduce (T T' : Finset I) (hT : T ⊆ T') (r : ∀ i, X i) :
    ∑ i ∈ T', (a i).hom ((p i).hom (∑ j ∈ T, (a j).hom (r j))) = ∑ j ∈ T, (a j).hom (r j) := by
  classical
  symm
  refine (Finset.sum_congr rfl fun i hi => ?_).trans (Finset.sum_subset hT fun i _ hi => ?_)
  · rw [qcoh_proj_sum a p h1 h2, ite_eq_left hi]
  · rw [qcoh_proj_sum a p h1 h2, ite_eq_right hi, map_zero]

private theorem qcoh_isColimit (h3 : ∀ x : P, ∃ (T : Finset I) (r : ∀ i, X i), x = ∑ i ∈ T, (a
    i).hom (r i)) :
    Nonempty (IsColimit (Cofan.mk P a)) := by
  classical
  let d : ∐ X ⟶ P := Sigma.desc a
  have hd : ∀ i y, d.hom ((Sigma.ι X i).hom y) = (a i).hom y := fun i y =>
    congrArg (fun f : X i ⟶ P => f.hom y) (Sigma.ι_comp_desc a i)
  have hdT : ∀ (T : Finset I) (r : ∀ i, X i), d.hom (∑ i ∈ T, (Sigma.ι X i).hom (r i)) =
      ∑ i ∈ T, (a i).hom (r i) := fun T r => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hd i _
  have : IsIso d := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · refine (injective_iff_map_eq_zero d.hom).2 fun x hx => ?_
      obtain ⟨T, r, rfl⟩ := qcoh_exists_sum (coproductIsCoproduct X) x
      change d.hom (∑ i ∈ T, (Sigma.ι X i).hom (r i)) = 0 at hx
      rw [hdT] at hx
      refine Finset.sum_eq_zero fun i hi => ?_
      have h := qcoh_proj_sum a p h1 h2 T r i
      rw [hx, map_zero, ite_eq_left hi] at h
      rw [← h, map_zero]
    · intro x
      obtain ⟨T, r, rfl⟩ := h3 x
      exact ⟨_, hdT T r⟩
  have : IsIso ((coproductIsCoproduct X).desc (Cofan.mk P a)) := this
  exact ⟨IsColimit.ofPointIso (coproductIsCoproduct X)⟩

end Modules

section Proj
variable {𝒜 : Type w} [Category.{v} 𝒜] [HasZeroMorphisms 𝒜] {I : Type u} (G : I → 𝒜)
  [HasCoproduct G]

open Classical in
/-- The projections of a coproduct. -/
private def sigmaProj (i : I) : ∐ G ⟶ G i :=
  Sigma.desc fun j => if h : j = i then eqToHom (congrArg G h) else 0

private theorem ι_sigmaProj (i : I) : Sigma.ι G i ≫ sigmaProj G i = 𝟙 _ := by
  unfold sigmaProj
  rw [Sigma.ι_comp_desc, dite_eq_left rfl, eqToHom_refl]

private theorem ι_sigmaProj_ne (i j : I) (h : i ≠ j) : Sigma.ι G i ≫ sigmaProj G j = 0 := by
  unfold sigmaProj
  rw [Sigma.ι_comp_desc, dite_eq_right h]

end Proj

variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}}
  {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

private theorem qcoh_sec_ext (h : EtaleSite sch 𝒯) (F : SheafOfModules.{u} (strSheaf sch h𝒪)) {V :
    𝒮}
    (s t : sec F V) (hst : ∀ x : sch.obj V, ∃ (W : 𝒮) (f : W ⟶ V),
      (rest F f).hom s = (rest F f).hom t ∧ x ∈ Set.range (sch.map f)) : s = t := by
  have h1 : Presheaf.equalizerSieve (F := F.val.presheaf) (X := op V) s t ∈ 𝒯 V :=
    (h.cover V _).2 hst
  have h2 := (((isSheaf_iff_isSheaf_of_type _ _).1
    (Presheaf.isSheaf_comp_of_isSheaf 𝒯 F.val.presheaf (forget _) F.isSheaf)) _ h1).isSeparatedFor
  exact h2.ext fun W f hf => hf

private theorem qcoh_rest_secMap {F G : SheafOfModules.{u} (strSheaf sch h𝒪)} (φ : F ⟶ G) {W V : 𝒮}
    (f : W ⟶ V) (s : sec F V) :
    (rest G f).hom ((secMap φ V).hom s) = (secMap φ W).hom ((rest F f).hom s) :=
  (congrArg (fun a => a.hom s)
    (((SheafOfModules.toSheaf (strSheaf sch h𝒪)).map φ).hom.naturality f.op)).symm

private theorem qcoh_open (h : EtaleSite sch 𝒯) {W V : 𝒮} (f : W ⟶ V) :
    IsOpen (Set.range (sch.map f)) := by
  have := h.etale f
  exact (sch.map f).isOpenMap.isOpen_range

/-- Every section of a coproduct over an affine object is a finite sum. -/
private theorem qcoh_sum (h : EtaleSite sch 𝒯) {I : Type u} (G : I → SheafOfModules.{u} (strSheaf
    sch h𝒪))
    [HasCoproduct G] {V : 𝒮} (hV : V ∈ affs sch) (s : sec (∐ G) V) :
    ∃ (T : Finset I) (r : ∀ i, sec (G i) V), s = ∑ i ∈ T, (secMap (Sigma.ι G i) V).hom (r i) := by
  classical
  have : IsAffine (sch.obj V) := hV
  obtain ⟨S, hS, hS'⟩ := qcoh_locally_sum G s
  choose W f hf hx using (h.cover V S).1 hS
  choose T r hr using fun x => hS' (W x) (f x) (hf x)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => Set.range (sch.map (f x)))
    fun x => (qcoh_open h (f x)).mem_nhds (hx x)
  refine ⟨t.biUnion T, fun i => (secMap (sigmaProj G i) V).hom s, qcoh_sec_ext h _ _ _ fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht.symm ▸ Set.mem_univ x :
    x ∈ ⋃ x ∈ t, Set.range (sch.map (f x)))
  refine ⟨W y, f y, ?_, hxy⟩
  rw [map_sum]
  simp only [qcoh_rest_secMap]
  rw [hr y]
  exact (qcoh_reproduce (fun i => (mev sch h𝒪 (W y)).map (Sigma.ι G i))
    (fun i => (mev sch h𝒪 (W y)).map (sigmaProj G i))
    (fun i => by rw [← Functor.map_comp, ι_sigmaProj, CategoryTheory.Functor.map_id])
    (fun i j hij => by rw [← Functor.map_comp, ι_sigmaProj_ne G i j hij, Functor.map_zero])
    (T y) _ (Finset.subset_biUnion_of_mem T hy) (r y)).symm

variable [IsGrothendieckAbelian.{u} (SheafOfModules.{u} (strSheaf sch h𝒪))]
attribute [local instance high] hasCoproduct_sheaf

private theorem BC_sigma (h : EtaleSite sch 𝒯) (I : Type u)
    (G : I → SheafOfModules.{u} (strSheaf sch h𝒪)) (hG : ∀ i, BC (G i)) :
    BC (∐ G) ∧ ∀ V ∈ affs sch, ∀ s : sec (∐ G) V, ∃ (T : Finset I) (r : ∀ i, sec (G i) V),
      s = ∑ i ∈ T, (secMap (Sigma.ι G i) V).hom (r i) := by
  refine ⟨?_, fun V hV s => qcoh_sum h G hV s⟩
  have key : ∀ V ∈ affs sch, Nonempty (IsColimit (Cofan.mk ((mev sch h𝒪 V).obj (∐ G))
      fun i => (mev sch h𝒪 V).map (Sigma.ι G i))) := fun V hV =>
    qcoh_isColimit _ (fun i => (mev sch h𝒪 V).map (sigmaProj G i))
      (fun i => by rw [← Functor.map_comp, ι_sigmaProj, CategoryTheory.Functor.map_id])
      (fun i j hij => by rw [← Functor.map_comp, ι_sigmaProj_ne G i j hij, Functor.map_zero])
      (fun s => qcoh_sum h G hV s)
  intro V W hV hW f
  obtain ⟨c⟩ := key V hV
  obtain ⟨c'⟩ := key W hW
  exact isBC_cofan c c' (fun i => mrest (G i) f) (mrest (∐ G) f)
    (fun i => mrest_nat (Sigma.ι G i) f) (fun i => hG i hV hW f)

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u t

section General
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}}
  {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance high] hasCoproduct_sheaf

private theorem acyclicFamily [IsGrothendieckAbelian.{u} (SheafOfModules.{u} (strSheaf sch h𝒪))]
    [HasDerivedCategory.{t} (SheafOfModules.{u} (strSheaf sch h𝒪))] (h : EtaleSite sch 𝒯) :
    AcyclicFamily (fun V : affs sch => freeAt (strSheaf sch h𝒪) V.1)
      (BC (sch := sch) (h𝒪 := h𝒪)) where
  separating := separating_affs h
  vanish V _ hG n hn f := cartan _ (hasCechCovers_of_BC h hG) V.2 n hn f
end General

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
universe u

section Generic
variable {k : Type (u + 1)} [CommRing k] {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
  [Linear k 𝒞]

/-- Inclusions of full DG subcategories. -/
private def fullIncl {p q : CochainComplex 𝒞 ℤ → Prop} (h : ∀ K, p K → q K) :
    fullDG k p ⟶ fullDG k q where
  obj K := ⟨K.obj, h _ K.property⟩
  map _ _ := 𝟙 _

private theorem restrict_yoneda_eq {p q : CochainComplex 𝒞 ℤ → Prop} (h : ∀ K, p K → q K)
    (E : fullDG k q) :
    restrictModule (fullIncl (k := k) h) ((dgYoneda k).obj E) = yon (k := k) p E.obj := by
  refine congrArg DGFunctor.mk (EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => ?_)
  rw [eqToHom_refl, Category.comp_id]
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  change (dgPrecomp k E (Y := (⟨X.unop.obj, h _ X.unop.property⟩ : fullDG k q))
      (Z := (⟨Y.unop.obj, h _ Y.unop.property⟩ : fullDG k q)) n a) =
    dgPrecomp k E.obj (Y := X.unop.obj) (Z := Y.unop.obj) n a
  refine CochainComplex.HomComplex.Cochain.ext _ _ fun i j hij => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
  let X' : fullDG k q := ⟨X.unop.obj, h _ X.unop.property⟩
  let Y' : fullDG k q := ⟨Y.unop.obj, h _ Y.unop.property⟩
  refine (dgPrecomp_v k E (Y := X') (Z := Y') a i j hij b).trans
    (Eq.trans ?_ (dgPrecomp_v k E.obj (Y := X.unop.obj) (Z := Y.unop.obj) a i j hij b).symm)
  exact DGFullSubcategory.dgComp_eq k (X := Y') (Y := X') (Z := E) (p := n) (q := i) (n := j)
    a b (by omega)
end Generic

attribute [local instance] HasDerivedCategory.standard

private theorem hasCoproduct_complex {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
    [IsGrothendieckAbelian.{u} 𝒞] (I : Type u) (K : I → CochainComplex 𝒞 ℤ) :
    HasCoproduct K := inferInstance

/-- Coproducts of complexes of sheaves of modules. -/
private theorem hasCoproduct_modules [SourceTheory.{u}] (X : SourceSpace.{u})
    [IsGrothendieckAbelian.{u} (Modules X)] (I : Type u)
    (K : I → CochainComplex (Modules X) ℤ) : HasCoproduct K := hasCoproduct_complex I K

attribute [local instance high] hasCoproduct_modules

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  {X : SourceSpace.{u}} {A : CommRingCat.{u}}
  {π : X.sheaf ⟶ represented.obj (Spec A)} (S : ScalarLinearitySource A π)

/-- The perfect K-injective complexes. -/
private def perfP (K : CochainComplex (Modules X) ℤ) : Prop :=
  K.IsKInjective ∧ IsSourcePerfect O L J R (DerivedCategory.Q.obj K)

/-- The literal test module of a quasi-coherent K-injective complex is the abstract one. -/
private theorem allPerfectTestsYoneda_eq (E : qcohDGCategory O L J R S) :
    letI := S.linear
    allPerfectTestsYoneda O L J R S E =
      yon (k := LargeScalar A) (perfP O L J R) (show CochainComplex (Modules X) ℤ from E.obj) :=
  letI := S.linear
  restrict_yoneda_eq (k := LargeScalar A) (𝒞 := Modules X) (p := perfP O L J R)
    (fun _ hK => ⟨hK.1, sourcePerfect_quasiCoherent O L J R hK.2⟩) E

/-- The geometric input: closure of quasi-coherent complexes, shifts of perfect complexes and
compactness of perfect complexes against quasi-coherent ones. -/
private structure GeometricInput (X : SourceSpace.{u}) [IsGrothendieckAbelian.{u} (Modules X)] :
    Prop where
  localizing : Localizing.{u} (fun K : CochainComplex (Modules X) ℤ =>
    IsSourceQuasiCoherent O L J R (DerivedCategory.Q.obj K))
  shift : ∀ (K : CochainComplex (Modules X) ℤ) (n : ℤ), perfP O L J R K → perfP O L J R (K⟦n⟧)
  compact : ∀ P : CochainComplex (Modules X) ℤ, perfP O L J R P →
    ∀ (I : Type u) (K : I → CochainComplex (Modules X) ℤ),
      (∀ a, IsSourceQuasiCoherent O L J R (DerivedCategory.Q.obj (K a))) →
      ∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (∐ K),
        ∃ (s : Finset I) (h : ∀ a, DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj (K a)),
          f = ∑ a ∈ s, h a ≫ DerivedCategory.Q.map (Sigma.ι K a)

private theorem exists_iso_of_geometricInput [IsGrothendieckAbelian.{u} (Modules X)]
    (hX : GeometricInput O L J R X)
    {ι : Type u} (rep : ι → perfectDGCategory O L J R S)
    (hrep : ∀ x : perfectDGCategory O L J R S, ∃ i, Nonempty
      (DGHomotopyCategory.of (LargeScalar A) (rep i) ≅ DGHomotopyCategory.of (LargeScalar A) x))
    (U : RestrictionModel (perfectIntoQCoh O L J R S))
    (Q : CofibrantReplacement (qcohDGCategory O L J R S))
    (P : YonedaReplacementDiagram O L J R S U Q)
    (M : DGDerivedModules (LargeScalar A) (perfectDGCategory O L J R S))
    (hM : HasSmallCohomology O L J R S M) :
    ∃ x : Q.category, Nonempty (DGHomotopyCategory.of (LargeScalar A) (P.functor.obj x) ≅
      DGHomotopyCategory.of (LargeScalar A) M) := by
  rw [SmallEssentialImageReduction.exists_iso_iff O L J R S U Q P M]
  let := S.linear
  obtain ⟨E, hE, hW, f, hf⟩ := exists_quasiIso_yon (k := LargeScalar A) (𝒞 := Modules X)
    (p := perfP O L J R) (fun K hK => hK.1) hX.shift hX.localizing
    (fun K hK => sourcePerfect_quasiCoherent O L J R hK.2) hX.compact rep hrep M.obj M.property hM
  refine ⟨⟨E, hE, hW⟩, ?_⟩
  rw [allPerfectTestsYoneda_eq O L J R S ⟨E, hE, hW⟩]
  exact ⟨f, hf⟩

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open CochainComplex.HomComplex
universe u

attribute [local instance] HasDerivedCategory.standard

section Homotopy
variable {k : Type (u + 1)} [CommRing k] {𝒜 : Type (u + 1)} [Category.{u + 1} 𝒜]
  [Abelian 𝒜] [Linear k 𝒜] {p : CochainComplex 𝒜 ℤ → Prop}

private theorem ofHom_mem {X Y : CochainComplex 𝒜 ℤ} (f : X ⟶ Y) :
    Cochain.ofHom f ∈ dgCycles k X Y := by
  rw [mem_dgCycles, dgDifferential_linearHomComplex]
  exact δ_ofHom f

private def hcl {X Y : DGFullSubcategory p} (f : X.obj ⟶ Y.obj) :
    DGHomotopyCategory.of k X ⟶ DGHomotopyCategory.of k Y :=
  DGHomotopyCategory.homOf k (Cochain.ofHom f)
    ((DGFullSubcategory.mem_dgCycles_iff (R := k)).2 (ofHom_mem (k := k) f))

private theorem hcl_comp {X Y : DGFullSubcategory p} (f : X.obj ⟶ Y.obj)
    (g : Y.obj ⟶ X.obj) (h : Homotopy (f ≫ g) (𝟙 _)) :
    hcl (k := k) (X := X) (Y := Y) f ≫ hcl g = 𝟙 _ := by
  unfold hcl
  rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
    DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]
  refine ⟨Cochain.ofHomotopy h, ?_⟩
  rw [dgCompZero_def, DGFullSubcategory.dgDifferential_eq, DGFullSubcategory.dgComp_eq,
    DGFullSubcategory.dgId_eq, dgDifferential_linearHomComplex, dgComp_linearHomComplex,
    dgId_linearHomComplex]
  simpa only [zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_comp] using! δ_ofHomotopy h

/-- K-injective complexes isomorphic in the derived category are isomorphic in the DG homotopy
category. -/
private theorem nonempty_iso_of_derived (X Y : DGFullSubcategory p) [X.obj.IsKInjective]
    [Y.obj.IsKInjective] (e : DerivedCategory.Q.obj X.obj ≅ DerivedCategory.Q.obj Y.obj) :
    Nonempty (DGHomotopyCategory.of k X ≅ DGHomotopyCategory.of k Y) := by
  let a := DerivedCategory.quotientCompQhIso 𝒜
  let b := a.app X.obj ≪≫ e ≪≫ (a.app Y.obj).symm
  let Q := HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)
  obtain ⟨f, hf⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj X.obj) Y.obj).2 b.hom
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj Y.obj) X.obj).2 b.inv
  have h : HomotopyEquiv X.obj Y.obj := HomotopyCategory.homotopyEquivOfIso ⟨f, g, by
      apply (CochainComplex.IsKInjective.Qh_map_bijective _ X.obj).1
      rw [Functor.map_comp, hf, hg, b.hom_inv_id, DerivedCategory.Qh.map_id]
      rfl, by
      apply (CochainComplex.IsKInjective.Qh_map_bijective _ Y.obj).1
      rw [Functor.map_comp, hf, hg, b.inv_hom_id, DerivedCategory.Qh.map_id]
      rfl⟩
  exact ⟨⟨hcl h.hom, hcl h.inv, hcl_comp _ _ h.homotopyHomInvId,
    hcl_comp _ _ h.homotopyInvHomId⟩⟩

end Homotopy

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
  (S : ScalarLinearitySource T.ring (affineProperProjection D T))

/-- A `u`-small set of representatives of the perfect tests up to homotopy equivalence. -/
private theorem representatives_perf : ∃ (ι : Type u) (rep : ι → perfectDGCategory O L J R S),
    ∀ E : perfectDGCategory O L J R S, ∃ i : ι, Nonempty
      (DGHomotopyCategory.of (LargeScalar T.ring) (rep i) ≅
        DGHomotopyCategory.of (LargeScalar T.ring) E) := by
  let Qf : perfectDGCategory O L J R S → Derived (familySpace D T.test) :=
    fun E => DerivedCategory.Q.obj E.obj
  have := essentiallySmall_sourcePerfect O L J R D T
  have : ObjectProperty.EssentiallySmall.{u} (.ofObj Qf) :=
    ObjectProperty.EssentiallySmall.of_le (Q := fun E => IsSourcePerfect O L J R E)
      (by rintro _ ⟨E⟩; exact E.property.2)
  obtain ⟨P, hP, hsub, hcov⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{u} (.ofObj Qf)
  have pick (q : Subtype P) : ∃ E, Qf E = q.val := by
    rcases q with ⟨Y, hY⟩
    obtain ⟨E⟩ := hsub _ hY
    exact ⟨E, rfl⟩
  choose rep hr using pick
  let e := equivShrink.{u} (Subtype P)
  refine ⟨_, rep ∘ e.symm, fun E => ?_⟩
  obtain ⟨Y, hY, ⟨i⟩⟩ := hcov _ ⟨E⟩
  let := S.linear
  let E' := rep (e.symm (e ⟨Y, hY⟩))
  have h1 : E'.obj.IsKInjective := E'.property.1
  have h2 : E.obj.IsKInjective := E.property.1
  refine ⟨e ⟨Y, hY⟩, nonempty_iso_of_derived (k := LargeScalar T.ring)
    (p := perfectProperty O L J R S) E' E ?_⟩
  change Qf E' ≅ Qf E
  exact eqToIso (by simp only [E', e.symm_apply_apply, hr]) ≪≫ i.symm

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u t

section Abstract
variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞]

/-- `P` has bounded cohomological dimension and is compact, against the objects of `𝒬`. -/
private structure Good (𝒬 : ObjectProperty 𝒞) (P : DerivedCategory 𝒞) : Prop where
  bound : ∃ N : ℤ, ∀ G : 𝒞, 𝒬 G → ∀ n : ℤ, N < n →
    ∀ f : P ⟶ ((singleFunctor 𝒞 0).obj G)⟦n⟧, f = 0
  compact : ∀ (A : Type u) (G : A → 𝒞), (∀ a, 𝒬 (G a)) → ∀ (n : ℤ)
    (f : P ⟶ ((singleFunctor 𝒞 0).obj (∐ G))⟦n⟧), ∃ (s : Finset A)
      (h : ∀ a, P ⟶ ((singleFunctor 𝒞 0).obj (G a))⟦n⟧),
      f = ∑ a ∈ s, h a ≫ ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧'

/-- A finite natural resolution of the identity functor by retracts of the functors `T v`. -/
private def FiniteResolution {ν : Type*} (T : ν → 𝒞 ⥤ 𝒞) : Prop :=
  ∃ (d : ℕ) (Z C : ℕ → 𝒞 ⥤ 𝒞) (i : ∀ n, Z n ⟶ C n) (p : ∀ n, C n ⟶ Z (n + 1))
    (w : ∀ n G, (i n).app G ≫ (p n).app G = 0),
    (∀ n, (Z n).Additive ∧ (C n).Additive) ∧
    (∀ n G, (ShortComplex.mk _ _ (w n G)).ShortExact) ∧ Nonempty (Z 0 ≅ 𝟭 𝒞) ∧
    (∀ G, IsZero ((Z (d + 1)).obj G)) ∧ ∀ n, ∃ v : ν, Nonempty (Retract (C n) (T v))

end Abstract

section Resolution
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasBinaryProducts 𝒮]

/-- The functor with sections `G(V ⨯ W)` over `W`. -/
private def prodPush (V : 𝒮) : SheafOfModules.{u} (strSheaf sch h𝒪) ⥤ SheafOfModules.{u} (strSheaf
    sch h𝒪) :=
  SheafOfModules.pushforward.{u} (𝟙 ((strSheaf sch h𝒪).over V)) ⋙
    SheafOfModules.pushforward.{u} (SheafOfModules.pushforwardOver V)

end Resolution

section Space
attribute [local instance] HasDerivedCategory.standard
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  {X : SourceSpace.{u}}

private theorem hasCoproduct_modX [IsGrothendieckAbelian.{u} (Modules X)] {I : Type u}
    (G : I → Modules X) : HasCoproduct G := hasCoproduct_gab G

attribute [local instance high] hasCoproduct_modX

/-- Quasi-coherent sheaves of modules on the chart site. -/
private def BCX : ObjectProperty (Modules X) := BC (sch := chartForget X) (h𝒪 := SiteSource.isSheaf)

/-- Quasi-coherent sheaves of modules on the étale site of a scheme. -/
private def BCS (S : Scheme.{u}) : ObjectProperty (EtaleModules O S) :=
  BC (sch := Scheme.Etale.forget S ⋙ Over.forget S) (h𝒪 := (O S).isSheaf)

/-- The functor with sections `G(V ×_X W)` over a chart `W`. -/
private def prodPushX [HasBinaryProducts (EtaleChart X)] (V : EtaleChart X) : Modules X ⥤ Modules
    X :=
  prodPush (sch := chartForget X) (h𝒪 := SiteSource.isSheaf) V

end Space

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe v u₁ u₂ v₁ v₂ u

section PushAdd
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

private instance pushforward_additive : (SheafOfModules.pushforward.{v} φ).Additive where
  map_add {M N f g} := by
    ext X x
    rfl
end PushAdd

section Resolution
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasBinaryProducts 𝒮]

private instance prodPush_additive' (V : 𝒮) : (prodPush (sch := sch) (h𝒪 := h𝒪) V).Additive := by
  unfold prodPush
  infer_instance

end Resolution

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits

section RetractCech
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]

/-- A retract of an additive functor is additive. -/
private theorem additive_of_retract {C T : 𝒞 ⥤ 𝒟} [T.Additive] (h : Retract C T) : C.Additive where
  map_add {X Y f g} := by
    have key : ∀ k : X ⟶ Y, C.map k = h.i.app X ≫ T.map k ≫ h.r.app Y := by
      intro k
      have hr : h.i.app Y ≫ h.r.app Y = 𝟙 _ := by
        simp
      rw [← Category.assoc, ← h.i.naturality, Category.assoc, hr, Category.comp_id]
    rw [key, key, key, T.map_add, Preadditive.add_comp, Preadditive.comp_add]

variable [HasEqualizers 𝒟]

/-- The image of an idempotent natural endomorphism, as the kernel of `1 - e`. -/
private def idemImage (T : 𝒞 ⥤ 𝒟) (e : T ⟶ T) : 𝒞 ⥤ 𝒟 := kernel (𝟙 T - e)

/-- The image of an idempotent is a retract. -/
private def idemImageRetract (T : 𝒞 ⥤ 𝒟) (e : T ⟶ T) (he : e ≫ e = e) :
    Retract (idemImage T e) T where
  i := kernel.ι (𝟙 T - e)
  r := kernel.lift (𝟙 T - e) e (by rw [Preadditive.comp_sub, he, Category.comp_id, sub_self])
  retract := by
    change kernel.ι _ ≫ kernel.lift _ _ _ = 𝟙 (kernel _)
    apply equalizer.hom_ext
    rw [Category.assoc, kernel.lift_ι, Category.id_comp]
    have h0 := kernel.condition (𝟙 T - e)
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h0
    exact h0.symm

private theorem idemImage_additive (T : 𝒞 ⥤ 𝒟) [T.Additive] (e : T ⟶ T) (he : e ≫ e = e) :
    (idemImage T e).Additive := additive_of_retract (idemImageRetract T e he)

end RetractCech

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite DerivedCategory
universe u t

section ResCech
variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞]

/-- The kernel of a natural transformation, computed pointwise. -/
@[simps]
private def kerFunCech {A B : 𝒞 ⥤ 𝒞} (δ : A ⟶ B) : 𝒞 ⥤ 𝒞 where
  obj G := kernel (δ.app G)
  map {G H} f := kernel.lift _ (kernel.ι _ ≫ A.map f) (by
    rw [Category.assoc, δ.naturality, ← Category.assoc, kernel.condition, zero_comp])
  map_id G := by apply equalizer.hom_ext; simp
  map_comp f g := by apply equalizer.hom_ext; simp

/-- The inclusion of the pointwise kernel. -/
@[simps]
private def kerιCech {A B : 𝒞 ⥤ 𝒞} (δ : A ⟶ B) : kerFunCech δ ⟶ A where
  app G := kernel.ι (δ.app G)
  naturality G H f := by simp

omit [IsGrothendieckAbelian.{u} 𝒞] [HasDerivedCategory.{t} 𝒞] in
private theorem kerFunCech_additive {A B : 𝒞 ⥤ 𝒞} [A.Additive] (δ : A ⟶ B) : (kerFunCech δ).Additive
    where
  map_add {G H f g} := by
    apply equalizer.hom_ext
    simp [A.map_add]

variable (C : ℕ → 𝒞 ⥤ 𝒞) (δ : ∀ n, C n ⟶ C (n + 1)) (ε : 𝟭 𝒞 ⟶ C 0)

/-- The cycle functors of the resolution. -/
private def resZCech : ℕ → 𝒞 ⥤ 𝒞
  | 0 => 𝟭 𝒞
  | m + 1 => kerFunCech (δ (m + 1))

/-- Inclusion of the cycles. -/
private def resICech : ∀ n, resZCech C δ n ⟶ C n
  | 0 => ε
  | m + 1 => kerιCech (δ (m + 1))

/-- Projection onto the next cycles. -/
@[simps]
private def resPCech (hδ : ∀ n G, (δ n).app G ≫ (δ (n + 1)).app G = 0) (n : ℕ) :
    C n ⟶ resZCech C δ (n + 1) where
  app G := kernel.lift ((δ (n + 1)).app G) ((δ n).app G) (hδ n G)
  naturality G H f := by
    change _ ≫ kernel.lift _ _ _ = kernel.lift _ _ _ ≫ (kerFunCech (δ (n + 1))).map f
    apply equalizer.hom_ext
    simp [(δ n).naturality]

omit [IsGrothendieckAbelian.{u} 𝒞] [HasDerivedCategory.{t} 𝒞] in
private theorem finiteResolution_of_exactCech {ν : Type*} {T : ν → 𝒞 ⥤ 𝒞} (d : ℕ) [∀ n, (C
    n).Additive]
    (hε : ∀ G, ε.app G ≫ (δ 0).app G = 0) (hδ : ∀ n G, (δ n).app G ≫ (δ (n + 1)).app G = 0)
    (hmono : ∀ G, Mono (ε.app G))
    (hex0 : ∀ G, (ShortComplex.mk _ _ (hε G)).Exact)
    (hex : ∀ n G, (ShortComplex.mk _ _ (hδ n G)).Exact)
    (hzero : ∀ n G, d < n → IsZero ((C n).obj G))
    (hret : ∀ n, ∃ v, Nonempty (Retract (C n) (T v))) :
    FiniteResolution T := by
  have w : ∀ n G, (resICech C δ ε n).app G ≫ (resPCech C δ hδ n).app G = 0 := by
    intro n G
    apply equalizer.hom_ext
    cases n with
    | zero => simpa [resICech] using hε G
    | succ m => simp [resICech]
  refine ⟨d, resZCech C δ, C, resICech C δ ε, resPCech C δ hδ, w, ?_, ?_, ⟨Iso.refl _⟩, ?_, hret⟩
  · intro n
    refine ⟨?_, inferInstance⟩
    cases n with
    | zero => change (𝟭 𝒞).Additive; infer_instance
    | succ m => exact kerFunCech_additive _
  · intro n G
    have hepi : Epi ((resPCech C δ hδ n).app G) :=
      (ShortComplex.exact_iff_epi_kernel_lift _).1 (hex n G)
    cases n with
    | zero =>
      have hm := hmono G
      refine { exact := ?_, mono_f := hm, epi_g := hepi }
      let φ : ShortComplex.mk _ _ (w 0 G) ⟶ ShortComplex.mk _ _ (hε G) :=
        { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι _
          comm₁₂ := by simp [resICech]
          comm₂₃ := by simp }
      have : Mono φ.τ₃ := by dsimp [φ]; infer_instance
      have : Epi φ.τ₁ := by dsimp [φ]; infer_instance
      have : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (hex0 G)
    | succ m =>
      have hm : Mono ((resICech C δ ε (m + 1)).app G) := by
        dsimp [resICech, kerιCech]; infer_instance
      refine { exact := ?_, mono_f := hm, epi_g := hepi }
      let φ : ShortComplex.mk _ _ (w (m + 1) G) ⟶
          ShortComplex.mk _ _ (kernel.condition ((δ (m + 1)).app G)) :=
        { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι _
          comm₁₂ := by simp [resICech]
          comm₂₃ := by simp }
      have : Mono φ.τ₃ := by dsimp [φ]; infer_instance
      have : Epi φ.τ₁ := by dsimp [φ]; infer_instance
      have : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
        (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
  · intro G
    exact IsZero.of_mono (kernel.ι ((δ (d + 1)).app G)) (hzero (d + 1) G (by omega))

end ResCech

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u

section

section ResolutionCech
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasBinaryProducts 𝒮]

/-- Restriction `G(W) → G(V ⨯ W)`, the unit of the adjunction defining `prodPush`. -/
private def prodPushUnitCech (V : 𝒮) : 𝟭 _ ⟶ prodPush (sch := sch) (h𝒪 := h𝒪) V :=
  (SheafOfModules.overPushforwardOverAdj V).unit

private theorem prodPushUnitCech_app_val_app (V : 𝒮) (G : SheafOfModules.{u} (strSheaf sch h𝒪)) (W :
    𝒮)
    (s : G.val.obj (op W)) :
    ((prodPushUnitCech V).app G).val.app (op W) s =
      G.val.map ((Over.forgetAdjStar V).counit.app W).op s :=
  SheafOfModules.pushforwardPushforwardAdj_unit_app_val_app _ _ _ _ _ G (op W) s

private theorem forgetAdjStar_counit_Cech (V W : 𝒮) :
    (Over.forgetAdjStar V).counit.app W = (prod.snd : V ⨯ W ⟶ W) := by
  simp

/-- With `hcov`, restriction to `U ⨯ W` is a monomorphism. -/
private theorem mono_prodPushUnitCech (U : 𝒮)
    (hcov : ∀ W : 𝒮, Sieve.generate (Presieve.singleton (prod.fst : W ⨯ U ⟶ W)) ∈ 𝒯 W)
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) : Mono ((prodPushUnitCech U).app G) := by
  constructor
  intro M f g hfg
  ext1
  apply PresheafOfModules.hom_ext
  intro W
  apply (forget₂ (ModuleCat _) AddCommGrpCat).map_injective
  apply G.isSheaf.hom_ext ⟨_, hcov W.unop⟩
  rintro ⟨Y0, _, ⟨Z0, h, _, ⟨⟩, rfl⟩⟩
  have key : ∀ k : M ⟶ G, (forget₂ (ModuleCat _) AddCommGrpCat).map (k.val.app W) ≫
      G.val.presheaf.map (h ≫ prod.fst).op =
      (forget₂ (ModuleCat _) AddCommGrpCat).map
        (((k ≫ (prodPushUnitCech U).app G).val.app W)) ≫
        G.val.presheaf.map (h ≫ (prod.braiding W.unop U).hom).op := by
    intro k
    have h1 : (forget₂ (ModuleCat _) AddCommGrpCat).map (k.val.app W) ≫
        G.val.presheaf.map (prod.snd : U ⨯ W.unop ⟶ W.unop).op =
        (forget₂ (ModuleCat _) AddCommGrpCat).map
          (((k ≫ (prodPushUnitCech U).app G).val.app W)) := by
      ext x
      change _ = ((prodPushUnitCech U).app G).val.app W (k.val.app W x)
      rw [prodPushUnitCech_app_val_app, forgetAdjStar_counit_Cech]
      rfl
    have e : (h ≫ prod.fst) =
        (h ≫ (prod.braiding W.unop U).hom) ≫ (prod.snd : U ⨯ W.unop ⟶ W.unop) := by simp
    simp only [e, op_comp, Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)
  dsimp only
  rw [key f, key g, hfg]

end ResolutionCech

end

section

section ResolutionX4e
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasBinaryProducts 𝒮]

/-- The natural map `V ⨯ W ⟶ V' ⨯ W` over `Over.star`. -/
@[simps]
private def starMapCech {V V' : 𝒮} (φ : V ⟶ V') :
    Over.star V ⋙ Over.forget V ⟶ Over.star V' ⋙ Over.forget V' where
  app W := prod.map φ (𝟙 W)

private instance starForgetContCech (V : 𝒮) : (Over.star V ⋙ Over.forget V).IsContinuous 𝒯 𝒯 :=
  Functor.isContinuous_comp _ _ _ (𝒯.over V) _

/-- Restriction along `V ⟶ V'`, `G(V' ⨯ W) → G(V ⨯ W)`. -/
private def prodPushMapCech {V V' : 𝒮} (φ : V ⟶ V') :
    prodPush (sch := sch) (h𝒪 := h𝒪) V' ⟶ prodPush (sch := sch) (h𝒪 := h𝒪) V :=
  (SheafOfModules.pushforwardComp _ _).hom ≫
    SheafOfModules.pushforwardNatTrans _ (starMapCech φ) ≫
    (SheafOfModules.pushforwardCongr (by
      ext W x
      simp only [SheafOfModules.pushforwardOver, Functor.sheafPushforwardContinuousNatTrans]
      simp only [Functor.comp_obj, Functor.op_obj, Scheme.Γ_obj, CommRingCat.forgetToRingCat_obj,
        Over.forget_obj, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, Scheme.Γ_map,
        CategoryTheory.Functor.map_id, Category.comp_id, ObjectProperty.ι_obj,
        ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.whiskerRight_app,
        NatTrans.op_app, starMapCech_app, RingCat.hom_comp, CommRingCat.forgetToRingCat_map_hom,
        RingHom.coe_comp, Function.comp_apply]
      have e : sch.map (prod.map φ (𝟙 W.unop)) ≫ sch.map prod.snd = sch.map prod.snd := by
        rw [← sch.map_comp]; simp
      conv_rhs => rw [← e]
      rw [Scheme.Hom.comp_appTop]
      rfl)).hom ≫ (SheafOfModules.pushforwardComp _ _).inv

private theorem prodPushMapCech_comp {V V' V'' : 𝒮} (φ : V ⟶ V') (ψ : V' ⟶ V'') :
    prodPushMapCech (sch := sch) (h𝒪 := h𝒪) (φ ≫ ψ) = prodPushMapCech ψ ≫ prodPushMapCech φ := by
  ext G W x
  have key : ∀ y : G.val.presheaf.obj (op (V'' ⨯ W.unop)),
      G.val.presheaf.map (prod.map (φ ≫ ψ) (𝟙 W.unop)).op y =
      G.val.presheaf.map (prod.map φ (𝟙 W.unop)).op
        (G.val.presheaf.map (prod.map ψ (𝟙 W.unop)).op y) := by
    intro y
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, prod.map_map,
      Category.comp_id]
  exact key x

private theorem prodPushMapCech_id (V : 𝒮) :
    prodPushMapCech (sch := sch) (h𝒪 := h𝒪) (𝟙 V) = 𝟙 _ := by
  ext G W x
  have key : ∀ y : G.val.presheaf.obj (op (V ⨯ W.unop)),
      G.val.presheaf.map (prod.map (𝟙 V) (𝟙 W.unop)).op y = y := by
    intro y
    simp
  exact key x

end ResolutionX4e

end

section

section ResolutionX4f
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasBinaryProducts 𝒮]

end ResolutionX4f

end

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
open CategoryTheory AlgebraicGeometry
universe u

/-- A global function on an affine scheme that is not nilpotent is nonzero at some geometric
point. -/
private theorem exists_geomPoint_ne_zeroCech {X : Scheme.{u}} [IsAffine X] (E : Γ(X, ⊤))
    (hE : ¬ IsNilpotent E) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (g : Spec (CommRingCat.of Ω) ⟶ X),
      (Scheme.Γ.map g.op).hom E ≠ 0 := by
  classical
  rw [nilpotent_iff_mem_prime] at hE
  push Not at hE
  obtain ⟨P, hP, hEP⟩ := hE
  let K := FractionRing (Γ(X, ⊤) ⧸ P)
  let Ω := AlgebraicClosure K
  let φ : Γ(X, ⊤) →+* Ω := (algebraMap K Ω).comp
    ((algebraMap (Γ(X, ⊤) ⧸ P) K).comp (Ideal.Quotient.mk P))
  have hφ : φ E ≠ 0 := by
    intro h0
    apply hEP
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : algebraMap (Γ(X, ⊤) ⧸ P) K (Ideal.Quotient.mk P E) = 0 :=
      (map_eq_zero_iff (algebraMap K Ω) (algebraMap K Ω).injective).1 h0
    exact (map_eq_zero_iff _ (IsFractionRing.injective (Γ(X, ⊤) ⧸ P) K)).1 h1
  let g : Spec (CommRingCat.of Ω) ⟶ X := Spec.map (CommRingCat.ofHom φ) ≫ X.isoSpec.inv
  refine ⟨Ω, inferInstance, inferInstance, g, fun h0 => hφ ?_⟩
  have hg : g ≫ X.toSpecΓ = Spec.map (CommRingCat.ofHom φ) := by
    simp [g, ← Scheme.isoSpec_hom]
  have h2 : (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso Γ(X, ⊤)).inv E) = 0 := by
    rw [← hg, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
    change g.appTop ((Scheme.ΓSpecIso Γ(X, ⊤)).hom ((Scheme.ΓSpecIso Γ(X, ⊤)).inv E)) = 0
    rw [Iso.inv_hom_id_apply]
    exact h0
  have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom h2
  rw [map_zero] at h3
  rw [← h3]
  change _ = ((Spec.map (CommRingCat.ofHom φ)).appTop ≫ (Scheme.ΓSpecIso _).hom) _
  rw [Scheme.ΓSpecIso_naturality]
  change _ = φ ((Scheme.ΓSpecIso Γ(X, ⊤)).hom ((Scheme.ΓSpecIso Γ(X, ⊤)).inv E))
  rw [Iso.inv_hom_id_apply]

/-- The pairs `i < j` of `Fin (p + 1)`. -/
private def offPairsCech (p : ℕ) : Finset (Fin (p + 1) × Fin (p + 1)) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

/-- The off-diagonal idempotent `∏_{i<j} (1 - e i j)`. -/
private def offDiagCech {A : Type*} [CommRing A] {p : ℕ} (e : Fin (p + 1) → Fin (p + 1) → A) : A :=
  ∏ ij ∈ offPairsCech p, (1 - e ij.1 ij.2)

private theorem offDiagCech_idem {A : Type*} [CommRing A] {p : ℕ} (e : Fin (p + 1) → Fin (p + 1) →
    A)
    (he : ∀ i j, e i j * e i j = e i j) : offDiagCech e * offDiagCech e = offDiagCech e := by
  unfold offDiagCech
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ij _ => ?_
  have := he ij.1 ij.2
  linear_combination this

private theorem map_offDiagCech_eq_zero {A B : Type*} [CommRing A] [CommRing B] {p : ℕ}
    (e : Fin (p + 1) → Fin (p + 1) → A) (ψ : A →+* B) (i j : Fin (p + 1)) (hij : i < j)
    (h : ψ (e i j) = 1) : ψ (offDiagCech e) = 0 := by
  unfold offDiagCech
  rw [map_prod]
  refine Finset.prod_eq_zero (i := (i, j)) (by simp [offPairsCech, hij]) ?_
  rw [map_sub, map_one, h, sub_self]

/-- Off the diagonals, a family of `p + 1 ≥ d + 1` points of an étale affine `Y ⟶ U`
lying over the same point has no geometric points: the off-diagonal idempotent vanishes. The
bound `d` depends only on `f`. -/
private theorem offDiag_eq_zeroCech {Y U : Scheme.{u}} [IsAffine Y] [IsAffine U] (f : Y ⟶ U) [Etale
    f] :
    ∃ d : ℕ, ∀ (X : Scheme.{u}) [IsAffine X] (p : ℕ), d ≤ p →
      ∀ (y : Fin (p + 1) → (X ⟶ Y)), (∀ i j, y i ≫ f = y j ≫ f) →
      ∀ (e : Fin (p + 1) → Fin (p + 1) → Γ(X, ⊤)), (∀ i j, e i j * e i j = e i j) →
      (∀ i j (Z : Scheme.{u}) (g : Z ⟶ X), g ≫ y i = g ≫ y j →
        (Scheme.Γ.map g.op).hom (e i j) = 1) →
      offDiagCech e = 0 := by
  classical
  obtain ⟨d, hd⟩ := exists_fibre_bound f
  refine ⟨d, fun X _ p hdp y hy e he hey => ?_⟩
  by_contra hE0
  have hnil : ¬ IsNilpotent (offDiagCech e) := by
    rintro ⟨n, hn⟩
    apply hE0
    have hpow : ∀ m : ℕ, offDiagCech e ^ (m + 1) = offDiagCech e := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, offDiagCech_idem e he]
    cases n with
    | zero =>
      rw [pow_zero] at hn
      rw [← mul_one (offDiagCech e), hn, mul_zero]
    | succ m => rw [← hpow m, hn]
  obtain ⟨Ω, _, _, g, hg⟩ := exists_geomPoint_ne_zeroCech _ hnil
  have hne : ∀ i j : Fin (p + 1), i < j → g ≫ y i ≠ g ≫ y j := by
    intro i j hij h
    exact hg (map_offDiagCech_eq_zero e _ i j hij (hey i j _ g h))
  obtain ⟨i, j, hij, h⟩ := hd Ω (fun k => g ≫ y (Fin.castLE (by omega) k)) (by
    intro i j
    simp only [Category.assoc]
    rw [hy (Fin.castLE _ i) (Fin.castLE _ j)])
  have hij' : (Fin.castLE (by omega) i : Fin (p + 1)) ≠ Fin.castLE (by omega) j := by
    intro h'
    exact hij (Fin.castLE_injective _ h')
  rcases lt_or_gt_of_ne hij' with hlt | hlt
  · exact hne _ _ hlt h
  · exact hne _ _ hlt h.symm

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u

section PowCech
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] [HasBinaryProducts 𝒮]

/-- The `(p + 1)`-fold product `U_p = (⋯(U ⨯ U) ⨯ ⋯) ⨯ U`. -/
private def powCech (U : 𝒮) : ℕ → 𝒮
  | 0 => U
  | p + 1 => powCech U p ⨯ U

/-- The projections `pr_i : U_p ⟶ U`. -/
private def prCech (U : 𝒮) : ∀ p : ℕ, Fin (p + 1) → (powCech U p ⟶ U)
  | 0, _ => 𝟙 U
  | p + 1, i => Fin.lastCases (prod.snd : powCech U p ⨯ U ⟶ U)
      (fun k => (prod.fst : powCech U p ⨯ U ⟶ powCech U p) ≫ prCech U p k) i

variable {sch : 𝒮 ⥤ Scheme.{u}}

private theorem powCech_mem_affs (haff : ∀ V ∈ affs sch, ∀ W ∈ affs sch, (V ⨯ W) ∈ affs sch)
    {U : 𝒮} (hU : U ∈ affs sch) : ∀ p : ℕ, powCech U p ∈ affs sch
  | 0 => hU
  | p + 1 => haff _ (powCech_mem_affs haff hU p) _ hU

/-- On `U_p`, `p ≥ d`, the off-diagonal idempotent built from the diagonal
idempotents of the projections vanishes, with `d` uniform in `p`. -/
private theorem offDiag_eq_zero_powCech {𝒯 : GrothendieckTopology 𝒮} (h : EtaleSite sch 𝒯)
    (haff : ∀ V ∈ affs sch, ∀ W ∈ affs sch, (V ⨯ W) ∈ affs sch) {U : 𝒮} (hU : U ∈ affs sch) :
    ∃ d : ℕ, ∀ p : ℕ, d ≤ p →
      ∀ e : Fin (p + 1) → Fin (p + 1) → Γ(sch.obj (powCech U p), ⊤),
        (∀ i j, e i j * e i j = e i j) →
        (∀ i j (Z : Scheme.{u}) (g : Z ⟶ sch.obj (powCech U p)),
          (Scheme.Γ.map g.op).hom (e i j) = 1 ↔
            g ≫ sch.map (prCech U p i) = g ≫ sch.map (prCech U p j)) →
        offDiagCech e = 0 := by
  have hUU : IsAffine (sch.obj (U ⨯ U)) := haff U hU U hU
  have hU' : IsAffine (sch.obj U) := hU
  have hf : Etale (sch.map (prod.fst : U ⨯ U ⟶ U)) := h.etale _
  obtain ⟨d, hd⟩ := offDiag_eq_zeroCech (sch.map (prod.fst : U ⨯ U ⟶ U))
  refine ⟨d, fun p hdp e he hdiag => ?_⟩
  have hX : IsAffine (sch.obj (powCech U p)) := powCech_mem_affs haff hU p
  refine hd (sch.obj (powCech U p)) p hdp
    (fun i => sch.map (prod.lift (prCech U p 0) (prCech U p i))) ?_ e he ?_
  · intro i j
    simp only [← sch.map_comp, prod.lift_fst]
  · intro i j Z g hg
    refine (hdiag i j Z g).2 ?_
    have := congrArg (· ≫ sch.map (prod.snd : U ⨯ U ⟶ U)) hg
    simpa only [Category.assoc, ← sch.map_comp, prod.lift_snd] using this

end PowCech

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
open CategoryTheory AlgebraicGeometry
universe u

private theorem isUnit_appTop_iffCech {X Z : Scheme.{u}} (E : Γ(X, ⊤)) (g : Z ⟶ X) :
    (∀ z : Z, g z ∈ X.basicOpen E) ↔ IsUnit (g.appTop E) := by
  have hpre : ∀ z : Z, z ∈ Z.basicOpen (g.appTop E) ↔ g z ∈ X.basicOpen E := by
    intro z
    rw [← Scheme.preimage_basicOpen_top]
    rfl
  constructor
  · intro h
    exact RingedSpace.isUnit_of_isUnit_germ Z.toRingedSpace ⊤ (g.appTop E)
      (fun z _ => (Z.mem_basicOpen_top _ z).1 ((hpre z).2 (h z)))
  · intro hu z
    refine (hpre z).1 ?_
    rw [Scheme.basicOpen_of_isUnit (X := Z) hu]
    trivial

/-- A morphism factors through the clopen piece `D(E)` of an idempotent `E` iff `E` pulls back
to `1`. -/
private theorem factors_basicOpen_iffCech {X Z : Scheme.{u}} (E : Γ(X, ⊤)) (hE : E * E = E)
    (g : Z ⟶ X) :
    (∃ k : Z ⟶ X.basicOpen E, k ≫ (X.basicOpen E).ι = g) ↔ (Scheme.Γ.map g.op).hom E = 1 := by
  have hidem : g.appTop E * g.appTop E = g.appTop E := by rw [← map_mul, hE]
  have hunit : IsUnit (g.appTop E) ↔ g.appTop E = 1 := by
    constructor
    · intro hu
      exact hu.mul_left_cancel (by rw [hidem, mul_one])
    · intro h1
      rw [h1]
      exact isUnit_one
  change _ ↔ g.appTop E = 1
  rw [← hunit, ← isUnit_appTop_iffCech]
  constructor
  · rintro ⟨k, rfl⟩ z
    have : (X.basicOpen E).ι (k z) ∈ Set.range (X.basicOpen E).ι := ⟨k z, rfl⟩
    rw [Scheme.Opens.range_ι] at this
    exact this
  · intro hz
    have H : Set.range g ⊆ Set.range (X.basicOpen E).ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hz z
    exact ⟨IsOpenImmersion.lift _ g H, IsOpenImmersion.lift_fac _ g H⟩

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
universe u

private theorem map_offDiagCech {A B : Type*} [CommRing A] [CommRing B] {p : ℕ}
    (e : Fin (p + 1) → Fin (p + 1) → A) (ψ : A →+* B) :
    ψ (offDiagCech e) = offDiagCech (fun i j => ψ (e i j)) := by
  unfold offDiagCech
  rw [map_prod]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [map_sub, map_one]

/-- The off-diagonal idempotent is `1` exactly when all the diagonal idempotents `e i j`,
`i < j`, vanish. -/
private theorem offDiagCech_eq_one_iff {A : Type*} [CommRing A] {p : ℕ}
    (e : Fin (p + 1) → Fin (p + 1) → A) (he : ∀ i j, e i j * e i j = e i j) :
    offDiagCech e = 1 ↔ ∀ i j, i < j → e i j = 0 := by
  classical
  constructor
  · intro h1 i j hij
    have hmem : (i, j) ∈ offPairsCech p := by simp [offPairsCech, hij]
    have hprod := Finset.mul_prod_erase (offPairsCech p) (fun ij => 1 - e ij.1 ij.2) hmem
    unfold offDiagCech at h1
    rw [h1] at hprod
    set r := ∏ x ∈ (offPairsCech p).erase (i, j), (1 - e x.1 x.2)
    have hf : (1 - e i j) * (1 - e i j) = 1 - e i j := by
      have := he i j
      linear_combination this
    have : 1 - e i j = 1 := by
      calc 1 - e i j = (1 - e i j) * ((1 - e i j) * r) := by rw [hprod, mul_one]
        _ = ((1 - e i j) * (1 - e i j)) * r := by ring
        _ = 1 := by rw [hf]; exact hprod
    linear_combination -this
  · intro h0
    unfold offDiagCech
    refine Finset.prod_eq_one fun ij hij => ?_
    have hlt : ij.1 < ij.2 := by simpa [offPairsCech] using hij
    rw [h0 _ _ hlt, sub_zero]

/-- Pulled back along a ring map, the off-diagonal idempotent is `1` iff every diagonal
idempotent `e i j`, `i < j`, pulls back to `0`. -/
private theorem map_offDiagCech_eq_one_iff {A B : Type*} [CommRing A] [CommRing B] {p : ℕ}
    (e : Fin (p + 1) → Fin (p + 1) → A) (he : ∀ i j, e i j * e i j = e i j) (ψ : A →+* B) :
    ψ (offDiagCech e) = 1 ↔ ∀ i j, i < j → ψ (e i j) = 0 := by
  rw [map_offDiagCech]
  exact offDiagCech_eq_one_iff _ fun i j => by rw [← map_mul, he]

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u

section Pow
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] [HasBinaryProducts 𝒮]

/-- The map into `U_p` with the given components. -/
private def powLift {U Z : 𝒮} : ∀ {p : ℕ}, (Fin (p + 1) → (Z ⟶ U)) → (Z ⟶ powCech U p)
  | 0, x => x 0
  | _ + 1, x => prod.lift (powLift fun i => x i.castSucc) (x (Fin.last _))

private theorem powLift_pr {U Z : 𝒮} : ∀ {p : ℕ} (x : Fin (p + 1) → (Z ⟶ U)) (i : Fin (p + 1)),
    powLift x ≫ prCech U p i = x i
  | 0, x, i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact Category.comp_id _
  | p + 1, x, i => by
    induction i using Fin.lastCases with
    | last => simp [powLift, prCech]
    | cast k => simp [powLift, prCech, powLift_pr]

private theorem pow_hom_ext {U Z : 𝒮} : ∀ {p : ℕ} (f g : Z ⟶ powCech U p),
    (∀ i, f ≫ prCech U p i = g ≫ prCech U p i) → f = g
  | 0, f, g, h => (Category.comp_id f).symm.trans ((h 0).trans (Category.comp_id g))
  | p + 1, f, g, h => by
    apply prod.hom_ext
    · refine pow_hom_ext _ _ fun k => ?_
      simpa [prCech] using h k.castSucc
    · simpa [prCech] using h (Fin.last _)

private theorem comp_powLift {U Z Z' : 𝒮} {p : ℕ} (g : Z' ⟶ Z) (x : Fin (p + 1) → (Z ⟶ U)) :
    g ≫ powLift x = powLift fun i => g ≫ x i :=
  pow_hom_ext _ _ fun i => by simp [powLift_pr]

private theorem powLift_pr_self {U : 𝒮} {p : ℕ} (Z : 𝒮) (v : Z ⟶ powCech U p) :
    powLift (fun i => v ≫ prCech U p i) = v :=
  pow_hom_ext _ _ fun i => by simp [powLift_pr]

end Pow

section Trace
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} [HasBinaryProducts 𝒮]

/-- The value of a function on `U_p` at a tuple of points. -/
private def fnAt {U Z : 𝒮} {p : ℕ} (b : Γ(sch.obj (powCech U p), ⊤)) (x : Fin (p + 1) → (Z ⟶ U)) :
    Γ(sch.obj Z, ⊤) :=
  (Scheme.Γ.map (sch.map (powLift x)).op).hom b

/-- Data for the alternating projector on `U_p`: `b` has trace `E`, both vanish on the diagonals,
and locally a tuple has a coincidence or `E = 1`. -/
private structure TraceData (sch : 𝒮 ⥤ Scheme.{u}) (𝒯 : GrothendieckTopology 𝒮) (U : 𝒮) (p : ℕ)
    where
  E : Γ(sch.obj (powCech U p), ⊤)
  b : Γ(sch.obj (powCech U p), ⊤)
  trace : ∀ {Z : 𝒮} (x : Fin (p + 1) → (Z ⟶ U)),
    ∑ σ : Equiv.Perm (Fin (p + 1)), fnAt b (fun i => x (σ i)) = fnAt E x
  diag : ∀ {Z : 𝒮} (x : Fin (p + 1) → (Z ⟶ U)) (i j : Fin (p + 1)), i ≠ j → x i = x j →
    fnAt b x = 0
  loc : ∀ {Z : 𝒮} (x : Fin (p + 1) → (Z ⟶ U)), ∃ S ∈ 𝒯 Z, ∀ ⦃Z' : 𝒮⦄ (f : Z' ⟶ Z), S f →
    (∃ i j, i ≠ j ∧ f ≫ x i = f ≫ x j) ∨ fnAt E (fun i => f ≫ x i) = 1

end Trace

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda

/-- Alternating functions vanishing on the diagonals. -/
private def IsAltFun {α N : Type*} [AddCommGroup N] {n : ℕ} (φ : (Fin n → α) → N) : Prop :=
  (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → α),
    φ (fun i => x (σ i)) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • φ x) ∧
  ∀ (x : Fin n → α) (i j : Fin n), i ≠ j → x i = x j → φ x = 0

/-- The Čech differential on functions of tuples. -/
private def dFun {α N : Type*} [AddCommGroup N] {n : ℕ} (φ : (Fin n → α) → N) (x : Fin (n + 1) →
    α) : N :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ (fun k => x (i.succAbove k))

private theorem dFun_cons {α N : Type*} [AddCommGroup N] {n : ℕ} (φ : (Fin (n + 1) → α) → N) (u : α)
    (x : Fin (n + 1) → α) :
    dFun φ (Fin.cons u x : Fin (n + 2) → α) =
      φ x - dFun (fun y : Fin n → α => φ (Fin.cons u y)) x := by
  unfold dFun
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have e : (fun k => (Fin.cons u x : Fin (n + 2) → α) (i.succ.succAbove k)) =
        Fin.cons u (fun k => x (i.succAbove k)) := by
      funext k
      induction k using Fin.cases with
      | zero => simp
      | succ k => simp
    rw [e, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

private theorem isAltFun_cons {α N : Type*} [AddCommGroup N] {n : ℕ} {φ : (Fin (n + 1) → α) → N}
    (h : IsAltFun φ) (u : α) : IsAltFun fun y : Fin n → α => φ (Fin.cons u y) := by
  refine ⟨fun σ x => ?_, fun x i j hij e => ?_⟩
  · have := h.1 (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons u x)
    rw [Equiv.Perm.decomposeFin.symm_sign] at this
    simp only [ite_true, one_mul] at this
    rw [← this]
    refine congrArg φ (funext fun k => ?_)
    induction k using Fin.cases with
    | zero => simp
    | succ k => simp
  · exact h.2 _ i.succ j.succ (by simpa using hij) (by simpa using e)

/-- The multilinear extension of a function of tuples. -/
private theorem exists_multilinearMap {α N : Type*} [AddCommGroup N] : ∀ {n : ℕ} (φ : (Fin n → α)
    → N),
    ∃ A : MultilinearMap (RingHom.id ℤ) (fun _ : Fin n => α →₀ ℤ) N,
      ∀ x : Fin n → α, A (fun i => Finsupp.single (x i) 1) = φ x
  | 0, φ => ⟨MultilinearMap.constOfIsEmpty (RingHom.id ℤ) _ (φ Fin.elim0), fun x => by
      change φ Fin.elim0 = φ x; exact congrArg φ (Subsingleton.elim _ _)⟩
  | n + 1, φ => by
    choose A hA using fun a : α => exists_multilinearMap fun y : Fin n → α => φ (Fin.cons a y)
    refine ⟨((Finsupp.linearCombination ℤ A : (α →₀ ℤ) →ₗ[ℤ] _)).uncurryLeft, fun x => ?_⟩
    rw [LinearMap.uncurryLeft_apply, Finsupp.linearCombination_single, one_smul]
    refine (hA (x 0) (Fin.tail x)).trans (congrArg φ (Fin.cons_self_tail x))

/-- The alternating multilinear extension of an alternating function. -/
private theorem exists_alternatingMap {α N : Type*} [AddCommGroup N] {n : ℕ} {φ : (Fin n → α) → N}
    (h : IsAltFun φ) : ∃ A : (α →₀ ℤ) [⋀^Fin n]→ₗ[ℤ] N,
      ∀ x : Fin n → α, A (fun i => Finsupp.single (x i) 1) = φ x := by
  classical
  obtain ⟨A, hA⟩ := exists_multilinearMap φ
  refine ⟨{ A with map_eq_zero_of_eq' := fun v i j e hij => ?_ }, hA⟩
  change A v = 0
  have hv : v = fun k => ∑ a ∈ (v k).support, (v k a) • Finsupp.single a (1 : ℤ) := by
    funext k
    conv_lhs => rw [← Finsupp.sum_single (v k)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hval : ∀ r : Fin n → α, A (fun k => (v k (r k)) • Finsupp.single (r k) (1 : ℤ)) =
      (∏ k, v k (r k)) • φ r := fun r => by
    rw [MultilinearMap.map_smul_univ, hA]; rfl
  have hsw : ∀ k, v (Equiv.swap i j k) = v k := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · rw [Equiv.swap_apply_left, e]
    rcases eq_or_ne k j with rfl | hk'
    · rw [Equiv.swap_apply_right, e]
    · rw [Equiv.swap_apply_of_ne_of_ne hk hk']
  rw [hv, MultilinearMap.map_sum_finset]
  refine Finset.sum_involution (fun r _ => fun k => r (Equiv.swap i j k)) ?_ ?_ ?_ ?_
  · intro r _
    rw [hval, hval, h.1, Equiv.Perm.sign_swap hij]
    have : ∏ k, v k (r (Equiv.swap i j k)) = ∏ k, v k (r k) := by
      rw [← Equiv.prod_comp (Equiv.swap i j) fun k => v k (r k)]
      exact Finset.prod_congr rfl fun k _ => by rw [hsw]
    rw [this]; simp
  · intro r _ hr hr'
    refine hr ?_
    rw [hval, h.2 r i j hij, smul_zero]
    have := congrFun hr' i
    simpa using this.symm
  · intro r hr
    rw [Fintype.mem_piFinset] at hr ⊢
    intro k
    rw [← hsw k]; exact hr _
  · intro r _
    funext k
    simp

private theorem dFun_comp_adj {α N : Type*} [AddCommGroup N] {n : ℕ} {φ : (Fin n → α) → N}
    (h : IsAltFun φ) (x : Fin (n + 1) → α) (i j : Fin (n + 1)) (hij : i ≠ j) (e : x i = x j) :
    dFun φ x = 0 := by
  obtain ⟨A, hA⟩ := exists_alternatingMap h
  have key := (AlternatingMap.alternatizeUncurryFin
    ((Finsupp.linearCombination ℤ (fun _ : α => A)) : (α →₀ ℤ) →ₗ[ℤ] _)).map_eq_zero_of_eq
      (fun i => Finsupp.single (x i) 1) (i := i) (j := j) (by simp only [e]) hij
  rw [AlternatingMap.alternatizeUncurryFin_apply] at key
  rw [← key]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finsupp.linearCombination_single, one_smul]
  rw [← hA]
  rfl

private theorem isAltFun_dFun {α N : Type*} [AddCommGroup N] {n : ℕ} {φ : (Fin n → α) → N}
    (h : IsAltFun φ) : IsAltFun (dFun φ) := by
  refine ⟨fun σ x => ?_, fun x i j hij e => dFun_comp_adj h x i j hij e⟩
  obtain ⟨A, hA⟩ := exists_alternatingMap h
  have hd : ∀ y : Fin (n + 1) → α, dFun φ y = AlternatingMap.alternatizeUncurryFin
      ((Finsupp.linearCombination ℤ (fun _ : α => A)) : (α →₀ ℤ) →ₗ[ℤ] _)
        (fun i => Finsupp.single (y i) 1) := by
    intro y
    rw [AlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finsupp.linearCombination_single, one_smul]
    rw [← hA]
    rfl
  rw [hd, hd]
  have := AlternatingMap.map_perm (AlternatingMap.alternatizeUncurryFin
      ((Finsupp.linearCombination ℤ (fun _ : α => A)) : (α →₀ ℤ) →ₗ[ℤ] _))
        (fun i => Finsupp.single (x i) 1) σ
  exact this

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u

/-- The closed subscheme of an affine scheme cut out by an ideal of global functions. -/
private theorem trace_exists_closed {X : Scheme.{u}} [IsAffine X] (I : Ideal Γ(X, ⊤)) :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ X), ∀ a : Γ(X, ⊤), (Scheme.Γ.map g.op).hom a = 0 ↔ a ∈ I := by
  let π : Γ(X, ⊤) ⟶ CommRingCat.of (Γ(X, ⊤) ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  refine ⟨Spec (CommRingCat.of (Γ(X, ⊤) ⧸ I)), Spec.map π ≫ X.isoSpec.inv, fun a => ?_⟩
  have key : (Scheme.ΓSpecIso _).hom ((Scheme.Γ.map (Spec.map π ≫ X.isoSpec.inv).op).hom a) =
      π.hom a := by
    change (Scheme.ΓSpecIso _).hom ((Spec.map π ≫ X.isoSpec.inv).appTop a) = _
    have h1 := Scheme.toSpecΓ_appTop X
    have h2 : X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
      rw [← cancel_epi X.isoSpec.hom.appTop, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
      change _ = X.toSpecΓ.appTop ≫ _
      rw [h1, Iso.hom_inv_id]; rfl
    have h3 : (Spec.map π ≫ X.isoSpec.inv).appTop ≫ (Scheme.ΓSpecIso _).hom = π := by
      rw [Scheme.Hom.comp_appTop, h2, Category.assoc, Scheme.ΓSpecIso_naturality,
        Iso.inv_hom_id_assoc]
    exact congrArg (fun f => f.hom a) h3
  have hinj := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, ⊤) ⧸ I))).hom).1
  rw [← map_eq_zero_iff (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, ⊤) ⧸ I))).hom.hom hinj]
  refine Iff.trans (Eq.congr_left key) ?_
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Idempotents of an affine scheme are determined by the maps pulling them back to `1`. -/
private theorem trace_idem_ext {X : Scheme.{u}} [IsAffine X] (e e' : Γ(X, ⊤)) (he : e * e = e)
    (he' : e' * e' = e')
    (h : ∀ (Z : Scheme.{u}) (g : Z ⟶ X),
      (Scheme.Γ.map g.op).hom e = 1 ↔ (Scheme.Γ.map g.op).hom e' = 1) : e = e' := by
  have key : ∀ a b : Γ(X, ⊤), a * a = a →
      (∀ (Z : Scheme.{u}) (g : Z ⟶ X),
        (Scheme.Γ.map g.op).hom a = 1 → (Scheme.Γ.map g.op).hom b = 1) → a * b = a := by
    intro a b ha hab
    obtain ⟨Z, g, hg⟩ := trace_exists_closed (Ideal.span {1 - a})
    have h1 : (Scheme.Γ.map g.op).hom a = 1 := by
      have := (hg (1 - a)).2 (Ideal.subset_span rfl)
      rw [map_sub, map_one] at this
      exact (sub_eq_zero.1 this).symm
    have h2 := (hg (1 - b)).1 (by rw [map_sub, map_one, hab Z g h1, sub_self])
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
    linear_combination a * hc + c * ha
  have h1 := key e e' he fun Z g => (h Z g).1
  have h2 := key e' e he' fun Z g => (h Z g).2
  rw [← h1, mul_comm, h2]

section

section Pullback
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}}

/-- Pullback of functions along a map of the site. -/
private def trace_pb (sch : 𝒮 ⥤ Scheme.{u}) {V W : 𝒮} (f : W ⟶ V) : Γ(sch.obj V, ⊤) →+* Γ(sch.obj W,
    ⊤) :=
  (Scheme.Γ.map (sch.map f).op).hom

private theorem trace_pb_id (V : 𝒮) (a : Γ(sch.obj V, ⊤)) : trace_pb sch (𝟙 V) a = a := by
  have : Scheme.Γ.map (sch.map (𝟙 V)).op = 𝟙 _ := by
    rw [sch.map_id, op_id, Scheme.Γ.map_id]
  exact congrArg (fun f => f.hom a) this

private theorem trace_pb_comp {V W W' : 𝒮} (g : W' ⟶ W) (f : W ⟶ V) (a : Γ(sch.obj V, ⊤)) :
    trace_pb sch (g ≫ f) a = trace_pb sch g (trace_pb sch f a) := by
  have : Scheme.Γ.map (sch.map (g ≫ f)).op =
      Scheme.Γ.map (sch.map f).op ≫ Scheme.Γ.map (sch.map g).op := by
    rw [sch.map_comp, op_comp, Scheme.Γ.map_comp]
  exact congrArg (fun f => f.hom a) this

end Pullback

section Perm
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} [HasBinaryProducts 𝒮]

/-- The permutation of the factors of `U_p`. -/
private def trace_perm (U : 𝒮) (p : ℕ) (σ : Equiv.Perm (Fin (p + 1))) : powCech U p ⟶ powCech U p :=
  powLift fun i => prCech U p (σ i)

private theorem trace_perm_pr (U : 𝒮) (p : ℕ) (σ : Equiv.Perm (Fin (p + 1))) (i : Fin (p + 1)) :
    trace_perm U p σ ≫ prCech U p i = prCech U p (σ i) := powLift_pr _ i

private theorem trace_perm_one (U : 𝒮) (p : ℕ) : trace_perm U p 1 = 𝟙 _ :=
  pow_hom_ext _ _ fun i => by rw [trace_perm_pr, Category.id_comp]; rfl

private theorem trace_perm_mul (U : 𝒮) (p : ℕ) (σ τ : Equiv.Perm (Fin (p + 1))) :
    trace_perm U p (σ * τ) = trace_perm U p σ ≫ trace_perm U p τ :=
  pow_hom_ext _ _ fun i => by
    rw [trace_perm_pr, Category.assoc, trace_perm_pr, trace_perm_pr]; rfl

private theorem trace_powLift_perm {U Z : 𝒮} {p : ℕ} (x : Fin (p + 1) → (Z ⟶ U))
    (σ : Equiv.Perm (Fin (p + 1))) :
    powLift (fun i => x (σ i)) = powLift x ≫ trace_perm U p σ :=
  pow_hom_ext _ _ fun i => by
    rw [powLift_pr, Category.assoc, trace_perm_pr, powLift_pr]

/-- The symmetric group acts on the functions on `U_p`. -/
@[instance_reducible]
private def trace_action (sch : 𝒮 ⥤ Scheme.{u}) (U : 𝒮) (p : ℕ) :
    MulSemiringAction (Equiv.Perm (Fin (p + 1))) Γ(sch.obj (powCech U p), ⊤) where
  smul σ a := trace_pb sch (trace_perm U p σ) a
  one_smul a := by
    change trace_pb sch (trace_perm U p 1) a = a
    rw [trace_perm_one, trace_pb_id]
  mul_smul σ τ a := by
    change trace_pb sch (trace_perm U p (σ * τ)) a = _
    rw [trace_perm_mul, trace_pb_comp]; rfl
  smul_zero σ := map_zero (trace_pb sch (trace_perm U p σ))
  smul_add σ a b := map_add (trace_pb sch (trace_perm U p σ)) a b
  smul_one σ := map_one (trace_pb sch (trace_perm U p σ))
  smul_mul σ a b := map_mul (trace_pb sch (trace_perm U p σ)) a b

/-- The diagonal idempotents of `U_p`. -/
private def TraceDiag (sch : 𝒮 ⥤ Scheme.{u}) (U : 𝒮) (p : ℕ)
    (e : Fin (p + 1) → Fin (p + 1) → Γ(sch.obj (powCech U p), ⊤)) : Prop :=
  ∀ i j, e i j * e i j = e i j ∧ ∀ (Z : Scheme.{u}) (g : Z ⟶ sch.obj (powCech U p)),
    (Scheme.Γ.map g.op).hom (e i j) = 1 ↔
      g ≫ sch.map (prCech U p i) = g ≫ sch.map (prCech U p j)

variable {U : 𝒮} {p : ℕ} {e : Fin (p + 1) → Fin (p + 1) → Γ(sch.obj (powCech U p), ⊤)}

private theorem trace_diag_symm [IsAffine (sch.obj (powCech U p))] (he : TraceDiag sch U p e)
    (i j : Fin (p + 1)) : e i j = e j i :=
  trace_idem_ext _ _ (he i j).1 (he j i).1 fun Z g => by
    rw [(he i j).2, (he j i).2]; exact eq_comm

private theorem trace_diag_perm [IsAffine (sch.obj (powCech U p))] (he : TraceDiag sch U p e)
    (σ : Equiv.Perm (Fin (p + 1))) (i j : Fin (p + 1)) :
    trace_pb sch (trace_perm U p σ) (e i j) = e (σ i) (σ j) := by
  refine trace_idem_ext _ _ (by rw [← map_mul, (he i j).1]) (he _ _).1 fun Z g => ?_
  have h1 : (Scheme.Γ.map g.op).hom (trace_pb sch (trace_perm U p σ) (e i j)) =
      (Scheme.Γ.map (g ≫ sch.map (trace_perm U p σ)).op).hom (e i j) := by
    rw [op_comp, Scheme.Γ.map_comp]; rfl
  rw [h1, (he i j).2, (he _ _).2]
  simp only [Category.assoc, ← sch.map_comp, trace_perm_pr]

private theorem trace_offDiag_one_iff [IsAffine (sch.obj (powCech U p))] (he : TraceDiag sch U p e)
    {B : Type*} [CommRing B] (ψ : Γ(sch.obj (powCech U p), ⊤) →+* B) :
    ψ (offDiagCech e) = 1 ↔ ∀ i j, i ≠ j → ψ (e i j) = 0 := by
  rw [map_offDiagCech_eq_one_iff e (fun i j => (he i j).1)]
  refine ⟨fun h i j hij => ?_, fun h i j hij => h i j hij.ne⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h i j hlt
  · rw [trace_diag_symm he]; exact h j i hlt

private theorem trace_offDiag_zero [IsAffine (sch.obj (powCech U p))] (he : TraceDiag sch U p e)
    {B : Type*} [CommRing B] (ψ : Γ(sch.obj (powCech U p), ⊤) →+* B) (i j : Fin (p + 1))
    (hij : i ≠ j) (h : ψ (e i j) = 1) : ψ (offDiagCech e) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact map_offDiagCech_eq_zero e ψ i j hlt h
  · exact map_offDiagCech_eq_zero e ψ j i hlt (by rw [trace_diag_symm he]; exact h)

private theorem trace_offDiag_perm [IsAffine (sch.obj (powCech U p))] (he : TraceDiag sch U p e)
    (σ : Equiv.Perm (Fin (p + 1))) :
    trace_pb sch (trace_perm U p σ) (offDiagCech e) = offDiagCech e := by
  have hE := offDiagCech_idem e fun i j => (he i j).1
  refine trace_idem_ext _ _ (by rw [← map_mul, hE]) hE fun Z g => ?_
  refine Iff.trans (trace_offDiag_one_iff he
    ((Scheme.Γ.map g.op).hom.comp (trace_pb sch (trace_perm U p σ)))) ?_
  refine Iff.trans ?_ (trace_offDiag_one_iff he (Scheme.Γ.map g.op).hom).symm
  have hp : ∀ i j, ((Scheme.Γ.map g.op).hom.comp (trace_pb sch (trace_perm U p σ))) (e i j) =
      (Scheme.Γ.map g.op).hom (e (σ i) (σ j)) := fun i j =>
    congrArg (Scheme.Γ.map g.op).hom (trace_diag_perm he σ i j)
  refine ⟨fun h i j hij => ?_, fun h i j hij => (hp i j).trans (h _ _ fun e => hij (σ.injective e))⟩
  have := (hp _ _).symm.trans (h (σ.symm i) (σ.symm j) fun e => hij (σ.symm.injective e))
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- The action is free off the diagonals. -/
private theorem trace_offDiag_free [IsAffine (sch.obj (powCech U p))] (he : TraceDiag sch U p e)
    (σ : Equiv.Perm (Fin (p + 1))) (hσ : σ ≠ 1) :
    offDiagCech e ∈ Ideal.span (Set.range fun a : Γ(sch.obj (powCech U p), ⊤) =>
      trace_pb sch (trace_perm U p σ) a - a) := by
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra h
    push Not at h
    exact hσ (Equiv.ext h)
  obtain ⟨Z, g, hg⟩ := trace_exists_closed (Ideal.span (Set.range
    fun a : Γ(sch.obj (powCech U p), ⊤) => trace_pb sch (trace_perm U p σ) a - a))
  rw [← hg]
  have hgs : g ≫ sch.map (trace_perm U p σ) = g := by
    apply ext_of_isAffine
    ext a
    have := (hg _).2 (Ideal.subset_span ⟨a, rfl⟩)
    rw [map_sub, sub_eq_zero] at this
    rw [Scheme.Hom.comp_appTop]
    exact this
  refine trace_offDiag_zero he (Scheme.Γ.map g.op).hom (σ i) i hi (((he _ _).2 Z g).2 ?_)
  rw [← trace_perm_pr, sch.map_comp, ← Category.assoc, hgs]

end Perm

end

section

private theorem trace_offDiag_isUnit {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B] {p : ℕ}
    (e : Fin (p + 1) → Fin (p + 1) → A) (ψ : A →+* B)
    (h : ∀ i j, i < j → ¬ IsUnit (ψ (e i j))) : IsUnit (ψ (offDiagCech e)) := by
  rw [map_offDiagCech]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun ij hij => ?_
  have hlt : ij.1 < ij.2 := by simpa [offPairsCech] using hij
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel (ψ (e ij.1 ij.2)) 1)).resolve_left
    (h _ _ hlt)

section Trace
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}

/-- The clopen piece of an idempotent function, as an object of the site. -/
private theorem trace_exists_piece (h : EtaleSite sch 𝒯) (Z : 𝒮) (E : Γ(sch.obj Z, ⊤)) (hE : E * E
    = E)
    (z : sch.obj Z) (hz : z ∈ (sch.obj Z).basicOpen E) :
    ∃ (Z' : 𝒮) (q : Z' ⟶ Z), trace_pb sch q E = 1 ∧ z ∈ Set.range (sch.map q) := by
  obtain ⟨Z', eV, q, hq, -⟩ := h.lift Z _ ((sch.obj Z).basicOpen E).ι inferInstance
  refine ⟨Z', q, ?_, eV.inv ⟨z, hz⟩, ?_⟩
  · exact (factors_basicOpen_iffCech E hE (sch.map q)).1 ⟨eV.hom, hq.symm⟩
  · rw [hq, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
    rfl

variable [HasBinaryProducts 𝒮]

/-- Trace data for the alternating projectors; `E = 0` for `p ≥ d`. -/
private theorem trace_exists_traceData (h : EtaleSite sch 𝒯)
    (haff : ∀ V ∈ affs sch, ∀ W ∈ affs sch, (V ⨯ W) ∈ affs sch) {U : 𝒮} (hU : U ∈ affs sch)
    (hdiag : ∀ (W : 𝒮) (x y : W ⟶ U), ∃ e : Γ(sch.obj W, ⊤), e * e = e ∧
      ∀ (Z : Scheme.{u}) (g : Z ⟶ sch.obj W),
        (Scheme.Γ.map g.op).hom e = 1 ↔ g ≫ sch.map x = g ≫ sch.map y) :
    ∃ d : ℕ, ∀ p : ℕ, ∃ D : TraceData sch 𝒯 U p, d ≤ p → D.E = 0 := by
  obtain ⟨d, hd⟩ := offDiag_eq_zero_powCech h haff hU
  refine ⟨d, fun p => ?_⟩
  have hX : IsAffine (sch.obj (powCech U p)) := powCech_mem_affs haff hU p
  choose e he using fun i j : Fin (p + 1) => hdiag (powCech U p) (prCech U p i) (prCech U p j)
  have he : TraceDiag sch U p e := he
  have hE := offDiagCech_idem e fun i j => (he i j).1
  obtain ⟨b, hbE, hb⟩ : ∃ b : Γ(sch.obj (powCech U p), ⊤), b * offDiagCech e = b ∧
      ∑ σ : Equiv.Perm (Fin (p + 1)), trace_pb sch (trace_perm U p σ) b = offDiagCech e := by
    let := trace_action sch U p
    exact exists_trace_eq (Γ := Equiv.Perm (Fin (p + 1))) (offDiagCech e) hE
      (fun σ => trace_offDiag_perm he σ) (fun σ hσ => trace_offDiag_free he σ hσ)
  have hone : ∀ {Z : 𝒮} (x : Fin (p + 1) → (Z ⟶ U)) (i j : Fin (p + 1)), x i = x j →
      trace_pb sch (powLift x) (e i j) = 1 := by
    intro Z x i j hij
    refine ((he i j).2 _ (sch.map (powLift x))).2 ?_
    rw [← sch.map_comp, ← sch.map_comp, powLift_pr, powLift_pr, hij]
  refine ⟨⟨offDiagCech e, b, ?_, ?_, ?_⟩, fun hdp => hd p hdp e (fun i j => (he i j).1)
    fun i j => (he i j).2⟩
  · intro Z x
    change _ = trace_pb sch (powLift x) (offDiagCech e)
    rw [← hb, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change trace_pb sch (powLift fun i => x (σ i)) b = _
    rw [trace_powLift_perm, trace_pb_comp]
  · intro Z x i j hij hx
    change trace_pb sch (powLift x) b = 0
    rw [← hbE, map_mul, trace_offDiag_zero he _ i j hij (hone x i j hx), mul_zero]
  · intro Z x
    have hcomp : ∀ {Z' : 𝒮} (f : Z' ⟶ Z) (a : Γ(sch.obj (powCech U p), ⊤)),
        trace_pb sch f (trace_pb sch (powLift x) a) = trace_pb sch (powLift fun i => f ≫ x i) a :=
            by
      intro Z' f a
      rw [← trace_pb_comp, comp_powLift]
    let S : Sieve Z :=
      { arrows := fun Z' f => (∃ i j, i ≠ j ∧ f ≫ x i = f ≫ x j) ∨
          trace_pb sch f (trace_pb sch (powLift x) (offDiagCech e)) = 1
        downward_closed := by
          rintro Y Y' f (⟨i, j, hij, hf⟩ | hf) g
          · exact Or.inl ⟨i, j, hij, by rw [Category.assoc, Category.assoc, hf]⟩
          · exact Or.inr (by rw [trace_pb_comp, hf, map_one]) }
    refine ⟨S, (h.cover Z S).2 fun z => ?_, fun Z' f hf => ?_⟩
    · by_cases hz : ∃ i j, i < j ∧ z ∈ (sch.obj Z).basicOpen (trace_pb sch (powLift x) (e i j))
      · obtain ⟨i, j, hij, hz⟩ := hz
        obtain ⟨Z', q, hq, hzq⟩ := trace_exists_piece h Z _ (by rw [← map_mul, (he i j).1]) z hz
        refine ⟨Z', q, Or.inl ⟨i, j, hij.ne, h.faithful _ _ ?_⟩, hzq⟩
        rw [hcomp] at hq
        have := ((he i j).2 _ (sch.map (powLift fun i => q ≫ x i))).1 hq
        rwa [← sch.map_comp, ← sch.map_comp, powLift_pr, powLift_pr] at this
      · push Not at hz
        have hu : z ∈ (sch.obj Z).basicOpen (trace_pb sch (powLift x) (offDiagCech e)) := by
          rw [Scheme.mem_basicOpen_top]
          refine trace_offDiag_isUnit e
            (((sch.obj Z).presheaf.germ ⊤ z trivial).hom.comp (trace_pb sch (powLift x))) ?_
          intro i j hij hu
          exact hz i j hij ((Scheme.mem_basicOpen_top _ _ _).2 hu)
        obtain ⟨Z', q, hq, hzq⟩ := trace_exists_piece h Z _ (by rw [← map_mul, hE]) z hu
        exact ⟨Z', q, Or.inr hq, hzq⟩
    · refine hf.imp id fun hf => ?_
      rwa [hcomp] at hf

end Trace

end

section

section QF1
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasBinaryProducts 𝒮]

/-- The value of a section over `V ⨯ W` at a pair of points. -/
private def cech_ev (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V W Z : 𝒮} (v : Z ⟶ V) (z : Z ⟶ W) :
    sec G (V ⨯ W) →+ sec G Z :=
  (rest G (prod.lift v z)).hom

omit [HasBinaryProducts 𝒮] in
private theorem cech_rest_rest (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V W Z : 𝒮} (f : Z ⟶ W)
    (g : W ⟶ V) (s : sec G V) :
    (rest G f).hom ((rest G g).hom s) = (rest G (f ≫ g)).hom s := by
  change _ = (G.val.presheaf.map (f ≫ g).op).hom s
  rw [op_comp, Functor.map_comp]; rfl

omit [HasBinaryProducts 𝒮] in
private theorem cech_rest_id (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V : 𝒮} (s : sec G V) :
    (rest G (𝟙 V)).hom s = s := by
  change (G.val.presheaf.map (𝟙 (op V))).hom s = s
  rw [CategoryTheory.Functor.map_id]; rfl

private theorem cech_rest_ev (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V W Z Z' : 𝒮} (f : Z' ⟶ Z)
    (v : Z ⟶ V) (z : Z ⟶ W) (s : sec G (V ⨯ W)) :
    (rest G f).hom (cech_ev G v z s) = cech_ev G (f ≫ v) (f ≫ z) s := by
  unfold cech_ev
  rw [cech_rest_rest]
  congr 3
  apply prod.hom_ext <;> simp

private theorem cech_ev_rest (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V W V' W' Z : 𝒮}
    (g : V' ⨯ W' ⟶ V ⨯ W) (v : Z ⟶ V') (z : Z ⟶ W') (s : sec G (V ⨯ W)) :
    cech_ev G v z ((rest G g).hom s) =
      cech_ev G (prod.lift v z ≫ g ≫ prod.fst) (prod.lift v z ≫ g ≫ prod.snd) s := by
  unfold cech_ev
  rw [cech_rest_rest]
  congr 3
  apply prod.hom_ext <;> simp

private theorem cech_ev_ext (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V W : 𝒮} (s s' : sec G (V ⨯
    W))
    (h : ∀ (Z : 𝒮) (v : Z ⟶ V) (z : Z ⟶ W), cech_ev G v z s = cech_ev G v z s') : s = s' := by
  have := h (V ⨯ W) prod.fst prod.snd
  unfold cech_ev at this
  rw [prod.lift_fst_snd] at this
  rwa [cech_rest_id, cech_rest_id] at this

/-- Values of the pullback along a map of the first factor. -/
private theorem cech_ev_map (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V V' W Z : 𝒮} (φ : V ⟶ V')
    (v : Z ⟶ V) (z : Z ⟶ W) (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) V').obj G) W) :
    cech_ev G v z ((secMap ((prodPushMapCech φ).app G) W).hom s) =
      cech_ev G (v ≫ φ) z (show sec G (V' ⨯ W) from s) := by
  change cech_ev G v z ((rest G (prod.map φ (𝟙 W))).hom s) = _
  rw [cech_ev_rest]
  congr 2 <;> simp

omit [HasBinaryProducts 𝒮] in
private theorem cech_Γ_comp {U V W : 𝒮} (a : U ⟶ V) (b : V ⟶ W) (r : Γ(sch.obj W, ⊤)) :
    (Scheme.Γ.map (sch.map a).op).hom ((Scheme.Γ.map (sch.map b).op).hom r) =
      (Scheme.Γ.map (sch.map (a ≫ b)).op).hom r := by
  rw [sch.map_comp, op_comp, Functor.map_comp]
  rfl

omit [HasBinaryProducts 𝒮] in
private theorem cech_mrest_smul (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V Z : 𝒮} (f : Z ⟶ V)
    (c : Γ(sch.obj V, ⊤)) (s : msec G V) :
    (rest G f).hom (show sec G V from c • s) =
      (show sec G Z from (Scheme.Γ.map (sch.map f).op).hom c •
        (show msec G Z from (rest G f).hom (show sec G V from s))) :=
  (mrest G f).hom.map_smul c s

/-- Multiplication by a function on sections, as an additive map. -/
private def cech_smul (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V : 𝒮} (c : Γ(sch.obj V, ⊤)) :
    sec G V →+ sec G V where
  toFun s := show sec G V from c • (show msec G V from s)
  map_zero' := smul_zero (A := msec G V) c
  map_add' s t := smul_add (A := msec G V) c s t

omit [HasBinaryProducts 𝒮] in
private theorem cech_rest_smul (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V Z : 𝒮} (f : Z ⟶ V)
    (c : Γ(sch.obj V, ⊤)) (s : sec G V) :
    (rest G f).hom (cech_smul G c s) =
      cech_smul G ((Scheme.Γ.map (sch.map f).op).hom c) ((rest G f).hom s) :=
  cech_mrest_smul G f c s

omit [HasBinaryProducts 𝒮] in
private theorem cech_smul_comm (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V : 𝒮} (c c' : Γ(sch.obj
    V, ⊤))
    (s : sec G V) : cech_smul G c (cech_smul G c' s) = cech_smul G c' (cech_smul G c s) := by
  have key : ∀ (M : ModuleCat.{u} Γ(sch.obj V, ⊤)) (m : M), c • c' • m = c' • c • m := by
    intro M m
    rw [smul_smul, smul_smul, mul_comm]
  exact key (msec G V) s

private theorem cech_prodPush_smul (V : 𝒮) (G : SheafOfModules.{u} (strSheaf sch h𝒪)) (W : 𝒮ᵒᵖ)
    (r : (strSheaf sch h𝒪).obj.obj W)
    (x : ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W) :
    r • x = (show ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W from
      cech_smul G ((Scheme.Γ.map (sch.map (prod.snd : V ⨯ W.unop ⟶ W.unop)).op).hom r) x) := rfl

private theorem cech_mul_aux (V : 𝒮) (b : Γ(sch.obj V, ⊤)) (G : SheafOfModules.{u} (strSheaf sch
    h𝒪))
    (W : 𝒮ᵒᵖ) (r : (strSheaf sch h𝒪).obj.obj W)
    (s : ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W) :
    (show ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W from
      cech_smul G ((Scheme.Γ.map (sch.map (prod.fst : V ⨯ W.unop ⟶ V)).op).hom b) (r • s)) =
      r • (show ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W from
        cech_smul G ((Scheme.Γ.map (sch.map (prod.fst : V ⨯ W.unop ⟶ V)).op).hom b) s) :=
  (congrArg (cech_smul G _) (cech_prodPush_smul V G W r s)).trans
    ((cech_smul_comm G _ _ s).trans (cech_prodPush_smul V G W r _).symm)

/-- Multiplication by a function on `V`, on sections. -/
private def cech_mulLin (V : 𝒮) (b : Γ(sch.obj V, ⊤)) (G : SheafOfModules.{u} (strSheaf sch h𝒪)) (W
    : 𝒮ᵒᵖ) :
    ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W →ₗ[(strSheaf sch h𝒪).obj.obj W]
      ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W where
  toFun s := cech_smul G ((Scheme.Γ.map (sch.map (prod.fst : V ⨯ W.unop ⟶ V)).op).hom b) s
  map_add' s t := map_add (cech_smul G _) s t
  map_smul' r s := cech_mul_aux V b G W r s

/-- Multiplication by a function on `V`, as a map of modules of sections. -/
private def cech_mulHom (V : 𝒮) (b : Γ(sch.obj V, ⊤)) (G : SheafOfModules.{u} (strSheaf sch h𝒪)) (W
    : 𝒮ᵒᵖ) :
    ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W ⟶
      ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W :=
  ModuleCat.ofHom (X := ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W)
    (Y := ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G).val.obj W) (cech_mulLin V b G W)

/-- Multiplication by a function on `V`. -/
private def cech_mul (V : 𝒮) (b : Γ(sch.obj V, ⊤)) :
    prodPush (sch := sch) (h𝒪 := h𝒪) V ⟶ prodPush (sch := sch) (h𝒪 := h𝒪) V where
  app G := ⟨{
    app := fun W => cech_mulHom V b G W
    naturality := fun {W W'} f => by
      ext s
      change cech_smul G _ ((rest G (prod.map (𝟙 V) f.unop)).hom s) =
        (rest G (prod.map (𝟙 V) f.unop)).hom (cech_smul G _ s)
      rw [cech_rest_smul]
      rw [cech_Γ_comp, prod.map_fst, Category.comp_id] }⟩
  naturality G G' f := by
    ext W s
    exact ((f.val.app (op (V ⨯ W.unop))).hom.map_smul _ _).symm

private theorem cech_mul_apply (V : 𝒮) (b : Γ(sch.obj V, ⊤)) (G : SheafOfModules.{u} (strSheaf sch
    h𝒪))
    (W : 𝒮) (s : sec G (V ⨯ W)) :
    (secMap ((cech_mul V b).app G) W).hom s =
      cech_smul G ((Scheme.Γ.map (sch.map (prod.fst : V ⨯ W ⟶ V)).op).hom b) s := rfl

/-- Values of a multiple. -/
private theorem cech_ev_mul (V : 𝒮) (b : Γ(sch.obj V, ⊤)) (G : SheafOfModules.{u} (strSheaf sch h𝒪))
    {W Z : 𝒮} (v : Z ⟶ V) (z : Z ⟶ W)
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) V).obj G) W) :
    cech_ev G v z ((secMap ((cech_mul V b).app G) W).hom s) =
      cech_smul G ((Scheme.Γ.map (sch.map v).op).hom b)
        (cech_ev G v z (show sec G (V ⨯ W) from s)) := by
  rw [cech_mul_apply]
  unfold cech_ev
  rw [cech_rest_smul, cech_Γ_comp, prod.lift_fst]

omit [HasBinaryProducts 𝒮] in
private theorem cech_smul_zero_left (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V : 𝒮} (s : sec G
    V) :
    cech_smul G (0 : Γ(sch.obj V, ⊤)) s = 0 :=
  zero_smul Γ(sch.obj V, ⊤) (show msec G V from s)

omit [HasBinaryProducts 𝒮] in
private theorem cech_smul_one (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V : 𝒮} (s : sec G V) :
    cech_smul G (1 : Γ(sch.obj V, ⊤)) s = s :=
  one_smul Γ(sch.obj V, ⊤) (show msec G V from s)

omit [HasBinaryProducts 𝒮] in
private theorem cech_smul_sum (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V : 𝒮} {ι : Type*} (T :
    Finset ι)
    (c : ι → Γ(sch.obj V, ⊤)) (s : sec G V) :
    ∑ i ∈ T, cech_smul G (c i) s = cech_smul G (∑ i ∈ T, c i) s :=
  (Finset.sum_smul (M := msec G V) (s := T) (f := c) (x := s)).symm

/-- `secMap` as an additive map. -/
private def cech_secMapHom (F G : SheafOfModules.{u} (strSheaf sch h𝒪)) (V : 𝒮) (s : sec F V) :
    (F ⟶ G) →+ sec G V where
  toFun f := (secMap f V).hom s
  map_zero' := rfl
  map_add' _ _ := rfl

omit [HasBinaryProducts 𝒮] in
private theorem cech_secMap_comp {F G H : SheafOfModules.{u} (strSheaf sch h𝒪)} (f : F ⟶ G) (g : G ⟶
    H)
    (V : 𝒮) (s : sec F V) : (secMap (f ≫ g) V).hom s = (secMap g V).hom ((secMap f V).hom s) :=
  rfl

omit [HasBinaryProducts 𝒮] in
private theorem cech_hom_ext {F G : SheafOfModules.{u} (strSheaf sch h𝒪)} (f g : F ⟶ G)
    (h : ∀ (W : 𝒮) (s : sec F W), (secMap f W).hom s = (secMap g W).hom s) : f = g := by
  ext W s
  exact h W.unop s

end QF1

end

section

section QF2
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}

/-- Sections agreeing on a cover are equal. -/
private theorem cech_sec_ext (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V : 𝒮} (S : Sieve V) (hS :
    S ∈ 𝒯 V)
    (s t : sec G V) (h : ∀ ⦃Z : 𝒮⦄ (f : Z ⟶ V), S f → (rest G f).hom s = (rest G f).hom t) :
    s = t := by
  have h2 := (((isSheaf_iff_isSheaf_of_type _ _).1
    (Presheaf.isSheaf_comp_of_isSheaf 𝒯 G.val.presheaf (CategoryTheory.forget _) G.isSheaf))
      S hS).isSeparatedFor
  exact h2.ext fun Z f hf => h f hf

variable [HasBinaryProducts 𝒮]

/-- The permutation of the factors. -/
private def cech_perm (U : 𝒮) (p : ℕ) (σ : Equiv.Perm (Fin (p + 1))) : powCech U p ⟶ powCech U p :=
  powLift fun i => prCech U p (σ i)

/-- The face omitting the `i`-th factor. -/
private def cech_face (U : 𝒮) (p : ℕ) (i : Fin (p + 2)) : powCech U (p + 1) ⟶ powCech U p :=
  powLift fun k => prCech U (p + 1) (i.succAbove k)

private theorem cech_lift_perm {U Z : 𝒮} {p : ℕ} (x : Fin (p + 1) → (Z ⟶ U)) (σ : Equiv.Perm (Fin (p
    + 1))) :
    powLift x ≫ cech_perm U p σ = powLift fun i => x (σ i) := by
  unfold cech_perm
  rw [comp_powLift]
  simp only [powLift_pr]

private theorem cech_lift_face {U Z : 𝒮} {p : ℕ} (x : Fin (p + 2) → (Z ⟶ U)) (i : Fin (p + 2)) :
    powLift x ≫ cech_face U p i = powLift fun k => x (i.succAbove k) := by
  unfold cech_face
  rw [comp_powLift]
  simp only [powLift_pr]

/-- The alternating projector. -/
private def cech_proj {U : 𝒮} {p : ℕ} (D : TraceData sch 𝒯 U p) :
    prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p) ⟶ prodPush (powCech U p) :=
  ∑ σ : Equiv.Perm (Fin (p + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
    (cech_mul (powCech U p) D.b ≫ prodPushMapCech (cech_perm U p σ))

/-- The Čech differential. -/
private def cech_diff (U : 𝒮) (p : ℕ) :
    prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p) ⟶ prodPush (powCech U (p + 1)) :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • prodPushMapCech (cech_face U p i)

/-- The value of a section over `U_p ⨯ W` at a tuple of points. -/
private def cech_tev (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {U W : 𝒮} {p : ℕ}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W) {Z : 𝒮} (z : Z ⟶ W)
    (x : Fin (p + 1) → (Z ⟶ U)) : sec G Z :=
  cech_ev G (powLift x) z (show sec G (powCech U p ⨯ W) from s)

omit [HasBinaryProducts 𝒮] in
private theorem cech_app_sum
    {F F' : SheafOfModules.{u} (strSheaf sch h𝒪) ⥤ SheafOfModules.{u} (strSheaf sch h𝒪)}
    {ι : Type*} (T : Finset ι) (c : ι → ℤ) (α : ι → (F ⟶ F'))
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) (W : 𝒮) (s : sec (F.obj G) W) :
    (secMap ((∑ i ∈ T, c i • α i).app G) W).hom s =
      ∑ i ∈ T, c i • (secMap ((α i).app G) W).hom s := by
  rw [NatTrans.app_sum]
  refine (map_sum (cech_secMapHom _ _ W s) _ T).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [NatTrans.app_zsmul]
  exact map_zsmul (cech_secMapHom _ _ W s) _ _

private theorem cech_tev_proj {U : 𝒮} {p : ℕ} (D : TraceData sch 𝒯 U p)
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W Z : 𝒮} (z : Z ⟶ W) (x : Fin (p + 1) → (Z ⟶ U))
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W) :
    cech_tev G ((secMap ((cech_proj D).app G) W).hom s) z x =
      ∑ σ : Equiv.Perm (Fin (p + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
        cech_smul G (fnAt D.b fun i => x (σ i)) (cech_tev G s z fun i => x (σ i)) := by
  unfold cech_proj cech_tev
  rw [cech_app_sum]
  refine (map_sum (cech_ev G (powLift x) z) _ _).trans (Finset.sum_congr rfl fun σ _ => ?_)
  refine (map_zsmul (cech_ev G (powLift x) z) _ _).trans (congrArg _ ?_)
  rw [NatTrans.comp_app, cech_secMap_comp, cech_ev_map, cech_lift_perm]
  exact cech_ev_mul _ _ _ _ _ _

private theorem cech_tev_diff {U : 𝒮} {p : ℕ}
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W Z : 𝒮} (z : Z ⟶ W) (x : Fin (p + 2) → (Z ⟶ U))
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W) :
    cech_tev G ((secMap ((cech_diff U p).app G) W).hom s) z x = dFun (cech_tev G s z) x := by
  unfold cech_diff cech_tev dFun
  rw [cech_app_sum]
  refine (map_sum (cech_ev G (powLift x) z) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (map_zsmul (cech_ev G (powLift x) z) _ _).trans (congrArg _ ?_)
  rw [cech_ev_map, cech_lift_face]

private theorem cech_tev_ext (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {U W : 𝒮} {p : ℕ}
    (s s' : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W)
    (h : ∀ (Z : 𝒮) (z : Z ⟶ W) (x : Fin (p + 1) → (Z ⟶ U)), cech_tev G s z x = cech_tev G s' z x) :
    s = s' := by
  let s₁ : sec G (powCech U p ⨯ W) := s
  let s₂ : sec G (powCech U p ⨯ W) := s'
  have key : ∀ (Z : 𝒮) (v : Z ⟶ powCech U p) (z : Z ⟶ W), cech_ev G v z s₁ = cech_ev G v z s₂ := by
    intro Z v z
    have h1 : cech_ev G (powLift fun i => v ≫ prCech U p i) z s₁ =
      cech_ev G (powLift fun i => v ≫ prCech U p i) z s₂ := h Z z fun i => v ≫ prCech U p i
    rwa [powLift_pr_self] at h1
  have e : s₁ = s₂ := cech_ev_ext G s₁ s₂ key
  exact e

private theorem cech_rest_tev (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {U W : 𝒮} {p : ℕ}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W) {Z Z' : 𝒮} (f : Z' ⟶ Z)
    (z : Z ⟶ W) (x : Fin (p + 1) → (Z ⟶ U)) :
    (rest G f).hom (cech_tev G s z x) = cech_tev G s (f ≫ z) fun i => f ≫ x i := by
  unfold cech_tev
  rw [cech_rest_ev, comp_powLift]

/-- Values of a restriction. -/
private theorem cech_tev_rest (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {U W W' : 𝒮} {p : ℕ} (g :
    W' ⟶ W)
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W) {Z : 𝒮}
    (z : Z ⟶ W') (x : Fin (p + 1) → (Z ⟶ U)) :
    cech_tev G ((rest ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) g).hom s) z x =
      cech_tev G s (z ≫ g) x := by
  have key := cech_ev_rest G (prod.map (𝟙 (powCech U p)) g) (powLift x) z
    (show sec G (powCech U p ⨯ W) from s)
  have e1 : prod.lift (powLift x) z ≫ prod.map (𝟙 (powCech U p)) g ≫ prod.fst = powLift x := by
    simp
  have e2 : prod.lift (powLift x) z ≫ prod.map (𝟙 (powCech U p)) g ≫ prod.snd = z ≫ g := by
    simp
  rw [e1, e2] at key
  exact key

/-- Alternating sections vanishing on the diagonals. -/
private def cech_isAlt (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {U W : 𝒮} {p : ℕ}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W) : Prop :=
  ∀ (Z : 𝒮) (z : Z ⟶ W), IsAltFun (cech_tev G s z)

private theorem cech_isAlt_proj {U : 𝒮} {p : ℕ} (D : TraceData sch 𝒯 U p)
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W : 𝒮}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W) :
    cech_isAlt G ((secMap ((cech_proj D).app G) W).hom s) := by
  refine fun Z z => ⟨fun τ x => ?_, fun x i j hij e => ?_⟩
  · rw [cech_tev_proj, cech_tev_proj, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    rw [Equiv.coe_mulLeft, smul_smul, map_mul, Units.val_mul, ← mul_assoc]
    have h : (((Equiv.Perm.sign τ : ℤˣ) : ℤ) * ((Equiv.Perm.sign τ : ℤˣ) : ℤ)) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [h, one_mul]
    rfl
  · rw [cech_tev_proj]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [D.diag _ (σ.symm i) (σ.symm j) (by simpa using hij) (by simpa using e),
      cech_smul_zero_left, smul_zero]

private theorem cech_rest_fnAt {U Z Z' : 𝒮} {p : ℕ} (b : Γ(sch.obj (powCech U p), ⊤)) (f : Z' ⟶ Z)
    (x : Fin (p + 1) → (Z ⟶ U)) :
    (Scheme.Γ.map (sch.map f).op).hom (fnAt b x) = fnAt b fun i => f ≫ x i := by
  unfold fnAt
  rw [cech_Γ_comp, comp_powLift]

private theorem cech_tev_proj_of_isAlt {U : 𝒮} {p : ℕ} (D : TraceData sch 𝒯 U p)
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W : 𝒮}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W) (hs : cech_isAlt G s)
    {Z : 𝒮} (z : Z ⟶ W) (x : Fin (p + 1) → (Z ⟶ U)) :
    cech_tev G ((secMap ((cech_proj D).app G) W).hom s) z x =
      cech_smul G (fnAt D.E x) (cech_tev G s z x) := by
  rw [cech_tev_proj, ← D.trace, ← cech_smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [(hs Z z).1 σ x, map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul]

private theorem cech_proj_of_isAlt {U : 𝒮} {p : ℕ} (D : TraceData sch 𝒯 U p)
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W : 𝒮}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W) (hs : cech_isAlt G s) :
    (secMap ((cech_proj D).app G) W).hom s = s := by
  refine cech_tev_ext G _ _ fun Z z x => ?_
  obtain ⟨S, hS, hx⟩ := D.loc x
  refine cech_sec_ext G S hS _ _ fun Z' f hf => ?_
  rw [cech_tev_proj_of_isAlt D G s hs, cech_rest_smul, cech_rest_tev, cech_rest_fnAt]
  rcases hx f hf with ⟨i, j, hij, e⟩ | h1
  · rw [(hs Z' (f ≫ z)).2 _ i j hij e, map_zero]
  · rw [h1, cech_smul_one]

end QF2

end

section

section QF3
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Monomorphisms are injective on sections. -/
private theorem cech_secMap_injective {M N : SheafOfModules.{u} (strSheaf sch h𝒪)} (φ : M ⟶ N) [Mono
    φ]
    (V : 𝒮) (s s' : sec M V) (h : (secMap φ V).hom s = (secMap φ V).hom s') : s = s' := by
  have := SheafOfModules.Finite.evaluationPreservesFiniteLimits (R := strSheaf sch h𝒪) (op V)
  have hm : Mono ((SheafOfModules.evaluation (strSheaf sch h𝒪) (op V)).map φ) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 hm h

/-- Exactness from local lifts of sections. -/
private theorem cech_exact_of_local {S : ShortComplex (SheafOfModules.{u} (strSheaf sch h𝒪))}
    (h : ∀ (W : 𝒮) (s : sec S.X₂ W), (secMap S.g W).hom s = 0 → ∃ T ∈ 𝒯 W, ∀ ⦃Z : 𝒮⦄ (f : Z ⟶ W),
      T f → ∃ t : sec S.X₁ Z, (secMap S.f Z).hom t = (rest S.X₂ f).hom s) : S.Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  have hl : Sheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf (strSheaf sch h𝒪)).map (kernel.lift S.g S.f S.zero)) := by
    constructor
    intro W y
    have h0 : (secMap S.g W).hom ((secMap (kernel.ι S.g) W).hom y) = 0 := by
      rw [← cech_secMap_comp, kernel.condition]
      rfl
    obtain ⟨T, hT, hl⟩ := h W _ h0
    refine 𝒯.superset_covering ?_ hT
    intro Z f hf
    obtain ⟨t, ht⟩ := hl f hf
    refine ⟨t, cech_secMap_injective (kernel.ι S.g) Z _ _ ?_⟩
    refine (cech_secMap_comp (kernel.lift S.g S.f S.zero) (kernel.ι S.g) Z t).symm.trans ?_
    rw [kernel.lift_ι, ht]
    exact (congrArg (fun a => a.hom y)
      (((SheafOfModules.toSheaf (strSheaf sch h𝒪)).map (kernel.ι S.g)).hom.naturality f.op)).symm
  have := Sheaf.epi_of_isLocallySurjective
    ((SheafOfModules.toSheaf (strSheaf sch h𝒪)).map (kernel.lift S.g S.f S.zero))
  exact (SheafOfModules.toSheaf (strSheaf sch h𝒪)).epi_of_epi_map this

omit [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}] in
private theorem cech_isZero {M : SheafOfModules.{u} (strSheaf sch h𝒪)}
    (h : ∀ (W : 𝒮) (s : sec M W), s = 0) : 𝟙 M = 0 :=
  cech_hom_ext _ _ fun W s => (h W _).trans (h W ((secMap (0 : M ⟶ M) W).hom s)).symm

end QF3

end

section

private theorem cech_dFun_sub {α N : Type*} [AddCommGroup N] {n : ℕ} (φ ψ : (Fin n → α) → N)
    (x : Fin (n + 1) → α) : dFun (fun y => φ y - ψ y) x = dFun φ x - dFun ψ x := by
  unfold dFun
  simp only [smul_sub, Finset.sum_sub_distrib]

private theorem cech_dFun_dFun {α N : Type*} [AddCommGroup N] : ∀ {n : ℕ} (φ : (Fin n → α) → N)
    (x : Fin (n + 2) → α), dFun (dFun φ) x = 0
  | 0, φ, x => by
    unfold dFun
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have e : ∀ a b : Fin 0 → α, φ a = φ b := fun a b => congrArg φ (Subsingleton.elim a b)
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
    rw [e _ (fun k => x ((1 : Fin 2).succAbove ((0 : Fin 1).succAbove k))), add_neg_cancel]
  | n + 1, φ, x => by
    rw [← Fin.cons_self_tail x, dFun_cons]
    have e : (fun y : Fin (n + 1) → α => dFun φ (Fin.cons (x 0) y)) =
        fun y => φ y - dFun (fun w : Fin n → α => φ (Fin.cons (x 0) w)) y := by
      funext y
      exact dFun_cons φ (x 0) y
    rw [e, cech_dFun_sub, cech_dFun_dFun, sub_zero, sub_self]

section QF4
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasBinaryProducts 𝒮]

omit [HasBinaryProducts 𝒮] in
private theorem cech_nat_ext {F F' : SheafOfModules.{u} (strSheaf sch h𝒪) ⥤
      SheafOfModules.{u} (strSheaf sch h𝒪)} (α β : F ⟶ F')
    (h : ∀ (G : SheafOfModules.{u} (strSheaf sch h𝒪)) (W : 𝒮) (s : sec (F.obj G) W),
      (secMap (α.app G) W).hom s = (secMap (β.app G) W).hom s) : α = β := by
  ext1
  funext G
  exact cech_hom_ext _ _ (h G)

private theorem cech_isAlt_of_proj {U : 𝒮} {p : ℕ} (D : TraceData sch 𝒯 U p)
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W : 𝒮}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W)
    (h : (secMap ((cech_proj D).app G) W).hom s = s) : cech_isAlt G s := by
  have := cech_isAlt_proj D G s
  rwa [h] at this

private theorem cech_proj_idem {U : 𝒮} {p : ℕ} (D : TraceData sch 𝒯 U p) :
    cech_proj (h𝒪 := h𝒪) D ≫ cech_proj D = cech_proj D := by
  refine cech_nat_ext _ _ fun G W s => ?_
  rw [NatTrans.comp_app, cech_secMap_comp]
  exact cech_proj_of_isAlt D G _ (cech_isAlt_proj D G s)

private theorem cech_isAlt_diff (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {U W : 𝒮} {p : ℕ}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) W) (hs : cech_isAlt G s) :
    cech_isAlt G ((secMap ((cech_diff U p).app G) W).hom s) := by
  intro Z z
  have e : cech_tev G ((secMap ((cech_diff U p).app G) W).hom s) z = dFun (cech_tev G s z) :=
    funext fun x => cech_tev_diff G z x s
  rw [e]
  exact isAltFun_dFun (hs Z z)

private theorem cech_proj_diff_proj {U : 𝒮} {p : ℕ} (D : TraceData sch 𝒯 U p)
    (D' : TraceData sch 𝒯 U (p + 1)) :
    cech_proj (h𝒪 := h𝒪) D ≫ cech_diff U p ≫ cech_proj D' = cech_proj D ≫ cech_diff U p := by
  refine cech_nat_ext _ _ fun G W s => ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, cech_secMap_comp, cech_secMap_comp,
    cech_secMap_comp]
  exact cech_proj_of_isAlt D' G _ (cech_isAlt_diff G _ (cech_isAlt_proj D G s))

private theorem cech_diff_diff (U : 𝒮) (p : ℕ) :
    cech_diff (sch := sch) (h𝒪 := h𝒪) U p ≫ cech_diff U (p + 1) = 0 := by
  refine cech_nat_ext _ _ fun G W s => ?_
  rw [NatTrans.comp_app, cech_secMap_comp]
  refine cech_tev_ext G _ _ fun Z z x => ?_
  rw [cech_tev_diff]
  have e : cech_tev G ((secMap ((cech_diff U p).app G) W).hom s) z = dFun (cech_tev G s z) :=
    funext fun x => cech_tev_diff G z x s
  rw [e, cech_dFun_dFun]
  exact (map_zero (cech_ev G (powLift x) z)).symm

/-- The unit into `prodPush U_0`. -/
private def cech_unit (U : 𝒮) : 𝟭 _ ⟶ prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U 0) :=
  prodPushUnitCech (powCech U 0)

private theorem cech_tev_unit (U : 𝒮) (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W : 𝒮} (s : sec
    G W)
    {Z : 𝒮} (z : Z ⟶ W) (x : Fin 1 → (Z ⟶ U)) :
    cech_tev (p := 0) G ((secMap ((cech_unit U).app G) W).hom s) z x = (rest G z).hom s := by
  have e : (secMap ((cech_unit U).app G) W).hom s =
      (show sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U 0)).obj G) W from
        (rest G (prod.snd : powCech U 0 ⨯ W ⟶ W)).hom s) := by
    refine (prodPushUnitCech_app_val_app (powCech U 0) G W s).trans ?_
    rw [forgetAdjStar_counit_Cech]
    rfl
  rw [e]
  unfold cech_tev cech_ev
  refine (cech_rest_rest G _ _ s).trans ?_
  rw [prod.lift_snd]

private theorem cech_isAlt_zero (U : 𝒮) (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W : 𝒮}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U 0)).obj G) W) :
    cech_isAlt (p := 0) G s := by
  have h1 : ∀ i j : Fin (0 + 1), i = j := fun i j =>
    (Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm
  refine fun Z z => ⟨fun σ x => ?_, fun x i j hij _ => absurd (h1 i j) hij⟩
  have : σ = 1 := Equiv.ext fun i => h1 _ _
  subst this
  simp

private theorem cech_unit_proj {U : 𝒮} (D : TraceData sch 𝒯 U 0) :
    cech_unit (h𝒪 := h𝒪) U ≫ cech_proj D = cech_unit U := by
  refine cech_nat_ext _ _ fun G W s => ?_
  rw [NatTrans.comp_app, cech_secMap_comp]
  exact cech_proj_of_isAlt D G _ (cech_isAlt_zero U G _)

private theorem cech_unit_diff (U : 𝒮) : cech_unit (sch := sch) (h𝒪 := h𝒪) U ≫ cech_diff U 0 = 0
    := by
  refine cech_nat_ext _ _ fun G W s => ?_
  rw [NatTrans.comp_app, cech_secMap_comp]
  refine cech_tev_ext G _ _ fun Z z x => ?_
  rw [cech_tev_diff]
  unfold dFun
  simp only [cech_tev_unit]
  rw [Fin.sum_univ_two]
  refine Eq.trans ?_ (map_zero (cech_ev G (powLift x) z)).symm
  simp

end QF4

end

section

section QF5
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasBinaryProducts 𝒮]

omit [HasBinaryProducts 𝒮] in
private theorem cech_rest_secMap {F G : SheafOfModules.{u} (strSheaf sch h𝒪)} (φ : F ⟶ G) {W V : 𝒮}
    (f : W ⟶ V) (s : sec F V) :
    (rest G f).hom ((secMap φ V).hom s) = (secMap φ W).hom ((rest F f).hom s) :=
  (congrArg (fun a => a.hom s)
    (((SheafOfModules.toSheaf (strSheaf sch h𝒪)).map φ).hom.naturality f.op)).symm

/-- Local contraction in degree `0`. -/
private theorem cech_contract_zero {U : 𝒮} (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W : 𝒮}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U 0)).obj G) W)
    (hd : (secMap ((cech_diff U 0).app G) W).hom s = 0) {Z : 𝒮} (z : Z ⟶ W) (v : Z ⟶ U) :
    ∃ t : sec G Z, (secMap ((cech_unit U).app G) Z).hom t =
      (rest ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U 0)).obj G) z).hom s := by
  refine ⟨cech_tev (p := 0) G s z fun _ => v, ?_⟩
  refine cech_tev_ext (p := 0) G _ _ fun Z' z' x => ?_
  rw [cech_tev_unit, cech_rest_tev, cech_tev_rest]
  have h := cech_tev_diff G (z' ≫ z) (Fin.cons (z' ≫ v) x) s
  rw [hd, dFun_cons] at h
  have h0 : (0 : sec G Z') = _ := (map_zero (cech_ev G (powLift _) (z' ≫ z))).symm.trans h
  have h1 := (sub_eq_zero.1 h0.symm)
  rw [h1]
  unfold dFun
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

/-- The map `cons` on the powers: `U_p ⨯ Z ⟶ U_{p + 1}` with first component the point `v`. -/
private def cech_consMap {U Z : 𝒮} (p : ℕ) (v : Z ⟶ U) : powCech U p ⨯ Z ⟶ powCech U (p + 1) :=
  powLift (Fin.cons (prod.snd ≫ v) fun i => prod.fst ≫ prCech U p i)

/-- Local contraction in higher degrees. -/
private theorem cech_contract_succ {U : 𝒮} (p : ℕ) (D : TraceData sch 𝒯 U p)
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W : 𝒮}
    (s : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U (p + 1))).obj G) W)
    (hs : cech_isAlt G s)
    (hd : (secMap ((cech_diff U (p + 1)).app G) W).hom s = 0) {Z : 𝒮} (z : Z ⟶ W) (v : Z ⟶ U) :
    ∃ t : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) Z,
      (secMap ((cech_proj D).app G) Z).hom t = t ∧
      (secMap ((cech_diff U p).app G) Z).hom t =
        (rest ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U (p + 1))).obj G) z).hom s := by
  let t₀ : sec G (powCech U p ⨯ Z) := cech_ev G (cech_consMap p v) (prod.snd ≫ z)
    (show sec G (powCech U (p + 1) ⨯ W) from s)
  let t : sec ((prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p)).obj G) Z := t₀
  have ht : ∀ (Z' : 𝒮) (z' : Z' ⟶ Z) (x : Fin (p + 1) → (Z' ⟶ U)),
      cech_tev G t z' x = cech_tev G s (z' ≫ z) (Fin.cons (z' ≫ v) x) := by
    intro Z' z' x
    change (rest G (prod.lift (powLift x) z')).hom t₀ = _
    refine (cech_rest_ev G _ _ _ _).trans ?_
    unfold cech_tev cech_consMap
    rw [comp_powLift]
    congr 2
    · congr 1
      funext i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp [powLift_pr]
    · simp
  have hta : cech_isAlt G t := by
    intro Z' z'
    have e : cech_tev G t z' = fun x => cech_tev G s (z' ≫ z) (Fin.cons (z' ≫ v) x) :=
      funext fun x => ht Z' z' x
    rw [e]
    exact isAltFun_cons (hs Z' (z' ≫ z)) _
  refine ⟨t, cech_proj_of_isAlt D G t hta, ?_⟩
  refine cech_tev_ext G _ _ fun Z' z' x => ?_
  rw [cech_tev_diff, cech_tev_rest]
  have h := cech_tev_diff G (z' ≫ z) (Fin.cons (z' ≫ v) x) s
  rw [hd, dFun_cons] at h
  have h0 : (0 : sec G Z') = _ := (map_zero (cech_ev G (powLift _) (z' ≫ z))).symm.trans h
  have h1 := (sub_eq_zero.1 h0.symm)
  rw [h1]
  congr 1
  funext y
  exact ht Z' z' y

end QF5

end

section

section QF6
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasBinaryProducts 𝒮]

omit [HasBinaryProducts 𝒮] in
private theorem cech_secMap_of_eq {F G H : SheafOfModules.{u} (strSheaf sch h𝒪)} {f : F ⟶ G} {g : G
    ⟶ H}
    {k : F ⟶ H} (h : f ≫ g = k) (V : 𝒮) (s : sec F V) :
    (secMap g V).hom ((secMap f V).hom s) = (secMap k V).hom s := by
  subst h; rfl

/-- Lifting cycles of degree `0` over the cover. -/
private theorem cech_lift_zero {U : 𝒮}
    {C₀ : SheafOfModules.{u} (strSheaf sch h𝒪) ⥤ SheafOfModules.{u} (strSheaf sch h𝒪)}
    (i : C₀ ⟶ prodPush (powCech U 0)) (r : prodPush (powCech U 0) ⟶ C₀) (hir : i ≫ r = 𝟙 _)
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W Z : 𝒮} (c : sec (C₀.obj G) W)
    (hd : (secMap ((cech_diff U 0).app G) W).hom ((secMap (i.app G) W).hom c) = 0)
    (f : Z ⟶ W) (v : Z ⟶ U) :
    ∃ t : sec G Z, (secMap ((cech_unit U ≫ r).app G) Z).hom t = (rest (C₀.obj G) f).hom c := by
  obtain ⟨t, ht⟩ := cech_contract_zero G _ hd f v
  refine ⟨t, ?_⟩
  have h1 := congrArg (secMap (r.app G) Z).hom ht
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  · refine (congrArg (secMap (r.app G) Z).hom (cech_rest_secMap (i.app G) f c)).trans ?_
    exact (cech_secMap_of_eq (k := 𝟙 _) (by rw [← NatTrans.comp_app, hir]; rfl) Z _).trans rfl

/-- Lifting cycles of positive degree over the cover. -/
private theorem cech_lift_succ {U : 𝒮} (n : ℕ) (D : TraceData sch 𝒯 U n) (D' : TraceData sch 𝒯 U (n
    + 1))
    {C C' : SheafOfModules.{u} (strSheaf sch h𝒪) ⥤ SheafOfModules.{u} (strSheaf sch h𝒪)}
    (i : C ⟶ prodPush (powCech U n)) (r : prodPush (powCech U n) ⟶ C)
    (hri : r ≫ i = cech_proj D)
    (i' : C' ⟶ prodPush (powCech U (n + 1))) (r' : prodPush (powCech U (n + 1)) ⟶ C')
    (hir' : i' ≫ r' = 𝟙 _) (hia' : i' ≫ cech_proj D' = i')
    (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W Z : 𝒮} (c : sec (C'.obj G) W)
    (hd : (secMap ((cech_diff U (n + 1)).app G) W).hom ((secMap (i'.app G) W).hom c) = 0)
    (f : Z ⟶ W) (v : Z ⟶ U) :
    ∃ t : sec (C.obj G) Z, (secMap ((i ≫ cech_diff U n ≫ r').app G) Z).hom t =
      (rest (C'.obj G) f).hom c := by
  have hc : (secMap ((cech_proj D').app G) W).hom ((secMap (i'.app G) W).hom c) =
      (secMap (i'.app G) W).hom c :=
    cech_secMap_of_eq (by rw [← NatTrans.comp_app, hia']) W c
  obtain ⟨t, ht, hdt⟩ := cech_contract_succ n D G _ (cech_isAlt_of_proj D' G _ hc) hd f v
  refine ⟨(secMap (r.app G) Z).hom t, ?_⟩
  have h0 : (secMap (i.app G) Z).hom ((secMap (r.app G) Z).hom t) = t :=
    (cech_secMap_of_eq (by rw [← NatTrans.comp_app, hri]) Z t).trans ht
  have h1 := congrArg (secMap (r'.app G) Z).hom hdt
  refine Eq.trans ?_ (h1.trans ?_)
  · have h2 := congrArg (fun y => (secMap (r'.app G) Z).hom
      ((secMap ((cech_diff U n).app G) Z).hom y)) h0
    exact Eq.trans rfl h2
  · refine (congrArg (secMap (r'.app G) Z).hom (cech_rest_secMap (i'.app G) f c)).trans ?_
    exact (cech_secMap_of_eq (k := 𝟙 _) (by rw [← NatTrans.comp_app, hir']; rfl) Z _).trans rfl

/-- Alternating cochains vanish when `E = 0`. -/
private theorem cech_isZero_of_E {U : 𝒮} (n : ℕ) (D : TraceData sch 𝒯 U n) (hD : D.E = 0)
    {C : SheafOfModules.{u} (strSheaf sch h𝒪) ⥤ SheafOfModules.{u} (strSheaf sch h𝒪)}
    (i : C ⟶ prodPush (powCech U n)) (r : prodPush (powCech U n) ⟶ C) (hir : i ≫ r = 𝟙 _)
    (hia : i ≫ cech_proj D = i) (G : SheafOfModules.{u} (strSheaf sch h𝒪)) : 𝟙 (C.obj G) = 0 := by
  refine cech_isZero fun W c => ?_
  have hc : (secMap ((cech_proj D).app G) W).hom ((secMap (i.app G) W).hom c) =
      (secMap (i.app G) W).hom c :=
    cech_secMap_of_eq (by rw [← NatTrans.comp_app, hia]) W c
  have h1 : (secMap (i.app G) W).hom c = 0 := by
    refine hc.symm.trans (cech_tev_ext G _ _ fun Z z x => ?_)
    rw [cech_tev_proj_of_isAlt D G _ (cech_isAlt_of_proj D G _ hc), hD]
    have e0 : fnAt (0 : Γ(sch.obj (powCech U n), ⊤)) x = 0 := map_zero _
    rw [e0, cech_smul_zero_left]
    exact (map_zero (cech_ev G (powLift x) z)).symm
  have h2 : (secMap (r.app G) W).hom ((secMap (i.app G) W).hom c) = c :=
    (cech_secMap_of_eq (k := 𝟙 _) (by rw [← NatTrans.comp_app, hir]; rfl) W _).trans rfl
  rw [← h2, h1, map_zero]

variable [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The retracts of alternating cochains form a finite resolution. -/
private theorem cech_resolution_aux [IsGrothendieckAbelian.{u} (SheafOfModules.{u} (strSheaf sch
    h𝒪))]
    {U : 𝒮} (hpow : ∀ p, powCech U p ∈ affs sch)
    (hcov : ∀ W : 𝒮, Sieve.generate (Presieve.singleton (prod.fst : W ⨯ U ⟶ W)) ∈ 𝒯 W)
    (d : ℕ) (D : ∀ p, TraceData sch 𝒯 U p) (hD : ∀ p, d ≤ p → (D p).E = 0)
    (C : ℕ → SheafOfModules.{u} (strSheaf sch h𝒪) ⥤ SheafOfModules.{u} (strSheaf sch h𝒪))
    (i : ∀ p, C p ⟶ prodPush (powCech U p)) (r : ∀ p, prodPush (powCech U p) ⟶ C p)
    (hir : ∀ p, i p ≫ r p = 𝟙 _) (hri : ∀ p, r p ≫ i p = cech_proj (D p))
    (hadd : ∀ p, (C p).Additive) :
    FiniteResolution (fun V : affs sch => prodPush (sch := sch) (h𝒪 := h𝒪) V.1) := by
  have hia : ∀ p, i p ≫ cech_proj (D p) = i p := fun p => by
    rw [← hri, ← Category.assoc, hir, Category.id_comp]
  have hidi : ∀ p, i p ≫ cech_diff U p ≫ cech_proj (D (p + 1)) = i p ≫ cech_diff U p := fun p => by
    rw [← hia p, Category.assoc, cech_proj_diff_proj, Category.assoc]
  let δ : ∀ p, C p ⟶ C (p + 1) := fun p => i p ≫ cech_diff U p ≫ r (p + 1)
  let ε : 𝟭 _ ⟶ C 0 := cech_unit U ≫ r 0
  have hεi : ε ≫ i 0 = cech_unit U := by
    change (cech_unit U ≫ r 0) ≫ i 0 = _
    rw [Category.assoc, hri, cech_unit_proj]
  have hδi : ∀ p, δ p ≫ i (p + 1) = i p ≫ cech_diff U p := fun p => by
    change (i p ≫ cech_diff U p ≫ r (p + 1)) ≫ i (p + 1) = _
    rw [Category.assoc, Category.assoc, hri, hidi]
  have hεδ : ε ≫ δ 0 = 0 := by
    change ε ≫ i 0 ≫ cech_diff U 0 ≫ r 1 = 0
    rw [← Category.assoc, hεi, ← Category.assoc, cech_unit_diff, zero_comp]
  have hδδ : ∀ p, δ p ≫ δ (p + 1) = 0 := fun p => by
    change δ p ≫ i (p + 1) ≫ cech_diff U (p + 1) ≫ r (p + 2) = 0
    rw [← Category.assoc, hδi, Category.assoc, ← Category.assoc (cech_diff U p), cech_diff_diff,
      zero_comp, comp_zero]
  have app : ∀ {F F' F'' : SheafOfModules.{u} (strSheaf sch h𝒪) ⥤
      SheafOfModules.{u} (strSheaf sch h𝒪)} {α : F ⟶ F'} {β : F' ⟶ F''} {γ : F ⟶ F''}
      (_ : α ≫ β = γ) (G : SheafOfModules.{u} (strSheaf sch h𝒪)),
      α.app G ≫ β.app G = γ.app G := by
    intro F F' F'' α β γ h G
    rw [← h, NatTrans.comp_app]
  have hdc : ∀ p G W (c : sec ((C p).obj G) W), (secMap ((δ p).app G) W).hom c = 0 →
      (secMap ((cech_diff U p).app G) W).hom ((secMap ((i p).app G) W).hom c) = 0 := by
    intro p G W c h
    rw [cech_secMap_of_eq (app rfl G) W c, ← cech_secMap_of_eq (app (hδi p) G) W c, h, map_zero]
  have hcov' : ∀ (W : 𝒮) {Z : 𝒮} (f : Z ⟶ W),
      Sieve.generate (Presieve.singleton (prod.fst : W ⨯ U ⟶ W)) f → Nonempty (Z ⟶ U) := by
    rintro W Z _ ⟨Y, k, _, ⟨⟩, rfl⟩
    exact ⟨k ≫ prod.snd⟩
  let := HasDerivedCategory.standard (SheafOfModules.{u} (strSheaf sch h𝒪))
  refine finiteResolution_of_exactCech C δ ε d (fun G => app hεδ G) (fun n G => app (hδδ n) G)
    ?_ ?_ ?_ ?_ fun n => ⟨⟨powCech U n, hpow n⟩, ⟨⟨i n, r n, hir n⟩⟩⟩
  · intro G
    have : Mono ((cech_unit (sch := sch) (h𝒪 := h𝒪) U).app G) := mono_prodPushUnitCech U hcov G
    have h2 : Mono (ε.app G ≫ (i 0).app G) := by
      rw [app hεi G]; exact this
    exact mono_of_mono _ ((i 0).app G)
  · intro G
    refine cech_exact_of_local fun W c h => ⟨_, hcov W, fun Z f hf => ?_⟩
    obtain ⟨v⟩ := hcov' W f hf
    exact cech_lift_zero (i 0) (r 0) (hir 0) G c (hdc 0 G W c h) f v
  · intro n G
    refine cech_exact_of_local fun W c h => ⟨_, hcov W, fun Z f hf => ?_⟩
    obtain ⟨v⟩ := hcov' W f hf
    exact cech_lift_succ n (D n) (D (n + 1)) (i n) (r n) (hri n) (i (n + 1)) (r (n + 1))
      (hir (n + 1)) (hia (n + 1)) G c (hdc (n + 1) G W c h) f v
  · intro n G hn
    rw [IsZero.iff_id_eq_zero]
    exact cech_isZero_of_E n (D n) (hD n hn.le) (i n) (r n) (hir n) (hia n) G

end QF6

section QF6Final
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  [HasBinaryProducts 𝒮]
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The alternating Čech resolution from trace data. -/
private theorem cech_resolution_of_traceData
    [IsGrothendieckAbelian.{u} (SheafOfModules.{u} (strSheaf sch h𝒪))]
    {U : 𝒮} (hpow : ∀ p, powCech U p ∈ affs sch)
    (hcov : ∀ W : 𝒮, Sieve.generate (Presieve.singleton (prod.fst : W ⨯ U ⟶ W)) ∈ 𝒯 W)
    (d : ℕ) (D : ∀ p, TraceData sch 𝒯 U p) (hD : ∀ p, d ≤ p → (D p).E = 0) :
    FiniteResolution (fun V : affs sch => prodPush (sch := sch) (h𝒪 := h𝒪) V.1) := by
  let ρ := fun p => idemImageRetract (prodPush (sch := sch) (h𝒪 := h𝒪) (powCech U p))
    (cech_proj (D p)) (cech_proj_idem (D p))
  refine cech_resolution_aux hpow hcov d D hD (fun p => idemImage _ (cech_proj (D p)))
    (fun p => (ρ p).i) (fun p => (ρ p).r) (fun p => (ρ p).retract) (fun p => ?_)
    fun p => idemImage_additive _ _ (cech_proj_idem (D p))
  exact kernel.lift_ι _ _ _

end QF6Final

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u t

section Resolution
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasBinaryProducts 𝒮]

variable [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The alternating Čech resolution for an affine étale cover `U` with clopen diagonals. -/
private theorem exists_affineResolution [IsGrothendieckAbelian.{u} (SheafOfModules.{u} (strSheaf
    sch h𝒪))]
    (h : EtaleSite sch 𝒯) (haff : ∀ V ∈ affs sch, ∀ W ∈ affs sch, (V ⨯ W) ∈ affs sch)
    {U : 𝒮} (hU : U ∈ affs sch)
    (hcov : ∀ W : 𝒮, Sieve.generate (Presieve.singleton (prod.fst : W ⨯ U ⟶ W)) ∈ 𝒯 W)
    (hdiag : ∀ (W : 𝒮) (x y : W ⟶ U), ∃ e : Γ(sch.obj W, ⊤), e * e = e ∧
      ∀ (Z : Scheme.{u}) (g : Z ⟶ sch.obj W),
        (Scheme.Γ.map g.op).hom e = 1 ↔ g ≫ sch.map x = g ≫ sch.map y) :
    FiniteResolution (fun V : affs sch => prodPush (sch := sch) (h𝒪 := h𝒪) V.1) := by
  obtain ⟨d, hd⟩ := trace_exists_traceData h haff hU hdiag
  choose D hD using hd
  exact cech_resolution_of_traceData (powCech_mem_affs haff hU) hcov d D hD

end Resolution

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.Pretriangulated
universe u t

section Tri
set_option linter.unusedSectionVars false
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Vanishing of `Hom(P, X⟦m⟧)` above `N`. -/
private def resVal (P : D) (N : ℤ) (X : D) : Prop := ∀ m : ℤ, N < m → ∀ f : P ⟶ X⟦m⟧, f = 0

private theorem resVal_iso {P : D} {N : ℤ} {X Y : D} (e : X ≅ Y) (h : resVal P N X) : resVal P N Y
    := by
  intro m hm f
  have := h m hm (f ≫ (shiftFunctor D m).map e.inv)
  simpa [← Functor.map_comp] using congrArg (· ≫ (shiftFunctor D m).map e.hom) this

private theorem resVal_retract {P : D} {N : ℤ} {X Y : D} (r : Retract X Y) (h : resVal P N Y) :
    resVal P N X := by
  intro m hm f
  have := h m hm (f ≫ (shiftFunctor D m).map r.i)
  have e := congrArg (· ≫ (shiftFunctor D m).map r.r) this
  simpa [← Functor.map_comp] using e

private theorem resVal_zero {P : D} (N : ℤ) {X : D} (hX : IsZero X) : resVal P N X := by
  intro m hm f
  exact ((shiftFunctor D m).map_isZero hX).eq_of_tgt _ _

private theorem resVal_triangle {P : D} (T : Triangle D) (hT : T ∈ distTriang D) {N₂ N₃ : ℤ}
    (h₂ : resVal P N₂ T.obj₂) (h₃ : resVal P N₃ T.obj₃) : resVal P (max N₂ (N₃ + 1)) T.obj₁ := by
  intro m hm f
  have hT' := inv_rot_of_distTriang _ (Triangle.shift_distinguished T hT m)
  have h0 := h₂ m (by omega) (f ≫ (shiftFunctor D m).map T.mor₁)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT' f (by
    change f ≫ (m.negOnePow • T.mor₁⟦m⟧') = 0
    rw [Linear.comp_units_smul, h0, smul_zero])
  have hg0 : g = 0 := by
    have e : ((T.obj₃)⟦m⟧)⟦(-1 : ℤ)⟧ ≅ T.obj₃⟦m - 1⟧ :=
      ((shiftFunctorAdd' D m (-1) (m - 1) (by omega)).app T.obj₃).symm
    have := h₃ (m - 1) (by omega) (g ≫ e.hom)
    simpa using congrArg (· ≫ e.inv) this
  rw [hg, hg0, zero_comp]

end Tri

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.Pretriangulated DerivedCategory
universe u t

section

section Abstract
variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞]

omit [IsGrothendieckAbelian.{u} 𝒞] in
private theorem res_bound {𝒬 : ObjectProperty 𝒞} {ν : Type*} {T : ν → 𝒞 ⥤ 𝒞}
    (hT : FiniteResolution T) (P : DerivedCategory 𝒞)
    (hbound : ∀ v, ∃ N : ℤ, ∀ G : 𝒞, 𝒬 G → ∀ n : ℤ, N < n →
      ∀ f : P ⟶ ((singleFunctor 𝒞 0).obj ((T v).obj G))⟦n⟧, f = 0) :
    ∃ N : ℤ, ∀ G : 𝒞, 𝒬 G → ∀ n : ℤ, N < n →
      ∀ f : P ⟶ ((singleFunctor 𝒞 0).obj G)⟦n⟧, f = 0 := by
  obtain ⟨d, Z, C, i, p, w, hadd, hses, ⟨e0⟩, hZ, hret⟩ := hT
  have hC : ∀ n, ∃ N, ∀ G, 𝒬 G → resVal P N ((singleFunctor 𝒞 0).obj ((C n).obj G)) := by
    intro n
    obtain ⟨v, ⟨r⟩⟩ := hret n
    obtain ⟨N, hN⟩ := hbound v
    exact ⟨N, fun G hG => resVal_retract (r.map ((evaluation 𝒞 𝒞).obj G ⋙ singleFunctor 𝒞 0))
      (hN G hG)⟩
  have key : ∀ k : ℕ, ∃ N, ∀ G, 𝒬 G →
      resVal P N ((singleFunctor 𝒞 0).obj ((Z (d + 1 - k)).obj G)) := by
    intro k
    induction k with
    | zero => exact ⟨0, fun G _ => resVal_zero 0 ((singleFunctor 𝒞 0).map_isZero (hZ G))⟩
    | succ k ih =>
      by_cases hk : k + 1 ≤ d + 1
      · have hn : d + 1 - k = (d + 1 - (k + 1)) + 1 := by omega
        obtain ⟨N1, h1⟩ := ih
        obtain ⟨N2, h2⟩ := hC (d + 1 - (k + 1))
        refine ⟨max N2 (N1 + 1), fun G hG => ?_⟩
        have hT := (hses (d + 1 - (k + 1)) G).singleTriangle_distinguished
        have h1' := h1 G hG
        rw [hn] at h1'
        exact resVal_triangle _ hT (h2 G hG) h1'
      · have : d + 1 - (k + 1) = d + 1 - k := by omega
        rw [this]; exact ih
  obtain ⟨N, hN⟩ := key (d + 1)
  have h0 : d + 1 - (d + 1) = 0 := by simp
  rw [h0] at hN
  exact ⟨N, fun G hG n hn f =>
    resVal_iso ((singleFunctor 𝒞 0).mapIso (e0.app G)) (hN G hG) n hn f⟩

end Abstract

end

section

section Tri
set_option linter.unusedSectionVars false
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

private theorem res_lift2 {P : D} (T : Triangle D) (hT : T ∈ distTriang D) (m : ℤ)
    (f : P ⟶ T.obj₂⟦m⟧) (hf : f ≫ T.mor₂⟦m⟧' = 0) : ∃ g : P ⟶ T.obj₁⟦m⟧, f = g ≫ T.mor₁⟦m⟧' := by
  have hT' := Triangle.shift_distinguished T hT m
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT' f (by
    change f ≫ (m.negOnePow • T.mor₂⟦m⟧') = 0
    rw [Linear.comp_units_smul, hf, smul_zero])
  refine ⟨m.negOnePow • g, ?_⟩
  rw [hg]
  change g ≫ (m.negOnePow • T.mor₁⟦m⟧') = _
  rw [Linear.comp_units_smul, Linear.units_smul_comp]

/-- The shifted connecting map. -/
private def resMap (T : Triangle D) (m : ℤ) : T.obj₃⟦m - 1⟧ ⟶ T.obj₁⟦m⟧ :=
  T.mor₃⟦m - 1⟧' ≫ (shiftFunctorAdd' D 1 (m - 1) m (by omega)).inv.app T.obj₁

private theorem res_lift1 {P : D} (T : Triangle D) (hT : T ∈ distTriang D) (m : ℤ)
    (f : P ⟶ T.obj₁⟦m⟧) (hf : f ≫ T.mor₁⟦m⟧' = 0) : ∃ g : P ⟶ T.obj₃⟦m - 1⟧, f = g ≫ resMap T m :=
        by
  have hT' := Triangle.shift_distinguished T hT (m - 1)
  let E : (T.obj₁⟦m - 1⟧)⟦(1 : ℤ)⟧ ≅ T.obj₁⟦m⟧ :=
    ((shiftFunctorAdd' D (m - 1) 1 m (by omega)).app T.obj₁).symm
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hT' (f ≫ E.inv) (by
    change (f ≫ E.inv) ≫ ((m - 1).negOnePow • T.mor₁⟦m - 1⟧')⟦(1 : ℤ)⟧' = 0
    have := (shiftFunctorAdd' D (m - 1) 1 m (by omega)).hom.naturality T.mor₁
    simp only [Functor.map_units_smul, Linear.comp_units_smul]
    dsimp [E] at this ⊢
    rw [Category.assoc, ← this, ← Category.assoc, hf, zero_comp, smul_zero])
  refine ⟨(m - 1).negOnePow • g, ?_⟩
  have hf' : f = (f ≫ E.inv) ≫ E.hom := by simp
  rw [hf', hg]
  change (g ≫ ((m - 1).negOnePow • T.mor₃⟦m - 1⟧' ≫
    (shiftFunctorComm D 1 (m - 1)).hom.app T.obj₁)) ≫ E.hom = _
  simp only [resMap, Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  congr 3
  dsimp [E]
  rw [shiftFunctorComm_eq D 1 (m - 1) m (by omega)]
  simp

end Tri

end

section

section Tri
set_option linter.unusedSectionVars false
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

private theorem resMap_nat {T₁ T₂ : Triangle D} (φ : T₁ ⟶ T₂) (m : ℤ) :
    φ.hom₃⟦m - 1⟧' ≫ resMap T₂ m = resMap T₁ m ≫ φ.hom₁⟦m⟧' := by
  have h := φ.comm₃
  have n := (shiftFunctorAdd' D 1 (m - 1) m (by omega)).inv.naturality φ.hom₁
  dsimp at n
  simp only [resMap, ← Category.assoc, ← Functor.map_comp, ← h]
  simp only [Functor.map_comp, Category.assoc, n]

end Tri

section Abstract
variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞]

/-- Compactness of `P` against `F` on `𝒬`. -/
private def ResComp (𝒬 : ObjectProperty 𝒞) (P : DerivedCategory 𝒞) (F : 𝒞 ⥤ 𝒞) : Prop :=
  ∀ (A : Type u) (G : A → 𝒞), (∀ a, 𝒬 (G a)) → ∀ (n : ℤ)
    (f : P ⟶ ((singleFunctor 𝒞 0).obj (F.obj (∐ G)))⟦n⟧), ∃ (s : Finset A)
      (h : ∀ a, P ⟶ ((singleFunctor 𝒞 0).obj (F.obj (G a)))⟦n⟧),
      f = ∑ a ∈ s, h a ≫ ((singleFunctor 𝒞 0).map (F.map (Sigma.ι G a)))⟦n⟧'

private theorem resComp_retract {𝒬 : ObjectProperty 𝒞} {P : DerivedCategory 𝒞} {F F' : 𝒞 ⥤ 𝒞}
    (r : Retract F F') (h : ResComp 𝒬 P F') : ResComp 𝒬 P F := by
  intro A G hG n f
  obtain ⟨s, k, hk⟩ := h A G hG n (f ≫ ((singleFunctor 𝒞 0).map (r.i.app (∐ G)))⟦n⟧')
  refine ⟨s, fun a => k a ≫ ((singleFunctor 𝒞 0).map (r.r.app (G a)))⟦n⟧', ?_⟩
  have e : f = (f ≫ ((singleFunctor 𝒞 0).map (r.i.app (∐ G)))⟦n⟧') ≫
      ((singleFunctor 𝒞 0).map (r.r.app (∐ G)))⟦n⟧' := by
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← NatTrans.comp_app, r.retract]
    simp
  rw [e, hk, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Category.assoc, ← Functor.map_comp, NatTrans.naturality]

private theorem res_proj {P : DerivedCategory 𝒞} (F : 𝒞 ⥤ 𝒞) [F.Additive]
    {A : Type u} (G : A → 𝒞) (m : ℤ) (s : Finset A)
    (x : ∀ a, P ⟶ ((singleFunctor 𝒞 0).obj (F.obj (G a)))⟦m⟧)
    (hx : ∑ a ∈ s, x a ≫ ((singleFunctor 𝒞 0).map (F.map (Sigma.ι G a)))⟦m⟧' = 0) :
    ∀ b ∈ s, x b = 0 := by
  classical
  intro b hb
  have := congrArg (· ≫ ((singleFunctor 𝒞 0).map (F.map (Sigma.π G b)))⟦m⟧') hx
  simp only [Preadditive.sum_comp, Category.assoc, ← Functor.map_comp, zero_comp] at this
  rw [Finset.sum_eq_single b] at this
  · simpa [Sigma.ι_π] using this
  · intro a _ hab
    simp [Sigma.ι_π_of_ne G hab]
  · intro h; exact absurd hb h

end Abstract

end

section

private theorem res_combine {D : Type*} [Category D] [Preadditive D] {A : Type*} {W : A → D} {V P :
    D}
    (X : ∀ a, W a ⟶ V) (s s' : Finset A) (x y : ∀ a, P ⟶ W a) :
    ∃ (t : Finset A) (h : ∀ a, P ⟶ W a),
      ∑ a ∈ s, x a ≫ X a + ∑ a ∈ s', y a ≫ X a = ∑ a ∈ t, h a ≫ X a := by
  classical
  refine ⟨s ∪ s', fun a => (if a ∈ s then x a else 0) + (if a ∈ s' then y a else 0), ?_⟩
  simp only [Preadditive.add_comp, Finset.sum_add_distrib]
  have e1 : ∑ a ∈ s ∪ s', (if a ∈ s then x a else 0) ≫ X a = ∑ a ∈ s, x a ≫ X a := by
    rw [← Finset.sum_subset Finset.subset_union_left (fun a _ ha => by simp [ha])]
    exact Finset.sum_congr rfl fun a ha => by simp [ha]
  have e2 : ∑ a ∈ s ∪ s', (if a ∈ s' then y a else 0) ≫ X a = ∑ a ∈ s', y a ≫ X a := by
    rw [← Finset.sum_subset Finset.subset_union_right (fun a _ ha => by simp [ha])]
    exact Finset.sum_congr rfl fun a ha => by simp [ha]
  rw [e1, e2]

section Abstract
variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞]

private theorem res_step {𝒬 : ObjectProperty 𝒞} {P : DerivedCategory 𝒞} {Z1 C1 Z2 : 𝒞 ⥤ 𝒞}
    [Z2.Additive] (i : Z1 ⟶ C1) (p : C1 ⟶ Z2) (w : ∀ G, i.app G ≫ p.app G = 0)
    (hses : ∀ G, (ShortComplex.mk _ _ (w G)).ShortExact)
    (hC : ResComp 𝒬 P C1) (hZ : ResComp 𝒬 P Z2) : ResComp 𝒬 P Z1 := by
  intro A G hG m f
  obtain ⟨s, h, hh⟩ := hC A G hG m (f ≫ ((singleFunctor 𝒞 0).map (i.app (∐ G)))⟦m⟧')
  have h2 : ∑ a ∈ s, (h a ≫ ((singleFunctor 𝒞 0).map (p.app (G a)))⟦m⟧') ≫
      ((singleFunctor 𝒞 0).map (Z2.map (Sigma.ι G a)))⟦m⟧' = 0 := by
    have : (f ≫ ((singleFunctor 𝒞 0).map (i.app (∐ G)))⟦m⟧') ≫
        ((singleFunctor 𝒞 0).map (p.app (∐ G)))⟦m⟧' = 0 := by
      rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, w, Functor.map_zero,
        Functor.map_zero, comp_zero]
    rw [hh, Preadditive.sum_comp] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Category.assoc, ← Functor.map_comp, NatTrans.naturality]
  have h3 := res_proj Z2 G m s _ h2
  have h4 : ∀ a, ∃ l : P ⟶ ((singleFunctor 𝒞 0).obj (Z1.obj (G a)))⟦m⟧,
      a ∈ s → h a = l ≫ ((singleFunctor 𝒞 0).map (i.app (G a)))⟦m⟧' := by
    intro a
    by_cases ha : a ∈ s
    · obtain ⟨l, hl⟩ := res_lift2 _ (hses (G a)).singleTriangle_distinguished m (h a) (h3 a ha)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose l hl using h4
  let f₀ := f - ∑ a ∈ s, l a ≫ ((singleFunctor 𝒞 0).map (Z1.map (Sigma.ι G a)))⟦m⟧'
  have h5 : f₀ ≫ ((singleFunctor 𝒞 0).map (i.app (∐ G)))⟦m⟧' = 0 := by
    simp only [f₀, Preadditive.sub_comp, Preadditive.sum_comp, hh]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hl a ha]
    simp only [Category.assoc, ← Functor.map_comp, NatTrans.naturality]
  obtain ⟨g, hg⟩ := res_lift1 _ (hses (∐ G)).singleTriangle_distinguished m f₀ h5
  obtain ⟨s', k, hk⟩ := hZ A G hG (m - 1) g
  have hnat : ∀ a, ((singleFunctor 𝒞 0).map (Z2.map (Sigma.ι G a)))⟦m - 1⟧' ≫
      resMap (hses (∐ G)).singleTriangle m =
      resMap (hses (G a)).singleTriangle m ≫
        ((singleFunctor 𝒞 0).map (Z1.map (Sigma.ι G a)))⟦m⟧' := fun a =>
    resMap_nat (ShortComplex.ShortExact.singleTriangle.map (hses (G a)) (hses (∐ G))
      { τ₁ := Z1.map (Sigma.ι G a), τ₂ := C1.map (Sigma.ι G a), τ₃ := Z2.map (Sigma.ι G a),
        comm₁₂ := i.naturality _, comm₂₃ := p.naturality _ }) m
  obtain ⟨t, h', ht⟩ := res_combine (fun a => ((singleFunctor 𝒞 0).map (Z1.map (Sigma.ι G a)))⟦m⟧')
    s s' l (fun a => k a ≫ resMap (hses (G a)).singleTriangle m)
  refine ⟨t, h', ?_⟩
  rw [← ht]
  have hf : f = f₀ + ∑ a ∈ s, l a ≫ ((singleFunctor 𝒞 0).map (Z1.map (Sigma.ι G a)))⟦m⟧' := by
    simp [f₀]
  rw [hf, add_comm, hg, hk, Preadditive.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Category.assoc, hnat a, Category.assoc]

end Abstract

end

section

section Abstract
variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞]

/-- Goodness descends along a finite resolution of the identity: it holds for `P` when the
functors `T v` satisfy the bound and the compactness condition against `P`. -/
private theorem res_good_of_resolution {𝒬 : ObjectProperty 𝒞} {ν : Type*} {T : ν → 𝒞 ⥤ 𝒞}
    [∀ v, (T v).Additive] (hT : FiniteResolution T) (P : DerivedCategory 𝒞)
    (hbound : ∀ v, ∃ N : ℤ, ∀ G : 𝒞, 𝒬 G → ∀ n : ℤ, N < n →
      ∀ f : P ⟶ ((singleFunctor 𝒞 0).obj ((T v).obj G))⟦n⟧, f = 0)
    (hcomp : ∀ v, ∀ (A : Type u) (G : A → 𝒞), (∀ a, 𝒬 (G a)) → ∀ (n : ℤ)
      (f : P ⟶ ((singleFunctor 𝒞 0).obj ((T v).obj (∐ G)))⟦n⟧), ∃ (s : Finset A)
        (h : ∀ a, P ⟶ ((singleFunctor 𝒞 0).obj ((T v).obj (G a)))⟦n⟧),
        f = ∑ a ∈ s, h a ≫ ((singleFunctor 𝒞 0).map ((T v).map (Sigma.ι G a)))⟦n⟧') :
    Good 𝒬 P := by
  refine ⟨res_bound hT P hbound, ?_⟩
  obtain ⟨d, Z, C, i, p, w, hadd, hses, ⟨e0⟩, hZ, hret⟩ := hT
  have hC : ∀ n, ResComp 𝒬 P (C n) := fun n => by
    obtain ⟨v, ⟨r⟩⟩ := hret n
    exact resComp_retract r (hcomp v)
  have key : ∀ k : ℕ, ResComp 𝒬 P (Z (d + 1 - k)) := by
    intro k
    induction k with
    | zero =>
      intro A G hG m f
      refine ⟨∅, fun _ => 0, ?_⟩
      simp only [Finset.sum_empty]
      exact ((shiftFunctor _ m).map_isZero ((singleFunctor 𝒞 0).map_isZero (hZ _))).eq_of_tgt _ _
    | succ k ih =>
      by_cases hk : k + 1 ≤ d + 1
      · have hn : d + 1 - k = (d + 1 - (k + 1)) + 1 := by omega
        have := (hadd (d + 1 - (k + 1) + 1)).1
        rw [hn] at ih
        exact res_step (i _) (p _) (w _) (hses _) (hC _) ih
      · have : d + 1 - (k + 1) = d + 1 - k := by omega
        rw [this]; exact ih
  have h0 := key (d + 1)
  rw [Nat.sub_self] at h0
  exact resComp_retract ⟨e0.inv, e0.hom, e0.inv_hom_id⟩ h0

end Abstract

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
universe u t

section Abstract
variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]

/-- Five-term closure. -/
private theorem res_five {𝒬 : ObjectProperty 𝒞}
    (hker : ∀ {F G : 𝒞} (f : F ⟶ G), 𝒬 F → 𝒬 G → 𝒬 (kernel f))
    (hcoker : ∀ {F G : 𝒞} (f : F ⟶ G), 𝒬 F → 𝒬 G → 𝒬 (cokernel f))
    (hext : ∀ S : ShortComplex 𝒞, S.ShortExact → 𝒬 S.X₁ → 𝒬 S.X₃ → 𝒬 S.X₂)
    {A B X C D : 𝒞} (f : A ⟶ B) (g : B ⟶ X) (h : X ⟶ C) (k : C ⟶ D)
    (w1 : f ≫ g = 0) (w2 : g ≫ h = 0) (w3 : h ≫ k = 0)
    (e1 : (ShortComplex.mk f g w1).Exact) (e2 : (ShortComplex.mk g h w2).Exact)
    (e3 : (ShortComplex.mk h k w3).Exact)
    (hA : 𝒬 A) (hB : 𝒬 B) (hC : 𝒬 C) (hD : 𝒬 D) : 𝒬 X := by
  have m : Mono (cokernel.desc f g w1) := e1.mono_cokernelDesc
  have ep : Epi (kernel.lift k h w3) := e3.epi_kernelLift
  let S := ShortComplex.mk (cokernel.desc f g w1) (kernel.lift k h w3)
    (by ext; simp [w2])
  let S' := ShortComplex.mk (cokernel.desc f g w1) h (by ext; simp [w2])
  have hS' : S'.Exact := by
    let φ : ShortComplex.mk g h w2 ⟶ S' :=
      { τ₁ := cokernel.π f, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 e2
  have hS : S.Exact := by
    let φ : S ⟶ S' := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι k }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hS'
  exact hext S ⟨hS⟩ (hcoker f hA hB) (hker k hC hD)

variable [IsGrothendieckAbelian.{u} 𝒞] [HasDerivedCategory.{t} 𝒞]

private theorem res_localizing_homology {𝒬 : ObjectProperty 𝒞} (hiso : 𝒬.IsClosedUnderIsomorphisms)
    (hker : ∀ {F G : 𝒞} (f : F ⟶ G), 𝒬 F → 𝒬 G → 𝒬 (kernel f))
    (hcoker : ∀ {F G : 𝒞} (f : F ⟶ G), 𝒬 F → 𝒬 G → 𝒬 (cokernel f))
    (hext : ∀ S : ShortComplex 𝒞, S.ShortExact → 𝒬 S.X₁ → 𝒬 S.X₃ → 𝒬 S.X₂)
    (hsum : ∀ (I : Type u) (G : I → 𝒞), (∀ i, 𝒬 (G i)) → 𝒬 (∐ G)) :
    Localizing.{u} (fun K : CochainComplex 𝒞 ℤ => ∀ n : ℤ, 𝒬 (K.homology n)) where
  quasiIso {K L} f hf := by
    constructor
    · intro h n
      exact 𝒬.prop_of_iso (asIso (HomologicalComplex.homologyMap f n)) (h n)
    · intro h n
      exact 𝒬.prop_of_iso (asIso (HomologicalComplex.homologyMap f n)).symm (h n)
  cone {K L} f hK hL := by
    intro n
    let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)
    have hT : T ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished f
    let F := DerivedCategory.homologyFunctor 𝒞 0
    have q : ∀ (M : CochainComplex 𝒞 ℤ) (m : ℤ), 𝒬 (M.homology m) →
        𝒬 ((F.shift m).obj (DerivedCategory.Q.obj M)) := fun M m hM =>
      𝒬.prop_of_iso ((DerivedCategory.homologyFunctorFactors 𝒞 m).app M).symm hM
    have := res_five hker hcoker hext _ _ _ _ _ _ _
      (F.homologySequence_exact₂ T hT n) (F.homologySequence_exact₃ T hT n (n + 1) rfl)
      (F.homologySequence_exact₁ T hT n (n + 1) rfl)
      (q K n (hK n)) (q L n (hL n)) (q K (n + 1) (hK _)) (q L (n + 1) (hL _))
    exact 𝒬.prop_of_iso ((DerivedCategory.homologyFunctorFactors 𝒞 n).app _) this
  shift K n hK := by
    intro m
    exact 𝒬.prop_of_iso
      (((HomologicalComplex.homologyFunctor 𝒞 (ComplexShape.up ℤ) 0).shiftIso n m (n + m)
        rfl).app K).symm (hK _)
  sum A K hK := by
    intro n
    have := hsum A (fun a => (K a).homology n) (fun a => hK a n)
    exact 𝒬.prop_of_iso
      (PreservesCoproduct.iso (HomologicalComplex.homologyFunctor 𝒞 (ComplexShape.up ℤ) n) K).symm
      this

end Abstract

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u

section

section Generic
variable {A B : Type*} [Category* A] [Category* B] [Abelian A]
variable [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]

/-- Exact functors commute with cohomology of derived objects. -/
private def mapDerivedCohomology (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (E : DerivedCategory A) (n : ℤ) :
    F.obj ((DerivedCategory.homologyFunctor A n).obj E) ≅
      (DerivedCategory.homologyFunctor B n).obj (F.mapDerivedCategory.obj E) := by
  let K := DerivedCategory.Q.objPreimage E
  let e := DerivedCategory.Q.objObjPreimageIso E
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  exact F.mapIso ((DerivedCategory.homologyFunctor A n).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactors A n).app K) ≪≫
    ((K.sc n).mapHomologyIso F).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors B n).app L).symm ≪≫
    (DerivedCategory.homologyFunctor B n).mapIso
      ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso e)

end Generic

attribute [local instance] HasDerivedCategory.standard

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O) {X : SourceSpace.{u}}

/-- The chart module functor: restriction followed by the affine identification. -/
private abbrev affineChartFunctor (B : AffineSourceChart X) :=
  chartModuleRestriction (R.chart X B.chart) ⋙
    etaleModulePullback (L.ringed (eqToHom B.scheme_eq.symm))

/-- Restriction to an affine chart commutes with cohomology sheaves. -/
private def affineChartCohomology (C : AffineSourceChart X) (E : Derived X) (n : ℤ) :
    (affineChartFunctor O L R C).obj ((DerivedCategory.homologyFunctor _ n).obj E) ≅
      (DerivedCategory.homologyFunctor _ n).obj ((affineChartRestriction O L R C).obj E) := by
  let f := eqToHom C.scheme_eq.symm
  let := rawPullback_equivalence O L f
  let D := chartDerivedRestriction (R.chart X C.chart)
  let G := etaleModulePullback (L.ringed f)
  exact G.mapIso (mapDerivedCohomology (chartModuleRestriction (R.chart X C.chart)) E n) ≪≫
    mapDerivedCohomology G (D.obj E) n ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso
      ((derivedIso O L f).app (D.obj E)).symm

/-- Chart restriction of cohomology of a perfect object. -/
private def perfectChartCohomology (B : AffineSourceChart X) (E : Derived X) (n : ℤ)
    (K : StrictPerfectComplex B.ring)
    (e : (affineChartRestriction O L R B).obj E ≅ associatedEtaleDerived (J B.ring) K.complex) :
    (affineChartFunctor O L R B).obj ((DerivedCategory.homologyFunctor _ n).obj E) ≅
      (J B.ring).functor.obj (K.complex.homology n) :=
  affineChartCohomology O L R B E n ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors (EtaleModules O (Spec B.ring)) n).app
      (associatedEtaleComplex.{u} (J B.ring) K.complex) ≪≫
    (K.complex.sc n).mapHomologyIso (J B.ring).functor

private theorem isLE_perfect' (hX : ∃ B : AffineSourceChart X, Epi B.chart.map)
    (P : Derived X) (h : IsSourcePerfect O L J R P) : ∃ b : ℤ, P.IsLE b := by
  obtain ⟨B, hB⟩ := hX
  obtain ⟨hr, hg⟩ := grothendieckOfEpiChart R B.chart
  have := rawPullback_equivalence O L (eqToHom B.scheme_eq.symm)
  have : (affineChartFunctor O L R B).Faithful := Functor.Faithful.comp _ _
  obtain ⟨K, ⟨e⟩⟩ := h B
  have hz (n : ℤ) (hn : K.upper < n) :
      IsZero ((DerivedCategory.homologyFunctor _ n).obj P) := by
    have hk : IsZero (K.complex.homology n) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
        ((K.complex.sc n).exact_of_isZero_X₂ (K.outside n (.inr hn)))
    rw [IsZero.iff_id_eq_zero]
    exact (affineChartFunctor O L R B).map_injective ((((J B.ring).functor.map_isZero hk).of_iso
      (perfectChartCohomology O L J R B P n K e)).eq_of_src _ _)
  exact ⟨K.upper, (DerivedCategory.isLE_iff _ _).mpr (fun n hn => hz n hn)⟩

end

section

/-- Transport of a shift isomorphism along an isomorphism of functors. -/
private def shiftIsoOfIso {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    {P Q : C ⥤ D} (α : P ≅ Q) [Q.CommShift ℤ] (Y : C) (n : ℤ) :
    P.obj (Y⟦n⟧) ≅ (P.obj Y)⟦n⟧ :=
  α.app _ ≪≫ (Q.commShiftIso n).app Y ≪≫ (shiftFunctor D n).mapIso (α.app Y).symm

/-- The shift of a strict perfect complex. -/
private def shiftStrictPerfect {A : CommRingCat.{u}} (K : StrictPerfectComplex A) (n : ℤ) :
    StrictPerfectComplex A where
  complex := K.complex⟦n⟧
  lower := K.lower - n
  upper := K.upper - n
  outside i hi := K.outside (i + n) (by omega)
  finite i := K.finite (i + n)
  projective i := K.projective (i + n)

attribute [local instance] HasDerivedCategory.standard

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O) {X : SourceSpace.{u}}

/-- The associated derived object commutes with shifts. -/
private def associatedShift {A : CommRingCat.{u}} (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    (associatedEtaleDerived (J A) K)⟦n⟧ ≅ associatedEtaleDerived (J A) (K⟦n⟧) :=
  ((DerivedCategory.Q.commShiftIso n).app _).symm ≪≫
    DerivedCategory.Q.mapIso
      ((((J A).functor.mapHomologicalComplex (.up ℤ)).commShiftIso n).app K).symm

/-- The affine chart restriction commutes with shifts. -/
private def affineRestrictionShift (B : AffineSourceChart X) (E : Derived X) (n : ℤ) :
    (affineChartRestriction O L R B).obj (E⟦n⟧) ≅ ((affineChartRestriction O L R B).obj E)⟦n⟧ := by
  let f := eqToHom B.scheme_eq.symm
  let := rawPullback_equivalence O L f
  let D := (chartModuleRestriction (R.chart X B.chart)).mapDerivedCategory
  exact (etaleDerivedPullback (L.derived f)).mapIso ((D.commShiftIso n).app E) ≪≫
    shiftIsoOfIso (derivedIso O L f) (D.obj E) n

private theorem sourcePerfect_iso {E E' : Derived X} (e : E ≅ E') (h : IsSourcePerfect O L J R
    E) :
    IsSourcePerfect O L J R E' := by
  intro B
  obtain ⟨K, ⟨e'⟩⟩ := h B
  exact ⟨K, ⟨(affineChartRestriction O L R B).mapIso e.symm ≪≫ e'⟩⟩

private theorem sourcePerfect_shift {E : Derived X} (n : ℤ) (h : IsSourcePerfect O L J R E) :
    IsSourcePerfect O L J R (E⟦n⟧) := by
  intro B
  obtain ⟨K, ⟨e⟩⟩ := h B
  exact ⟨shiftStrictPerfect K n, ⟨affineRestrictionShift O L R B E n ≪≫ (shiftFunctor _ n).mapIso
      e ≪≫
    associatedShift O J K.complex n⟩⟩

private theorem perfP_shift' (K : CochainComplex (Modules X) ℤ) (n : ℤ)
    (h : perfP O L J R K) : perfP O L J R (K⟦n⟧) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨inferInstance, ?_⟩
  exact sourcePerfect_iso O L J R ((DerivedCategory.Q.commShiftIso n).app K).symm
    (sourcePerfect_shift O L J R n h2)

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open DerivedCategory
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
universe u

attribute [local instance] HasDerivedCategory.standard

section
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}

private theorem et_isBC_comp_iso {A B : CommRingCat.{u}} (ρ : A ⟶ B) {M M' : ModuleCat.{u} A}
    {N N' : ModuleCat.{u} B} (e : M' ≅ M) (e' : N ≅ N')
    (φ : M ⟶ (ModuleCat.restrictScalars ρ.hom).obj N) (h : IsBC ρ φ) :
    IsBC ρ (e.hom ≫ φ ≫ (ModuleCat.restrictScalars ρ.hom).map e'.hom) := by
  unfold IsBC at *
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  infer_instance

/-- Sections of an isomorphism of sheaves of modules. -/
private def et_msecIso {G G' : SheafOfModules.{u} (strSheaf sch h𝒪)} (e : G ≅ G') (V : 𝒮) :
    msec G V ≅ msec G' V :=
  (SheafOfModules.evaluation _ (op V)).mapIso e

private theorem et_BC_of_iso {G G' : SheafOfModules.{u} (strSheaf sch h𝒪)} (e : G ≅ G')
    (hG : BC G) : BC G' := by
  intro V W hV hW f
  have nat : mrest G f ≫ (ModuleCat.restrictScalars _).map (et_msecIso e W).hom =
      (et_msecIso e V).hom ≫ mrest G' f := e.hom.val.naturality f.op
  have key : mrest G' f = (et_msecIso e V).symm.hom ≫ mrest G f ≫
      (ModuleCat.restrictScalars _).map (et_msecIso e W).hom := by
    rw [nat]; simp
  rw [key]
  exact et_isBC_comp_iso _ _ _ _ (hG hV hW f)
end

section Space
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)

private theorem et_BCS_of_iso {S : Scheme.{u}} {G G' : EtaleModules O S} (e : G ≅ G')
    (hG : BCS O S G) : BCS O S G' :=
  et_BC_of_iso (sch := Scheme.Etale.forget S ⋙ Over.forget S) (h𝒪 := (O S).isSheaf) e hG

private theorem et_BCS_J (B : CommRingCat.{u}) (M : ModuleCat.{u} B) :
    BCS O (Spec B) ((J B).functor.obj M) := by
  intro V W hV hW f
  have : IsAffine V.left := hV
  have : IsAffine W.left := hW
  exact isBC_associated' (J B) M f

/-- Homology of an associated complex. -/
private def et_homologyIso (B : CommRingCat.{u}) (K : CochainComplex (ModuleCat.{u} B) ℤ) (n : ℤ) :
    (homologyFunctor _ n).obj (associatedEtaleDerived (J B) K) ≅
      (J B).functor.obj (K.homology n) :=
  (homologyFunctorFactors _ n).app _ ≪≫ (K.sc n).mapHomologyIso (J B).functor

private theorem et_affine_iff_mp (B : CommRingCat.{u}) (E : EtaleDerived O (Spec B))
    (h : ∃ K : CochainComplex (ModuleCat.{u} B) ℤ, Nonempty (E ≅ associatedEtaleDerived (J B) K))
    (n : ℤ) : BCS O (Spec B) ((homologyFunctor _ n).obj E) := by
  obtain ⟨K, ⟨e⟩⟩ := h
  exact et_BCS_of_iso O (((homologyFunctor _ n).mapIso e ≪≫ et_homologyIso O J B K n).symm)
    (et_BCS_J O J B _)

end Space

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits DerivedCategory
open _root_.CategoryTheory.Pretriangulated
universe u t

section

variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞]

private theorem et_good_of_iso {𝒬 : ObjectProperty 𝒞} {P P' : DerivedCategory 𝒞} (e : P ≅ P')
    (h : Good 𝒬 P) : Good 𝒬 P' where
  bound := by
    obtain ⟨N, hN⟩ := h.bound
    refine ⟨N, fun G hG n hn f => ?_⟩
    have := hN G hG n hn (e.hom ≫ f)
    simpa using congrArg (e.inv ≫ ·) this
  compact A G hG n f := by
    obtain ⟨s, k, hk⟩ := h.compact A G hG n (e.hom ≫ f)
    refine ⟨s, fun a => e.inv ≫ k a, ?_⟩
    have := congrArg (e.inv ≫ ·) hk
    simpa [Preadditive.comp_sum] using this

/-- Finite sums into a coproduct are injective. -/
private theorem et_sum_inj {P : DerivedCategory 𝒞} {A : Type u} (G : A → 𝒞) (n : ℤ) (s : Finset A)
    (k : ∀ a, P ⟶ ((singleFunctor 𝒞 0).obj (G a))⟦n⟧)
    (hk : ∑ a ∈ s, k a ≫ ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧' = 0) :
    ∀ b ∈ s, k b = 0 := by
  classical
  intro b hb
  have := congrArg (· ≫ ((singleFunctor 𝒞 0).map (Sigma.π G b))⟦n⟧') hk
  simp only [Preadditive.sum_comp, Category.assoc, ← Functor.map_comp, zero_comp] at this
  rw [Finset.sum_eq_single b] at this
  · simpa using this
  · intro a _ hab
    rw [Sigma.ι_π_of_ne _ hab]; simp
  · intro h; exact absurd hb h

/-- Good objects are closed under extensions in distinguished triangles. -/
private theorem et_good_of_triangle {𝒬 : ObjectProperty 𝒞} (T : Triangle (DerivedCategory 𝒞))
    (hT : T ∈ distTriang _) (h₁ : Good 𝒬 T.obj₁) (h₃ : Good 𝒬 T.obj₃) : Good 𝒬 T.obj₂ where
  bound := by
    obtain ⟨N₁, hN₁⟩ := h₁.bound
    obtain ⟨N₃, hN₃⟩ := h₃.bound
    refine ⟨max N₁ N₃, fun G hG n hn f => ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ T hT f
      (hN₁ G hG n (lt_of_le_of_lt (le_max_left _ _) hn) _)
    rw [hN₃ G hG n (lt_of_le_of_lt (le_max_right _ _) hn) g, comp_zero]
  compact A G hG n f := by
    classical
    obtain ⟨s, k, hk⟩ := h₁.compact A G hG n (T.mor₁ ≫ f)
    have hT' := inv_rot_of_distTriang T hT
    have hzero : ∀ b ∈ s, (Triangle.invRotate T).mor₁ ≫ k b = 0 := by
      apply et_sum_inj G n s
      have h0 : (Triangle.invRotate T).mor₁ ≫ T.mor₁ ≫ f = 0 := by
        rw [← Category.assoc]
        have := comp_distTriang_mor_zero₁₂ _ hT'
        exact (congrArg (· ≫ f) this).trans zero_comp
      rw [hk, Preadditive.comp_sum] at h0
      simpa only [Category.assoc] using h0
    have hm : ∀ b ∈ s, ∃ m : T.obj₂ ⟶ ((singleFunctor 𝒞 0).obj (G b))⟦n⟧, k b = T.mor₁ ≫ m :=
      fun b hb => Triangle.yoneda_exact₂ _ hT' (k b) (hzero b hb)
    let m : ∀ b, T.obj₂ ⟶ ((singleFunctor 𝒞 0).obj (G b))⟦n⟧ := fun b =>
      if hb : b ∈ s then (hm b hb).choose else 0
    have hkm : ∀ b ∈ s, k b = T.mor₁ ≫ m b := fun b hb => by
      simp only [m, hb, dite_true]; exact (hm b hb).choose_spec
    have hf' : T.mor₁ ≫ (f - ∑ a ∈ s, m a ≫ ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧') = 0 := by
      rw [Preadditive.comp_sub, hk, Preadditive.comp_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hkm a ha, Category.assoc]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT _ hf'
    obtain ⟨t, r, hr⟩ := h₃.compact A G hG n g
    refine ⟨s ∪ t, fun a => m a + if a ∈ t then T.mor₂ ≫ r a else 0, ?_⟩
    have e1 : ∑ a ∈ s ∪ t, m a ≫ ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧' =
        ∑ a ∈ s, m a ≫ ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧' := by
      symm
      refine Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_
      simp [m, ha]
    have e2 : ∑ a ∈ s ∪ t, (if a ∈ t then T.mor₂ ≫ r a else 0) ≫
          ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧' =
        ∑ a ∈ t, (T.mor₂ ≫ r a) ≫ ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧' := by
      symm
      rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := s))
        (f := fun a => (if a ∈ t then T.mor₂ ≫ r a else 0) ≫
          ((singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧')]
      · exact Finset.sum_congr rfl fun a ha => by simp [ha]
      · intro a _ ha; simp [ha]
    simp only [Preadditive.add_comp, Finset.sum_add_distrib, e1, e2]
    rw [← sub_eq_iff_eq_add', hg, hr, Preadditive.comp_sum]
    simp only [Category.assoc]

private theorem et_good_of_isZero {𝒬 : ObjectProperty 𝒞} {P : DerivedCategory 𝒞} (hP : IsZero P) :
    Good 𝒬 P where
  bound := ⟨0, fun _ _ _ _ _ => hP.eq_of_src _ _⟩
  compact _ _ _ _ _ := ⟨∅, fun _ => 0, hP.eq_of_src _ _⟩

/-- Good objects are closed under retracts. -/
private theorem et_good_of_retract {𝒬 : ObjectProperty 𝒞} {P P' : DerivedCategory 𝒞}
    (i : P' ⟶ P) (p : P ⟶ P') (hip : i ≫ p = 𝟙 P') (h : Good 𝒬 P) : Good 𝒬 P' where
  bound := by
    obtain ⟨N, hN⟩ := h.bound
    refine ⟨N, fun G hG n hn f => ?_⟩
    have := congrArg (i ≫ ·) (hN G hG n hn (p ≫ f))
    simpa [reassoc_of% hip] using this
  compact A G hG n f := by
    obtain ⟨s, k, hk⟩ := h.compact A G hG n (p ≫ f)
    refine ⟨s, fun a => i ≫ k a, ?_⟩
    have := congrArg (i ≫ ·) hk
    simpa [Preadditive.comp_sum, reassoc_of% hip] using this

/-- Good objects are closed under binary biproducts. -/
private theorem et_good_biprod {𝒬 : ObjectProperty 𝒞} {P P' : DerivedCategory 𝒞}
    (h : Good 𝒬 P) (h' : Good 𝒬 P') : Good 𝒬 (P ⊞ P') :=
  et_good_of_triangle _ (binaryBiproductTriangle_distinguished P P') h h'

/-- Dévissage along a short exact sequence of complexes. -/
private theorem et_good_of_shortExact {𝒬 : ObjectProperty 𝒞} {S : ShortComplex (CochainComplex 𝒞 ℤ)}
    (hS : S.ShortExact) (h₁ : Good 𝒬 (DerivedCategory.Q.obj S.X₁))
    (h₃ : Good 𝒬 (DerivedCategory.Q.obj S.X₃)) : Good 𝒬 (DerivedCategory.Q.obj S.X₂) :=
  et_good_of_triangle _ (triangleOfSES_distinguished hS) h₁ h₃

end

section

variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [HasDerivedCategory.{t} 𝒞]

/-- Unshifting a map out of a shift. -/
private def et_shPhi {P W : DerivedCategory 𝒞} (k n : ℤ) (f : P⟦k⟧ ⟶ W⟦n⟧) : P ⟶ W⟦n - k⟧ :=
  (shiftShiftNeg P k).inv ≫ f⟦-k⟧' ≫ (shiftFunctorAdd' _ n (-k) (n - k) (by omega)).inv.app W

private theorem et_shPhi_inj {P W : DerivedCategory 𝒞} (k n : ℤ) (f f' : P⟦k⟧ ⟶ W⟦n⟧)
    (h : et_shPhi k n f = et_shPhi k n f') : f = f' := by
  apply (shiftFunctor (DerivedCategory 𝒞) (-k)).map_injective
  simp only [et_shPhi] at h
  rw [cancel_epi, cancel_mono] at h
  exact h

private theorem et_shPhi_surj {P W : DerivedCategory 𝒞} (k n : ℤ) (g : P ⟶ W⟦n - k⟧) :
    ∃ f : P⟦k⟧ ⟶ W⟦n⟧, et_shPhi k n f = g := by
  obtain ⟨f, hf⟩ := (shiftFunctor (DerivedCategory 𝒞) (-k)).map_surjective
    ((shiftShiftNeg P k).hom ≫ g ≫
      (shiftFunctorAdd' _ n (-k) (n - k) (by omega)).hom.app W)
  refine ⟨f, ?_⟩
  simp [et_shPhi, hf]

private theorem et_shPhi_comp {P W W' : DerivedCategory 𝒞} (k n : ℤ) (f : P⟦k⟧ ⟶ W⟦n⟧) (u : W ⟶
    W') :
    et_shPhi k n (f ≫ u⟦n⟧') = et_shPhi k n f ≫ u⟦n - k⟧' := by
  simp only [et_shPhi, Functor.map_comp, Category.assoc]
  congr 2
  exact (shiftFunctorAdd' _ n (-k) (n - k) (by omega)).inv.naturality u

private theorem et_shPhi_sum {P W : DerivedCategory 𝒞} {ι : Type*} (s : Finset ι) (k n : ℤ)
    (f : ι → (P⟦k⟧ ⟶ W⟦n⟧)) :
    et_shPhi k n (∑ i ∈ s, f i) = ∑ i ∈ s, et_shPhi k n (f i) := by
  simp [et_shPhi, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]

private theorem et_shPhi_zero {P W : DerivedCategory 𝒞} (k n : ℤ) :
    et_shPhi k n (0 : P⟦k⟧ ⟶ W⟦n⟧) = 0 := by
  simp [et_shPhi]

/-- Good objects are closed under shifts. -/
private theorem et_good_shift [IsGrothendieckAbelian.{u} 𝒞] {𝒬 : ObjectProperty 𝒞}
    {P : DerivedCategory 𝒞} (h : Good 𝒬 P) (k : ℤ) : Good 𝒬 (P⟦k⟧) where
  bound := by
    obtain ⟨N, hN⟩ := h.bound
    refine ⟨N + k, fun G hG n hn f => et_shPhi_inj k n _ _ ?_⟩
    rw [et_shPhi_zero]
    exact hN G hG (n - k) (by omega) _
  compact A G hG n f := by
    obtain ⟨s, k', hk⟩ := h.compact A G hG (n - k) (et_shPhi k n f)
    choose h' hh' using fun a => et_shPhi_surj (P := P) k n (k' a)
    refine ⟨s, h', et_shPhi_inj k n _ _ ?_⟩
    rw [hk, et_shPhi_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [et_shPhi_comp, hh']

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits DerivedCategory
universe u t

variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [HasDerivedCategory.{t} 𝒞]

/-- No maps from a sheaf to a negative shift of a sheaf. -/
private theorem et_single_neg (X Y : 𝒞) (n : ℤ) (hn : n < 0)
    (f : (singleFunctor 𝒞 0).obj X ⟶ ((singleFunctor 𝒞 0).obj Y)⟦n⟧) : f = 0 := by
  have : TStructure.t.IsGE (((singleFunctor 𝒞 0).obj Y)⟦n⟧) (-n) :=
    TStructure.t.isGE_shift _ 0 n (-n)
  have : TStructure.t.IsLE ((singleFunctor 𝒞 0).obj X) 0 :=
    (inferInstance : ((singleFunctor 𝒞 0).obj X).IsLE 0)
  exact TStructure.t.zero f 0 (-n)

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe v w

variable {𝒞 : Type w} [Category.{v} 𝒞] [Abelian 𝒞]

private theorem et_isZero_GE (K : CochainComplex 𝒞 ℤ) (n i : ℤ) (hi : i ≤ n) :
    IsZero ((K.stupidTrunc (ComplexShape.embeddingUpIntGE (n + 1))).X i) :=
  K.isZero_stupidTrunc_X _ i (fun j h => by simp at h; omega)

private theorem et_isZero_LE (K : CochainComplex 𝒞 ℤ) (n i : ℤ) (hi : n < i) :
    IsZero ((K.stupidTrunc (ComplexShape.embeddingUpIntLE n)).X i) :=
  K.isZero_stupidTrunc_X _ i (fun j h => by simp at h; omega)

/-- The brutal truncation short complex `σ_{>n} K ⟶ K ⟶ σ_{≤n} K`. -/
private def et_stupidSC (K : CochainComplex 𝒞 ℤ) (n : ℤ) : ShortComplex (CochainComplex 𝒞 ℤ) :=
  ShortComplex.mk (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (n + 1)))
    (K.πStupidTrunc (ComplexShape.embeddingUpIntLE n)) (by
      ext i
      by_cases hi : i ≤ n
      · exact (et_isZero_GE K n i hi).eq_of_src _ _
      · exact (et_isZero_LE K n i (by omega)).eq_of_tgt _ _)

private theorem et_stupidSC_shortExact (K : CochainComplex 𝒞 ℤ) (n : ℤ) :
    (et_stupidSC K n).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  by_cases hi : i ≤ n
  · have : IsIso ((K.πStupidTrunc (ComplexShape.embeddingUpIntLE n)).f i) :=
      K.isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE n) (i := (n - i).toNat)
        (by simp; omega)
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.exact_iff_mono _ ((et_isZero_GE K n i hi).eq_of_src _ _)]
      dsimp [et_stupidSC]; infer_instance
    · dsimp [et_stupidSC]; infer_instance
    · dsimp [et_stupidSC]; infer_instance
  · have : IsIso ((K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (n + 1))).f i) :=
      K.isIso_ιStupidTrunc_f (ComplexShape.embeddingUpIntGE (n + 1)) (i := (i - (n + 1)).toNat)
        (by simp; omega)
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.exact_iff_epi _ ((et_isZero_LE K n i (by omega)).eq_of_tgt _ _)]
      dsimp [et_stupidSC]; infer_instance
    · dsimp [et_stupidSC]; infer_instance
    · dsimp [et_stupidSC]; infer_instance

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits DerivedCategory
universe u t

section

variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞]

omit [IsGrothendieckAbelian.{u} 𝒞] [HasDerivedCategory.{t} 𝒞] in
private theorem et_T_stupid (T : ObjectProperty 𝒞) [T.IsClosedUnderIsomorphisms]
    (hT0 : ∀ X : 𝒞, IsZero X → T X) (K : CochainComplex 𝒞 ℤ) (hK : ∀ i, T (K.X i))
    {ι : Type*} {c : ComplexShape ι} (e : c.Embedding (ComplexShape.up ℤ)) [e.IsRelIff] (i : ℤ) :
    T ((K.stupidTrunc e).X i) := by
  by_cases h : ∃ j, e.f j = i
  · obtain ⟨j, hj⟩ := h
    exact T.prop_of_iso (K.stupidTruncXIso e hj).symm (hK i)
  · push Not at h
    exact hT0 _ (K.isZero_stupidTrunc_X e i h)

/-- Dévissage of a bounded complex along brutal truncations. -/
private theorem et_good_of_bounded {𝒬 : ObjectProperty 𝒞} (T : ObjectProperty 𝒞)
    [T.IsClosedUnderIsomorphisms] (hT0 : ∀ X : 𝒞, IsZero X → T X)
    (hbase : ∀ (L : CochainComplex 𝒞 ℤ) (i : ℤ), (∀ j, j ≠ i → IsZero (L.X j)) →
      T (L.X i) → Good 𝒬 (DerivedCategory.Q.obj L)) (a : ℤ) :
    ∀ (N : ℕ) (K : CochainComplex 𝒞 ℤ), (∀ i, i < a ∨ a + N < i → IsZero (K.X i)) →
      (∀ i, T (K.X i)) → Good 𝒬 (DerivedCategory.Q.obj K) := by
  intro N
  induction N with
  | zero =>
    intro K hout hK
    exact hbase K a (fun j hj => hout j (by omega)) (hK a)
  | succ N ih =>
    intro K hout hK
    have hS := et_stupidSC_shortExact K (a + N)
    refine et_good_of_shortExact hS ?_ ?_
    · refine hbase _ (a + (N + 1 : ℕ)) (fun j hj => ?_) (et_T_stupid T hT0 K hK _ _)
      by_cases hj' : j ≤ a + N
      · exact et_isZero_GE K (a + N) j hj'
      · change IsZero ((K.stupidTrunc _).X j)
        by_cases hm : ∃ m, (ComplexShape.embeddingUpIntGE (a + N + 1)).f m = j
        · obtain ⟨m, hm⟩ := hm
          exact (hout j (by push_cast at hj ⊢; omega)).of_iso (K.stupidTruncXIso _ hm)
        · push Not at hm
          exact K.isZero_stupidTrunc_X _ j hm
    · refine ih _ (fun i hi => ?_) (et_T_stupid T hT0 K hK _)
      by_cases hi' : a + N < i
      · exact et_isZero_LE K (a + N) i hi'
      · change IsZero ((K.stupidTrunc _).X i)
        by_cases hm : ∃ m, (ComplexShape.embeddingUpIntLE (a + N)).f m = i
        · obtain ⟨m, hm⟩ := hm
          exact (hout i (by omega)).of_iso (K.stupidTruncXIso _ hm)
        · push Not at hm
          exact K.isZero_stupidTrunc_X _ i hm

end

section

variable {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]

/-- A complex concentrated in one degree is the single complex there. -/
private def et_isoSingle (L : CochainComplex 𝒞 ℤ) (i : ℤ) (hL : ∀ j, j ≠ i → IsZero (L.X j)) :
    L ≅ (HomologicalComplex.single 𝒞 (ComplexShape.up ℤ) i).obj (L.X i) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun j => if h : j = i then eqToIso (by rw [h]) ≪≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i (L.X i)).symm ≪≫
        eqToIso (by rw [h])
      else (hL j h).iso (HomologicalComplex.isZero_single_obj_X _ _ _ _ h))
    (fun j k _ => by
      by_cases hj : j = i
      · have hk : k ≠ i := by
          rintro rfl; simp_all
        exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk).eq_of_tgt _ _
      · exact (hL j hj).eq_of_src _ _)

/-- Good for a complex concentrated in one degree. -/
private theorem et_good_of_concentrated [IsGrothendieckAbelian.{u} 𝒞] [HasDerivedCategory.{t} 𝒞]
    {𝒬 : ObjectProperty 𝒞} (L : CochainComplex 𝒞 ℤ) (i : ℤ)
    (hL : ∀ j, j ≠ i → IsZero (L.X j)) (h : Good 𝒬 ((singleFunctor 𝒞 0).obj (L.X i))) :
    Good 𝒬 (DerivedCategory.Q.obj L) :=
  et_good_of_iso (((singleFunctors 𝒞).shiftIso (-i) i 0 (by omega)).app (L.X i) ≪≫
    (singleFunctorIsoCompQ 𝒞 i).app (L.X i) ≪≫
    DerivedCategory.Q.mapIso (et_isoSingle L i hL).symm) (et_good_shift h (-i))

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry DerivedCategory
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
universe u

section

attribute [local instance] HasDerivedCategory.standard

section Space
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)

/-- Terms of associated strictly perfect complexes. -/
private def et_T (B : CommRingCat.{u}) : ObjectProperty (EtaleModules O (Spec B)) := fun X =>
  (∃ P : ModuleCat.{u} B, Module.Finite B P ∧ Module.Projective B P ∧
    Nonempty (X ≅ (J B).functor.obj P)) ∨ IsZero X

private instance (B : CommRingCat.{u}) : (et_T O J B).IsClosedUnderIsomorphisms where
  of_iso e h := by
    rcases h with ⟨P, h1, h2, ⟨e'⟩⟩ | h
    · exact Or.inl ⟨P, h1, h2, ⟨e.symm ≪≫ e'⟩⟩
    · exact Or.inr (h.of_iso e.symm)

/-- A strictly perfect complex is good when the sheaves `J(P)`, `P` finite projective, are. -/
private theorem et_good_affine_of_base (B : CommRingCat.{u})
    [IsGrothendieckAbelian.{u} (EtaleModules O (Spec B))] (K : StrictPerfectComplex B)
    (hbase : ∀ P : ModuleCat.{u} B, Module.Finite B P → Module.Projective B P →
      Good (BCS O (Spec B)) ((singleFunctor _ 0).obj ((J B).functor.obj P))) :
    Good (BCS O (Spec B)) (associatedEtaleDerived (J B) K.complex) := by
  refine et_good_of_bounded (et_T O J B) (fun X hX => Or.inr hX) ?_ K.lower
    (K.upper - K.lower).toNat _ (fun i hi => ?_) (fun i => ?_)
  · intro L i hL hT
    refine et_good_of_concentrated L i hL ?_
    rcases hT with ⟨P, h1, h2, ⟨e⟩⟩ | h
    · exact et_good_of_iso ((singleFunctor _ 0).mapIso e.symm) (hbase P h1 h2)
    · exact et_good_of_isZero (Functor.map_isZero _ h)
  · exact Functor.map_isZero _ (K.outside i (by omega))
  · exact Or.inl ⟨K.complex.X i, K.finite i, K.projective i, ⟨Iso.refl _⟩⟩

end Space

end

section

attribute [local instance] HasDerivedCategory.standard

section Space
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)

/-- Finite projective terms reduce to finite free ones. -/
private theorem et_base_of_free (B : CommRingCat.{u})
    [IsGrothendieckAbelian.{u} (EtaleModules O (Spec B))]
    (hfree : ∀ n : ℕ, Good (BCS O (Spec B))
      ((singleFunctor _ 0).obj ((J B).functor.obj (ModuleCat.of B (Fin n → B)))))
    (P : ModuleCat.{u} B) (h1 : Module.Finite B P) (h2 : Module.Projective B P) :
    Good (BCS O (Spec B)) ((singleFunctor _ 0).obj ((J B).functor.obj P)) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' B P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  let F := (J B).functor ⋙ singleFunctor (EtaleModules O (Spec B)) 0
  have hip : (ModuleCat.ofHom s : P ⟶ ModuleCat.of B (Fin n → B)) ≫ ModuleCat.ofHom f = 𝟙 P := by
    ext x; exact LinearMap.congr_fun hs x
  exact et_good_of_retract (F.map (ModuleCat.ofHom s)) (F.map (ModuleCat.ofHom f))
    (by rw [← F.map_comp, hip, F.map_id]; rfl) (hfree n)

/-- A strictly perfect complex is good when the sheaves `J(B ^ n)` are. -/
private theorem et_good_affine_of_free (B : CommRingCat.{u})
    [IsGrothendieckAbelian.{u} (EtaleModules O (Spec B))] (K : StrictPerfectComplex B)
    (hfree : ∀ n : ℕ, Good (BCS O (Spec B))
      ((singleFunctor _ 0).obj ((J B).functor.obj (ModuleCat.of B (Fin n → B))))) :
    Good (BCS O (Spec B)) (associatedEtaleDerived (J B) K.complex) :=
  et_good_affine_of_base O J B K (et_base_of_free O J B hfree)

end Space

end

section

attribute [local instance] HasDerivedCategory.standard

section Space
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)

/-- Finite free terms reduce to `J(B)`. -/
private theorem et_free_of_one (B : CommRingCat.{u})
    [IsGrothendieckAbelian.{u} (EtaleModules O (Spec B))]
    (h1 : Good (BCS O (Spec B)) ((singleFunctor _ 0).obj ((J B).functor.obj (ModuleCat.of B B)))) :
    ∀ n : ℕ, Good (BCS O (Spec B))
      ((singleFunctor _ 0).obj ((J B).functor.obj (ModuleCat.of B (Fin n → B)))) := by
  intro n
  induction n with
  | zero =>
    exact et_good_of_isZero (Functor.map_isZero _ (Functor.map_isZero _
      (ModuleCat.isZero_of_subsingleton _)))
  | succ n ih =>
    have := preservesBinaryBiproduct_of_preservesBiproduct
      ((J B).functor ⋙ singleFunctor (EtaleModules O (Spec B)) 0)
      (ModuleCat.of B B) (ModuleCat.of B (Fin n → B))
    exact et_good_of_iso ((((J B).functor ⋙ singleFunctor (EtaleModules O (Spec B)) 0).mapBiprod
      (ModuleCat.of B B) (ModuleCat.of B (Fin n → B))).symm ≪≫
      ((J B).functor ⋙ singleFunctor (EtaleModules O (Spec B)) 0).mapIso
      (ModuleCat.biprodIsoProd (ModuleCat.of B B) (ModuleCat.of B (Fin n → B)) ≪≫
      (Fin.consLinearEquiv B (fun _ : Fin (n + 1) => (B : Type u))).toModuleIso))
      (et_good_biprod h1 ih)

/-- A strictly perfect complex is good when the sheaf `J(B)` in degree `0` is. -/
private theorem et_good_affine_of_one (B : CommRingCat.{u})
    [IsGrothendieckAbelian.{u} (EtaleModules O (Spec B))] (K : StrictPerfectComplex B)
    (h1 : Good (BCS O (Spec B)) ((singleFunctor _ 0).obj ((J B).functor.obj (ModuleCat.of B B)))) :
    Good (BCS O (Spec B)) (associatedEtaleDerived (J B) K.complex) :=
  et_good_affine_of_free O J B K (et_free_of_one O J B h1)

end Space

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite DerivedCategory
universe u t w v w' v' w'' v''

section Transfer
variable {𝒜 : Type w} [Category.{v} 𝒜] {𝒟₁ : Type w'} [Category.{v'} 𝒟₁] [Preadditive 𝒟₁]
  [HasShift 𝒟₁ ℤ] {𝒟₂ : Type w''} [Category.{v''} 𝒟₂] [Preadditive 𝒟₂] [HasShift 𝒟₂ ℤ]

/-- Boundedness transfers along additive equivalences of the `Hom` groups. -/
private theorem hom_bound_transfer (𝒬 : ObjectProperty 𝒜) (X : 𝒜 ⥤ 𝒟₁) (Y : 𝒜 ⥤ 𝒟₂) (P : 𝒟₁) (P' :
    𝒟₂)
    (e : ∀ (n : ℤ) (G : 𝒜), (P ⟶ (X.obj G)⟦n⟧) ≃+ (P' ⟶ (Y.obj G)⟦n⟧))
    (hb : ∃ N : ℤ, ∀ G : 𝒜, 𝒬 G → ∀ n : ℤ, N < n → ∀ f : P' ⟶ (Y.obj G)⟦n⟧, f = 0) :
    ∃ N : ℤ, ∀ G : 𝒜, 𝒬 G → ∀ n : ℤ, N < n → ∀ f : P ⟶ (X.obj G)⟦n⟧, f = 0 := by
  obtain ⟨N, hN⟩ := hb
  refine ⟨N, fun G hG n hn f => ?_⟩
  have h0 : e n G f = 0 := hN G hG n hn _
  exact (map_eq_zero_iff (e n G) (e n G).injective).1 h0

/-- Compactness transfers along natural additive equivalences of the `Hom` groups. -/
private theorem hom_compact_transfer (X : 𝒜 ⥤ 𝒟₁) (Y : 𝒜 ⥤ 𝒟₂) (P : 𝒟₁)
    (P' : 𝒟₂)
    (e : ∀ (n : ℤ) (G : 𝒜), (P ⟶ (X.obj G)⟦n⟧) ≃+ (P' ⟶ (Y.obj G)⟦n⟧))
    (he : ∀ (n : ℤ) {G G' : 𝒜} (g : G ⟶ G') (f : P ⟶ (X.obj G)⟦n⟧),
      e n G' (f ≫ (X.map g)⟦n⟧') = e n G f ≫ (Y.map g)⟦n⟧')
    (A : Type u) (G : A → 𝒜) [HasCoproduct G] (n : ℤ)
    (hc : ∀ f' : P' ⟶ (Y.obj (∐ G))⟦n⟧, ∃ (s : Finset A) (h : ∀ a, P' ⟶ (Y.obj (G a))⟦n⟧),
      f' = ∑ a ∈ s, h a ≫ (Y.map (Sigma.ι G a))⟦n⟧')
    (f : P ⟶ (X.obj (∐ G))⟦n⟧) :
    ∃ (s : Finset A) (h : ∀ a, P ⟶ (X.obj (G a))⟦n⟧),
      f = ∑ a ∈ s, h a ≫ (X.map (Sigma.ι G a))⟦n⟧' := by
  obtain ⟨s, h', hf⟩ := hc (e n _ f)
  refine ⟨s, fun a => (e n (G a)).symm (h' a), ?_⟩
  apply (e n (∐ G)).injective
  rw [hf, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [he, AddEquiv.apply_symm_apply]

end Transfer

section Through
variable {𝒜 : Type w} [Category.{v} 𝒜]
  {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [IsGrothendieckAbelian.{u} 𝒞]
  [HasDerivedCategory.{t} 𝒞]

/-- Boundedness of a good object against `Φ G`. -/
private theorem hom_bound_through {𝒬 : ObjectProperty 𝒜} {𝒬' : ObjectProperty 𝒞} (Φ : 𝒜 ⥤ 𝒞)
    (hΦ : ∀ G, 𝒬 G → 𝒬' (Φ.obj G)) (P : DerivedCategory 𝒞) (hP : Good 𝒬' P) :
    ∃ N : ℤ, ∀ G : 𝒜, 𝒬 G → ∀ n : ℤ, N < n →
      ∀ f : P ⟶ ((Φ ⋙ singleFunctor 𝒞 0).obj G)⟦n⟧, f = 0 := by
  obtain ⟨N, hN⟩ := hP.bound
  exact ⟨N, fun G hG n hn f => hN _ (hΦ G hG) n hn f⟩

/-- Compactness of a good object against `Φ G`, for `Φ` preserving the coproducts. -/
private theorem hom_compact_through {𝒬 : ObjectProperty 𝒜} {𝒬' : ObjectProperty 𝒞} (Φ : 𝒜 ⥤ 𝒞)
    (hΦ : ∀ G, 𝒬 G → 𝒬' (Φ.obj G)) (P : DerivedCategory 𝒞) (hP : Good 𝒬' P)
    (A : Type u) (G : A → 𝒜) [HasCoproduct G] (hG : ∀ a, 𝒬 (G a))
    [IsIso (sigmaComparison Φ G)] (n : ℤ)
    (f : P ⟶ ((Φ ⋙ singleFunctor 𝒞 0).obj (∐ G))⟦n⟧) :
    ∃ (s : Finset A) (h : ∀ a, P ⟶ ((Φ ⋙ singleFunctor 𝒞 0).obj (G a))⟦n⟧),
      f = ∑ a ∈ s, h a ≫ ((Φ ⋙ singleFunctor 𝒞 0).map (Sigma.ι G a))⟦n⟧' := by
  let c := sigmaComparison Φ G
  obtain ⟨s, h, hf⟩ := hP.compact A (fun a => Φ.obj (G a)) (fun a => hΦ _ (hG a)) n
    (f ≫ ((singleFunctor 𝒞 0).map (inv c))⟦n⟧')
  refine ⟨s, h, ?_⟩
  have : f = (f ≫ ((singleFunctor 𝒞 0).map (inv c))⟦n⟧') ≫ ((singleFunctor 𝒞 0).map c)⟦n⟧' := by
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, IsIso.inv_hom_id]
    simp
  rw [this, hf, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  simp only [c, ι_comp_sigmaComparison, Functor.comp_map]

end Through

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite DerivedCategory
universe w v w' v' w'' v''

section

section HomTransfer
variable {𝒜 : Type w} [Category.{v} 𝒜] {𝒟₁ : Type w'} [Category.{v'} 𝒟₁] [Preadditive 𝒟₁]
  [HasShift 𝒟₁ ℤ] {𝒟₂ : Type w''} [Category.{v''} 𝒟₂] [Preadditive 𝒟₂] [HasShift 𝒟₂ ℤ]

/-- A natural additive equivalence of the `Hom` groups, as used by `hom_compact_transfer`. -/
private structure HomTransfer' (X : 𝒜 ⥤ 𝒟₁) (Y : 𝒜 ⥤ 𝒟₂) (P : 𝒟₁) (P' : 𝒟₂) where
  e : ∀ (n : ℤ) (G : 𝒜), (P ⟶ (X.obj G)⟦n⟧) ≃+ (P' ⟶ (Y.obj G)⟦n⟧)
  nat : ∀ (n : ℤ) {G G' : 𝒜} (g : G ⟶ G') (f : P ⟶ (X.obj G)⟦n⟧),
    e n G' (f ≫ (X.map g)⟦n⟧') = e n G f ≫ (Y.map g)⟦n⟧'

/-- A fully faithful additive functor commuting with the shifts gives a transfer. -/
private def HomTransfer'.ofFullyFaithful (Ψ : 𝒟₁ ⥤ 𝒟₂) [Ψ.Full] [Ψ.Faithful] [Ψ.Additive]
    [Ψ.CommShift ℤ] (X : 𝒜 ⥤ 𝒟₁) (P : 𝒟₁) :
    HomTransfer' X (X ⋙ Ψ) P (Ψ.obj P) where
  e n G :=
    { toFun := fun f => Ψ.map f ≫ (Ψ.commShiftIso n).hom.app (X.obj G)
      invFun := fun f' => Ψ.preimage (f' ≫ (Ψ.commShiftIso n).inv.app (X.obj G))
      left_inv := fun f => by simp
      right_inv := fun f' => by simp
      map_add' := fun f g => by simp [Preadditive.add_comp] }
  nat n G G' g f := by
    simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc,
      Functor.comp_map]
    congr 1
    exact ((Ψ.commShiftIso n).hom.naturality (X.map g))

/-- Composition of transfers. -/
private def HomTransfer'.trans {𝒟₃ : Type*} [Category 𝒟₃] [Preadditive 𝒟₃] [HasShift 𝒟₃ ℤ]
    {X : 𝒜 ⥤ 𝒟₁} {Y : 𝒜 ⥤ 𝒟₂} {Z : 𝒜 ⥤ 𝒟₃} {P : 𝒟₁} {P' : 𝒟₂} {P'' : 𝒟₃}
    (t₁ : HomTransfer' X Y P P') (t₂ : HomTransfer' Y Z P' P'') :
    HomTransfer' X Z P P'' where
  e n G := (t₁.e n G).trans (t₂.e n G)
  nat n G G' g f := by
    simp only [AddEquiv.trans_apply]
    rw [t₁.nat, t₂.nat]

/-- Changing the target by a natural isomorphism. -/
private def HomTransfer'.ofIsoTarget [∀ n : ℤ, (shiftFunctor 𝒟₁ n).Additive] {X X' : 𝒜 ⥤ 𝒟₁}
    (i : X ≅ X') (P : 𝒟₁) : HomTransfer' X X' P P where
  e n G :=
    { toFun := fun f => f ≫ (i.hom.app G)⟦n⟧'
      invFun := fun f => f ≫ (i.inv.app G)⟦n⟧'
      left_inv := fun f => by
        simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]; simp
      right_inv := fun f => by
        simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]; simp
      map_add' := fun f g => by simp }
  nat n G G' g f := by
    simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, Category.assoc, ← Functor.map_comp]
    congr 2
    exact i.hom.naturality g

end HomTransfer

end

section

section Adj
variable {𝒜 : Type w} [Category.{v} 𝒜] {𝒟₁ : Type w'} [Category.{v'} 𝒟₁] [Preadditive 𝒟₁]
  [HasShift 𝒟₁ ℤ] {𝒟₂ : Type w''} [Category.{v''} 𝒟₂] [Preadditive 𝒟₂] [HasShift 𝒟₂ ℤ]

/-- A (derived) adjunction `F ⊣ G` with `G` additive and commuting with the shifts gives a
transfer `Hom(P, (G Y)⟦n⟧) ≃+ Hom(F P, Y⟦n⟧)`. -/
private def HomTransfer'.ofAdjunction {F : 𝒟₁ ⥤ 𝒟₂} {G : 𝒟₂ ⥤ 𝒟₁} (adj : F ⊣ G) [G.Additive]
    [G.CommShift ℤ] (Y : 𝒜 ⥤ 𝒟₂) (P : 𝒟₁) :
    HomTransfer' (Y ⋙ G) Y P (F.obj P) where
  e n A :=
    { toFun := fun f => (adj.homEquiv _ _).symm (f ≫ (G.commShiftIso n).inv.app (Y.obj A))
      invFun := fun g => adj.homEquiv _ _ g ≫ (G.commShiftIso n).hom.app (Y.obj A)
      left_inv := fun f => by simp
      right_inv := fun g => by simp
      map_add' := fun f g => by
        simp only [Preadditive.add_comp]
        apply (adj.homEquiv _ _).injective
        rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add,
          ← Adjunction.homEquiv_unit, ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] }
  nat n A A' u f := by
    simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, Category.assoc, Functor.comp_map]
    rw [← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    have := (G.commShiftIso n).inv.naturality (Y.map u)
    simp only [Functor.comp_map] at this
    rw [Category.assoc, ← this]

end Adj

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite DerivedCategory
universe u w v w' v' w'' v''

section QTransfer
variable {𝒜 : Type w} [Category.{v} 𝒜] {𝒟₁ : Type w'} [Category.{v'} 𝒟₁] [Preadditive 𝒟₁]
  [HasShift 𝒟₁ ℤ] {𝒟₂ : Type w''} [Category.{v''} 𝒟₂] [Preadditive 𝒟₂] [HasShift 𝒟₂ ℤ]

/-- A natural additive equivalence of the `Hom` groups, on the objects of `𝒬` only. -/
private structure QTransfer' (𝒬 : ObjectProperty 𝒜) (X : 𝒜 ⥤ 𝒟₁) (Y : 𝒜 ⥤ 𝒟₂) (P : 𝒟₁)
    (P' : 𝒟₂) where
  e : ∀ (n : ℤ) (G : 𝒜), 𝒬 G → ((P ⟶ (X.obj G)⟦n⟧) ≃+ (P' ⟶ (Y.obj G)⟦n⟧))
  nat : ∀ (n : ℤ) {G G' : 𝒜} (hG : 𝒬 G) (hG' : 𝒬 G') (g : G ⟶ G') (f : P ⟶ (X.obj G)⟦n⟧),
    e n G' hG' (f ≫ (X.map g)⟦n⟧') = e n G hG f ≫ (Y.map g)⟦n⟧'

variable {𝒬 : ObjectProperty 𝒜}

/-- Every transfer restricts to `𝒬`. -/
private def HomTransfer'.toQ {X : 𝒜 ⥤ 𝒟₁} {Y : 𝒜 ⥤ 𝒟₂} {P : 𝒟₁} {P' : 𝒟₂}
    (t : HomTransfer' X Y P P') (𝒬 : ObjectProperty 𝒜) : QTransfer' 𝒬 X Y P P' where
  e n G _ := t.e n G
  nat n _ _ _ _ g f := t.nat n g f

/-- Composition of transfers on `𝒬`. -/
private def QTransfer'.trans {𝒟₃ : Type*} [Category 𝒟₃] [Preadditive 𝒟₃] [HasShift 𝒟₃ ℤ]
    {X : 𝒜 ⥤ 𝒟₁} {Y : 𝒜 ⥤ 𝒟₂} {Z : 𝒜 ⥤ 𝒟₃} {P : 𝒟₁} {P' : 𝒟₂} {P'' : 𝒟₃}
    (t₁ : QTransfer' 𝒬 X Y P P') (t₂ : QTransfer' 𝒬 Y Z P' P'') :
    QTransfer' 𝒬 X Z P P'' where
  e n G hG := (t₁.e n G hG).trans (t₂.e n G hG)
  nat n G G' hG hG' g f := by
    simp only [AddEquiv.trans_apply]
    rw [t₁.nat, t₂.nat]

/-- Changing the target by isomorphisms natural on `𝒬` (such as `R prodPush ≅ prodPush` on
quasi-coherent sheaves). -/
private def QTransfer'.ofIsoTarget [∀ n : ℤ, (shiftFunctor 𝒟₁ n).Additive] {X X' : 𝒜 ⥤ 𝒟₁}
    (i : ∀ G, 𝒬 G → (X.obj G ≅ X'.obj G))
    (hi : ∀ {G G' : 𝒜} (hG : 𝒬 G) (hG' : 𝒬 G') (g : G ⟶ G'),
      X.map g ≫ (i G' hG').hom = (i G hG).hom ≫ X'.map g) (P : 𝒟₁) :
    QTransfer' 𝒬 X X' P P where
  e n G hG :=
    { toFun := fun f => f ≫ ((i G hG).hom)⟦n⟧'
      invFun := fun f => f ≫ ((i G hG).inv)⟦n⟧'
      left_inv := fun f => by
        simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]; simp
      right_inv := fun f => by
        simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]; simp
      map_add' := fun f g => by simp }
  nat n G G' hG hG' g f := by
    simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, Category.assoc, ← Functor.map_comp]
    congr 2
    exact hi hG hG' g

/-- Boundedness transfers along a transfer on `𝒬`. -/
private theorem hom_bound_transferQ {X : 𝒜 ⥤ 𝒟₁} {Y : 𝒜 ⥤ 𝒟₂} {P : 𝒟₁} {P' : 𝒟₂}
    (t : QTransfer' 𝒬 X Y P P')
    (hb : ∃ N : ℤ, ∀ G : 𝒜, 𝒬 G → ∀ n : ℤ, N < n → ∀ f : P' ⟶ (Y.obj G)⟦n⟧, f = 0) :
    ∃ N : ℤ, ∀ G : 𝒜, 𝒬 G → ∀ n : ℤ, N < n → ∀ f : P ⟶ (X.obj G)⟦n⟧, f = 0 := by
  obtain ⟨N, hN⟩ := hb
  refine ⟨N, fun G hG n hn f => ?_⟩
  have h0 : t.e n G hG f = 0 := hN G hG n hn _
  exact (map_eq_zero_iff (t.e n G hG) (t.e n G hG).injective).1 h0

/-- Compactness transfers along a transfer on `𝒬`, for families whose coproduct is in `𝒬`. -/
private theorem hom_compact_transferQ {X : 𝒜 ⥤ 𝒟₁} {Y : 𝒜 ⥤ 𝒟₂} {P : 𝒟₁} {P' : 𝒟₂}
    (t : QTransfer' 𝒬 X Y P P')
    (A : Type u) (G : A → 𝒜) [HasCoproduct G] (hG : ∀ a, 𝒬 (G a)) (hs : 𝒬 (∐ G)) (n : ℤ)
    (hc : ∀ f' : P' ⟶ (Y.obj (∐ G))⟦n⟧, ∃ (s : Finset A) (h : ∀ a, P' ⟶ (Y.obj (G a))⟦n⟧),
      f' = ∑ a ∈ s, h a ≫ (Y.map (Sigma.ι G a))⟦n⟧')
    (f : P ⟶ (X.obj (∐ G))⟦n⟧) :
    ∃ (s : Finset A) (h : ∀ a, P ⟶ (X.obj (G a))⟦n⟧),
      f = ∑ a ∈ s, h a ≫ (X.map (Sigma.ι G a))⟦n⟧' := by
  obtain ⟨s, h', hf⟩ := hc (t.e n _ hs f)
  refine ⟨s, fun a => (t.e n (G a) (hG a)).symm (h' a), ?_⟩
  apply (t.e n (∐ G) hs).injective
  rw [hf, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [t.nat n (hG a) hs, AddEquiv.apply_symm_apply]

end QTransfer

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits

section

section KInj
universe w v w' v'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]
  {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive] [G.Additive]

/-- The unit of `F ⊣ G` on a cochain complex. -/
private def derivedUnitC (adj : F ⊣ G) (K : CochainComplex 𝒜 ℤ) :
    K ⟶ (G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj K) where
  f n := adj.unit.app (K.X n)
  comm' i j _ := by
    simp only [Functor.mapHomologicalComplex_obj_d]
    exact (adj.unit.naturality (K.d i j)).symm

/-- The transpose of a map into `G` of a complex. -/
private def derivedTransposeC (adj : F ⊣ G) {K : CochainComplex 𝒜 ℤ} {I : CochainComplex ℬ ℤ}
    (f : K ⟶ (G.mapHomologicalComplex _).obj I) :
    (F.mapHomologicalComplex _).obj K ⟶ I where
  f n := (adj.homEquiv _ _).symm (f.f n)
  comm' i j _ := by
    have hc := f.comm i j
    simp only [Functor.mapHomologicalComplex_obj_d] at hc
    simp only [Functor.mapHomologicalComplex_obj_d, Adjunction.homEquiv_counit]
    rw [← F.map_comp_assoc, ← hc, F.map_comp_assoc, Category.assoc,
      Adjunction.counit_naturality]

private lemma derived_unit_transpose (adj : F ⊣ G) {K : CochainComplex 𝒜 ℤ} {I : CochainComplex ℬ ℤ}
    (f : K ⟶ (G.mapHomologicalComplex _).obj I) :
    f = derivedUnitC adj K ≫ (G.mapHomologicalComplex _).map (derivedTransposeC adj f) := by
  ext n
  simp [derivedUnitC, derivedTransposeC, Adjunction.homEquiv_counit]

/-- A right adjoint of a functor preserving acyclic complexes preserves K-injective complexes. -/
private theorem derived_isKInjective_map (adj : F ⊣ G)
    (hF : ∀ K : CochainComplex 𝒜 ℤ, K.Acyclic → ((F.mapHomologicalComplex _).obj K).Acyclic)
    (I : CochainComplex ℬ ℤ) [CochainComplex.IsKInjective I] :
    CochainComplex.IsKInjective ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) where
  nonempty_homotopy_zero {K} f hK := by
    let h := CochainComplex.IsKInjective.homotopyZero (derivedTransposeC adj f) (hF K hK)
    let h' := (G.mapHomotopy h).compLeft (derivedUnitC adj K)
    rw [derived_unit_transpose adj f]
    refine ⟨h'.trans (Homotopy.ofEq ?_)⟩
    simp
end KInj

end

section

section KInj2
universe w v w' v'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]

/-- An exact additive functor preserves acyclic complexes. -/
private theorem derived_acyclic_map (F : 𝒜 ⥤ ℬ) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (K : CochainComplex 𝒜 ℤ) (hK : K.Acyclic) :
    ((F.mapHomologicalComplex _).obj K).Acyclic := fun n =>
  ((hK n).map F : ((K.sc n).map F).Exact)

/-- The right adjoint of an exact functor preserves K-injective complexes. -/
private theorem derived_isKInjective_map_of_exact {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (adj : F ⊣ G)
    (I : CochainComplex ℬ ℤ) [CochainComplex.IsKInjective I] :
    CochainComplex.IsKInjective ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  derived_isKInjective_map adj (derived_acyclic_map F) I
end KInj2

end

section

section HoAdj
universe w v w' v'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]
  {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive] [G.Additive]

/-- The counit of `F ⊣ G` on a cochain complex. -/
private def derivedCounitC (adj : F ⊣ G) (I : CochainComplex ℬ ℤ) :
    (F.mapHomologicalComplex _).obj ((G.mapHomologicalComplex _).obj I) ⟶ I where
  f n := adj.counit.app (I.X n)
  comm' i j _ := by
    simp only [Functor.mapHomologicalComplex_obj_d]
    exact (adj.counit_naturality (I.d i j)).symm

private lemma derived_transpose_eq (adj : F ⊣ G) {K : CochainComplex 𝒜 ℤ} {I : CochainComplex ℬ ℤ}
    (f : K ⟶ (G.mapHomologicalComplex _).obj I) :
    derivedTransposeC adj f = (F.mapHomologicalComplex _).map f ≫ derivedCounitC adj I := by
  ext n
  simp [derivedTransposeC, derivedCounitC, Adjunction.homEquiv_counit]

private lemma derived_untranspose (adj : F ⊣ G) {K : CochainComplex 𝒜 ℤ} {I : CochainComplex ℬ ℤ}
    (g : (F.mapHomologicalComplex _).obj K ⟶ I) :
    derivedTransposeC adj (derivedUnitC adj K ≫ (G.mapHomologicalComplex _).map g) = g := by
  ext n
  simp [derivedTransposeC, derivedUnitC, Adjunction.homEquiv_counit]

/-- Untransposition respects homotopies. -/
private def derivedUntransposeHomotopy (adj : F ⊣ G) {K : CochainComplex 𝒜 ℤ} {I : CochainComplex
    ℬ ℤ}
    {f g : (F.mapHomologicalComplex _).obj K ⟶ I} (h : Homotopy f g) :
    Homotopy (derivedUnitC adj K ≫ (G.mapHomologicalComplex _).map f)
      (derivedUnitC adj K ≫ (G.mapHomologicalComplex _).map g) :=
  (G.mapHomotopy h).compLeft _

end HoAdj

end

section

section QK
universe w v
variable {C : Type w} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- Every map in the derived category into a K-injective complex comes from a chain map. -/
private lemma derived_Q_map_surj (K L : CochainComplex C ℤ) [CochainComplex.IsKInjective L]
    (g : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ φ : K ⟶ L, DerivedCategory.Q.map φ = g := by
  obtain ⟨g', hg'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj K) L).2
    ((DerivedCategory.quotientCompQhIso C).hom.app K ≫ g ≫
      (DerivedCategory.quotientCompQhIso C).inv.app L)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective g'
  refine ⟨φ, ?_⟩
  have h := (DerivedCategory.quotientCompQhIso C).hom.naturality φ
  rw [← cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app K), ← h]
  simp only [Functor.comp_map, hg', Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj,
    Category.comp_id]

/-- Chain maps into a K-injective complex with the same image in the derived category are
homotopic. -/
private lemma derived_Q_map_inj {K L : CochainComplex C ℤ} [CochainComplex.IsKInjective L]
    (φ₁ φ₂ : K ⟶ L) (h : DerivedCategory.Q.map φ₁ = DerivedCategory.Q.map φ₂) :
    Nonempty (Homotopy φ₁ φ₂) := by
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  apply (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj K) L).1
  have h₁ := (DerivedCategory.quotientCompQhIso C).hom.naturality φ₁
  have h₂ := (DerivedCategory.quotientCompQhIso C).hom.naturality φ₂
  simp only [Functor.comp_map] at h₁ h₂
  rw [← cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app L), h₁, h₂, h]
end QK

end

section

section DerAdj2
universe w v w' v'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]
  {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The derived counit `F' (Q (G L)) ⟶ Q L`. -/
private def derivedDC (adj : F ⊣ G) (L : CochainComplex ℬ ℤ) :
    F.mapDerivedCategory.obj
      (DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) ⟶
      DerivedCategory.Q.obj L :=
  F.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map (derivedCounitC adj L)

/-- Transposition at the derived level. -/
private def derivedPhi (adj : F ⊣ G) (X : DerivedCategory 𝒜) (L : CochainComplex ℬ ℤ)
    (g : X ⟶ DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) :
    F.mapDerivedCategory.obj X ⟶ DerivedCategory.Q.obj L :=
  F.mapDerivedCategory.map g ≫ derivedDC adj L

private lemma derivedPhi_comp (adj : F ⊣ G) {X Y : DerivedCategory 𝒜} (L : CochainComplex ℬ ℤ) (f
    : X
    ⟶ Y)
    (g : Y ⟶ DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) :
    derivedPhi adj X L (f ≫ g) = F.mapDerivedCategory.map f ≫ derivedPhi adj Y L g := by
  simp [derivedPhi]

private lemma derivedPhi_Q (adj : F ⊣ G) (K : CochainComplex 𝒜 ℤ) (L : CochainComplex ℬ ℤ)
    (φ : K ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :
    derivedPhi adj _ L (DerivedCategory.Q.map φ) =
      F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map (derivedTransposeC adj φ) := by
  have h := F.mapDerivedCategoryFactors.hom.naturality φ
  simp only [Functor.comp_map] at h
  rw [derivedPhi, derivedDC, ← Category.assoc, h, Category.assoc, ← Functor.map_comp,
    derived_transpose_eq]

private lemma derivedPhi_bijective_Q (adj : F ⊣ G) (K : CochainComplex 𝒜 ℤ) (L : CochainComplex ℬ ℤ)
    [CochainComplex.IsKInjective L] :
    Function.Bijective (derivedPhi adj (DerivedCategory.Q.obj K) L) := by
  have := derived_isKInjective_map_of_exact adj L
  constructor
  · intro g₁ g₂ hg
    obtain ⟨φ₁, rfl⟩ := derived_Q_map_surj _ _ g₁
    obtain ⟨φ₂, rfl⟩ := derived_Q_map_surj _ _ g₂
    rw [derivedPhi_Q, derivedPhi_Q, cancel_epi] at hg
    obtain ⟨h⟩ := derived_Q_map_inj _ _ hg
    apply DerivedCategory.Q_map_eq_of_homotopy
    rw [derived_unit_transpose adj φ₁, derived_unit_transpose adj φ₂]
    exact derivedUntransposeHomotopy adj h
  · intro h
    obtain ⟨ψ, hψ⟩ := derived_Q_map_surj _ _ (F.mapDerivedCategoryFactors.inv.app K ≫ h)
    refine ⟨DerivedCategory.Q.map (derivedUnitC adj K ≫ (G.mapHomologicalComplex _).map ψ), ?_⟩
    rw [derivedPhi_Q, derived_untranspose, hψ, Iso.hom_inv_id_app_assoc]
end DerAdj2

end

section

section DerAdj3
universe w v w' v'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]
  {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private lemma derivedPhi_bijective (adj : F ⊣ G) (X : DerivedCategory 𝒜) (L : CochainComplex ℬ ℤ)
    [CochainComplex.IsKInjective L] :
    Function.Bijective (derivedPhi adj X L) := by
  let e := (DerivedCategory.Q (C := 𝒜)).objObjPreimageIso X
  have hb := derivedPhi_bijective_Q adj ((DerivedCategory.Q (C := 𝒜)).objPreimage X) L
  have h : derivedPhi adj X L = (fun h => F.mapDerivedCategory.map e.inv ≫ h) ∘
      derivedPhi adj _ L ∘ (fun g => e.hom ≫ g) := by
    funext g
    simp [derivedPhi_comp, ← Functor.map_comp_assoc]
  rw [h]
  refine Function.Bijective.comp ?_ (hb.comp ?_)
  · exact ⟨fun a b hab => by simpa using congrArg (F.mapDerivedCategory.map e.hom ≫ ·) hab,
      fun b => ⟨F.mapDerivedCategory.map e.hom ≫ b, by simp [← Functor.map_comp_assoc]⟩⟩
  · exact ⟨fun a b hab => by simpa using congrArg (e.inv ≫ ·) hab,
      fun b => ⟨e.inv ≫ b, by simp⟩⟩

variable (I : MathlibExt.FunctorialKInjective ℬ)

/-- Objects of the derived right adjoint. -/
private abbrev derivedGobj (Y : DerivedCategory ℬ) : DerivedCategory 𝒜 :=
  DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (I.functor.obj ((DerivedCategory.Q (C := ℬ)).objPreimage Y)))

/-- `Y ≅ Q (I Y')`. -/
private def derivedYiso (Y : DerivedCategory ℬ) :
    Y ≅ DerivedCategory.Q.obj (I.functor.obj ((DerivedCategory.Q (C := ℬ)).objPreimage Y)) :=
  haveI := I.quasiIso ((DerivedCategory.Q (C := ℬ)).objPreimage Y)
  have hI : IsIso (DerivedCategory.Q.map
      (I.unit.app ((DerivedCategory.Q (C := ℬ)).objPreimage Y))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ℬ) _).2 inferInstance
  ((DerivedCategory.Q (C := ℬ)).objObjPreimageIso Y).symm ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map
      (I.unit.app ((DerivedCategory.Q (C := ℬ)).objPreimage Y))) hI

/-- The adjunction bijection. -/
private def derivedE (adj : F ⊣ G) (X : DerivedCategory 𝒜) (Y : DerivedCategory ℬ) :
    (F.mapDerivedCategory.obj X ⟶ Y) ≃ (X ⟶ derivedGobj (G := G) I Y) :=
  haveI := I.kInjective ((DerivedCategory.Q (C := ℬ)).objPreimage Y)
  ((Iso.refl _).homCongr (derivedYiso I Y)).trans
    (Equiv.ofBijective _ (derivedPhi_bijective adj X _)).symm

private lemma derivedE_nat (adj : F ⊣ G) (X' X : DerivedCategory 𝒜) (Y : DerivedCategory ℬ) (f :
    X' ⟶ X)
    (g : F.mapDerivedCategory.obj X ⟶ Y) :
    derivedE I adj X' Y (F.mapDerivedCategory.map f ≫ g) = f ≫ derivedE I adj X Y g := by
  have := I.kInjective ((DerivedCategory.Q (C := ℬ)).objPreimage Y)
  apply (derivedPhi_bijective adj X' _).1
  rw [derivedPhi_comp]
  have e1 := (Equiv.ofBijective _ (derivedPhi_bijective adj X'
    (I.functor.obj ((DerivedCategory.Q (C := ℬ)).objPreimage Y)))).apply_symm_apply
  have e2 := (Equiv.ofBijective _ (derivedPhi_bijective adj X
    (I.functor.obj ((DerivedCategory.Q (C := ℬ)).objPreimage Y)))).apply_symm_apply
  simp only [Equiv.ofBijective_apply] at e1 e2
  simp only [derivedE, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, e1,
      e2]
  simp

/-- The derived right adjoint. -/
private def derivedDerivedG (adj : F ⊣ G) : DerivedCategory ℬ ⥤ DerivedCategory 𝒜 :=
  Adjunction.rightAdjointOfEquiv (derivedE I adj) (derivedE_nat I adj)

/-- The derived adjunction `F' ⊣ R G`. -/
private def derivedDerivedAdj (adj : F ⊣ G) : F.mapDerivedCategory ⊣ derivedDerivedG I adj :=
  Adjunction.adjunctionOfEquivRight (derivedE I adj) (derivedE_nat I adj)
end DerAdj3

end

section

section Derived
universe w v w' v'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]

end Derived

end

section

section DerObj
universe w v w' v'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]

end DerObj

end

section

section GobjIso
universe w v w' v'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] {G : ℬ ⥤ 𝒜} [G.Additive]

end GobjIso

end

section

section Vanish
universe w v w' v'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]
  {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

end Vanish

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
universe u

/-- Restriction to a chart is left adjoint to the pushforward `j_*` along a right adjoint
`Gs : EtaleChart X ⥤ U.scheme.Etale` of the chart reindexing on sites (e.g. `W ↦ W ×_X U`),
given the ring-map compatibilities of `SheafOfModules.pushforwardPushforwardAdj`. -/
private def derivedChartAdj {O : ∀ S : Scheme.{u}, EtaleStructureSource S}
    {X : SourceSpace.{u}} [SiteSource X] {U : EtaleChart X}
    (R : ChartRestrictionSource O U) (Gs : EtaleChart X ⥤ U.scheme.Etale)
    [Gs.IsContinuous (smallEtaleTopology X) U.scheme.smallEtaleTopology]
    (adj : R.reindex ⊣ Gs)
    (ψ : structureRing X ⟶ (Gs.sheafPushforwardContinuous RingCat.{u} (smallEtaleTopology X)
      U.scheme.smallEtaleTopology).obj (etaleStructureRing O U.scheme))
    (H₁ : Functor.whiskerRight (NatTrans.op adj.counit) (structureRing X).obj =
      ψ.hom ≫ Gs.op.whiskerLeft R.ringMap.hom)
    (H₂ : R.ringMap.hom ≫ R.reindex.op.whiskerLeft ψ.hom ≫
      Functor.whiskerRight (NatTrans.op adj.unit) (etaleStructureRing O U.scheme).obj =
        𝟙 (etaleStructureRing O U.scheme).obj) :
    chartModuleRestriction R ⊣ SheafOfModules.pushforward.{u} ψ :=
  letI := R.continuous
  SheafOfModules.pushforwardPushforwardAdj adj R.ringMap ψ H₁ H₂

end AllPerfectTestsYoneda

end

section
set_option warn.classDefReducibility false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits

section RAdj
universe w v w' v'
variable {𝒟₁ : Type w} [Category.{v} 𝒟₁] {𝒟₂ : Type w'} [Category.{v'} 𝒟₂]

/-- The right adjoint of a shift-commuting functor commutes with shifts. -/
private def derivedRightCommShift [HasShift 𝒟₁ ℤ] [HasShift 𝒟₂ ℤ] {F' : 𝒟₁ ⥤ 𝒟₂} {G' : 𝒟₂ ⥤ 𝒟₁}
    (adj : F' ⊣ G') [F'.CommShift ℤ] : G'.CommShift ℤ :=
  adj.rightAdjointCommShift ℤ

/-- A right adjoint between preadditive categories with binary products is additive. -/
private theorem derivedRightAdditive [Preadditive 𝒟₁] [Preadditive 𝒟₂] [HasBinaryProducts 𝒟₂]
    {F' : 𝒟₁ ⥤ 𝒟₂} {G' : 𝒟₂ ⥤ 𝒟₁} (adj : F' ⊣ G') : G'.Additive :=
  haveI : G'.IsRightAdjoint := adj.isRightAdjoint
  Functor.additive_of_preserves_binary_products G'
end RAdj

end AllPerfectTestsYoneda

end

section
set_option warn.classDefReducibility false
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
universe u

section Chart
attribute [local instance] HasDerivedCategory.standard
variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S}
    {X : SourceSpace.{u}} [SiteSource X] {U : EtaleChart X}
    (R : ChartRestrictionSource O U) (Gs : EtaleChart X ⥤ U.scheme.Etale)
    [Gs.IsContinuous (smallEtaleTopology X) U.scheme.smallEtaleTopology]
    (adj : R.reindex ⊣ Gs)
    (ψ : structureRing X ⟶ (Gs.sheafPushforwardContinuous RingCat.{u} (smallEtaleTopology X)
      U.scheme.smallEtaleTopology).obj (etaleStructureRing O U.scheme))

variable [IsGrothendieckAbelian.{u} (EtaleModules O U.scheme)]
    (H₁ : Functor.whiskerRight (NatTrans.op adj.counit) (structureRing X).obj =
      ψ.hom ≫ Gs.op.whiskerLeft R.ringMap.hom)
    (H₂ : R.ringMap.hom ≫ R.reindex.op.whiskerLeft ψ.hom ≫
      Functor.whiskerRight (NatTrans.op adj.unit) (etaleStructureRing O U.scheme).obj =
        𝟙 (etaleStructureRing O U.scheme).obj)

end Chart

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits DerivedCategory

section

section QC1
universe w v t
variable {𝒞 : Type w} [Category.{v} 𝒞] [Abelian 𝒞] [HasDerivedCategory.{t} 𝒞]

/-- A cocycle of degree `0` whose associated map in the derived category vanishes is a boundary. -/
private lemma transfer_cycle_zero (J : CochainComplex 𝒞 ℤ) {A : 𝒞} (x : A ⟶ J.cycles 0)
    (h : ∀ f : (singleFunctor 𝒞 0).obj A ⟶ DerivedCategory.Q.obj J, f = 0) :
    x ≫ J.homologyπ 0 = 0 := by
  let φ : (HomologicalComplex.single 𝒞 (ComplexShape.up ℤ) 0).obj A ⟶ J :=
    HomologicalComplex.mkHomFromSingle (x ≫ J.iCycles 0) (fun k _ => by simp)
  have h0 : DerivedCategory.Q.map φ = 0 := h _
  have h1 : HomologicalComplex.homologyMap φ 0 = 0 := by
    have := DerivedCategory.homologyFunctorFactors_hom_naturality φ 0
    rw [h0, Functor.map_zero, zero_comp] at this
    rw [← cancel_epi ((homologyFunctorFactors 𝒞 0).hom.app _), ← this, comp_zero]
  have h2 : HomologicalComplex.cyclesMap φ 0 =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 A).hom ≫ x := by
    rw [← cancel_mono (J.iCycles 0), HomologicalComplex.cyclesMap_i, Category.assoc,
      HomologicalComplex.singleObjCyclesSelfIso_hom, Category.assoc,
      HomologicalComplex.mkHomFromSingle_f]
  rw [← cancel_epi (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 A).hom,
    ← Category.assoc, ← h2, ← HomologicalComplex.homologyπ_naturality, h1, comp_zero, comp_zero]

variable {ι : Type*} {g : ι → 𝒞} (hg : (ObjectProperty.ofObj g).IsSeparating)
include hg

private lemma transfer_homology_zero (Z : DerivedCategory 𝒞)
    (h : ∀ (i : ι) (f : (singleFunctor 𝒞 0).obj (g i) ⟶ Z), f = 0) :
    IsZero ((homologyFunctor 𝒞 0).obj Z) := by
  let J := (DerivedCategory.Q (C := 𝒞)).objPreimage Z
  let e : DerivedCategory.Q.obj J ≅ Z := (DerivedCategory.Q (C := 𝒞)).objObjPreimageIso Z
  have hπ : J.homologyπ 0 = 0 := by
    apply hg
    rintro _ ⟨i⟩ x
    rw [comp_zero]
    refine transfer_cycle_zero J x fun f => ?_
    rw [← cancel_mono e.hom, h i (f ≫ e.hom), zero_comp]
  have h1 : IsZero (J.homology 0) :=
    (IsZero.iff_id_eq_zero _).2 (by rw [← cancel_epi (J.homologyπ 0), hπ]; simp)
  exact h1.of_iso (((homologyFunctor 𝒞 0).mapIso e).symm ≪≫ (homologyFunctorFactors 𝒞 0).app J)

/-- The homology of `Y` vanishes in degree `n` if there are no maps `g i ⟶ Y⟦n⟧`. -/
private lemma transfer_homology_shift_zero (Y : DerivedCategory 𝒞) (n : ℤ)
    (h : ∀ (i : ι) (f : (singleFunctor 𝒞 0).obj (g i) ⟶ Y⟦n⟧), f = 0) :
    IsZero ((homologyFunctor 𝒞 n).obj Y) :=
  (transfer_homology_zero hg _ h).of_iso
    (((homologyFunctor 𝒞 0).shiftIso n 0 n (add_zero n)).app Y).symm

/-- An object without maps from the shifted `g i`, except in degree `0`, is a single object. -/
private lemma transfer_exists_single (Y : DerivedCategory 𝒞)
    (h : ∀ (i : ι) (n : ℤ), n ≠ 0 → ∀ f : (singleFunctor 𝒞 0).obj (g i) ⟶ Y⟦n⟧, f = 0) :
    ∃ W : 𝒞, Nonempty (Y ≅ (singleFunctor 𝒞 0).obj W) := by
  have : Y.IsGE 0 := (isGE_iff Y 0).2 fun i hi =>
    transfer_homology_shift_zero hg Y i fun j => h j i hi.ne
  have : Y.IsLE 0 := (isLE_iff Y 0).2 fun i hi =>
    transfer_homology_shift_zero hg Y i fun j => h j i hi.ne'
  exact exists_iso_singleFunctor_obj_of_isGE_of_isLE Y 0

/-- A map `c : M[0] ⟶ Y` inducing bijections on maps from all objects in degree `0` is an
isomorphism when `Y` has no maps from the shifted `g i` in nonzero degrees. -/
private lemma transfer_isIso (Y : DerivedCategory 𝒞)
    (h : ∀ (i : ι) (n : ℤ), n ≠ 0 → ∀ f : (singleFunctor 𝒞 0).obj (g i) ⟶ Y⟦n⟧, f = 0)
    (M : 𝒞) (c : (singleFunctor 𝒞 0).obj M ⟶ Y)
    (hc : ∀ A : 𝒞, Function.Bijective
      (fun f : (singleFunctor 𝒞 0).obj A ⟶ (singleFunctor 𝒞 0).obj M => f ≫ c)) : IsIso c := by
  obtain ⟨W, ⟨e⟩⟩ := transfer_exists_single hg Y h
  obtain ⟨s, hs⟩ := (hc W).2 e.inv
  have hs : s ≫ c = e.inv := hs
  refine ⟨e.hom ≫ s, (hc M).1 ?_, ?_⟩
  · simp [hs]
  · simp [hs]

end QC1

end

section

section QC2
universe w v w' v' t t'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]
  [HasDerivedCategory.{t} 𝒜] [HasDerivedCategory.{t'} ℬ]
  {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] (adj : F ⊣ G)
  {RG : DerivedCategory ℬ ⥤ DerivedCategory 𝒜} (dadj : F.mapDerivedCategory ⊣ RG)

/-- The comparison `(G M)[0] ⟶ R G (M[0])`. -/
private def transfer_cmp (M : ℬ) :
    (singleFunctor 𝒜 0).obj (G.obj M) ⟶ RG.obj ((singleFunctor ℬ 0).obj M) :=
  dadj.homEquiv _ _ ((F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj M) ≫
    (singleFunctor ℬ 0).map (adj.counit.app M))

private lemma transfer_cmp_nat {M M' : ℬ} (a : M ⟶ M') :
    (singleFunctor 𝒜 0).map (G.map a) ≫ transfer_cmp adj dadj M' =
      transfer_cmp adj dadj M ≫ RG.map ((singleFunctor ℬ 0).map a) := by
  unfold transfer_cmp
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  congr 1
  have h := (F.mapDerivedCategorySingleFunctor 0).hom.naturality (G.map a)
  simp only [Functor.comp_map] at h
  rw [reassoc_of% h, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← adj.counit_naturality a]

private lemma transfer_cmp_bijective (M : ℬ) (A : 𝒜) : Function.Bijective
    (fun f : (singleFunctor 𝒜 0).obj A ⟶ (singleFunctor 𝒜 0).obj (G.obj M) =>
      f ≫ transfer_cmp adj dadj M) := by
  have key : ∀ a : A ⟶ G.obj M, (singleFunctor 𝒜 0).map a ≫ transfer_cmp adj dadj M =
      dadj.homEquiv _ _ ((F.mapDerivedCategorySingleFunctor 0).hom.app A ≫
        (singleFunctor ℬ 0).map ((adj.homEquiv _ _).symm a)) := by
    intro a
    unfold transfer_cmp
    rw [← Adjunction.homEquiv_naturality_left]
    congr 1
    have h := (F.mapDerivedCategorySingleFunctor 0).hom.naturality a
    simp only [Functor.comp_map] at h
    rw [reassoc_of% h, ← Functor.map_comp, Adjunction.homEquiv_counit]
  constructor
  · intro f f' hff
    obtain ⟨a, rfl⟩ := (singleFunctor 𝒜 0).map_surjective f
    obtain ⟨a', rfl⟩ := (singleFunctor 𝒜 0).map_surjective f'
    have hff : (singleFunctor 𝒜 0).map a ≫ transfer_cmp adj dadj M =
      (singleFunctor 𝒜 0).map a' ≫ transfer_cmp adj dadj M := hff
    rw [key, key] at hff
    have h1 := (dadj.homEquiv _ _).injective hff
    rw [cancel_epi] at h1
    rw [(adj.homEquiv _ _).symm.injective ((singleFunctor ℬ 0).map_injective h1)]
  · intro y
    obtain ⟨b, hb⟩ := (singleFunctor ℬ 0).map_surjective
      ((F.mapDerivedCategorySingleFunctor 0).inv.app A ≫ (dadj.homEquiv _ _).symm y)
    refine ⟨(singleFunctor 𝒜 0).map (adj.homEquiv _ _ b), ?_⟩
    dsimp only
    rw [key, Equiv.symm_apply_apply, hb, Iso.hom_inv_id_app_assoc, Equiv.apply_symm_apply]

variable [RG.Additive] [RG.CommShift ℤ]

/-- The comparison is an isomorphism on objects without higher extensions from the `F (g i)`. -/
private lemma transfer_cmp_isIso {ι : Type*} {g : ι → 𝒜} (hg : (ObjectProperty.ofObj
    g).IsSeparating) (M
    : ℬ)
    (hneg : ∀ (i : ι) (n : ℤ), n < 0 →
      ∀ f : (singleFunctor ℬ 0).obj (F.obj (g i)) ⟶ ((singleFunctor ℬ 0).obj M)⟦n⟧, f = 0)
    (hvan : ∀ (i : ι) (n : ℤ), 0 < n →
      ∀ f : (singleFunctor ℬ 0).obj (F.obj (g i)) ⟶ ((singleFunctor ℬ 0).obj M)⟦n⟧, f = 0) :
    IsIso (transfer_cmp adj dadj M) := by
  refine transfer_isIso hg _ (fun i n hn f => ?_) _ _ (transfer_cmp_bijective adj dadj M)
  let e := (HomTransfer'.ofAdjunction dadj (singleFunctor ℬ 0)
    ((singleFunctor 𝒜 0).obj (g i))).e n M
  apply e.injective
  rw [map_zero]
  let a := (F.mapDerivedCategorySingleFunctor 0).app (g i)
  rw [← cancel_epi a.inv, comp_zero]
  rcases lt_or_gt_of_ne hn with h | h
  · exact hneg i n h _
  · exact hvan i n h _

end QC2

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits DerivedCategory
universe u t

/-- Transfer of `Good` along an exact functor `F` with right adjoint `G`. -/
private theorem transfer_transfer {𝒜 : Type (u + 1)} [Category.{u + 1} 𝒜] [Abelian 𝒜]
    [IsGrothendieckAbelian.{u} 𝒜] [HasDerivedCategory.{t} 𝒜]
    {ℬ : Type (u + 1)} [Category.{u + 1} ℬ] [Abelian ℬ]
    [IsGrothendieckAbelian.{u} ℬ] [HasDerivedCategory.{t} ℬ]
    {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} (adj : F ⊣ G) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {ι : Type*} (g : ι → 𝒜) (hg : (ObjectProperty.ofObj g).IsSeparating)
    (𝒬 : ObjectProperty 𝒜) (𝒬' : ObjectProperty ℬ) (h𝒬 : ∀ M, 𝒬 M → 𝒬' (F.obj M))
    (hvan : ∀ (i : ι) (M : ℬ), 𝒬' M → ∀ n : ℤ, 0 < n →
      ∀ f : (singleFunctor ℬ 0).obj (F.obj (g i)) ⟶ ((singleFunctor ℬ 0).obj M)⟦n⟧, f = 0)
    (hs : ∀ (A : Type u) (M : A → 𝒜), (∀ a, 𝒬 (M a)) → 𝒬 (∐ M))
    (P : DerivedCategory 𝒜) (hP : Good 𝒬' (F.mapDerivedCategory.obj P)) :
    (∃ N : ℤ, ∀ M : 𝒜, 𝒬 M → ∀ n : ℤ, N < n →
      ∀ f : P ⟶ ((singleFunctor 𝒜 0).obj (G.obj (F.obj M)))⟦n⟧, f = 0) ∧
    ∀ (A : Type u) (M : A → 𝒜), (∀ a, 𝒬 (M a)) → ∀ (n : ℤ)
      (f : P ⟶ ((singleFunctor 𝒜 0).obj (G.obj (F.obj (∐ M))))⟦n⟧), ∃ (s : Finset A)
        (h : ∀ a, P ⟶ ((singleFunctor 𝒜 0).obj (G.obj (F.obj (M a))))⟦n⟧),
        f = ∑ a ∈ s, h a ≫ ((singleFunctor 𝒜 0).map (G.map (F.map (Sigma.ι M a))))⟦n⟧' := by
  let I := (CochainComplex.functorialKInjectiveResolution ℬ).toFunctorialKInjective
  let RG := derivedDerivedG I adj
  let dadj : F.mapDerivedCategory ⊣ RG := derivedDerivedAdj I adj
  let : RG.CommShift ℤ := derivedRightCommShift dadj
  have : RG.Additive := derivedRightAdditive dadj
  have hiso : ∀ M, 𝒬 M → IsIso (transfer_cmp adj dadj (F.obj M)) := fun M hM =>
    transfer_cmp_isIso adj dadj hg _ (fun _ n hn f => et_single_neg _ _ n hn f)
      (fun i n hn f => hvan i _ (h𝒬 M hM) n hn f)
  let t₁ : QTransfer' 𝒬 (F ⋙ G ⋙ singleFunctor 𝒜 0) ((F ⋙ singleFunctor ℬ 0) ⋙ RG) P P :=
    QTransfer'.ofIsoTarget (fun M hM => haveI := hiso M hM; asIso (transfer_cmp adj dadj (F.obj M)))
      (fun _ _ a => transfer_cmp_nat adj dadj (F.map a)) P
  let t := t₁.trans ((HomTransfer'.ofAdjunction dadj (F ⋙ singleFunctor ℬ 0) P).toQ 𝒬)
  refine ⟨hom_bound_transferQ t (hom_bound_through F h𝒬 _ hP), fun A M hM n f => ?_⟩
  have : PreservesColimitsOfSize.{u, u} F := adj.leftAdjoint_preservesColimits
  have : PreservesColimit (Discrete.functor M) F := inferInstance
  exact hom_compact_transferQ t A M hM (hs A M hM) n
    (hom_compact_through F h𝒬 _ hP A M hM n) f

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u t

section Affine
attribute [local instance] HasDerivedCategory.standard
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z)

/-- Sheaves of modules on a small étale site form a Grothendieck abelian category. -/
private theorem z_grothendieck (S : Scheme.{u}) : IsGrothendieckAbelian.{u} (EtaleModules O S) := by
  let e := equivSmallModel.{u} S.AffineEtale
  have : (e.inverse ⋙ Scheme.AffineEtale.Spec S).IsCoverDense S.smallEtaleTopology := by
    constructor
    intro U
    refine S.smallEtaleTopology.superset_covering ?_
      ((Scheme.AffineEtale.Spec S).is_cover_of_isCoverDense S.smallEtaleTopology U)
    rintro V _ ⟨W, a, b, rfl⟩
    let i := e.unitIso.app W
    exact ⟨⟨_, a ≫ (Scheme.AffineEtale.Spec S).map i.hom, (Scheme.AffineEtale.Spec S).map i.inv ≫ b,
      by simp [← Functor.map_comp_assoc]⟩⟩
  exact SheafOfModules.isGrothendieckAbelian_of_isCoverDense _ (e.inverse ⋙
    Scheme.AffineEtale.Spec S)

variable {O} {B : CommRingCat.{u}} (J : AffineEtaleModuleSource O B)

end Affine

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open CategoryTheory Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
universe u

section

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}

/-- The value of a map of sheaves of modules on sections, as a linear map. -/
private def assoc_app {S : Scheme.{u}} {F G : EtaleModules O S} (Φ : F ⟶ G) (U : S.Etale) :
    etSec F U →ₗ[Γ(U.left, ⊤)] etSec G U := (Φ.val.app (op U)).hom

private theorem assoc_app_rest {S : Scheme.{u}} {F G : EtaleModules O S} (Φ : F ⟶ G) {U V : S.Etale}
    (a : U ⟶ V) (x : etSec F V) : assoc_app Φ U (restSL F a x) = restSL G a (assoc_app Φ V x) :=
  PresheafOfModules.naturality_apply Φ.val a.op x

private theorem assoc_sec_ext {S : Scheme.{u}} (G : EtaleModules O S) {U : S.Etale} (x y : etSec G
    U)
    (h : ∀ (X : S.AffineEtale) (f : (Scheme.AffineEtale.Spec S).obj X ⟶ U),
      restSL G f x = restSL G f y) : x = y := by
  let Gs : Sheaf S.smallEtaleTopology (Type u) :=
    ⟨G.val.presheaf ⋙ CategoryTheory.forget _, Presheaf.isSheaf_comp_of_isSheaf _ _ _ G.isSheaf⟩
  exact Functor.IsCoverDense.ext (Scheme.AffineEtale.Spec S) Gs U fun X f => h X f

/-- Maps out of a sheaf with base change are determined by the sections over a terminal affine. -/
private theorem assoc_hom_ext {S : Scheme.{u}} {F G : EtaleModules O S} (hF : BCAll F)
    {W : S.Etale} [IsAffine W.left] (hW : IsTerminal W) (Φ Ψ : F ⟶ G)
    (h : ∀ x, assoc_app Φ W x = assoc_app Ψ W x) : Φ = Ψ := by
  have key (X : S.AffineEtale) (x : etSec F ((Scheme.AffineEtale.Spec S).obj X)) :
      assoc_app Φ _ x = assoc_app Ψ _ x := by
    refine congrFun ((hF (hW.from ((Scheme.AffineEtale.Spec S).obj X))).ext (σ := RingHom.id _)
      (assoc_app Φ _) (assoc_app Ψ _) (map_add _) (fun r x => (assoc_app Φ _).map_smul r x)
          (map_add _)
      (fun r x => (assoc_app Ψ _).map_smul r x) fun m => ?_) x
    rw [assoc_app_rest, assoc_app_rest, h]
  apply SheafOfModules.hom_ext
  ext ⟨U⟩ x
  change assoc_app Φ U x = assoc_app Ψ U x
  refine assoc_sec_ext G _ _ fun X f => ?_
  rw [← assoc_app_rest, ← assoc_app_rest, key]

/-- A linear map of sections over a terminal affine extends to a map of sheaves. -/
private theorem assoc_exists_hom {S : Scheme.{u}} {F G : EtaleModules O S} (hF : BCAll F)
    {W : S.Etale} [IsAffine W.left] (hW : IsTerminal W)
    (e : etSec F W →ₗ[Γ(W.left, ⊤)] etSec G W) :
    ∃ Φ : F ⟶ G, ∀ x, assoc_app Φ W x = e x := by
  let A := Scheme.AffineEtale.Spec S
  choose h hh using fun X : S.AffineEtale => exists_ext (G := G) hF e (hW.from (A.obj X))
  let i : A.op ⋙ F.val.presheaf ⟶ A.op ⋙ G.val.presheaf :=
    { app := fun X => AddCommGrpCat.ofHom
        (X := (etSec F (A.obj X.unop))) (Y := (etSec G (A.obj X.unop)))
        (h X.unop).toAddMonoidHom
      naturality := fun X Y f => by
        ext x
        exact ext_natural hF e (A.map f.unop) _ _ (hW.hom_ext _ _) _ (hh Y.unop) _ (hh X.unop) x }
  let φ : F.val.presheaf ⟶ G.val.presheaf :=
    Functor.IsCoverDense.sheafHom (G := A) (ℱ' := ⟨G.val.presheaf, G.isSheaf⟩) i
  have hφ : Functor.whiskerLeft A.op φ = i := Functor.IsCoverDense.sheafHom_restrict_eq _
  have hφ' (X : S.AffineEtale) (x : etSec F (A.obj X)) :
      (φ.app (op (A.obj X))).hom x = h X x :=
    congrArg (fun t => (t.app (op X)).hom x) hφ
  have hn {U : S.Etale} (X : S.AffineEtale) (f : A.obj X ⟶ U) (y : etSec F U) :
      restSL G f (φ.app (op U) y) = h X (restSL F f y) := by
    rw [← hφ']
    exact (congrArg (fun t => t.hom y) (φ.naturality f.op)).symm
  have hlin (U : S.Etaleᵒᵖ) (r : (etaleStructureRing O S).obj.obj U) (m : F.val.obj U) :
      φ.app U (r • m) = r • (show G.val.obj U from φ.app U m) := by
    obtain ⟨U⟩ := U
    refine assoc_sec_ext G (U := U) _ _ fun X f => ?_
    rw [(restSL G f).map_smulₛₗ]
    erw [hn, hn]
    exact (congrArg (h X) ((restSL F f).map_smulₛₗ r m)).trans ((h X).map_smul _ _)
  refine ⟨⟨PresheafOfModules.homMk φ hlin⟩, fun x => assoc_sec_ext G _ _ fun X f => ?_⟩
  refine (hn X f x).trans ?_
  rw [hW.hom_ext f (hW.from _)]
  exact hh X x

end

section

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} {B : CommRingCat.{u}}
  (J : AffineEtaleModuleSource O B)

/-- The elements of a module as global sections of the associated sheaf. -/
private def assoc_etaFun (M : ModuleCat.{u} B) (x : M) : etSec (J.functor.obj M) (topEt B) :=
  ((J.testIso (topEt B)).inv.app M).hom
    (appSL ((Scheme.Modules.pullbackId (Spec B)).inv.app (tilde M)) (topSL M x))

private theorem assoc_etaFun_bijective (M : ModuleCat.{u} B) : Function.Bijective (assoc_etaFun J
    M) :=
  (ConcreteCategory.bijective_of_isIso ((J.testIso (topEt B)).inv.app M)).comp
    ((ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullbackId (Spec B)).inv.app (tilde M)).app ⊤)).comp
      (ConcreteCategory.bijective_of_isIso (tilde.isoTop M).hom))

private theorem assoc_etaFun_add (M : ModuleCat.{u} B) (x y : M) :
    assoc_etaFun J M (x + y) = assoc_etaFun J M x + assoc_etaFun J M y := by
  let c := (Scheme.Modules.pullbackId (Spec B)).inv.app (tilde M)
  let t := (J.testIso (topEt B)).inv.app M
  exact ((congrArg (fun z => t.hom (appSL c z)) ((topSL M).map_add x y)).trans
      (congrArg t.hom ((appSL c).map_add _ _))).trans (t.hom.map_add _ _)

private theorem assoc_etaFun_smul (M : ModuleCat.{u} B) (b : B) (x : M) :
    assoc_etaFun J M (b • x) = (show Γ((topEt B).left, ⊤) from (Scheme.ΓSpecIso B).inv.hom b) •
      assoc_etaFun J M x := by
  let c := (Scheme.Modules.pullbackId (Spec B)).inv.app (tilde M)
  let t := (J.testIso (topEt B)).inv.app M
  exact ((congrArg (fun z => t.hom (appSL c z)) ((topSL M).map_smulₛₗ b x)).trans
      (congrArg t.hom ((appSL c).map_smulₛₗ _ _))).trans (t.hom.map_smul _ _)

private theorem assoc_topSL_naturality {M M' : ModuleCat.{u} B} (f : M ⟶ M') (x : M) :
    topSL M' (f.hom x) = appSL (tilde.map f) (topSL M x) :=
  (congrArg (fun k => k.hom x) (tilde.toOpen_map_app f ⊤)).symm

private theorem assoc_etaFun_naturality {M M' : ModuleCat.{u} B} (f : M ⟶ M') (x : M) :
    assoc_etaFun J M' (f.hom x) = assoc_app (J.functor.map f) (topEt B) (assoc_etaFun J M x) := by
  unfold assoc_etaFun
  rw [assoc_topSL_naturality]
  have h1 (y : Γ(tilde M, ⊤)) :
      appSL ((Scheme.Modules.pullbackId (Spec B)).inv.app (tilde M')) (appSL (tilde.map f) y) =
      appSL ((Scheme.Modules.pullback (𝟙 (Spec B))).map (tilde.map f))
        (appSL ((Scheme.Modules.pullbackId (Spec B)).inv.app (tilde M)) y) :=
    congrArg (fun t => (Scheme.Modules.Hom.app t ⊤).hom y)
      ((Scheme.Modules.pullbackId (Spec B)).inv.naturality (tilde.map f))
  rw [h1]
  exact congrArg (fun t => t.hom (appSL ((Scheme.Modules.pullbackId (Spec B)).inv.app (tilde M))
    (topSL M x))) ((J.testIso (topEt B)).inv.naturality f)

/-- The unit of the global section adjunction. -/
private def assoc_eta (M : ModuleCat.{u} B) : M ⟶ gm (J.functor.obj M) :=
  ModuleCat.ofHom (Y := gm (J.functor.obj M))
    { toFun := assoc_etaFun J M, map_add' := assoc_etaFun_add J M, map_smul' := assoc_etaFun_smul
        J M }

/-- Global sections of a map. -/
private def assoc_gmMap {F G : EtaleModules O (Spec B)} (Φ : F ⟶ G) : gm F ⟶ gm G :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso B).inv.hom).map (Φ.val.app (op (topEt B)))

private theorem assoc_adj_bijective (M : ModuleCat.{u} B) (F : EtaleModules O (Spec B)) :
    Function.Bijective (fun Φ : J.functor.obj M ⟶ F => assoc_eta J M ≫ assoc_gmMap Φ) := by
  constructor
  · intro Φ Ψ h
    refine assoc_hom_ext (sbc_restSL_associated J M) (topEtTerminal B) Φ Ψ fun x => ?_
    obtain ⟨m, rfl⟩ := (assoc_etaFun_bijective J M).2 x
    exact congrArg (fun k => k.hom m) h
  · intro a
    let E := Equiv.ofBijective _ (assoc_etaFun_bijective J M)
    have hE (m : M) : E.symm (assoc_etaFun J M m) = m := E.symm_apply_apply m
    let e : etSec (J.functor.obj M) (topEt B) →ₗ[Γ((topEt B).left, ⊤)] etSec F (topEt B) :=
      { toFun := fun x => a.hom (E.symm x)
        map_add' := fun x y => by
          obtain ⟨m, rfl⟩ := (assoc_etaFun_bijective J M).2 x
          obtain ⟨n, rfl⟩ := (assoc_etaFun_bijective J M).2 y
          rw [← assoc_etaFun_add, hE, hE, hE]
          exact a.hom.map_add m n
        map_smul' := fun r x => by
          obtain ⟨m, rfl⟩ := (assoc_etaFun_bijective J M).2 x
          obtain ⟨b, rfl⟩ := (bij_ΓSpecIso_inv B).2 r
          have := assoc_etaFun_smul J M b m
          refine (congrArg (fun z => a.hom (E.symm z)) this.symm).trans ?_
          rw [hE, hE]
          exact a.hom.map_smul b m }
    obtain ⟨Φ, hΦ⟩ := assoc_exists_hom (sbc_restSL_associated J M) (topEtTerminal B) e
    refine ⟨Φ, ?_⟩
    ext m
    refine (hΦ (assoc_etaFun J M m)).trans ?_
    exact congrArg a.hom (hE m)

/-- The adjunction bijection. -/
private def assoc_adjEquiv (M : ModuleCat.{u} B) (F : EtaleModules O (Spec B)) :
    (J.functor.obj M ⟶ F) ≃ (M ⟶ gm F) := Equiv.ofBijective _ (assoc_adj_bijective J M F)

private theorem assoc_exists_jAdj :
    ∃ G : EtaleModules O (Spec B) ⥤ ModuleCat.{u} B, Nonempty (J.functor ⊣ G) := by
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivRight (assoc_adjEquiv J) ?_⟩⟩
  intro M' M F f g
  ext x
  change assoc_app (J.functor.map f ≫ g) (topEt B) (assoc_etaFun J M' x) =
    assoc_app g (topEt B) (assoc_etaFun J M (f.hom x))
  rw [assoc_etaFun_naturality]
  rfl

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
universe u

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} {B : CommRingCat.{u}}
  (J : AffineEtaleModuleSource O B)

/-- The section `1` of the associated sheaf of `B`. -/
private def assoc_one : etSec (J.functor.obj (ModuleCat.of B B)) (topEt B) :=
  assoc_etaFun J (ModuleCat.of B B) (1 : B)

private theorem assoc_unit_ext {F : EtaleModules O (Spec B)}
    (Φ Ψ : J.functor.obj (ModuleCat.of B B) ⟶ F)
    (h : assoc_app Φ (topEt B) (assoc_one J) = assoc_app Ψ (topEt B) (assoc_one J)) : Φ = Ψ := by
  apply (assoc_adj_bijective J (ModuleCat.of B B) F).1
  apply ModuleCat.hom_ext
  exact LinearMap.ext_ring h

private theorem assoc_unit_surj {F : EtaleModules O (Spec B)} (s : etSec F (topEt B)) :
    ∃ Φ : J.functor.obj (ModuleCat.of B B) ⟶ F, assoc_app Φ (topEt B) (assoc_one J) = s := by
  obtain ⟨Φ, hΦ⟩ := (assoc_adj_bijective J (ModuleCat.of B B) F).2
    (ModuleCat.ofHom (Y := gm F) (LinearMap.toSpanSingleton B (gm F) (show gm F from s)))
  exact ⟨Φ, (congrArg (fun k => k.hom (1 : B)) hΦ).trans (one_smul B (show gm F from s))⟩

private theorem assoc_exists_jUnitIso : Nonempty (J.functor.obj (ModuleCat.of B B) ≅
    freeAt (strSheaf (Scheme.Etale.forget (Spec B) ⋙ Over.forget (Spec B)) (O (Spec B)).isSheaf)
      (topEt B)) := by
  let 𝒪 := strSheaf (Scheme.Etale.forget (Spec B) ⋙ Over.forget (Spec B)) (O (Spec B)).isSheaf
  let P : EtaleModules O (Spec B) := freeAt 𝒪 (topEt B)
  obtain ⟨ε, hε⟩ := exists_freeAtEquiv 𝒪 (topEt B)
  have hε' (M N : EtaleModules O (Spec B)) (a : M ⟶ N) (f : P ⟶ M) :
      ε N (f ≫ a) = assoc_app a (topEt B) (ε M f) := hε M N a f
  let JB : EtaleModules O (Spec B) := J.functor.obj (ModuleCat.of B B)
  let a : P ⟶ JB := (ε JB).symm (assoc_one J)
  have ha : ε JB a = assoc_one J := (ε JB).apply_symm_apply _
  obtain ⟨b, hb⟩ := assoc_unit_surj J (F := P) (ε P (𝟙 P))
  refine ⟨⟨b, a, assoc_unit_ext J _ _ ?_, (ε P).injective ?_⟩⟩
  · change assoc_app a _ (assoc_app b _ (assoc_one J)) = assoc_one J
    rw [hb, ← hε', Category.id_comp, ha]
  · exact (hε' _ _ b a).trans ((congrArg _ ha).trans hb)

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open DerivedCategory
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
universe u t

section General
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}
  [HasSheafify 𝒯 AddCommGrpCat.{u}] [𝒯.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance high] hasCoproduct_sheaf

/-- Maps from a free sheaf on an affine object to a coproduct of quasi-coherent sheaves. -/
private theorem assoc_hom_sigma [IsGrothendieckAbelian.{u} (SheafOfModules.{u} (strSheaf sch h𝒪))]
    (h : EtaleSite sch 𝒯) {V : 𝒮} (hV : V ∈ affs sch) (A : Type u)
    (G : A → SheafOfModules.{u} (strSheaf sch h𝒪)) (hG : ∀ a, BC (G a))
    (φ : freeAt (strSheaf sch h𝒪) V ⟶ ∐ G) :
    ∃ (s : Finset A) (k : ∀ a, freeAt (strSheaf sch h𝒪) V ⟶ G a),
      φ = ∑ a ∈ s, k a ≫ Sigma.ι G a := by
  obtain ⟨ε, hε⟩ := exists_freeAtEquiv (strSheaf sch h𝒪) V
  obtain ⟨T, r, hr⟩ := (BC_sigma h A G hG).2 V hV (ε _ φ)
  refine ⟨T, fun a => (ε _).symm (r a), (ε _).injective ?_⟩
  rw [map_sum, hr]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hε, AddEquiv.apply_symm_apply]

/-- The free sheaf on an affine object is good against quasi-coherent sheaves. -/
private theorem assoc_good_freeAt [IsGrothendieckAbelian.{u} (SheafOfModules.{u} (strSheaf sch h𝒪))]
    [HasDerivedCategory.{t} (SheafOfModules.{u} (strSheaf sch h𝒪))]
    (h : EtaleSite sch 𝒯) {V : 𝒮} (hV : V ∈ affs sch) :
    Good (BC (sch := sch) (h𝒪 := h𝒪))
      ((singleFunctor _ 0).obj (freeAt (strSheaf sch h𝒪) V)) where
  bound := ⟨0, fun G hG n hn f => (acyclicFamily h).vanish ⟨V, hV⟩ G hG n hn f⟩
  compact A G hG n f := by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · exact ⟨∅, fun _ => 0, et_single_neg _ _ n hn f⟩
    · let σ := shiftFunctorZero (DerivedCategory (SheafOfModules.{u} (strSheaf sch h𝒪))) ℤ
      obtain ⟨s, k, hk⟩ := assoc_hom_sigma h hV A G hG
        ((singleFunctor _ 0).preimage (f ≫ σ.hom.app _))
      refine ⟨s, fun a => (singleFunctor _ 0).map (k a) ≫
        σ.inv.app ((singleFunctor _ 0).obj (G a)), ?_⟩
      have h1 : f = (singleFunctor _ 0).map ((singleFunctor _ 0).preimage (f ≫ σ.hom.app _)) ≫
          σ.inv.app ((singleFunctor _ 0).obj (∐ G)) := by
        rw [Functor.map_preimage, Category.assoc]
        exact ((congrArg (f ≫ ·) (σ.hom_inv_id_app _)).trans (Category.comp_id f)).symm
      rw [h1, hk, Functor.map_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Functor.map_comp, Category.assoc, Category.assoc]
      congr 1
      exact σ.inv.naturality _
    · exact ⟨∅, fun _ => 0, (acyclicFamily h).vanish ⟨V, hV⟩ _ (BC_sigma h A G hG).1 n hn f⟩

end General

section Affine
attribute [local instance] HasDerivedCategory.standard
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)

/-- Strictly perfect complexes on an affine scheme are good. -/
private theorem assoc_good_affine (B : CommRingCat.{u}) [IsGrothendieckAbelian.{u} (EtaleModules O
    (Spec B))]
    (K : StrictPerfectComplex B) :
    Good (BCS O (Spec B)) (associatedEtaleDerived (J B) K.complex) := by
  obtain ⟨i⟩ := assoc_exists_jUnitIso (J B)
  have hG : IsGrothendieckAbelian.{u} (SheafOfModules.{u}
      (strSheaf (Scheme.Etale.forget (Spec B) ⋙ Over.forget (Spec B)) (O (Spec B)).isSheaf)) :=
    inferInstanceAs (IsGrothendieckAbelian.{u} (EtaleModules O (Spec B)))
  refine et_good_affine_of_one O J B K (et_good_of_iso ((singleFunctor _ 0).mapIso i.symm) ?_)
  exact assoc_good_freeAt (etaleSite_scheme (Spec B))
    (show IsAffine (topEt B).left from inferInstance)

end Affine

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits DerivedCategory
open _root_.CategoryTheory.Pretriangulated

section

section Lift
universe w v
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜]

/-- A map from a projective object to a homology object is induced by a map of complexes. -/
private theorem affine_exists_lift (A₀ : 𝒜) [Projective A₀] (K : CochainComplex 𝒜 ℤ) (n : ℤ)
    (φ : ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) n).obj A₀).homology n ⟶ K.homology n) :
    ∃ γ : (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) n).obj A₀ ⟶ K,
      HomologicalComplex.homologyMap γ n = φ := by
  let e := HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n A₀
  let P := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) n).obj A₀
  let z : A₀ ⟶ K.cycles n := Projective.factorThru (e.inv ≫ P.homologyπ n ≫ φ) (K.homologyπ n)
  have hz : z ≫ K.homologyπ n = e.inv ≫ P.homologyπ n ≫ φ := Projective.factorThru_comp _ _
  let γ : P ⟶ K := HomologicalComplex.mkHomFromSingle (z ≫ K.iCycles n)
    (fun k _ => by rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero])
  refine ⟨γ, ?_⟩
  have hc : HomologicalComplex.cyclesMap γ n = e.hom ≫ z := by
    rw [← cancel_mono (K.iCycles n), HomologicalComplex.cyclesMap_i,
      HomologicalComplex.mkHomFromSingle_f, Category.assoc,
      HomologicalComplex.singleObjCyclesSelfIso_hom, Category.assoc]
  rw [← cancel_epi (P.homologyπ n), HomologicalComplex.homologyπ_naturality, hc, Category.assoc, hz]
  simp

end Lift

end

section

section KL
universe w v
variable {ℬ : Type w} [Category.{v} ℬ] [Abelian ℬ] [HasDerivedCategory ℬ]
  {𝒬 : ObjectProperty ℬ} [𝒬.IsClosedUnderIsomorphisms] {A : ℬ}

/-- Maps from `A` in degree `n` to an object with cohomology in `𝒬` are detected on `ℋ^n`. -/
private theorem affine_single_eq_zero (h0 : ∀ Z : ℬ, IsZero Z → 𝒬 Z)
    (hvan : ∀ (n : ℤ) (Y : DerivedCategory ℬ), Coh 𝒬 Y → Y.IsLE (n - 1) →
      ∀ f : (singleFunctor ℬ n).obj A ⟶ Y, f = 0)
    (n : ℤ) (Y : DerivedCategory ℬ) (hY : Coh 𝒬 Y) (f : (singleFunctor ℬ n).obj A ⟶ Y)
    (hf : (homologyFunctor ℬ n).map f = 0) : f = 0 := by
  have hT := tt.triangleLTGE_distinguished n Y
  have h1 : f ≫ (tt.truncGEπ n).app Y = 0 := by
    apply eq_zero_of_isGE_of_homology (n := n) inferInstance
    rw [Functor.map_comp, hf, zero_comp]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT f h1
  have h2 := hvan n ((tt.truncLT n).obj Y) (hY.truncLT h0 n) inferInstance g
  exact hg.trans ((congrArg (· ≫ _) h2).trans zero_comp)

/-- If there are no maps from `A` in degree `n` to `Y`, then there are none from `A` to `ℋ^n Y`,
so `ℋ^n Y` vanishes. -/
private theorem affine_isZero_homology (h0 : ∀ Z : ℬ, IsZero Z → 𝒬 Z)
    (hvan : ∀ (n : ℤ) (Y : DerivedCategory ℬ), Coh 𝒬 Y → Y.IsLE (n - 1) →
      ∀ f : (singleFunctor ℬ n).obj A ⟶ Y, f = 0)
    (hzero : ∀ M : ℬ, 𝒬 M → (∀ f : A ⟶ M, f = 0) → IsZero M)
    (n : ℤ) (Y : DerivedCategory ℬ) (hY : Coh 𝒬 Y)
    (h : ∀ f : (singleFunctor ℬ n).obj A ⟶ Y, f = 0) :
    IsZero ((homologyFunctor ℬ n).obj Y) := by
  let W := (tt.truncGE n).obj Y
  let V := (tt.truncLT (n + 1)).obj W
  have hV1 : V.IsGE n := isGE_truncLT W _ _ inferInstance
  have hV2 : V.IsLE n := inferInstance
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE V n
  have hi := isIso_homology_truncLTι W (n + 1) n (by lia)
  have hj := isIso_homology_truncGEπ Y n n le_rfl
  let i : M ≅ (homologyFunctor ℬ n).obj Y :=
    ((singleFunctorCompHomologyFunctorIso ℬ n).app M).symm ≪≫ (homologyFunctor ℬ n).mapIso e.symm ≪≫
      asIso ((homologyFunctor ℬ n).map ((tt.truncLTι (n + 1)).app W)) ≪≫
        (asIso ((homologyFunctor ℬ n).map ((tt.truncGEπ n).app Y))).symm
  refine IsZero.of_iso (hzero M (𝒬.prop_of_iso i.symm (hY n)) fun s => ?_) i.symm
  have hT := tt.triangleLTGE_distinguished n Y
  let u : (singleFunctor ℬ n).obj A ⟶ W :=
    (singleFunctor ℬ n).map s ≫ e.inv ≫ (tt.truncLTι (n + 1)).app W
  have hs : Coh 𝒬 (((tt.truncLT n).obj Y)⟦(1 : ℤ)⟧) := fun q =>
    𝒬.prop_of_iso (((homologyFunctor ℬ 0).shiftIso 1 q (1 + q) rfl).app _).symm
      (hY.truncLT h0 n (1 + q))
  have hle : (((tt.truncLT n).obj Y)⟦(1 : ℤ)⟧).IsLE (n - 1) := by
    have h1 : tt.IsLE (((tt.truncLT n).obj Y)⟦(1 : ℤ)⟧) (n - 2) :=
      tt.isLE_shift _ (n - 1) 1 (n - 2) (by lia)
    exact tt.isLE_of_le _ (n - 2) (n - 1) (by lia)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hT u (hvan n _ hs hle _)
  have hu : u = 0 := hg.trans ((congrArg (· ≫ _) (h g)).trans zero_comp)
  have hr : IsIso ((homologyFunctor ℬ n).map (e.inv ≫ (tt.truncLTι (n + 1)).app W)) := by
    rw [Functor.map_comp]
    infer_instance
  have h3 : (homologyFunctor ℬ n).map ((singleFunctor ℬ n).map s) = 0 := by
    rw [← cancel_mono ((homologyFunctor ℬ n).map (e.inv ≫ (tt.truncLTι (n + 1)).app W)),
      ← Functor.map_comp, zero_comp, ← (homologyFunctor ℬ n).map_zero _ _]
    exact congrArg _ hu
  have := NatIso.naturality_1 (singleFunctorCompHomologyFunctorIso ℬ n) s
  rw [Functor.comp_map, h3, zero_comp, comp_zero] at this
  exact this.symm

end KL

end

section

section Full
universe w v w' v'
variable {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type w'} [Category.{v'} ℬ] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]
  {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {𝒬 : ObjectProperty ℬ} [𝒬.IsClosedUnderIsomorphisms] {A₀ : 𝒜}

variable (F A₀) in
/-- `F(A₀)` in degree `n`, as the image of the complex `A₀[-n]`. -/
private abbrev qbT (n : ℤ) : CochainComplex ℬ ℤ :=
  (F.mapHomologicalComplex _).obj ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) n).obj A₀)

variable (F A₀) in
/-- `F(A₀[-n]) ≅ F(A₀)[-n]` in the derived category. -/
private def qbTIso (n : ℤ) : DerivedCategory.Q.obj (qbT F A₀ n) ≅ (singleFunctor ℬ n).obj (F.obj
    A₀) :=
  DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app A₀) ≪≫
    ((singleFunctorIsoCompQ ℬ n).app (F.obj A₀)).symm

omit [HasDerivedCategory 𝒜] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
private theorem affine_T_eq_zero (h0 : ∀ Z : ℬ, IsZero Z → 𝒬 Z)
    (hvan : ∀ (n : ℤ) (Y : DerivedCategory ℬ), Coh 𝒬 Y → Y.IsLE (n - 1) →
      ∀ f : (singleFunctor ℬ n).obj (F.obj A₀) ⟶ Y, f = 0)
    (n : ℤ) (Y : DerivedCategory ℬ) (hY : Coh 𝒬 Y) (f : DerivedCategory.Q.obj (qbT F A₀ n) ⟶ Y)
    (hf : (homologyFunctor ℬ n).map f = 0) : f = 0 := by
  rw [← cancel_epi (qbTIso F A₀ n).inv, comp_zero]
  exact affine_single_eq_zero h0 hvan n Y hY _ (by rw [Functor.map_comp, hf, comp_zero])

omit [HasDerivedCategory 𝒜] in
/-- Fullness of the derived functor of `F` on maps out of `A₀[-n]`. -/
private theorem affine_exists_Q_map [Projective A₀] (h0 : ∀ Z : ℬ, IsZero Z → 𝒬 Z)
    (hvan : ∀ (n : ℤ) (Y : DerivedCategory ℬ), Coh 𝒬 Y → Y.IsLE (n - 1) →
      ∀ f : (singleFunctor ℬ n).obj (F.obj A₀) ⟶ Y, f = 0)
    (hfull : ∀ (N : 𝒜) (g : F.obj A₀ ⟶ F.obj N), ∃ φ : A₀ ⟶ N, F.map φ = g)
    (hF : ∀ N : 𝒜, 𝒬 (F.obj N)) (n : ℤ) (K : CochainComplex 𝒜 ℤ)
    (g : DerivedCategory.Q.obj (qbT F A₀ n) ⟶
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :
    ∃ γ : (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) n).obj A₀ ⟶ K,
      g = DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map γ) := by
  let P := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) n).obj A₀
  let FC := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let iP : (FC.obj P).homology n ≅ F.obj (P.homology n) := (P.sc n).mapHomologyIso F
  let iK : (FC.obj K).homology n ≅ F.obj (K.homology n) := (K.sc n).mapHomologyIso F
  let hn := homologyFunctorFactors ℬ n
  let h : (FC.obj P).homology n ⟶ (FC.obj K).homology n :=
    hn.inv.app (FC.obj P) ≫ (homologyFunctor ℬ n).map g ≫ hn.hom.app (FC.obj K)
  let e₀ := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n A₀
  obtain ⟨φ, hφ⟩ := hfull _ (F.map e₀.inv ≫ iP.inv ≫ h ≫ iK.hom)
  obtain ⟨γ, hγ⟩ := affine_exists_lift A₀ K n (e₀.hom ≫ φ)
  refine ⟨γ, ?_⟩
  have hn1 : HomologicalComplex.homologyMap (FC.map γ) n ≫ iK.hom =
      iP.hom ≫ F.map (HomologicalComplex.homologyMap γ n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      (φ := (HomologicalComplex.shortComplexFunctor 𝒜 (ComplexShape.up ℤ) n).map γ) F
  have hh : HomologicalComplex.homologyMap (FC.map γ) n = h := by
    rw [← cancel_mono iK.hom, hn1, hγ, Functor.map_comp, hφ, ← Functor.map_comp_assoc,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← sub_eq_zero]
  refine affine_T_eq_zero h0 hvan n _ (fun q => 𝒬.prop_of_iso
    ((homologyFunctorFactors ℬ q).app (FC.obj K) ≪≫ (K.sc q).mapHomologyIso F).symm (hF _)) _ ?_
  rw [Functor.map_sub, sub_eq_zero, ← cancel_mono (hn.hom.app (FC.obj K))]
  have h2 := hn.hom.naturality (FC.map γ)
  refine Eq.trans ?_ h2.symm
  change _ = hn.hom.app (FC.obj P) ≫ HomologicalComplex.homologyMap (FC.map γ) n
  rw [hh]
  simp only [h]
  rw [Iso.hom_inv_id_app_assoc]

/-- A map from `F(A₀)[-n]` to `F(G E)` that dies in `E` is zero. -/
private theorem affine_eq_zero_of_comp_counit [Projective A₀] (h0 : ∀ Z : ℬ, IsZero Z → 𝒬 Z)
    (hvan : ∀ (n : ℤ) (Y : DerivedCategory ℬ), Coh 𝒬 Y → Y.IsLE (n - 1) →
      ∀ f : (singleFunctor ℬ n).obj (F.obj A₀) ⟶ Y, f = 0)
    (hfull : ∀ (N : 𝒜) (g : F.obj A₀ ⟶ F.obj N), ∃ φ : A₀ ⟶ N, F.map φ = g)
    (hF : ∀ N : 𝒜, 𝒬 (F.obj N)) (adj : F ⊣ G) (E : CochainComplex ℬ ℤ)
    [CochainComplex.IsKInjective E] (n : ℤ)
    (g : DerivedCategory.Q.obj (qbT F A₀ n) ⟶
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj E)))
    (hg : g ≫ DerivedCategory.Q.map (derivedCounitC adj E) = 0) : g = 0 := by
  obtain ⟨γ, rfl⟩ := affine_exists_Q_map h0 hvan hfull hF n _ g
  have h1 : derivedPhi adj _ E (DerivedCategory.Q.map γ) = derivedPhi adj _ E 0 := by
    rw [derivedPhi_Q, derived_transpose_eq, Functor.map_comp, hg, comp_zero, derivedPhi,
        Functor.map_zero,
      zero_comp]
  have h2 := (derivedPhi_bijective_Q adj _ E).1 h1
  have h3 := F.mapDerivedCategoryFactors.hom.naturality γ
  simp only [Functor.comp_map] at h3
  rw [h2, Functor.map_zero, zero_comp] at h3
  exact ((cancel_epi (F.mapDerivedCategoryFactors.hom.app _)).1 (h3.symm.trans comp_zero.symm))

/-- Every map from `F(A₀)[-n]` to `E` factors through `F(G E)`. -/
private theorem affine_exists_factor (adj : F ⊣ G) (E : CochainComplex ℬ ℤ)
    [CochainComplex.IsKInjective E] (n : ℤ)
    (f : DerivedCategory.Q.obj (qbT F A₀ n) ⟶ DerivedCategory.Q.obj E) :
    ∃ g, f = g ≫ DerivedCategory.Q.map (derivedCounitC adj E) := by
  obtain ⟨ψ, hψ⟩ := (derivedPhi_bijective_Q adj
    ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) n).obj A₀) E).2
      (F.mapDerivedCategoryFactors.hom.app _ ≫ f)
  refine ⟨F.mapDerivedCategoryFactors.inv.app _ ≫ F.mapDerivedCategory.map ψ ≫
    F.mapDerivedCategoryFactors.hom.app _, ?_⟩
  rw [← cancel_epi (F.mapDerivedCategoryFactors.hom.app _), ← hψ, derivedPhi, derivedDC]
  simp
end Full

end

section

section Counit
universe u v w' v' t
variable {𝒜 : Type w'} [Category.{v} 𝒜] [Abelian 𝒜]
  {ℬ : Type (u + 1)} [Category.{u + 1} ℬ] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory.{t} ℬ]
  {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {𝒬 : ObjectProperty ℬ} [𝒬.IsClosedUnderIsomorphisms] {A₀ : 𝒜}

omit [HasDerivedCategory 𝒜] in
private theorem affine_coh_map (hF : ∀ N : 𝒜, 𝒬 (F.obj N)) (K : CochainComplex 𝒜 ℤ) :
    Coh 𝒬 (DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := fun q =>
  𝒬.prop_of_iso ((homologyFunctorFactors ℬ q).app
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≪≫ (K.sc q).mapHomologyIso F).symm (hF _)

omit [𝒬.IsClosedUnderIsomorphisms] in
/-- Cohomology in `𝒬` passes to cones. -/
private theorem affine_coh_cone (hker : ∀ {F G : ℬ} (f : F ⟶ G), 𝒬 F → 𝒬 G → 𝒬 (kernel f))
    (hcoker : ∀ {F G : ℬ} (f : F ⟶ G), 𝒬 F → 𝒬 G → 𝒬 (cokernel f))
    (hext : ∀ S : ShortComplex ℬ, S.ShortExact → 𝒬 S.X₁ → 𝒬 S.X₃ → 𝒬 S.X₂)
    (T : Triangle (DerivedCategory ℬ)) (hT : T ∈ distTriang _) (h₁ : Coh 𝒬 T.obj₁)
    (h₂ : Coh 𝒬 T.obj₂) : Coh 𝒬 T.obj₃ := fun n =>
  res_five hker hcoker hext _ _ _ _ _ _ _
    ((homologyFunctor ℬ 0).homologySequence_exact₂ T hT n)
    ((homologyFunctor ℬ 0).homologySequence_exact₃ T hT n (n + 1) rfl)
    ((homologyFunctor ℬ 0).homologySequence_exact₁ T hT n (n + 1) rfl)
    (h₁ n) (h₂ n) (h₁ (n + 1)) (h₂ (n + 1))

/-- An object without cohomology is zero. -/
private theorem affine_isZero_of_homology (Y : DerivedCategory ℬ)
    (h : ∀ n : ℤ, IsZero ((homologyFunctor ℬ n).obj Y)) : IsZero Y := by
  have h1 : Y.IsLE 0 := (isLE_iff Y 0).2 fun n _ => h n
  have h2 : Y.IsGE 1 := (isGE_iff Y 1).2 fun n _ => h n
  exact tt.isZero Y 0 1 (by lia)

variable (F A₀) in
/-- `F(A₀)` in degree `n` is a shift of `F(A₀)` in degree `n + 1`. -/
private def qbTShift (n : ℤ) :
    DerivedCategory.Q.obj (qbT F A₀ n) ≅ (DerivedCategory.Q.obj (qbT F A₀ (n + 1)))⟦(1 : ℤ)⟧ :=
  qbTIso F A₀ n ≪≫ (((singleFunctors ℬ).shiftIso 1 n (n + 1) (by lia)).app (F.obj A₀)).symm ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (qbTIso F A₀ (n + 1)).symm

/-- The counit `F(G E) ⟶ E` is an isomorphism in the derived category. -/
private theorem affine_isIso_counit [Projective A₀] (h0 : ∀ Z : ℬ, IsZero Z → 𝒬 Z)
    (hker : ∀ {F G : ℬ} (f : F ⟶ G), 𝒬 F → 𝒬 G → 𝒬 (kernel f))
    (hcoker : ∀ {F G : ℬ} (f : F ⟶ G), 𝒬 F → 𝒬 G → 𝒬 (cokernel f))
    (hext : ∀ S : ShortComplex ℬ, S.ShortExact → 𝒬 S.X₁ → 𝒬 S.X₃ → 𝒬 S.X₂)
    (hvan : ∀ (n : ℤ) (Y : DerivedCategory ℬ), Coh 𝒬 Y → Y.IsLE (n - 1) →
      ∀ f : (singleFunctor ℬ n).obj (F.obj A₀) ⟶ Y, f = 0)
    (hzero : ∀ M : ℬ, 𝒬 M → (∀ f : F.obj A₀ ⟶ M, f = 0) → IsZero M)
    (hfull : ∀ (N : 𝒜) (g : F.obj A₀ ⟶ F.obj N), ∃ φ : A₀ ⟶ N, F.map φ = g)
    (hF : ∀ N : 𝒜, 𝒬 (F.obj N)) (adj : F ⊣ G) (E : CochainComplex ℬ ℤ)
    [CochainComplex.IsKInjective E] (hE : Coh 𝒬 (DerivedCategory.Q.obj E)) :
    IsIso (DerivedCategory.Q.map (derivedCounitC adj E)) := by
  obtain ⟨C, q, δ, hT⟩ := distinguished_cocone_triangle (DerivedCategory.Q.map (derivedCounitC adj
      E))
  have hC : Coh 𝒬 C := affine_coh_cone hker hcoker hext _ hT (affine_coh_map hF _) hE
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (affine_isZero_of_homology C fun n =>
    affine_isZero_homology h0 hvan hzero n C hC fun f => ?_)
  rw [← cancel_epi (qbTIso F A₀ n).hom, comp_zero]
  generalize (qbTIso F A₀ n).hom ≫ f = f'
  have h1 : f' ≫ δ = 0 := by
    obtain ⟨g, hg⟩ := (shiftFunctor (DerivedCategory ℬ) (1 : ℤ)).map_surjective
      ((qbTShift F A₀ n).inv ≫ f' ≫ δ)
    have h2 : g = 0 := by
      apply affine_eq_zero_of_comp_counit h0 hvan hfull hF adj E (n + 1) g
      apply (shiftFunctor (DerivedCategory ℬ) (1 : ℤ)).map_injective
      rw [Functor.map_comp, hg, Functor.map_zero, Category.assoc, Category.assoc]
      have h3 : δ ≫ (DerivedCategory.Q.map (derivedCounitC adj E))⟦(1 : ℤ)⟧' = 0 :=
        comp_distTriang_mor_zero₃₁ _ hT
      rw [h3, comp_zero, comp_zero]
    rw [← cancel_epi (qbTShift F A₀ n).inv, ← hg, h2, Functor.map_zero, comp_zero]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hT f' h1
  obtain ⟨k, hk⟩ := affine_exists_factor adj E n g
  have h4 : DerivedCategory.Q.map (derivedCounitC adj E) ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  refine hg.trans ?_
  rw [hk, Category.assoc]
  exact (congrArg (k ≫ ·) h4).trans comp_zero
end Counit

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open DerivedCategory
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
universe u t

/-- Vanishing in all degrees for a member of an acyclic family. -/
private theorem affine_van {𝒞 : Type (u + 1)} [Category.{u + 1} 𝒞] [Abelian 𝒞]
    [IsGrothendieckAbelian.{u} 𝒞]
    [HasDerivedCategory.{t} 𝒞] {ι : Type*} {g : ι → 𝒞} {𝒬 : ObjectProperty 𝒞}
    [𝒬.IsClosedUnderIsomorphisms] (hg : AcyclicFamily g 𝒬) (i : ι) {A : 𝒞} (e : A ≅ g i) (n : ℤ)
    (Y : DerivedCategory 𝒞) (hY : Coh 𝒬 Y) (hle : Y.IsLE (n - 1))
    (f : (singleFunctor 𝒞 n).obj A ⟶ Y) : f = 0 := by
  have h : ∀ f : (singleFunctor 𝒞 n).obj (g i) ⟶ Y, f = 0 := by
    refine fun f => eq_zero_of_isLE hg _ (-n) (fun G hG m hm k => ?_) Y hY
      (by rwa [show - -n - 1 = n - 1 by lia]) f
    let s := ((singleFunctors 𝒞).shiftIso (-n) n 0 (by lia)).app (g i)
    rw [← cancel_epi s.hom, comp_zero]
    apply et_shPhi_inj (-n) m
    rw [et_shPhi_zero]
    exact hg.vanish i G hG (m - -n) (by lia) _
  rw [← cancel_epi ((singleFunctor 𝒞 n).map e.inv), comp_zero]
  exact h _

section Affine
attribute [local instance] HasDerivedCategory.standard
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z)

/-- A quasi-coherent sheaf on `Spec B` without maps from the structure sheaf is zero. -/
private theorem affine_isZero_of_BCS {B : CommRingCat.{u}} (J : AffineEtaleModuleSource O B)
    (M : EtaleModules O (Spec B)) (hM : BCS O (Spec B) M)
    (h : ∀ f : J.functor.obj (ModuleCat.of B B) ⟶ M, f = 0) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  have hM' : BCAll M := fun {U V} hU hV a => (isBC_etRest_iff M a).1 (hM hV hU a)
  refine assoc_hom_ext hM' (topEtTerminal B) _ _ fun x => ?_
  obtain ⟨Φ, rfl⟩ := assoc_unit_surj J x
  rw [h Φ]
  rfl

/-- The associated sheaf functor is full on maps out of `B`. -/
private theorem affine_full {B : CommRingCat.{u}} (J : AffineEtaleModuleSource O B) (N :
    ModuleCat.{u}
    B)
    (g : J.functor.obj (ModuleCat.of B B) ⟶ J.functor.obj N) :
    ∃ φ : ModuleCat.of B B ⟶ N, J.functor.map φ = g := by
  obtain ⟨m, hm⟩ := (assoc_etaFun_bijective J N).2 (assoc_app g (topEt B) (assoc_one J))
  let φ : ModuleCat.of B B ⟶ N := ModuleCat.ofHom (LinearMap.toSpanSingleton B N m)
  have h1 : φ.hom (1 : B) = m := one_smul B m
  have h2 : assoc_etaFun J N (φ.hom (1 : B)) = assoc_app (J.functor.map φ) (topEt B) (assoc_one J)
      :=
    assoc_etaFun_naturality J φ (1 : B)
  exact ⟨φ, assoc_unit_ext J _ _ (h2.symm.trans ((congrArg (assoc_etaFun J N) h1).trans hm))⟩

variable (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)

/-- Unbounded complexes on the étale site of an affine scheme with quasi-coherent cohomology are
the associated ones. -/
private theorem affine_affine_iff (B : CommRingCat.{u}) (E : EtaleDerived O (Spec B)) :
    (∃ K : CochainComplex (ModuleCat.{u} B) ℤ, Nonempty (E ≅ associatedEtaleDerived (J B) K)) ↔
      ∀ n : ℤ, BCS O (Spec B) ((homologyFunctor _ n).obj E) := by
  refine ⟨et_affine_iff_mp O J B E, fun hE => ?_⟩
  have hG := z_grothendieck O (Spec B)
  have hG' : IsGrothendieckAbelian.{u} (SheafOfModules.{u}
      (strSheaf (Scheme.Etale.forget (Spec B) ⋙ Over.forget (Spec B)) (O (Spec B)).isSheaf)) := hG
  obtain ⟨G, ⟨adj⟩⟩ := assoc_exists_jAdj (J B)
  have hGadd : G.Additive := derivedRightAdditive adj
  obtain ⟨u⟩ := assoc_exists_jUnitIso (J B)
  have hs := etaleSite_scheme (Spec B)
  have hcl : QCClosure (BCS O (Spec B)) := qcClosure_BC hs
  have hiso : (BCS O (Spec B)).IsClosedUnderIsomorphisms := hcl.iso
  have hF : ∀ N, BCS O (Spec B) ((J B).functor.obj N) := et_BCS_J O J B
  obtain ⟨I, f, hI, hf⟩ :=
    CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian.{u}
      (EtaleModules O (Spec B)) (DerivedCategory.Q.objPreimage E)
  let e : DerivedCategory.Q.obj I ≅ E :=
    (asIso (DerivedCategory.Q.map f)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso _
  have hac : AcyclicFamily (fun V : affs (Scheme.Etale.forget (Spec B) ⋙ Over.forget (Spec B)) =>
      freeAt (strSheaf (Scheme.Etale.forget (Spec B) ⋙ Over.forget (Spec B))
        (O (Spec B)).isSheaf) V.1) (BCS O (Spec B)) := acyclicFamily hs
  have hproj : Projective (ModuleCat.of B B) :=
    (IsProjective.iff_projective (R := B) B).1 inferInstance
  have := affine_isIso_counit (F := (J B).functor) (A₀ := ModuleCat.of B B) (𝒬 := BCS O (Spec B))
    (fun Z hZ => (BCS O (Spec B)).prop_of_iso
      (((J B).functor.map_isZero (ModuleCat.isZero_of_subsingleton (ModuleCat.of B PUnit))).iso hZ)
        (hF _))
    hcl.ker hcl.coker hcl.ext
    (fun n Y hY hle f => affine_van hac
      ⟨topEt B, (show IsAffine (topEt B).left from inferInstance)⟩ u n Y hY hle f)
    (affine_isZero_of_BCS O (J B)) (affine_full O (J B)) hF adj I
    (fun q => (BCS O (Spec B)).prop_of_iso ((homologyFunctor _ q).mapIso e).symm (hE q))
  exact ⟨(G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I,
    ⟨e.symm ≪≫ (asIso (DerivedCategory.Q.map (derivedCounitC adj I))).symm⟩⟩

end Affine

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
universe u

section

attribute [local instance] HasDerivedCategory.standard

section Iso
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}

end Iso

end

section

attribute [local instance] HasDerivedCategory.standard

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O) {X : SourceSpace.{u}}

/-- Quasi-coherence through the cohomology sheaves of the chart restrictions. -/
private theorem local_qcoh_iff_charts (E : Derived X) :
    IsSourceQuasiCoherent O L J R E ↔ ∀ C : AffineSourceChart X, ∀ n : ℤ,
      BCS O (Spec C.ring) ((affineChartFunctor O L R C).obj ((homologyFunctor _ n).obj E)) := by
  refine forall_congr' fun C => ?_
  rw [affine_affine_iff O J C.ring]
  exact forall_congr' fun n => ⟨fun h => et_BC_of_iso (affineChartCohomology O L R C E n).symm h,
    fun h => et_BC_of_iso (affineChartCohomology O L R C E n) h⟩

/-- If quasi-coherence of sheaves on the space is detected on the affine charts (`hcore`), then a
complex is quasi-coherent exactly when its cohomology sheaves are. -/
private theorem local_qcoh_iff_of_core
    (hcore : ∀ G : Modules X, BCX G ↔ ∀ C : AffineSourceChart X,
      BCS O (Spec C.ring) ((affineChartFunctor O L R C).obj G)) (E : Derived X) :
    IsSourceQuasiCoherent O L J R E ↔ ∀ n : ℤ, BCX ((homologyFunctor _ n).obj E) := by
  rw [local_qcoh_iff_charts]
  simp only [hcore]
  exact forall_comm

end

end AllPerfectTestsYoneda

end

section
namespace AllPerfectTestsYoneda
universe u

private theorem local_sbc_transfer {A A' B B' : Type u} [CommRing A] [CommRing A'] [CommRing B]
    [CommRing B']
    {α : A →+* A'} (hα : Function.Bijective α) {β : B →+* B'} {β' : B' →+* B}
    (hβ : ∀ b, β (β' b) = b) (hβ2 : ∀ b, β' (β b) = b)
    {ρ : A →+* B} {ρ' : A' →+* B'} (hcomm : ∀ a, β (ρ a) = ρ' (α a))
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] {_ : Module A M} {_ : Module A' M}
    {_ : Module B N} {_ : Module B' N} (hM : ∀ (a : A) (m : M), a • m = α a • m)
    (hN : ∀ (b : B) (n : N), b • n = β b • n)
    (f : M →ₛₗ[ρ'] N) (k : M →ₛₗ[ρ] N) (hk : ∀ m, k m = f m) (hf : SBC ρ' f) : SBC ρ k := by
  let idM : M →ₛₗ[α] M := ⟨⟨id, fun _ _ => rfl⟩, fun a m => hM a m⟩
  let idN : N →ₛₗ[β'] N := ⟨⟨id, fun _ _ => rfl⟩, fun b n => by simp only [id, hN, hβ]⟩
  have hβ'bij : Function.Bijective β' :=
    ⟨fun x y h => by rw [← hβ x, ← hβ y, h], fun b => ⟨β b, hβ2 b⟩⟩
  have h1 : SBC α idM := SBC.of_bijective idM hα Function.bijective_id
  have h2 : SBC β' idN := SBC.of_bijective idN hβ'bij Function.bijective_id
  let k1 : M →ₛₗ[ρ'.comp α] N := ⟨⟨f, f.map_add⟩, fun a m => by
    simp only [hM, f.map_smulₛₗ, RingHom.coe_comp, Function.comp_apply]⟩
  have h3 : SBC (ρ'.comp α) k1 := SBC.comp h1 hf (fun _ => rfl) _ (fun _ => rfl)
  exact SBC.comp h3 h2 (fun a => by simp [← hcomm, hβ2]) k (fun m => hk m)

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (R : ChartRestrictionSystem O) {X : SourceSpace.{u}}

private theorem local_schemeMap_eq (U : EtaleChart X) {Z Z' : U.scheme.Etale} (a : Z ⟶ Z') :
    ((R.chart X U).reindex.map a).schemeMap ≫ eqToHom ((R.chart X U).scheme_eq Z') =
      eqToHom ((R.chart X U).scheme_eq Z) ≫ a.left := by
  have key : ∀ {A B A' B' : Scheme.{u}} (f : A ⟶ B) (g : A' ⟶ B') (hA : A = A') (hB : B = B'),
      HEq f g → f ≫ eqToHom hB = eqToHom hA ≫ g := by
    intro A B A' B' f g hA hB h
    subst hA hB
    simpa using eq_of_heq h
  exact key _ _ _ _ ((R.chart X U).map_eq Z Z' a)

private theorem local_BCS_chartRestriction (U : EtaleChart X) (G : Modules X) (hG : BCX G) :
    BCS O U.scheme ((chartModuleRestriction (R.chart X U)).obj G) := by
  intro Z Z' hZ hZ' a
  have hZr : (R.chart X U).reindex.obj Z ∈ affs (chartForget X) := by
    change IsAffine ((R.chart X U).reindex.obj Z).scheme
    rw [(R.chart X U).scheme_eq Z]; exact hZ
  have hZr' : (R.chart X U).reindex.obj Z' ∈ affs (chartForget X) := by
    change IsAffine ((R.chart X U).reindex.obj Z').scheme
    rw [(R.chart X U).scheme_eq Z']; exact hZ'
  have h := hG hZr hZr' ((R.chart X U).reindex.map a)
  rw [isBC_iff] at h ⊢
  refine local_sbc_transfer (α := (Scheme.Γ.map (eqToHom ((R.chart X U).scheme_eq Z)).op).hom)
    (β := (Scheme.Γ.map (eqToHom ((R.chart X U).scheme_eq Z')).op).hom)
    (β' := (Scheme.Γ.map (eqToHom ((R.chart X U).scheme_eq Z').symm).op).hom) ?_ ?_ ?_ ?_ ?_ ?_
    _ _ (fun _ => rfl) h
  · exact ConcreteCategory.bijective_of_isIso (Scheme.Γ.map _)
  · intro b
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id]; rfl
  · intro b
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id]; rfl
  · intro x
    have e := congrArg (fun g => (Scheme.Γ.map g.op).hom x) (local_schemeMap_eq O R U a)
    simp only [op_comp, CategoryTheory.Functor.map_comp, CommRingCat.hom_comp,
      RingHom.comp_apply] at e
    exact e.symm
  · intro x m
    erw [ModuleCat.restrictScalars.smul_def]
    rw [(R.chart X U).ringMap_eq Z]; rfl
  · intro x m
    erw [ModuleCat.restrictScalars.smul_def]
    rw [(R.chart X U).ringMap_eq Z']; rfl

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (L : EtalePullbackSystem O)

private theorem local_BCS_pushforward {S S' : Scheme.{u}} (f : S' ⟶ S) [IsIso f] (H : EtaleModules O
    S')
    (hH : BCS O S' H) : BCS O S ((etaleModulePushforward (L.ringed f)).obj H) := by
  intro V W hV hW a
  have hV' : (etaleBaseChange f).obj V ∈ affs (Scheme.Etale.forget S' ⋙ Over.forget S') := by
    change IsAffine (pullback V.hom f)
    have : IsAffine ((𝟭 Scheme).obj V.left) := hV
    exact IsAffine.of_isIso (pullback.fst V.hom f)
  have hW' : (etaleBaseChange f).obj W ∈ affs (Scheme.Etale.forget S' ⋙ Over.forget S') := by
    change IsAffine (pullback W.hom f)
    have : IsAffine ((𝟭 Scheme).obj W.left) := hW
    exact IsAffine.of_isIso (pullback.fst W.hom f)
  have h := hH hV' hW' ((etaleBaseChange f).map a)
  rw [isBC_iff] at h ⊢
  refine local_sbc_transfer (α := (Scheme.Γ.map (pullback.fst V.hom f).op).hom)
    (β := (Scheme.Γ.map (pullback.fst W.hom f).op).hom)
    (β' := (Scheme.Γ.map (inv (pullback.fst W.hom f)).op).hom) ?_ ?_ ?_ ?_ ?_ ?_
    _ _ (fun _ => rfl) h
  · exact ConcreteCategory.bijective_of_isIso (Scheme.Γ.map _)
  · intro b
    rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, IsIso.hom_inv_id,
      op_id, CategoryTheory.Functor.map_id]; rfl
  · intro b
    rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, IsIso.inv_hom_id,
      op_id, CategoryTheory.Functor.map_id]; rfl
  · intro x
    have e := congrArg (fun g => (Scheme.Γ.map g.op).hom x)
      (show ((etaleBaseChange f).map a).left ≫ pullback.fst V.hom f =
        pullback.fst W.hom f ≫ a.left from by
          simp [etaleBaseChange])
    simp only [op_comp, CategoryTheory.Functor.map_comp, CommRingCat.hom_comp,
      RingHom.comp_apply] at e
    exact e.symm
  · intro x m
    erw [ModuleCat.restrictScalars.smul_def]
    rw [(L.ringed f).ringMap_eq V]; rfl
  · intro x m
    erw [ModuleCat.restrictScalars.smul_def]
    rw [(L.ringed f).ringMap_eq W]; rfl

end AllPerfectTestsYoneda

namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
universe u
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (L : EtalePullbackSystem O)

/-- `BCS` of the pullback along an isomorphism gives `BCS`. -/
private theorem local_BCS_of_pullback {S S' : Scheme.{u}} (f : S' ⟶ S) [IsIso f] (F : EtaleModules
    O S)
    (hF : BCS O S' ((etaleModulePullback (L.ringed f)).obj F)) : BCS O S F := by
  have := rawPullback_equivalence O L f
  have hu : IsIso ((etalePullPushAdjunction (L.ringed f)).unit) :=
    Adjunction.unit_isIso_of_L_fully_faithful _
  have h1 : BCS O S ((etaleModulePushforward (L.ringed f)).obj
      ((etaleModulePullback (L.ringed f)).obj F)) := local_BCS_pushforward O L f _ hF
  have h2 : BCS O S ((𝟭 _).obj F) :=
    et_BC_of_iso (asIso ((etalePullPushAdjunction (L.ringed f)).unit.app F)).symm h1
  intro V W hV hW a
  exact h2 hV hW a

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
universe u

section

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (L : EtalePullbackSystem O)

/-- The base-change-along-identity isomorphism of an étale test scheme. -/
private def local_bcIdIso {S : Scheme.{u}} (Z : S.Etale) : (etaleBaseChange (𝟙 S)).obj Z ≅ Z :=
  MorphismProperty.Over.isoMk (asIso (pullback.fst Z.hom (𝟙 S)))
    (by simp [etaleBaseChange, pullback.condition])

private theorem local_bcIdIso_nat {S : Scheme.{u}} {V W : S.Etale} (a : W ⟶ V) :
    a = (local_bcIdIso W).inv ≫ (etaleBaseChange (𝟙 S)).map a ≫ (local_bcIdIso V).hom := by
  rw [Iso.eq_inv_comp]
  apply MorphismProperty.Over.Hom.ext
  change pullback.fst W.hom (𝟙 S) ≫ a.left =
    ((etaleBaseChange (𝟙 S)).map a).left ≫ pullback.fst V.hom (𝟙 S)
  simp [etaleBaseChange]

private theorem local_smul {S : Scheme.{u}} (H : EtaleModules O S) (V : S.Etale)
    (x : Scheme.Γ.obj (op (pullback V.hom (𝟙 S)))) (m : etSec H ((etaleBaseChange (𝟙 S)).obj V)) :
    x • m = (Scheme.Γ.map (inv (pullback.fst V.hom (𝟙 S))).op).hom x •
      (show etSec ((etaleModulePushforward (L.ringed (𝟙 S))).obj H) V from m) := by
  erw [ModuleCat.restrictScalars.smul_def]
  rw [(L.ringed (𝟙 S)).ringMap_eq V]
  have hx : (Scheme.Γ.map (pullback.fst V.hom (𝟙 S)).op).hom
      ((Scheme.Γ.map (inv (pullback.fst V.hom (𝟙 S))).op).hom x) = x := by
    rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      IsIso.hom_inv_id, op_id, CategoryTheory.Functor.map_id]; rfl
  exact (congrArg (fun r => r • m) hx).symm

private theorem local_BCS_of_pushforward_id {S : Scheme.{u}} (H : EtaleModules O S)
    (hH : BCS O S ((etaleModulePushforward (L.ringed (𝟙 S))).obj H)) : BCS O S H := by
  intro V W hV hW a
  have hb : SBC _ (restSL H ((etaleBaseChange (𝟙 S)).map a)) := by
    have h := hH hV hW a
    rw [isBC_iff] at h
    refine local_sbc_transfer (α := (Scheme.Γ.map (inv (pullback.fst V.hom (𝟙 S))).op).hom)
      (β := (Scheme.Γ.map (inv (pullback.fst W.hom (𝟙 S))).op).hom)
      (β' := (Scheme.Γ.map (pullback.fst W.hom (𝟙 S)).op).hom) ?_ ?_ ?_ ?_ ?_ ?_
      _ _ (fun _ => rfl) h
    · exact ConcreteCategory.bijective_of_isIso (Scheme.Γ.map _)
    · intro b
      rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
        IsIso.inv_hom_id, op_id, CategoryTheory.Functor.map_id]; rfl
    · intro b
      rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
        IsIso.hom_inv_id, op_id, CategoryTheory.Functor.map_id]; rfl
    · intro x
      have e := congrArg (fun g => (Scheme.Γ.map g.op).hom x)
        (show inv (pullback.fst W.hom (𝟙 S)) ≫ ((etaleBaseChange (𝟙 S)).map a).left =
          a.left ≫ inv (pullback.fst V.hom (𝟙 S)) from by
            rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
            simp [etaleBaseChange])
      simp only [op_comp, CategoryTheory.Functor.map_comp, CommRingCat.hom_comp,
        RingHom.comp_apply] at e
      exact e
    · exact local_smul O L H V
    · exact local_smul O L H W
  have key := sbc_restSL_comp H (local_bcIdIso W).inv _ (sbc_restSL_iso H _)
    (sbc_restSL_comp H _ (local_bcIdIso V).hom hb (sbc_restSL_iso H _))
  rw [← local_bcIdIso_nat a] at key
  exact (isBC_etRest_iff H a).mpr key

end

section

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (L : EtalePullbackSystem O)

/-- Pullback along an identification `eqToHom` preserves and reflects `BCS`. -/
private theorem local_BCS_pullback_iff {S S' : Scheme.{u}} (h : S' = S) (F : EtaleModules O S) :
    BCS O S' ((etaleModulePullback (L.ringed (eqToHom h))).obj F) ↔ BCS O S F := by
  subst h
  change BCS O S' ((etaleModulePullback (L.ringed (𝟙 S'))).obj F) ↔ _
  refine ⟨local_BCS_of_pullback O L _ F, fun hF => ?_⟩
  have := rawPullback_equivalence O L (𝟙 S')
  have hu : IsIso ((etalePullPushAdjunction (L.ringed (𝟙 S'))).unit) :=
    Adjunction.unit_isIso_of_L_fully_faithful _
  have h1 : BCS O S' ((etaleModulePushforward (L.ringed (𝟙 S'))).obj
      ((etaleModulePullback (L.ringed (𝟙 S'))).obj F)) :=
    et_BC_of_iso (asIso ((etalePullPushAdjunction (L.ringed (𝟙 S'))).unit.app F)) hF
  intro V W hV hW a
  exact @local_BCS_of_pushforward_id O L S' _ (fun {V W} => h1) V W hV hW a

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u

section General
variable {𝒮 : Type (u + 1)} [Category.{u} 𝒮] {sch : 𝒮 ⥤ Scheme.{u}} {𝒯 : GrothendieckTopology 𝒮}
  {h𝒪 : Presheaf.IsSheaf 𝒯 (sch.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat.{u})}

/-- Restriction of sections as a bundled semilinear map. -/
private abbrev local_rest (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {W V : 𝒮} (f : W ⟶ V) :=
  toSL (Scheme.Γ.map (sch.map f).op) (mrest G f)

private theorem local_rest_comp (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {U V W : 𝒮} (a : U ⟶ V)
    (b : V ⟶ W) (x : msec G W) : local_rest G (a ≫ b) x = local_rest G a (local_rest G b x) :=
  congrArg (fun t => t.hom x) (G.val.presheaf.map_comp b.op a.op)

private theorem local_Γ_comp {U V W : 𝒮} (a : U ⟶ V) (b : V ⟶ W) (r : Scheme.Γ.obj (op (sch.obj
    W))) :
    (Scheme.Γ.map (sch.map a).op).hom ((Scheme.Γ.map (sch.map b).op).hom r) =
      (Scheme.Γ.map (sch.map (a ≫ b)).op).hom r := by
  rw [sch.map_comp, op_comp, Scheme.Γ.map_comp]; rfl

private theorem local_sbc_rest_comp (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {U V W : 𝒮} (a : U
    ⟶ V)
    (b : V ⟶ W) (ha : SBC _ (local_rest G a)) (hb : SBC _ (local_rest G b)) :
    SBC _ (local_rest G (a ≫ b)) :=
  hb.comp ha (local_Γ_comp a b) _ (local_rest_comp G a b)

private theorem local_sbc_rest_iso (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {U V : 𝒮} (a : U ⟶ V)
    [IsIso a] : SBC _ (local_rest G a) := by
  refine SBC.of_bijective _ ?_ ?_
  · exact ConcreteCategory.bijective_of_isIso (Scheme.Γ.map (sch.map a).op)
  · exact ConcreteCategory.bijective_of_isIso (G.val.presheaf.map a.op)

/-- `BC` along a map conjugate, through isomorphisms, to a map along which it holds. -/
private theorem local_isBC_of_conj (G : SheafOfModules.{u} (strSheaf sch h𝒪)) {V W V' W' : 𝒮}
    (f : W ⟶ V) (f' : W' ⟶ V') (eW : W ⟶ W') (eV : V' ⟶ V) [IsIso eW] [IsIso eV]
    (hf : f = eW ≫ f' ≫ eV)
    (h : IsBC (Scheme.Γ.map (sch.map f').op) (mrest G f')) :
    IsBC (Scheme.Γ.map (sch.map f).op) (mrest G f) := by
  rw [isBC_iff] at h ⊢
  have key := local_sbc_rest_comp G eW _ (local_sbc_rest_iso G eW)
    (local_sbc_rest_comp G f' eV h (local_sbc_rest_iso G eV))
  rw [← hf] at key
  exact key

end General

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u

section

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (R : ChartRestrictionSystem O) {X : SourceSpace.{u}}

private theorem local_smul_chart (U : EtaleChart X) (G : Modules X) (Z : U.scheme.Etale)
    (x : Scheme.Γ.obj (op ((R.chart X U).reindex.obj Z).scheme))
    (m : msec G ((R.chart X U).reindex.obj Z)) :
    x • m = (Scheme.Γ.map (eqToHom ((R.chart X U).scheme_eq Z).symm).op).hom x •
      (show etSec ((chartModuleRestriction (R.chart X U)).obj G) Z from m) := by
  erw [ModuleCat.restrictScalars.smul_def]
  rw [(R.chart X U).ringMap_eq Z]
  have hx : (Scheme.Γ.map (eqToHom ((R.chart X U).scheme_eq Z)).op).hom
      ((Scheme.Γ.map (eqToHom ((R.chart X U).scheme_eq Z).symm).op).hom x) = x := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id]; rfl
  exact (congrArg (fun r => r • m) hx).symm

/-- `local_BCS_chartRestriction` backwards: `BCS` of a chart restriction gives `BC` of the sheaf at
reindexed maps between affine objects. -/
private theorem local_BC_reindex_of_BCS (U : EtaleChart X) (G : Modules X)
    (hG : BCS O U.scheme ((chartModuleRestriction (R.chart X U)).obj G))
    {Z Z' : U.scheme.Etale} (hZ : IsAffine Z.left) (hZ' : IsAffine Z'.left) (a : Z' ⟶ Z) :
    IsBC (Scheme.Γ.map ((chartForget X).map ((R.chart X U).reindex.map a)).op)
      (mrest G ((R.chart X U).reindex.map a)) := by
  have h := hG hZ hZ' a
  rw [isBC_iff] at h ⊢
  refine local_sbc_transfer (α := (Scheme.Γ.map (eqToHom ((R.chart X U).scheme_eq Z).symm).op).hom)
    (β := (Scheme.Γ.map (eqToHom ((R.chart X U).scheme_eq Z').symm).op).hom)
    (β' := (Scheme.Γ.map (eqToHom ((R.chart X U).scheme_eq Z')).op).hom) ?_ ?_ ?_ ?_ ?_ ?_
    _ _ (fun _ => rfl) h
  · exact ConcreteCategory.bijective_of_isIso (Scheme.Γ.map _)
  · intro b
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id]; rfl
  · intro b
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id]; rfl
  · intro x
    have e0 := local_schemeMap_eq O R U a
    have e1 : eqToHom ((R.chart X U).scheme_eq Z').symm ≫ ((R.chart X U).reindex.map a).schemeMap =
        a.left ≫ eqToHom ((R.chart X U).scheme_eq Z).symm := by
      rw [← cancel_mono (eqToHom ((R.chart X U).scheme_eq Z)), Category.assoc, e0]
      simp
    have e := congrArg (fun g => (Scheme.Γ.map g.op).hom x) e1
    simp only [op_comp, CategoryTheory.Functor.map_comp, CommRingCat.hom_comp,
      RingHom.comp_apply] at e
    exact e
  · exact local_smul_chart O R U G Z
  · exact local_smul_chart O R U G Z'

end

private theorem local_chartHom_ext' {X : SourceSpace.{u}} {U V : EtaleChart X} (f g : ChartHom U V)
    (h : f.schemeMap = g.schemeMap) : f = g := by
  cases f; cases g; cases h; rfl

private theorem local_chartHom_ext {X : SourceSpace.{u}} {U V : EtaleChart X} (f g : U ⟶ V)
    (h : f.schemeMap = g.schemeMap) : f = g := local_chartHom_ext' f g h

private theorem local_chartHom_isIso {X : SourceSpace.{u}} {U V : EtaleChart X} (f : U ⟶ V)
    [IsIso f.schemeMap] : IsIso f := by
  let g : V ⟶ U := ⟨inv f.schemeMap, by
    rw [← f.commutes, ← Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]⟩
  exact ⟨⟨g, local_chartHom_ext _ _ (IsIso.hom_inv_id f.schemeMap),
    local_chartHom_ext _ _ (IsIso.inv_hom_id f.schemeMap)⟩⟩

private theorem local_heq_map {X : SourceSpace.{u}} {B B' : Scheme.{u}} (s : B = B')
    (a : represented.obj B ⟶ X.sheaf) (b : represented.obj B' ⟶ X.sheaf) (h : HEq a b) :
    a = represented.map (eqToHom s) ≫ b := by
  subst s; cases eq_of_heq h; simp

section

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (R : ChartRestrictionSystem O) {X : SourceSpace.{u}}

/-- `BCX` is detected on the affine charts. -/
private theorem local_BCX_of_charts (G : Modules X)
    (hG : ∀ C : AffineSourceChart X,
      BCS O C.chart.scheme ((chartModuleRestriction (R.chart X C.chart)).obj G)) : BCX G := by
  intro V W hV hW f
  have hV' : IsAffine V.scheme := hV
  have hW' : IsAffine W.scheme := hW
  let Z0 : V.scheme.Etale := MorphismProperty.Over.mk ⊤ V.scheme.isoSpec.inv (by infer_instance)
  let U := (R.chart X V).reindex.obj Z0
  let C : AffineSourceChart X := ⟨U, Γ(V.scheme, ⊤), (R.chart X V).scheme_eq Z0⟩
  have hU : BCS O U.scheme ((chartModuleRestriction (R.chart X U)).obj G) := by
    intro V₁ W₁ hV₁ hW₁ a₁
    exact @hG C V₁ W₁ hV₁ hW₁ a₁
  have sU : U.scheme = Spec Γ(V.scheme, ⊤) := (R.chart X V).scheme_eq Z0
  let p : V.scheme ⟶ U.scheme := V.scheme.isoSpec.hom ≫ eqToHom sU.symm
  have : Etale f.schemeMap := chart_etale f
  let ZV : U.scheme.Etale := MorphismProperty.Over.mk ⊤ p (by infer_instance)
  let ZW : U.scheme.Etale := MorphismProperty.Over.mk ⊤ (f.schemeMap ≫ p) (by infer_instance)
  let a : ZW ⟶ ZV := MorphismProperty.Over.homMk f.schemeMap rfl trivial
  have hb := local_BC_reindex_of_BCS O R U G hU (Z := ZV) (Z' := ZW) hV' hW' a
  let Ru := R.chart X U
  have sV : (Ru.reindex.obj ZV).scheme = V.scheme := Ru.scheme_eq ZV
  have sW : (Ru.reindex.obj ZW).scheme = W.scheme := Ru.scheme_eq ZW
  have hUmap := local_heq_map sU _ _ ((R.chart X V).object_map Z0)
  let eV : Ru.reindex.obj ZV ⟶ V := ⟨eqToHom sV, by
    rw [local_heq_map sV _ _ (Ru.object_map ZV)]
    change _ = _ ≫ represented.map p ≫ U.map
    rw [hUmap]
    simp only [p, ← Category.assoc, ← Functor.map_comp]
    congr 2
    simp [Z0]⟩
  let eW : W ⟶ Ru.reindex.obj ZW := ⟨eqToHom sW.symm, by
    rw [local_heq_map sW _ _ (Ru.object_map ZW)]
    change _ ≫ _ ≫ represented.map (f.schemeMap ≫ p) ≫ U.map = _
    rw [hUmap, ← f.commutes]
    simp only [p, ← Category.assoc, ← Functor.map_comp]
    congr 2
    simp [Z0]⟩
  have : IsIso eV.schemeMap := by change IsIso (eqToHom sV); infer_instance
  have : IsIso eW.schemeMap := by change IsIso (eqToHom sW.symm); infer_instance
  have := local_chartHom_isIso eV
  have := local_chartHom_isIso eW
  refine local_isBC_of_conj G f (Ru.reindex.map a) eW eV ?_ hb
  apply local_chartHom_ext
  change f.schemeMap = eqToHom sW.symm ≫ (Ru.reindex.map a).schemeMap ≫ eqToHom sV
  rw [local_schemeMap_eq O R U a]
  simp [a]

end

section

attribute [local instance] HasDerivedCategory.standard

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O) {X : SourceSpace.{u}}

/-- A sheaf of modules on the space is quasi-coherent exactly when its restrictions to all affine
charts are. -/
private theorem local_core (G : Modules X) : BCX G ↔ ∀ C : AffineSourceChart X,
    BCS O (Spec C.ring) ((affineChartFunctor O L R C).obj G) := by
  refine ⟨fun hG C => ?_, fun h => local_BCX_of_charts O R G fun C => ?_⟩
  · exact (local_BCS_pullback_iff O L C.scheme_eq.symm _).mpr
      (local_BCS_chartRestriction O R C.chart G hG)
  · exact (local_BCS_pullback_iff O L C.scheme_eq.symm _).mp (h C)

/-- A complex on the space is quasi-coherent when its cohomology sheaves are. -/
private theorem local_qcoh_iff (E : Derived X) :
    IsSourceQuasiCoherent O L J R E ↔ ∀ n : ℤ, BCX ((homologyFunctor _ n).obj E) :=
  local_qcoh_iff_of_core O L J R (local_core O L R) E

end

section

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
  {X : SourceSpace.{u}} [SiteSource X] {V : EtaleChart X} (r : ChartRestrictionSource O V)

omit [SiteSource X] in
private theorem chart_comp_schemeMap {U V W : EtaleChart X} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).schemeMap = f.schemeMap ≫ g.schemeMap := rfl

omit [SiteSource X] in
private theorem chart_id_schemeMap (U : EtaleChart X) : (𝟙 U : U ⟶ U).schemeMap = 𝟙 U.scheme := rfl

private theorem chart_schemeMap_eq {Z Z' : V.scheme.Etale} (a : Z ⟶ Z') :
    (r.reindex.map a).schemeMap ≫ eqToHom (r.scheme_eq Z') =
      eqToHom (r.scheme_eq Z) ≫ a.left := by
  have key : ∀ {A B A' B' : Scheme.{u}} (f : A ⟶ B) (g : A' ⟶ B') (hA : A = A') (hB : B = B'),
      HEq f g → f ≫ eqToHom hB = eqToHom hA ≫ g := by
    intro A B A' B' f g hA hB h
    subst hA hB
    simpa using eq_of_heq h
  exact key _ _ _ _ (r.map_eq Z Z' a)

/-- The structure map of a reindexed object. -/
private def chart_toV (Z : V.scheme.Etale) : r.reindex.obj Z ⟶ V :=
  ⟨eqToHom (r.scheme_eq Z) ≫ Z.hom, by
    rw [Functor.map_comp, Category.assoc]
    exact (local_heq_map (r.scheme_eq Z) _ _ (r.object_map Z)).symm⟩

private theorem chart_toV_schemeMap (Z : V.scheme.Etale) :
    (chart_toV r Z).schemeMap = eqToHom (r.scheme_eq Z) ≫ Z.hom := rfl

variable [HasBinaryProducts (EtaleChart X)]

/-- `W ↦ (V ⨯ W ⟶ V)`. -/
private def chart_Gs (V : EtaleChart X) : EtaleChart X ⥤ V.scheme.Etale where
  obj W := MorphismProperty.Over.mk ⊤ (prod.fst : V ⨯ W ⟶ V).schemeMap (chart_etale _)
  map {W W'} f := MorphismProperty.Over.homMk (prod.map (𝟙 V) f).schemeMap (by
    change (prod.map (𝟙 V) f).schemeMap ≫ (prod.fst : V ⨯ W' ⟶ V).schemeMap = _
    rw [← chart_comp_schemeMap, prod.map_fst, Category.comp_id]; rfl)
  map_id W := by
    apply MorphismProperty.Over.Hom.ext
    change (prod.map (𝟙 V) (𝟙 W)).schemeMap = _
    rw [prod.map_id_id]; rfl
  map_comp {W W' W''} f g := by
    apply MorphismProperty.Over.Hom.ext
    change (prod.map (𝟙 V) (f ≫ g)).schemeMap =
      (prod.map (𝟙 V) f).schemeMap ≫ (prod.map (𝟙 V) g).schemeMap
    rw [← chart_comp_schemeMap, prod.map_map, Category.comp_id]

/-- A map over `V` out of an étale scheme, as a chart map. -/
private def chart_ofLeft {Z : V.scheme.Etale} {W : EtaleChart X} (b : Z ⟶ (chart_Gs V).obj W) :
    r.reindex.obj Z ⟶ V ⨯ W :=
  ⟨eqToHom (r.scheme_eq Z) ≫ b.left, by
    have h1 : b.left ≫ (prod.fst : V ⨯ W ⟶ V).schemeMap = Z.hom := MorphismProperty.Over.w b
    rw [← (chart_toV r Z).commutes, ← (prod.fst : V ⨯ W ⟶ V).commutes, ← Category.assoc,
      ← Functor.map_comp, Category.assoc]
    refine congrArg (fun t => represented.map t ≫ V.map) ?_
    exact congrArg (fun t => eqToHom (r.scheme_eq Z) ≫ t) h1⟩

private theorem chart_ofLeft_schemeMap {Z : V.scheme.Etale} {W : EtaleChart X} (b : Z ⟶ (chart_Gs
    V).obj
    W) :
    (chart_ofLeft r b).schemeMap = eqToHom (r.scheme_eq Z) ≫ b.left := rfl

private theorem chart_ofLeft_fst {Z : V.scheme.Etale} {W : EtaleChart X} (b : Z ⟶ (chart_Gs V).obj
    W) :
    chart_ofLeft r b ≫ prod.fst = chart_toV r Z := by
  apply local_chartHom_ext
  rw [chart_comp_schemeMap, chart_ofLeft_schemeMap, chart_toV_schemeMap, Category.assoc]
  congr 1
  exact MorphismProperty.Over.w b

/-- A chart map to `V ⨯ W` over `V`, as a map of étale schemes. -/
private def chart_toLeft {Z : V.scheme.Etale} {W : EtaleChart X} (a : r.reindex.obj Z ⟶ V ⨯ W)
    (ha : a ≫ prod.fst = chart_toV r Z) : Z ⟶ (chart_Gs V).obj W :=
  MorphismProperty.Over.homMk (eqToHom (r.scheme_eq Z).symm ≫ a.schemeMap) (by
    change (eqToHom _ ≫ a.schemeMap) ≫ (prod.fst : V ⨯ W ⟶ V).schemeMap = Z.hom
    rw [Category.assoc, ← chart_comp_schemeMap, ha, chart_toV_schemeMap, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp])

private theorem chart_toLeft_left {Z : V.scheme.Etale} {W : EtaleChart X} (a : r.reindex.obj Z ⟶ V
    ⨯ W)
    (ha : a ≫ prod.fst = chart_toV r Z) :
    (chart_toLeft r a ha).left = eqToHom (r.scheme_eq Z).symm ≫ a.schemeMap := rfl

/-- Reindexing is left adjoint to the product with `V`. -/
private def chart_adj : r.reindex ⊣ chart_Gs V :=
  Adjunction.mkOfHomEquiv
    { homEquiv Z W :=
        { toFun a := chart_toLeft r (prod.lift (chart_toV r Z) a) (prod.lift_fst _ _)
          invFun b := chart_ofLeft r b ≫ prod.snd
          left_inv a := by
            have : chart_ofLeft r (chart_toLeft r (prod.lift (chart_toV r Z) a) (prod.lift_fst _
                _)) =
                prod.lift (chart_toV r Z) a := by
              apply local_chartHom_ext
              rw [chart_ofLeft_schemeMap, chart_toLeft_left, eqToHom_trans_assoc, eqToHom_refl,
                Category.id_comp]
            dsimp only
            rw [this, prod.lift_snd]
          right_inv b := by
            apply MorphismProperty.Over.Hom.ext
            rw [chart_toLeft_left]
            have : prod.lift (chart_toV r Z) (chart_ofLeft r b ≫ prod.snd) = chart_ofLeft r b := by
              apply prod.hom_ext
              · rw [prod.lift_fst, chart_ofLeft_fst]
              · rw [prod.lift_snd]
            rw [this, chart_ofLeft_schemeMap, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
      homEquiv_naturality_left_symm {Z' Z W} f g := by
        change chart_ofLeft r (f ≫ g) ≫ prod.snd = r.reindex.map f ≫ chart_ofLeft r g ≫ prod.snd
        rw [← Category.assoc]
        congr 1
        apply local_chartHom_ext
        rw [chart_comp_schemeMap, chart_ofLeft_schemeMap, chart_ofLeft_schemeMap, ← Category.assoc,
          chart_schemeMap_eq, Category.assoc]
        rfl
      homEquiv_naturality_right {Z W W'} f g := by
        apply MorphismProperty.Over.Hom.ext
        change eqToHom _ ≫ (prod.lift (chart_toV r Z) (f ≫ g)).schemeMap =
          (eqToHom _ ≫ (prod.lift (chart_toV r Z) f).schemeMap) ≫ (prod.map (𝟙 V) g).schemeMap
        rw [Category.assoc, ← chart_comp_schemeMap, prod.lift_map, Category.comp_id] }

private theorem chart_adj_counit (W : EtaleChart X) :
    (chart_adj r).counit.app W = chart_ofLeft r (𝟙 ((chart_Gs V).obj W)) ≫ prod.snd := rfl

private theorem chart_adj_unit (Z : V.scheme.Etale) :
    ((chart_adj r).unit.app Z).left = eqToHom (r.scheme_eq Z).symm ≫
      (prod.lift (chart_toV r Z) (𝟙 (r.reindex.obj Z))).schemeMap := rfl

end

section

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
  {X : SourceSpace.{u}} [SiteSource X] {V : EtaleChart X} (r : ChartRestrictionSource O V)

/-- Reindexing lifts covers. -/
private theorem chart_cocontinuous :
    r.reindex.IsCocontinuous V.scheme.smallEtaleTopology (smallEtaleTopology X) where
  cover_lift {Z S} hS := by
    rw [(etaleSite_scheme V.scheme).cover]
    rw [(etaleSite_space X).cover] at hS
    intro x
    obtain ⟨W, f, hf, y, hy⟩ := hS ((eqToHom (r.scheme_eq Z).symm : Z.left ⟶ _) x)
    have hfe := chart_etale f
    have hZ : Etale Z.hom := Z.prop
    let Z' : V.scheme.Etale := MorphismProperty.Over.mk ⊤
      ((f.schemeMap ≫ eqToHom (r.scheme_eq Z)) ≫ Z.hom) inferInstance
    let g : Z' ⟶ Z := MorphismProperty.Over.homMk (f.schemeMap ≫ eqToHom (r.scheme_eq Z)) rfl
    let k : r.reindex.obj Z' ⟶ W := ⟨eqToHom (r.scheme_eq Z'), by
      rw [← f.commutes, local_heq_map (r.scheme_eq Z') _ _ (r.object_map Z'),
        local_heq_map (r.scheme_eq Z) _ _ (r.object_map Z)]
      refine congrArg (fun t => represented.map (eqToHom (r.scheme_eq Z')) ≫ t) ?_
      change _ = represented.map ((f.schemeMap ≫ eqToHom (r.scheme_eq Z)) ≫ Z.hom) ≫ V.map
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]⟩
    refine ⟨Z', g, ?_, y, ?_⟩
    · change S (r.reindex.map g)
      have : r.reindex.map g = k ≫ f := by
        apply local_chartHom_ext
        have h := chart_schemeMap_eq r g
        rw [← cancel_mono (eqToHom (r.scheme_eq Z)), h, chart_comp_schemeMap, Category.assoc]
        rfl
      rw [this]
      exact S.downward_closed hf k
    · change (f.schemeMap ≫ eqToHom (r.scheme_eq Z)) y = x
      rw [Scheme.Hom.comp_apply]
      change (eqToHom (r.scheme_eq Z)) ((chartForget X).map f y) = x
      rw [hy, ← Scheme.Hom.comp_apply, eqToHom_trans, eqToHom_refl]
      rfl

variable [HasBinaryProducts (EtaleChart X)]

include r in
private theorem chart_Gs_continuous :
    (chart_Gs V).IsContinuous (smallEtaleTopology X) V.scheme.smallEtaleTopology := by
  have := chart_cocontinuous r
  exact (chart_adj r).isContinuous_of_isCocontinuous _ _

end

section

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
  {X : SourceSpace.{u}} [SiteSource X] {V : EtaleChart X} (r : ChartRestrictionSource O V)
  [HasBinaryProducts (EtaleChart X)]

/-- Functions of a map of charts. -/
private abbrev chart_Γ {A B : Scheme.{u}} (f : A ⟶ B) :
    (forget₂ CommRingCat RingCat.{u}).obj (Scheme.Γ.obj (op B)) ⟶
      (forget₂ CommRingCat RingCat.{u}).obj (Scheme.Γ.obj (op A)) :=
  (forget₂ CommRingCat RingCat.{u}).map (Scheme.Γ.map f.op)

omit [SiteSource X] [HasBinaryProducts (EtaleChart X)] in
private theorem chart_Γ_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    chart_Γ g ≫ chart_Γ f = chart_Γ (f ≫ g) := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp]

private theorem chart_Γ_id (A : Scheme.{u}) : chart_Γ (𝟙 A) = 𝟙 _ := by
  rw [chart_Γ, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

variable [(chart_Gs V).IsContinuous (smallEtaleTopology X) V.scheme.smallEtaleTopology]

variable (O V) in
/-- The ring map of the product with `V`. -/
private def chart_psi : structureRing X ⟶ ((chart_Gs V).sheafPushforwardContinuous RingCat.{u}
    (smallEtaleTopology X) V.scheme.smallEtaleTopology).obj (etaleStructureRing O V.scheme) :=
  ⟨{ app W := chart_Γ (prod.snd : V ⨯ W.unop ⟶ W.unop).schemeMap
     naturality W W' f := by
      change chart_Γ f.unop.schemeMap ≫ chart_Γ (prod.snd : V ⨯ W'.unop ⟶ W'.unop).schemeMap =
        chart_Γ (prod.snd : V ⨯ W.unop ⟶ W.unop).schemeMap ≫ chart_Γ (prod.map (𝟙 V)
            f.unop).schemeMap
      rw [chart_Γ_comp, chart_Γ_comp, ← chart_comp_schemeMap, ← chart_comp_schemeMap,
          prod.map_snd] }⟩

private theorem chart_H₁ : Functor.whiskerRight (NatTrans.op (chart_adj r).counit) (structureRing
    X).obj =
    (chart_psi O V).hom ≫ (chart_Gs V).op.whiskerLeft r.ringMap.hom := by
  ext W : 2
  change chart_Γ ((chart_adj r).counit.app W.unop).schemeMap =
    chart_Γ (prod.snd : V ⨯ W.unop ⟶ W.unop).schemeMap ≫ r.ringMap.hom.app (op ((chart_Gs V).obj
        W.unop))
  rw [r.ringMap_eq]
  change _ = _ ≫ chart_Γ (eqToHom (r.scheme_eq ((chart_Gs V).obj W.unop)))
  rw [chart_Γ_comp, chart_adj_counit, chart_comp_schemeMap, chart_ofLeft_schemeMap]
  congr 2

private theorem chart_H₂ : r.ringMap.hom ≫ r.reindex.op.whiskerLeft (chart_psi O V).hom ≫
    Functor.whiskerRight (NatTrans.op (chart_adj r).unit) (etaleStructureRing O V.scheme).obj =
      𝟙 (etaleStructureRing O V.scheme).obj := by
  ext Z : 2
  change r.ringMap.hom.app (op Z.unop) ≫
    chart_Γ (prod.snd : V ⨯ r.reindex.obj Z.unop ⟶ r.reindex.obj Z.unop).schemeMap ≫
      chart_Γ ((chart_adj r).unit.app Z.unop).left = _
  rw [r.ringMap_eq]
  change chart_Γ (eqToHom (r.scheme_eq Z.unop)) ≫ _ = _
  rw [chart_Γ_comp, chart_Γ_comp, chart_adj_unit]
  have : ((eqToHom (r.scheme_eq Z.unop).symm ≫
      (prod.lift (chart_toV r Z.unop) (𝟙 (r.reindex.obj Z.unop))).schemeMap) ≫
        (prod.snd : V ⨯ r.reindex.obj Z.unop ⟶ r.reindex.obj Z.unop).schemeMap) ≫
          eqToHom (r.scheme_eq Z.unop) = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, ← Category.assoc _ _ (eqToHom _), ← chart_comp_schemeMap,
      prod.lift_snd, chart_id_schemeMap, Category.id_comp, eqToHom_trans, eqToHom_refl]
  exact (congrArg chart_Γ this).trans (chart_Γ_id _)

variable (O V) in
/-- Direct image from the étale site of the chart `V`. -/
private abbrev chart_push : EtaleModules O V.scheme ⥤ Modules X := SheafOfModules.pushforward.{u}
    (chart_psi O V)

/-- Restriction to `V` is left adjoint to the direct image. -/
private def chart_chartAdj : chartModuleRestriction r ⊣ chart_push O V :=
  derivedChartAdj r (chart_Gs V) (chart_adj r) (chart_psi O V) (chart_H₁ r) (chart_H₂ r)

end

section

section Iso
variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
  {X : SourceSpace.{u}} [SourceTheory.{u}] {V : EtaleChart X} (r : ChartRestrictionSource O V)
  [HasBinaryProducts (EtaleChart X)]

private instance chart_ofLeft_isIso (W : EtaleChart X) :
    IsIso (chart_ofLeft r (𝟙 ((chart_Gs V).obj W))) := by
  have : IsIso (chart_ofLeft r (𝟙 ((chart_Gs V).obj W))).schemeMap := by
    rw [chart_ofLeft_schemeMap]
    change IsIso (eqToHom (r.scheme_eq ((chart_Gs V).obj W)) ≫ 𝟙 _)
    infer_instance
  exact local_chartHom_isIso _

/-- The product with `V` is reindexed from the étale site of `V`. -/
private def chart_kappa : Over.star V ⋙ Over.forget V ≅ chart_Gs V ⋙ r.reindex :=
  NatIso.ofComponents (fun W => (asIso (chart_ofLeft r (𝟙 ((chart_Gs V).obj W)))).symm) (by
    intro W W' f
    change prod.map (𝟙 V) f ≫ inv (chart_ofLeft r (𝟙 ((chart_Gs V).obj W'))) =
      inv (chart_ofLeft r (𝟙 ((chart_Gs V).obj W))) ≫ r.reindex.map ((chart_Gs V).map f)
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    apply local_chartHom_ext
    rw [chart_comp_schemeMap, chart_comp_schemeMap, chart_ofLeft_schemeMap, chart_ofLeft_schemeMap]
    change (_ ≫ 𝟙 _) ≫ _ = _ ≫ _ ≫ 𝟙 _
    have h := chart_schemeMap_eq r ((chart_Gs V).map f)
    erw [Category.comp_id, Category.comp_id]
    exact h.symm)

private theorem chart_kappa_hom (W : EtaleChart X) :
    (chart_kappa r).hom.app W = inv (chart_ofLeft r (𝟙 ((chart_Gs V).obj W))) := rfl

private theorem chart_kappa_schemeMap (W : EtaleChart X) :
    ((chart_kappa r).hom.app W).schemeMap ≫ eqToHom (r.scheme_eq ((chart_Gs V).obj W)) = 𝟙 _ := by
  have h := congrArg ChartHom.schemeMap
    (IsIso.inv_hom_id (chart_ofLeft r (𝟙 ((chart_Gs V).obj W))))
  rw [chart_comp_schemeMap, chart_ofLeft_schemeMap] at h
  rw [chart_kappa_hom]
  erw [Category.comp_id] at h
  exact h

variable [(chart_Gs V).IsContinuous (smallEtaleTopology X) V.scheme.smallEtaleTopology]

/-- Restriction to `V` followed by the direct image is the product with `V`. -/
private def chart_iso : chartModuleRestriction r ⋙ chart_push O V ≅ prodPushX V :=
  letI := r.continuous
  letI : (chart_Gs V ⋙ r.reindex).IsContinuous (smallEtaleTopology X) (smallEtaleTopology X) :=
    Functor.isContinuous_comp _ _ _ V.scheme.smallEtaleTopology _
  letI : (Over.star V ⋙ Over.forget V).IsContinuous (smallEtaleTopology X)
      (smallEtaleTopology X) := Functor.isContinuous_comp _ _ _ ((smallEtaleTopology X).over V) _
  SheafOfModules.pushforwardComp (chart_psi O V) r.ringMap ≪≫
    SheafOfModules.pushforwardCongr₂ _ (chart_kappa r) (by
      ext W : 3
      change (chart_Γ (prod.snd : V ⨯ W.unop ⟶ W.unop).schemeMap ≫
        r.ringMap.hom.app (op ((chart_Gs V).obj W.unop))) ≫
          chart_Γ ((chart_kappa r).hom.app W.unop).schemeMap =
        chart_Γ (prod.snd : V ⨯ W.unop ⟶ W.unop).schemeMap ≫ 𝟙 _
      rw [r.ringMap_eq, Category.assoc]
      congr 1
      change chart_Γ (eqToHom (r.scheme_eq ((chart_Gs V).obj W.unop))) ≫ _ = _
      rw [chart_Γ_comp, chart_kappa_schemeMap]
      exact chart_Γ_id _) ≪≫
    (SheafOfModules.pushforwardComp (SheafOfModules.pushforwardOver V)
      (𝟙 ((structureRing X).over V))).symm

end Iso

section Space
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (R : ChartRestrictionSystem O)
  {X : SourceSpace.{u}}

/-- The right adjoint of restriction to a chart, and its composite with restriction. -/
private theorem chart_exists_chartAdj [HasBinaryProducts (EtaleChart X)] (V : EtaleChart X) :
    ∃ G : EtaleModules O V.scheme ⥤ Modules X,
      Nonempty (chartModuleRestriction (R.chart X V) ⊣ G) ∧
      Nonempty (chartModuleRestriction (R.chart X V) ⋙ G ≅ prodPushX V) := by
  have := chart_Gs_continuous (R.chart X V)
  exact ⟨chart_push O V, ⟨chart_chartAdj (R.chart X V)⟩, ⟨chart_iso (R.chart X V)⟩⟩

/-- Restriction to a chart sends free sheaves on affine objects to such sheaves. -/
private theorem chart_chart_freeAt [HasBinaryProducts (EtaleChart X)] (V W : EtaleChart X)
    (hVW : (V ⨯ W) ∈ affs (chartForget X)) :
    ∃ Z : V.scheme.Etale, IsAffine Z.left ∧
      Nonempty ((chartModuleRestriction (R.chart X V)).obj
          (freeAt (strSheaf (chartForget X) (SiteSource.isSheaf (X := X))) W) ≅
        freeAt (strSheaf (Scheme.Etale.forget V.scheme ⋙ Over.forget V.scheme)
          (O V.scheme).isSheaf) Z) := by
  have := chart_Gs_continuous (R.chart X V)
  refine ⟨(chart_Gs V).obj W, hVW, ?_⟩
  let adj := chart_chartAdj (R.chart X V)
  let A := freeAt (strSheaf (chartForget X) (SiteSource.isSheaf (X := X))) W
  let B : EtaleModules O V.scheme := freeAt (strSheaf (Scheme.Etale.forget V.scheme ⋙
    Over.forget V.scheme) (O V.scheme).isSheaf) ((chart_Gs V).obj W)
  obtain ⟨e, he⟩ := exists_freeAtEquiv
    (strSheaf (chartForget X) (SiteSource.isSheaf (X := X))) W
  obtain ⟨e', he'⟩ := exists_freeAtEquiv (strSheaf (Scheme.Etale.forget V.scheme ⋙
    Over.forget V.scheme) (O V.scheme).isSheaf) ((chart_Gs V).obj W)
  let α (H : EtaleModules O V.scheme) :
      ((chartModuleRestriction (R.chart X V)).obj A ⟶ H) ≃ (B ⟶ H) :=
    (adj.homEquiv A H).trans ((e ((chart_push O V).obj H)).toEquiv.trans (e' H).toEquiv.symm)
  have hα : ∀ (H H' : EtaleModules O V.scheme) (g : H ⟶ H')
      (f : (chartModuleRestriction (R.chart X V)).obj A ⟶ H), α H' (f ≫ g) = α H f ≫ g := by
    intro H H' g f
    apply (e' H').injective
    refine Eq.trans ?_ (he' H H' g (α H f)).symm
    change e' H' ((e' H').symm _) = (secMap g _).hom (e' H ((e' H).symm _))
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    change e _ (adj.homEquiv A H' (f ≫ g)) = _
    rw [adj.homEquiv_naturality_right]
    exact he _ _ _ _
  exact ⟨((Coyoneda.fullyFaithful).preimageIso (X := op B) (Y := op _)
    (NatIso.ofComponents (fun H => (α H).symm.toIso) (by
      intro H H' g
      ext f
      apply (α H').injective
      change α H' ((α H').symm (f ≫ g)) = α H' ((α H).symm f ≫ g)
      rw [hα, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))).unop⟩

end Space

end

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite DerivedCategory
universe u t

section QE1
variable {𝒜 : Type (u + 1)} [Category.{u + 1} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{u} 𝒜]
  [HasDerivedCategory.{t} 𝒜]
  {ℬ : Type (u + 1)} [Category.{u + 1} ℬ] [Abelian ℬ] [IsGrothendieckAbelian.{u} ℬ]
  [HasDerivedCategory.{t} ℬ]

omit [IsGrothendieckAbelian.{u} 𝒜] [IsGrothendieckAbelian.{u} ℬ] in
/-- The functor induced on derived categories by an equivalence is an equivalence. -/
private theorem prodPush_mapDerived_isEquivalence (E : 𝒜 ⥤ ℬ) [E.IsEquivalence] [E.Additive] :
    E.mapDerivedCategory.IsEquivalence := by
  let Φ := E.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (.up ℤ)
  have : Φ.functor.IsEquivalence :=
    (E.asEquivalence.mapHomologicalComplex (.up ℤ)).isEquivalence_functor
  have : Φ.IsInduced := by
    constructor
    ext K L f
    exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f E
  have := Φ.isLocalizedEquivalence_of_isInduced
  exact Φ.localizedFunctor_isEquivalence DerivedCategory.Q DerivedCategory.Q

/-- The functor induced on derived categories commutes with the inclusion of degree `0`. -/
private def prodPush_single (E : 𝒜 ⥤ ℬ) [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits
    E] :
    singleFunctor 𝒜 0 ⋙ E.mapDerivedCategory ≅ E ⋙ singleFunctor ℬ 0 :=
  E.mapDerivedCategorySingleFunctor 0

/-- Good objects are detected by equivalences of abelian categories. -/
private theorem prodPush_good_of_equivalence (E : 𝒜 ⥤ ℬ) [E.IsEquivalence] [E.Additive]
    {𝒬 : ObjectProperty 𝒜} {𝒬' : ObjectProperty ℬ} (hE : ∀ M, 𝒬 M → 𝒬' (E.obj M))
    (P : DerivedCategory 𝒜) (hP : Good 𝒬' (E.mapDerivedCategory.obj P)) : Good 𝒬 P := by
  have := prodPush_mapDerived_isEquivalence E
  let t : HomTransfer' (singleFunctor 𝒜 0) (E ⋙ singleFunctor ℬ 0) P
      (E.mapDerivedCategory.obj P) :=
    (HomTransfer'.ofFullyFaithful E.mapDerivedCategory (singleFunctor 𝒜 0) P).trans
      (HomTransfer'.ofIsoTarget (prodPush_single E) _)
  constructor
  · exact hom_bound_transfer 𝒬 _ _ P _ t.e (hom_bound_through E hE _ hP)
  · intro A G hG n f
    exact hom_compact_transfer _ _ P _ t.e t.nat A G n (hom_compact_through E hE _ hP A G hG n) f

end QE1

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
universe u

section QE2
attribute [local instance] HasDerivedCategory.standard
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  {X : SourceSpace.{u}}

include R in
/-- An affine chart is isomorphic to one whose scheme is a spectrum. -/
private theorem prodPush_exists_affineSourceChart (V : EtaleChart X) (hV : V ∈ affs (chartForget
    X)) :
    ∃ C : AffineSourceChart X, Nonempty (V ≅ C.chart) := by
  have hV' : IsAffine V.scheme := hV
  let Z0 : V.scheme.Etale := MorphismProperty.Over.mk ⊤ V.scheme.isoSpec.inv (by infer_instance)
  let U := (R.chart X V).reindex.obj Z0
  have sU : U.scheme = Spec Γ(V.scheme, ⊤) := (R.chart X V).scheme_eq Z0
  have hUmap := local_heq_map sU _ _ ((R.chart X V).object_map Z0)
  let p : U ⟶ V := ⟨eqToHom sU ≫ V.scheme.isoSpec.inv, by
    rw [hUmap, Functor.map_comp, Category.assoc]; rfl⟩
  have : IsIso p.schemeMap := by
    change IsIso (eqToHom sU ≫ V.scheme.isoSpec.inv); infer_instance
  have := local_chartHom_isIso p
  exact ⟨⟨U, Γ(V.scheme, ⊤), sU⟩, ⟨(asIso p).symm⟩⟩

/-- The restriction of a perfect complex to an affine chart is good. -/
private theorem prodPush_good_restriction (P : Derived X) (hP : IsSourcePerfect O L J R P)
    (C : AffineSourceChart X) [IsGrothendieckAbelian.{u} (EtaleModules O C.chart.scheme)] :
    Good (BCS O C.chart.scheme) ((chartModuleRestriction (R.chart X C.chart)).mapDerivedCategory.obj
      P) := by
  obtain ⟨K, ⟨e⟩⟩ := hP C
  have := z_grothendieck O (Spec C.ring)
  have hK := assoc_good_affine O J C.ring K
  have := rawPullback_equivalence O L (eqToHom C.scheme_eq.symm)
  refine prodPush_good_of_equivalence (etaleModulePullback (L.ringed (eqToHom C.scheme_eq.symm)))
    (𝒬' := BCS O (Spec C.ring))
    (fun M hM => (local_BCS_pullback_iff O L C.scheme_eq.symm M).mpr hM) _ ?_
  refine et_good_of_iso (e.symm ≪≫ (derivedIso O L (eqToHom C.scheme_eq.symm)).app _) hK

end QE2

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u

section QE3
attribute [local instance] HasDerivedCategory.standard
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  {X : SourceSpace.{u}}

attribute [local instance high] hasCoproduct_modX

/-- The product functors of isomorphic charts are isomorphic. -/
private def prodPush_prodPushIso [HasBinaryProducts (EtaleChart X)] {V V' : EtaleChart X} (e : V ≅
    V') :
    prodPushX V ≅ prodPushX V' where
  hom := prodPushMapCech (sch := chartForget X) (h𝒪 := SiteSource.isSheaf) e.inv
  inv := prodPushMapCech (sch := chartForget X) (h𝒪 := SiteSource.isSheaf) e.hom
  hom_inv_id := (prodPushMapCech_comp e.hom e.inv).symm.trans
    ((congrArg _ e.hom_inv_id).trans (prodPushMapCech_id V))
  inv_hom_id := (prodPushMapCech_comp e.inv e.hom).symm.trans
    ((congrArg _ e.inv_hom_id).trans (prodPushMapCech_id V'))

/-- `prodPush_good_prodPush` for restriction to an affine chart followed by its right adjoint. -/
private theorem prodPush_good_FG [IsGrothendieckAbelian.{u} (Modules X)] [HasBinaryProducts
    (EtaleChart
    X)]
    (haff : ∀ V ∈ affs (chartForget X), ∀ W ∈ affs (chartForget X), (V ⨯ W) ∈ affs (chartForget X))
    (P : Derived X) (hP : IsSourcePerfect O L J R P) (C : AffineSourceChart X)
    (hC : C.chart ∈ affs (chartForget X))
    (G : EtaleModules O C.chart.scheme ⥤ Modules X)
    (adj : chartModuleRestriction (R.chart X C.chart) ⊣ G) :
    (∃ N : ℤ, ∀ M : Modules X, BCX M → ∀ n : ℤ, N < n →
      ∀ f : P ⟶ ((singleFunctor (Modules X) 0).obj
        (G.obj ((chartModuleRestriction (R.chart X C.chart)).obj M)))⟦n⟧, f = 0) ∧
    ∀ (A : Type u) (M : A → Modules X), (∀ a, BCX (M a)) → ∀ (n : ℤ)
      (f : P ⟶ ((singleFunctor (Modules X) 0).obj
        (G.obj ((chartModuleRestriction (R.chart X C.chart)).obj (∐ M))))⟦n⟧),
      ∃ (s : Finset A) (h : ∀ a, P ⟶ ((singleFunctor (Modules X) 0).obj
          (G.obj ((chartModuleRestriction (R.chart X C.chart)).obj (M a))))⟦n⟧),
        f = ∑ a ∈ s, h a ≫ ((singleFunctor (Modules X) 0).map
          (G.map ((chartModuleRestriction (R.chart X C.chart)).map (Sigma.ι M a))))⟦n⟧' := by
  have hB := z_grothendieck O C.chart.scheme
  have hB' : IsGrothendieckAbelian.{u} (SheafOfModules.{u} (strSheaf
      (Scheme.Etale.forget C.chart.scheme ⋙ Over.forget C.chart.scheme)
        (O C.chart.scheme).isSheaf)) := hB
  have hA' : IsGrothendieckAbelian.{u} (SheafOfModules.{u}
      (strSheaf (chartForget X) (SiteSource.isSheaf (X := X)))) :=
    inferInstanceAs (IsGrothendieckAbelian.{u} (Modules X))
  have : G.Additive := adj.right_adjoint_additive
  refine transfer_transfer adj
    (fun W : affs (chartForget X) =>
      freeAt (strSheaf (chartForget X) (SiteSource.isSheaf (X := X))) W.1)
    (separating_affs (etaleSite_space X)) (BCX (X := X)) (BCS O C.chart.scheme)
    (fun M hM => local_BCS_chartRestriction O R C.chart M hM) ?_ ?_ P
    (prodPush_good_restriction O L J R P hP C)
  · intro W M hM n hn f
    obtain ⟨Z, hZ, ⟨e⟩⟩ := chart_chart_freeAt O R C.chart W.1 (haff _ hC _ W.2)
    have key := (acyclicFamily (h𝒪 := (O C.chart.scheme).isSheaf)
      (etaleSite_scheme C.chart.scheme)).vanish ⟨Z, hZ⟩ M hM n hn
        ((singleFunctor _ 0).map e.inv ≫ f)
    rw [← cancel_epi ((singleFunctor (EtaleModules O C.chart.scheme) 0).map e.inv), comp_zero]
    exact key
  · intro A M hM
    exact (BC_sigma (h𝒪 := SiteSource.isSheaf (X := X)) (etaleSite_space X) A M hM).1

/-- For a source-perfect complex `P` and an affine chart `V`, `prodPushX V` satisfies a uniform
cohomological vanishing bound and finite-support coproduct factorization on `BCX`-objects. -/
private theorem prodPush_good_prodPush [IsGrothendieckAbelian.{u} (Modules X)]
    [HasBinaryProducts (EtaleChart X)]
    (haff : ∀ V ∈ affs (chartForget X), ∀ W ∈ affs (chartForget X), (V ⨯ W) ∈ affs (chartForget X))
    (P : Derived X) (hP : IsSourcePerfect O L J R P) (V : affs (chartForget X)) :
    (∃ N : ℤ, ∀ G : Modules X, BCX G → ∀ n : ℤ, N < n →
      ∀ f : P ⟶ ((singleFunctor (Modules X) 0).obj ((prodPushX V.1).obj G))⟦n⟧, f = 0) ∧
    ∀ (A : Type u) (G : A → Modules X), (∀ a, BCX (G a)) → ∀ (n : ℤ)
      (f : P ⟶ ((singleFunctor (Modules X) 0).obj ((prodPushX V.1).obj (∐ G)))⟦n⟧),
      ∃ (s : Finset A) (h : ∀ a, P ⟶ ((singleFunctor (Modules X) 0).obj
          ((prodPushX V.1).obj (G a)))⟦n⟧),
        f = ∑ a ∈ s, h a ≫ ((singleFunctor (Modules X) 0).map
          ((prodPushX V.1).map (Sigma.ι G a)))⟦n⟧' := by
  obtain ⟨C, ⟨e⟩⟩ := prodPush_exists_affineSourceChart O R V.1 V.2
  have hC : C.chart ∈ affs (chartForget X) := by
    change IsAffine C.chart.scheme
    rw [C.scheme_eq]; infer_instance
  obtain ⟨G, ⟨adj⟩, ⟨i⟩⟩ := chart_exists_chartAdj O R C.chart
  have h := prodPush_good_FG O L J R haff P hP C hC G adj
  let t : HomTransfer' (prodPushX V.1 ⋙ singleFunctor (Modules X) 0)
      ((chartModuleRestriction (R.chart X C.chart) ⋙ G) ⋙ singleFunctor (Modules X) 0) P P :=
    HomTransfer'.ofIsoTarget
      (Functor.isoWhiskerRight (prodPush_prodPushIso e ≪≫ i.symm) (singleFunctor (Modules X) 0)) P
  exact ⟨hom_bound_transfer (BCX (X := X)) _ _ P P t.e h.1,
    fun A M hM n f => hom_compact_transfer _ _ P P t.e t.nat A M n (h.2 A M hM n) f⟩

end QE3

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] hasCoproduct_modules hasCoproduct_modX

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)

/-- Products of charts, an affine cover and its diagonals, for a base change of the family. -/
private structure SpaceFacts (X : SourceSpace.{u}) : Prop where
  hasProd : HasBinaryProducts (EtaleChart X)
  aff : ∀ V ∈ affs (chartForget X), ∀ W ∈ affs (chartForget X), (V ⨯ W) ∈ affs (chartForget X)
  cover : ∃ U ∈ affs (chartForget X),
    (∀ W : EtaleChart X,
      Sieve.generate (Presieve.singleton (prod.fst : W ⨯ U ⟶ W)) ∈ smallEtaleTopology X W) ∧
    ∀ (W : EtaleChart X) (x y : W ⟶ U), ∃ e : Γ((chartForget X).obj W, ⊤), e * e = e ∧
      ∀ (Z : Scheme.{u}) (g : Z ⟶ (chartForget X).obj W),
        (Scheme.Γ.map g.op).hom e = 1 ↔
          g ≫ (chartForget X).map x = g ≫ (chartForget X).map y

end AllPerfectTestsYoneda

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda.Products
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
universe u

variable {X : SourceSpace.{u}}

private theorem repEtale_comp {U U' : Scheme.{u}} (a : represented.obj U ⟶ X.sheaf)
    (ha : IsRepresentablyEtale a) (f : U' ⟶ U) [Etale f] :
    IsRepresentablyEtale (represented.map f ≫ a) := by
  intro V b
  obtain ⟨Q, hQ⟩ := ha V b
  have h1 : IsPullback (represented.map (pullback.fst f Q.fst))
      (represented.map (pullback.snd f Q.fst)) (represented.map f) (represented.map Q.fst) :=
    (IsPullback.of_hasPullback f Q.fst).map represented
  have h := h1.paste_vert (SchemeFibreModel.isPullback Q)
  refine ⟨⟨⟨pullback f Q.fst, pullback.fst f Q.fst, pullback.snd f Q.fst ≫ Q.snd, ?_⟩, ?_⟩, ?_⟩
  · rw [Functor.map_comp]; exact h.w
  · have e : SchemeFibreSquare.comparison
        ⟨pullback f Q.fst, pullback.fst f Q.fst, pullback.snd f Q.fst ≫ Q.snd,
          by rw [Functor.map_comp]; exact h.w⟩ = h.isoPullback.hom := by
      apply pullback.hom_ext
      · simp [SchemeFibreSquare.comparison]
      · simp [SchemeFibreSquare.comparison]
    rw [e]; infer_instance
  · change Etale (pullback.snd f Q.fst ≫ Q.snd)
    infer_instance

/-- The chosen fibre model of two charts. -/
private def fib (W V : EtaleChart X) : SchemeFibreModel W.map V.map := (W.etale V.scheme
    V.map).choose

private theorem fib_etale (W V : EtaleChart X) : Etale (fib W V).snd := (W.etale V.scheme
    V.map).choose_spec

/-- The product chart. -/
private def prodChart (W V : EtaleChart X) : EtaleChart X :=
  haveI := fib_etale W V
  ⟨(fib W V).scheme, represented.map (fib W V).snd ≫ V.map, repEtale_comp _ V.etale _⟩

private def prodFst (W V : EtaleChart X) : prodChart W V ⟶ W :=
  ⟨(fib W V).fst, (fib W V).commutes⟩

private def prodSnd (W V : EtaleChart X) : prodChart W V ⟶ V :=
  ⟨(fib W V).snd, rfl⟩

private def prodLift {W V Z : EtaleChart X} (f : Z ⟶ W) (g : Z ⟶ V) : Z ⟶ prodChart W V :=
  ⟨represented.preimage ((SchemeFibreModel.isPullback (fib W V)).lift (represented.map f.schemeMap)
      (represented.map g.schemeMap) (by rw [f.commutes, g.commutes])), by
    change _ ≫ represented.map (fib W V).snd ≫ V.map = _
    rw [Functor.map_preimage, IsPullback.lift_snd_assoc, g.commutes]⟩

private theorem prodLift_fst {W V Z : EtaleChart X} (f : Z ⟶ W) (g : Z ⟶ V) :
    prodLift f g ≫ prodFst W V = f := by
  apply local_chartHom_ext
  apply represented.map_injective
  change represented.map (represented.preimage _ ≫ (fib W V).fst) = represented.map f.schemeMap
  rw [Functor.map_comp, Functor.map_preimage, IsPullback.lift_fst]

private theorem prodLift_snd {W V Z : EtaleChart X} (f : Z ⟶ W) (g : Z ⟶ V) :
    prodLift f g ≫ prodSnd W V = g := by
  apply local_chartHom_ext
  apply represented.map_injective
  change represented.map (represented.preimage _ ≫ (fib W V).snd) = represented.map g.schemeMap
  rw [Functor.map_comp, Functor.map_preimage, IsPullback.lift_snd]

private theorem prod_hom_ext {W V Z : EtaleChart X} (m m' : Z ⟶ prodChart W V)
    (h1 : m ≫ prodFst W V = m' ≫ prodFst W V) (h2 : m ≫ prodSnd W V = m' ≫ prodSnd W V) :
    m = m' := by
  have e1 : m.schemeMap ≫ (fib W V).fst = m'.schemeMap ≫ (fib W V).fst :=
    congrArg ChartHom.schemeMap h1
  have e2 : m.schemeMap ≫ (fib W V).snd = m'.schemeMap ≫ (fib W V).snd :=
    congrArg ChartHom.schemeMap h2
  obtain ⟨a, ha⟩ := m
  obtain ⟨b, hb⟩ := m'
  change Z.scheme ⟶ (fib W V).scheme at a b
  suffices a = b by subst this; rfl
  apply represented.map_injective
  apply (SchemeFibreModel.isPullback (fib W V)).hom_ext
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg represented.map e1
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg represented.map e2

/-- The product fan is a limit. -/
private def prodIsLimit (W V : EtaleChart X) : IsLimit (BinaryFan.mk (prodFst W V) (prodSnd W V)) :=
  BinaryFan.IsLimit.mk _ (fun f g => prodLift f g) (fun f g => prodLift_fst f g)
    (fun f g => prodLift_snd f g) (fun f g m h1 h2 =>
      prod_hom_ext _ _ ((show m ≫ prodFst W V = f from h1).trans (prodLift_fst f g).symm)
        ((show m ≫ prodSnd W V = g from h2).trans (prodLift_snd f g).symm))

private theorem hasProd : HasBinaryProducts (EtaleChart X) :=
  @hasBinaryProducts_of_hasLimit_pair _ _ (fun {W V} => HasLimit.mk ⟨_, prodIsLimit W V⟩)

end AllPerfectTestsYoneda.Products

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda.Products
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u

/-- Two fibre models of the same pair have isomorphic schemes. -/
private def fibreIso {F : FppfSheaf.{u}} {U V : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P Q : SchemeFibreModel a b) :
    P.scheme ≅ Q.scheme :=
  haveI := P.comparison_iso
  haveI := Q.comparison_iso
  represented.preimageIso (asIso P.toSchemeFibreSquare.comparison ≪≫
    (asIso Q.toSchemeFibreSquare.comparison).symm)

private theorem fib_affine (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
    (V W : EtaleChart (familySpace D T.test)) (hV : IsAffine V.scheme) (hW : IsAffine W.scheme) :
    IsAffine (fib V W).scheme := by
  have : IsAffine T.test.scheme := by rw [T.scheme_eq]; infer_instance
  obtain ⟨P, hP⟩ := D.separated T.test.scheme T.test.map V W
  have : IsAffine P.scheme := isAffine_of_isAffineHom (relativeDiagonalMap
    ((D.family T.test.scheme T.test.map).identification.hom ≫
      pullback.snd (sheafMap D.f) T.test.map) P)
  exact IsAffine.of_isIso (fibreIso (fib V W) P).hom

private theorem prod_affine (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
    [HasBinaryProducts (EtaleChart (familySpace D T.test))]
    (V W : EtaleChart (familySpace D T.test)) (hV : IsAffine V.scheme) (hW : IsAffine W.scheme) :
    IsAffine (V ⨯ W).scheme := by
  have : IsAffine ((chartForget _).obj (prodChart V W)) := fib_affine D T V W hV hW
  let e := (limit.isLimit (pair V W)).conePointUniqueUpToIso (prodIsLimit V W)
  have h2 : IsAffine ((chartForget _).obj (BinaryFan.mk (prodFst V W) (prodSnd V W)).pt) := this
  exact IsAffine.of_isIso ((chartForget _).mapIso e).hom

end AllPerfectTestsYoneda.Products

end

section
namespace AllPerfectTestsYoneda.Products
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

private theorem section_isPullback {Q U : Scheme.{u}} (p : Q ⟶ U) (s : U ⟶ Q) (h : s ≫ p = 𝟙 U) :
    IsPullback s s (pullback.diagonal p)
      (pullback.lift (𝟙 Q) (p ≫ s) (by rw [Category.id_comp, Category.assoc, h,
          Category.comp_id])) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk ?_ (fun c => c.fst ≫ p) ?_ ?_ ?_)
  · apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullback.diagonal_snd, pullback.lift_snd, Category.comp_id]
      rw [← Category.assoc, h, Category.id_comp]
  · intro c
    have h1 := congrArg (· ≫ pullback.fst p p) c.condition
    have h2 := congrArg (· ≫ pullback.snd p p) c.condition
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, pullback.lift_fst,
      pullback.lift_snd, Category.comp_id] at h1 h2
    calc (c.fst ≫ p) ≫ s = c.snd ≫ p ≫ s := by simp only [Category.assoc, h1]
      _ = c.fst := h2.symm
  · intro c
    have h1 := congrArg (· ≫ pullback.fst p p) c.condition
    have h2 := congrArg (· ≫ pullback.snd p p) c.condition
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, pullback.lift_fst,
      pullback.lift_snd, Category.comp_id] at h1 h2
    calc (c.fst ≫ p) ≫ s = c.snd ≫ p ≫ s := by simp only [Category.assoc, h1]
      _ = c.fst := h2.symm
      _ = c.snd := h1
  · intro c m hm _
    rw [← hm]; simp only [Category.assoc, h, Category.comp_id]

private theorem section_isOpenImmersion {Q U : Scheme.{u}} (p : Q ⟶ U) [Etale p] (s : U ⟶ Q)
    (h : s ≫ p = 𝟙 U) : IsOpenImmersion s :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (section_isPullback p s h)
    inferInstance

end AllPerfectTestsYoneda.Products

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda.Products
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
universe u

variable {X : SourceSpace.{u}}

private theorem etaleFst' {U V : EtaleChart X} (W : SchemeFibreModel U.map V.map) : Etale W.fst :=
    by
  obtain ⟨W', h⟩ := V.etale U.scheme U.map
  let := W.comparison_iso
  let := W'.comparison_iso
  let e := asIso W.comparison ≪≫ pullbackSymmetry U.map V.map ≪≫ (asIso W'.comparison).symm
  let a := represented.preimageIso e
  have ha : a.hom ≫ W'.snd = W.fst := by
    apply represented.map_injective
    rw [Functor.map_comp, show represented.map a.hom = e.hom from represented.map_preimage _,
      show represented.map W'.snd = W'.comparison ≫ pullback.snd V.map U.map from
        (pullback.lift_snd ..).symm]
    simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id_assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst ..
  rw [← ha]
  infer_instance

end AllPerfectTestsYoneda.Products

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda.Products
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u

section

variable {X : SourceSpace.{u}}

private theorem repExt' {B : Scheme.{u}} {F : FppfSheaf.{u}} (a b : represented.obj B ⟶ F)
    (h : a.hom.app (op B) (ULift.up (𝟙 B)) = b.hom.app (op B) (ULift.up (𝟙 B))) : a = b := by
  apply Sheaf.hom_ext
  ext ⟨Z⟩ ⟨f⟩
  have ha := ConcreteCategory.congr_hom (a.hom.naturality f.op)
    (show (represented.obj B).obj.obj (op B) from ULift.up (𝟙 B))
  have hb := ConcreteCategory.congr_hom (b.hom.naturality f.op)
    (show (represented.obj B).obj.obj (op B) from ULift.up (𝟙 B))
  simp only [ConcreteCategory.comp_apply, h] at ha hb
  change a.hom.app (op Z) (ULift.up f) = b.hom.app (op Z) (ULift.up f)
  have he : (represented.obj B).obj.map f.op (ULift.up (𝟙 B)) = ULift.up f :=
    congrArg ULift.up (Category.comp_id f)
  rw [← he, ha, hb]

private theorem surj' {U V : EtaleChart X} [Epi U.map] (W : SchemeFibreModel U.map V.map) :
    Function.Surjective W.snd := by
  have := (Sheaf.isLocallySurjective_iff_epi U.map).mpr inferInstance
  let s := V.map.hom.app (op V.scheme) (ULift.up (𝟙 V.scheme))
  have hs := Presheaf.imageSieve_mem Scheme.fppfTopology U.map.hom (U := op V.scheme) s
  have le : Scheme.fppfTopology ≤ Scheme.grothendieckTopology @Flat := by
    apply Precoverage.toGrothendieck_mono
    rw [Scheme.fppfPrecoverage_eq_inf]
    exact inf_le_left
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology (le _ hs)
  intro x
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  obtain ⟨⟨a⟩, ha⟩ := h𝒰 _ _ (Presieve.ofArrows.mk i)
  have h : represented.map a ≫ U.map = represented.map (𝒰.f i) ≫ V.map := by
    apply repExt'
    change U.map.hom.app _ (ULift.up (𝟙 _ ≫ a)) = V.map.hom.app _ (ULift.up (𝟙 _ ≫ 𝒰.f i))
    have e := ConcreteCategory.congr_hom (V.map.hom.naturality (𝒰.f i).op)
      (show (represented.obj V.scheme).obj.obj (op V.scheme) from ULift.up (𝟙 V.scheme))
    change V.map.hom.app _ (ULift.up (𝒰.f i ≫ 𝟙 _)) = X.sheaf.obj.map (𝒰.f i).op s at e
    rw [Category.id_comp, Category.id_comp]
    rw [Category.comp_id] at e
    exact ha.trans e.symm
  let := W.comparison_iso
  let g := pullback.lift (represented.map a) (represented.map (𝒰.f i)) h ≫ inv W.comparison
  have e : represented.preimage g ≫ W.snd = 𝒰.f i := by
    apply represented.map_injective
    rw [Functor.map_comp, represented.map_preimage,
      show represented.map W.snd = W.comparison ≫ pullback.snd U.map V.map from
        (pullback.lift_snd ..).symm]
    simp only [g, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_snd]
  exact ⟨(represented.preimage g) y, congrArg (fun f : 𝒰.X i ⟶ V.scheme => f y) e⟩

/-- Swap a fibre model. -/
private def swapModel {F : FppfSheaf.{u}} {U V : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P : SchemeFibreModel a b) :
    SchemeFibreModel b a where
  scheme := P.scheme
  fst := P.snd
  snd := P.fst
  commutes := P.commutes.symm
  comparison_iso := by
    have := P.comparison_iso
    have e : SchemeFibreSquare.comparison ⟨P.scheme, P.snd, P.fst, P.commutes.symm⟩ =
        P.toSchemeFibreSquare.comparison ≫ (pullbackSymmetry a b).hom := by
      apply pullback.hom_ext <;> simp [SchemeFibreSquare.comparison]
    rw [e]; infer_instance

private theorem fst_surj {W U : EtaleChart X} [Epi U.map] (P : SchemeFibreModel W.map U.map) :
    Function.Surjective P.fst :=
  surj' (swapModel P)

end

section

variable {X : SourceSpace.{u}}

private theorem prodFst_surj [HasBinaryProducts (EtaleChart X)] (W U : EtaleChart X) [Epi U.map] :
    Function.Surjective (prod.fst : W ⨯ U ⟶ W).schemeMap := by
  let e := (limit.isLimit (pair W U)).conePointUniqueUpToIso (prodIsLimit W U)
  have he : (prod.fst : W ⨯ U ⟶ W) = e.hom ≫ prodFst W U :=
    ((limit.isLimit (pair W U)).conePointUniqueUpToIso_hom_comp (prodIsLimit W U)
      ⟨WalkingPair.left⟩).symm
  have hi : IsIso ((chartForget X).map e.hom) := inferInstance
  rw [he]
  change Function.Surjective ((chartForget X).map e.hom ≫ (fib W U).fst)
  rw [Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (fst_surj (fib W U)).comp ((chartForget X).mapIso e).hom.homeomorph.surjective

private theorem cover_mem [HasBinaryProducts (EtaleChart X)] (W U : EtaleChart X) [Epi U.map] :
    Sieve.generate (Presieve.singleton (prod.fst : W ⨯ U ⟶ W)) ∈ smallEtaleTopology X W := by
  apply Functor.le_inducedTopology_iff.2 (preEtaleSite_space X).isContinuous W
  rw [PreEtaleSite.mem_topology]
  intro x
  obtain ⟨y, hy⟩ := prodFst_surj W U x
  exact ⟨W ⨯ U, prod.fst, ⟨_, 𝟙 _, prod.fst, Presieve.singleton_self _, Category.id_comp _⟩,
    y, hy⟩

end

end AllPerfectTestsYoneda.Products

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda.Products
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
universe u

variable {X : SourceSpace.{u}}

/-- The pair map of two chart maps into the fibre square. -/
private def pairMap {W U : EtaleChart X} (x y : W ⟶ U) : W.scheme ⟶ (fib U U).scheme :=
  represented.preimage ((SchemeFibreModel.isPullback (fib U U)).lift (represented.map x.schemeMap)
    (represented.map y.schemeMap) (by rw [x.commutes, y.commutes]))

private theorem pairMap_fst {W U : EtaleChart X} (x y : W ⟶ U) : pairMap x y ≫ (fib U U).fst =
    x.schemeMap := by
  apply represented.map_injective
  rw [Functor.map_comp, pairMap, Functor.map_preimage, IsPullback.lift_fst]

private theorem pairMap_snd {W U : EtaleChart X} (x y : W ⟶ U) : pairMap x y ≫ (fib U U).snd =
    y.schemeMap := by
  apply represented.map_injective
  rw [Functor.map_comp, pairMap, Functor.map_preimage, IsPullback.lift_snd]

/-- The diagonal of a chart over the space. -/
private def diagMap (U : EtaleChart X) : U.scheme ⟶ (fib U U).scheme := pairMap (𝟙 U) (𝟙 U)

private theorem diagMap_fst (U : EtaleChart X) : diagMap U ≫ (fib U U).fst = 𝟙 _ := pairMap_fst _ _

private theorem diagMap_snd (U : EtaleChart X) : diagMap U ≫ (fib U U).snd = 𝟙 _ := pairMap_snd _ _

private instance diagMap_openImm (U : EtaleChart X) : IsOpenImmersion (diagMap U) := by
  have := etaleFst' (fib U U)
  exact section_isOpenImmersion _ _ (diagMap_fst U)

private theorem fib_hom_ext {U : EtaleChart X} {Z : Scheme.{u}} (a b : Z ⟶ (fib U U).scheme)
    (h1 : a ≫ (fib U U).fst = b ≫ (fib U U).fst) (h2 : a ≫ (fib U U).snd = b ≫ (fib U U).snd) :
    a = b := by
  apply represented.map_injective
  apply (SchemeFibreModel.isPullback (fib U U)).hom_ext
  · rw [← Functor.map_comp, ← Functor.map_comp, h1]
  · rw [← Functor.map_comp, ← Functor.map_comp, h2]

private theorem eq_iff_range {W U : EtaleChart X} (x y : W ⟶ U) (Z : Scheme.{u}) (g : Z ⟶
    W.scheme) :
    g ≫ x.schemeMap = g ≫ y.schemeMap ↔
      Set.range (g ≫ pairMap x y) ⊆ Set.range (diagMap U) := by
  constructor
  · intro h
    have e : g ≫ pairMap x y = (g ≫ x.schemeMap) ≫ diagMap U := by
      apply fib_hom_ext
      · rw [Category.assoc, pairMap_fst, Category.assoc, diagMap_fst, Category.comp_id]
      · rw [Category.assoc, pairMap_snd, Category.assoc, diagMap_snd, Category.comp_id, h]
    rw [e]
    rintro _ ⟨z, rfl⟩
    exact ⟨_, rfl⟩
  · intro h
    have hl := IsOpenImmersion.lift_fac (diagMap U) (g ≫ pairMap x y) h
    have h1 := congrArg (· ≫ (fib U U).fst) hl
    have h2 := congrArg (· ≫ (fib U U).snd) hl
    simp only [Category.assoc, diagMap_fst, diagMap_snd, pairMap_fst, pairMap_snd,
      Category.comp_id] at h1 h2
    rw [← h1, ← h2]

end AllPerfectTestsYoneda.Products

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda.Products
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u

private theorem fibreIso_fst {F : FppfSheaf.{u}} {U V : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P Q : SchemeFibreModel a b) :
    (fibreIso P Q).hom ≫ Q.fst = P.fst := by
  apply represented.map_injective
  have := P.comparison_iso
  have := Q.comparison_iso
  rw [Functor.map_comp, fibreIso, Functor.preimageIso_hom, Functor.map_preimage]
  rw [show represented.map Q.fst = Q.toSchemeFibreSquare.comparison ≫ pullback.fst a b from
    (pullback.lift_fst ..).symm]
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id_assoc]
  exact pullback.lift_fst ..

private theorem fibreIso_snd {F : FppfSheaf.{u}} {U V : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P Q : SchemeFibreModel a b) :
    (fibreIso P Q).hom ≫ Q.snd = P.snd := by
  apply represented.map_injective
  have := P.comparison_iso
  have := Q.comparison_iso
  rw [Functor.map_comp, fibreIso, Functor.preimageIso_hom, Functor.map_preimage]
  rw [show represented.map Q.snd = Q.toSchemeFibreSquare.comparison ≫ pullback.snd a b from
    (pullback.lift_snd ..).symm]
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id_assoc]
  exact pullback.lift_snd ..

private theorem diag_closed (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
    (U : EtaleChart (familySpace D T.test)) (hU : IsAffine U.scheme) :
    IsClosed (Set.range (diagMap U)) := by
  have : IsAffine T.test.scheme := by rw [T.scheme_eq]; infer_instance
  obtain ⟨P, hP⟩ := D.separated T.test.scheme T.test.map U U
  let π := (D.family T.test.scheme T.test.map).identification.hom ≫
      pullback.snd (sheafMap D.f) T.test.map
  let rel := relativeDiagonalMap π P
  let i := (fibreIso (fib U U) P).hom ≫ rel
  have hc : diagMap U ≫ i = pullback.diagonal (chartStructuralMap π U) := by
    apply pullback.hom_ext
    · simp only [i, rel, relativeDiagonalMap, Category.assoc, pullback.lift_fst,
        pullback.diagonal_fst, fibreIso_fst, diagMap_fst]
    · simp only [i, rel, relativeDiagonalMap, Category.assoc, pullback.lift_snd,
        pullback.diagonal_snd, fibreIso_snd, diagMap_snd]
  have hcl : IsClosed (Set.range (diagMap U ≫ i)) := by
    rw [hc]; exact (pullback.diagonal (chartStructuralMap π U)).isClosedEmbedding.isClosed_range
  have hinj : Function.Injective i := by
    have : IsClosedImmersion rel := hP
    exact ((fibreIso (fib U U) P).hom ≫ rel).isEmbedding.injective
  have : Set.range (diagMap U) = i ⁻¹' Set.range (diagMap U ≫ i) := by
    ext q
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, hinj (by rw [← hu]; rfl)⟩
  rw [this]
  exact hcl.preimage i.continuous

end AllPerfectTestsYoneda.Products

end

section
namespace AllPerfectTestsYoneda.Products
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u

/-- A clopen set carries a global idempotent equal to `1` on it and `0` off it. -/
private theorem clopen_section (W : Scheme.{u}) (C : Set W) (hC : IsClopen C) :
    ∃ e : Γ(W, ⊤), e * e = e ∧
      W.presheaf.map (homOfLE le_top : (⟨C, hC.isOpen⟩ : W.Opens) ⟶ ⊤).op e = 1 ∧
      W.presheaf.map (homOfLE le_top : (⟨Cᶜ, hC.isClosed.isOpen_compl⟩ : W.Opens) ⟶ ⊤).op e = 0 :=
          by
  let U₁ : W.Opens := ⟨C, hC.isOpen⟩
  let U₂ : W.Opens := ⟨Cᶜ, hC.isClosed.isOpen_compl⟩
  have hbot : U₁ ⊓ U₂ = ⊥ := by
    ext x; simp [U₁, U₂]
  have hsub : Subsingleton Γ(W, U₁ ⊓ U₂) := by
    rw [hbot]; infer_instance
  have htop : U₁ ⊔ U₂ = ⊤ := by
    ext x; simp [U₁, U₂]
  let i := TopCat.Sheaf.objSupIsoProdEqLocus W.sheaf U₁ U₂
  let v : RingHom.eqLocus
      (RingHom.comp (W.sheaf.obj.map (homOfLE inf_le_left : U₁ ⊓ U₂ ⟶ U₁).op).hom
        (RingHom.fst (W.sheaf.obj.obj <| op U₁) (W.sheaf.obj.obj <| op U₂)))
      (RingHom.comp (W.sheaf.obj.map (homOfLE inf_le_right : U₁ ⊓ U₂ ⟶ U₂).op).hom
        (RingHom.snd (W.sheaf.obj.obj <| op U₁) (W.sheaf.obj.obj <| op U₂))) :=
    ⟨((1 : Γ(W, U₁)), (0 : Γ(W, U₂))), @Subsingleton.elim _ hsub _ _⟩
  let e' : Γ(W, U₁ ⊔ U₂) := i.inv v
  refine ⟨W.presheaf.map (eqToHom htop.symm).op e', ?_, ?_, ?_⟩
  · rw [← map_mul]
    congr 1
    change i.inv.hom v * i.inv.hom v = i.inv.hom v
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    simp [v]
  · rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
    exact W.sheaf.objSupIsoProdEqLocus_inv_fst U₁ U₂ v
  · rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
    exact W.sheaf.objSupIsoProdEqLocus_inv_snd U₁ U₂ v

private theorem clopen_idem' (W : Scheme.{u}) (C : Set W) (hC : IsClopen C) :
    ∃ e : Γ(W, ⊤), e * e = e ∧ ∀ (Z : Scheme.{u}) (g : Z ⟶ W),
      (Scheme.Γ.map g.op).hom e = 1 ↔ Set.range g ⊆ C := by
  obtain ⟨e, he, h1, h0⟩ := clopen_section W C hC
  refine ⟨e, he, fun Z g => ?_⟩
  have g1 : ∀ w (hw : w ∈ C), W.presheaf.germ ⊤ w trivial e = 1 := fun w hw => by
    rw [← TopCat.Presheaf.germ_res_apply W.presheaf
      (homOfLE le_top : (⟨C, hC.isOpen⟩ : W.Opens) ⟶ ⊤) w hw, h1, map_one]
  have g0 : ∀ w (hw : w ∉ C), W.presheaf.germ ⊤ w trivial e = 0 := fun w hw => by
    rw [← TopCat.Presheaf.germ_res_apply W.presheaf
      (homOfLE le_top : (⟨Cᶜ, hC.isClosed.isOpen_compl⟩ : W.Opens) ⟶ ⊤) w hw, h0, map_zero]
  have key : ∀ z, Z.presheaf.germ ⊤ z trivial ((Scheme.Γ.map g.op).hom e) =
      g.stalkMap z (W.presheaf.germ ⊤ (g z) trivial e) := fun z =>
    (Scheme.Hom.germ_stalkMap_apply g ⊤ z trivial e).symm
  have m1 : ∀ z, (Z.presheaf.germ ⊤ z trivial).hom 1 = 1 := fun z =>
    map_one (Z.presheaf.germ ⊤ z trivial).hom
  constructor
  · intro h
    rintro _ ⟨z, rfl⟩
    by_contra hz
    have := key z
    rw [g0 _ hz, h, map_zero] at this
    exact one_ne_zero ((m1 z).symm.trans this)
  · intro hr
    apply TopCat.Presheaf.section_ext Z.sheaf ⊤
    intro z _
    change Z.presheaf.germ ⊤ z trivial _ = Z.presheaf.germ ⊤ z trivial _
    rw [key, g1 _ (hr ⟨z, rfl⟩), map_one]
    exact (m1 z).symm

end AllPerfectTestsYoneda.Products

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda.Products
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
universe u

private theorem diag (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
    (U : EtaleChart (familySpace D T.test)) (hU : IsAffine U.scheme)
    (W : EtaleChart (familySpace D T.test)) (x y : W ⟶ U) :
    ∃ e : Γ((chartForget _).obj W, ⊤), e * e = e ∧
      ∀ (Z : Scheme.{u}) (g : Z ⟶ (chartForget _).obj W),
        (Scheme.Γ.map g.op).hom e = 1 ↔
          g ≫ (chartForget _).map x = g ≫ (chartForget _).map y := by
  have hC : IsClopen (pairMap x y ⁻¹' Set.range (diagMap U)) :=
    ⟨(diag_closed D T U hU).preimage (pairMap x y).continuous,
      (diagMap U).isOpenEmbedding.isOpen_range.preimage (pairMap x y).continuous⟩
  obtain ⟨e, he, hg⟩ := clopen_idem' W.scheme _ hC
  refine ⟨e, he, fun Z g => (hg Z g).trans ?_⟩
  refine Iff.trans ?_ (eq_iff_range x y Z g).symm
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.image_subset_iff]

private theorem spaceFacts' (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D) :
    SpaceFacts (familySpace D T.test) := by
  have hP : HasBinaryProducts (EtaleChart (familySpace D T.test)) := hasProd
  have : IsAffine T.test.scheme := by rw [T.scheme_eq]; infer_instance
  obtain ⟨U, hU, hE⟩ := D.quasiCompact T.test.scheme T.test.map
  refine ⟨hP, fun V hV W hW => prod_affine D T V W hV hW, U, hU,
    fun W => cover_mem W U, fun W x y => diag D T U hU W x y⟩

end AllPerfectTestsYoneda.Products

end

section
set_option backward.isDefEq.respectTransparency false
namespace AllPerfectTestsYoneda
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations DerivedCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] hasCoproduct_modules hasCoproduct_modX

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)

private theorem geometricInput (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
    [IsGrothendieckAbelian.{u} (Modules (familySpace D T.test))] :
    GeometricInput O L J R (familySpace D T.test) := by
  let X := familySpace D T.test
  have hs := etaleSite_space X
  have hGA : IsGrothendieckAbelian.{u} (SheafOfModules.{u}
      (strSheaf (chartForget X) (SiteSource.isSheaf (X := X)))) :=
    inferInstanceAs (IsGrothendieckAbelian.{u} (Modules X))
  have hcl : QCClosure (BCX (X := X)) := qcClosure_BC hs
  have hfacts := Products.spaceFacts' D T
  have := hfacts.hasProd
  obtain ⟨U, hU, hcov, hdiag⟩ := hfacts.cover
  have hres := exists_affineResolution (h𝒪 := SiteSource.isSheaf (X := X)) hs hfacts.aff hU hcov
      hdiag
  have hiso : (BCX (X := X)).IsClosedUnderIsomorphisms := hcl.iso
  have hloc := res_localizing_homology (𝒬 := BCX (X := X)) hcl.iso hcl.ker hcl.coker hcl.ext
    (fun I G hG => (BC_sigma hs I G hG).1)
  have hiff (K : CochainComplex (Modules X) ℤ) :
      IsSourceQuasiCoherent O L J R (DerivedCategory.Q.obj K) ↔ ∀ n : ℤ, BCX (K.homology n) := by
    rw [local_qcoh_iff]
    exact forall_congr' fun n =>
      (BCX (X := X)).prop_iff_of_iso ((homologyFunctorFactors (Modules X) n).app K)
  refine ⟨?_, perfP_shift' O L J R, ?_⟩
  · simpa only [hiff] using hloc
  · intro P hP I K hK f
    have hgood : Good (BCX (X := X)) (DerivedCategory.Q.obj P) := res_good_of_resolution hres _
      (fun V => (prodPush_good_prodPush O L J R hfacts.aff _ hP.2 V).1)
      (fun V => (prodPush_good_prodPush O L J R hfacts.aff _ hP.2 V).2)
    obtain ⟨N, hN⟩ := hgood.bound
    obtain ⟨b, hb⟩ := isLE_perfect' O L J R (exists_epi_affineSourceChart R D T) _ hP.2
    have hiso' : (BC (sch := chartForget X) (h𝒪 := SiteSource.isSheaf (X :=
        X))).IsClosedUnderIsomorphisms :=
      hiso
    exact exists_finset_factor (acyclicFamily (h𝒪 := SiteSource.isSheaf (X := X)) hs)
      (fun I G hG => (BC_sigma hs I G hG).1) _ N b hb hN hgood.compact I K
      (fun a n => (hiff (K a)).1 (hK a) n) f

end AllPerfectTestsYoneda

end
public section

namespace WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted

open _root_.CategoryTheory _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels

universe u

attribute [local instance] HasDerivedCategory.standard

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
  (S : ScalarLinearitySource T.ring (affineProperProjection D T))

variable (U : RestrictionModel (perfectIntoQCoh O L J R S))
  (Q : CofibrantReplacement (qcohDGCategory O L J R S))

variable (P : YonedaReplacementDiagram O L J R S U Q)

/-- Essential surjectivity of the derived Yoneda functor onto the modules with `u`-small
cohomology; with `native_all_perfect_tests_rhom_comparison` (full faithfulness) this is the
all-perfect-test derived Yoneda equivalence onto those modules. The whole module category over
`LargeScalar A` is not reached: it contains `u+1`-large modules (`HasSmallCohomology`). -/
theorem native_all_perfect_tests_yoneda_small_essential_image
    (M : DGDerivedModules (LargeScalar T.ring) (perfectDGCategory O L J R S))
    (_hM : HasSmallCohomology O L J R S M) :
  ∃ x : Q.category, Nonempty (DGHomotopyCategory.of (LargeScalar T.ring) (P.functor.obj x) ≅
    DGHomotopyCategory.of (LargeScalar T.ring) M) := by
  obtain ⟨B, _⟩ := exists_epi_affineSourceChart R D T
  have := (grothendieckOfEpiChart R B.chart).2
  obtain ⟨ι, rep, hrep⟩ := AllPerfectTestsYoneda.representatives_perf O L J R D T S
  exact AllPerfectTestsYoneda.exists_iso_of_geometricInput O L J R S
      (AllPerfectTestsYoneda.geometricInput O L J R D T) rep hrep
    U Q P M _hM

end WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted
