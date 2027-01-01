/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport
import MathlibExt.AlgebraicGeometry.DGFrameCoefficientConstructions
import MathlibExt.AlgebraicGeometry.DGFrameEndpointUnits
import MathlibExt.AlgebraicGeometry.DGFrameSimplexModule
import MathlibExt.CategoryTheory.CofibrantDGModuleScalarExtension
import MathlibExt.CategoryTheory.EnrichedDGModuleRestriction

/-!
# Ordinary realization on faces of a simplex

Uncurry each simplex and take its projective replacement. Restriction identifies its
values at the vertices, and each vertex restricts the same induction unit.

For a face inclusion, lift the augmentation of its cofibrant replacement through
the restricted augmentation of the ambient simplex. The adjunction for induction
sends the lift followed by the ambient unit to a map between induced modules.
At each vertex this map compares the two spans that define the realized legs.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DGFrameAllSimplexUnits
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open MathlibExt.AlgebraicGeometry.ProperOrdinaryGlueableRealization
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open scoped Simplicial

namespace MathlibExt.AlgebraicGeometry.RealizationFaceTriangles

universe u
variable {k : Type u} [CommRing k]
variable {A B C D : DGCat k}

/-- Apply `tensorWithIdentity` to the opposite of the source map. -/
private def envelopeMap (D : DGCat k) (f : A ⟶ B) : enveloping A D ⟶ enveloping B D :=
  tensorWithIdentity (EnrichedFunctor.op (V := Cochains k) f) D.carrier

private theorem envelopeMap_eq (f : A ⟶ B)
    (m : TensorMapModel (A := oppositeCategory A) (B := oppositeCategory B)
      (EnrichedFunctor.op (V := Cochains k) f) (𝟙 D)) :
    m.functor = envelopeMap D f := by
  apply EnrichedFunctor.ext (Cochains k) (fun x => m.object_eq x)
  exact m.map_eq

private theorem envelopeMap_comp (D : DGCat k) (f : A ⟶ B) (g : B ⟶ C) :
    envelopeMap D f ≫ envelopeMap D g = envelopeMap D (f ≫ g) := by
  refine EnrichedFunctor.ext (Cochains k) (fun _ => rfl) ?_
  intro x y
  change ((f.map y.1.unop x.1.unop ⊗ₘ 𝟙 (x.2 ⟶[Cochains k] y.2)) ≫
    (g.map _ _ ⊗ₘ 𝟙 _)) ≫ 𝟙 _ = (f.map _ _ ≫ g.map _ _) ⊗ₘ 𝟙 _
  rw [Category.comp_id, tensorHom_comp_tensorHom, Category.id_comp]

private theorem component_cast {X Y : Cochains k} (e : X = Y) {i : ℤ}
    {x : X.X i} {y : Y.X i} (h : HEq x y) : ((eqToHom e).f i).hom x = y := by
  subst Y
  exact eq_of_heq h

/-- Apply `HomologicalComplex.mapBifunctor.hom_ext` in each degree and
`ModuleCat.MonoidalCategory.tensor_ext` on each summand. -/
private theorem tensor_ext {X Y Z : Cochains k} {f g : X ⊗ Y ⟶ Z}
    (e : ∀ p q r (h : p + q = r) (a : X.X p) (b : Y.X q),
      (f.f r).hom ((X.ιTensorObj Y p q r h).hom (TensorProduct.tmul k a b)) =
      (g.f r).hom ((X.ιTensorObj Y p q r h).hom (TensorProduct.tmul k a b))) : f = g := by
  ext1 r
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q (h : p + q = r) =>
    ModuleCat.MonoidalCategory.tensor_ext fun a b => e p q r h a b

-- The value and action normalizations determine the whole module. This applies
-- even when the two uncurrying models were chosen independently.
private theorem uncurried_restrict (f : A ⟶ B) {M : Bimodule k B D}
    {N : Bimodule k A D} (U : EnvelopingModuleModel N) (V : EnvelopingModuleModel M)
    (t : N = ⟨f.comp (Cochains k) M.toEnrichedFunctor⟩) :
    U.module = restrictModule (envelopeMap D f) V.module := by
  subst N
  have hobj (x : (enveloping A D)ᵒᵖ) : U.module.toEnrichedFunctor.obj x =
      (restrictModule (envelopeMap D f) V.module).toEnrichedFunctor.obj x :=
    (U.value_eq x.unop.1.unop (op x.unop.2)).trans
      (V.value_eq (f.obj x.unop.1.unop) (op x.unop.2)).symm
  refine DGFunctor.ext_iff.mpr ?_
  refine EnrichedFunctor.ext (Cochains k) hobj ?_
  rintro ⟨⟨⟨x⟩, y⟩⟩ ⟨⟨⟨x'⟩, y'⟩⟩
  refine tensor_ext (X := dgHomComplex k x x') (Y := dgHomComplex k (op y) (op y')) ?_
  intro p q r h a b
  have e := U.action_eq x x' (op y) (op y') p q r a b h
  have v := V.action_eq (f.obj x) (f.obj x') (op y) (op y') p q r (f.dgMap p a) b h
  have w := HomologicalComplex.ι_tensorHom_apply (f.map x x') (𝟙 (dgHomComplex k (op y) (op y')))
    p q r h a b
  have z := congrArg (V.module.toEnrichedFunctor.dgMap
    (X := moduleIndex B D (f.obj x) (op y)) (Y := moduleIndex B D (f.obj x') (op y')) r) w
  rw [EnrichedFunctor.comp_dgMap] at e
  simp only [EnrichedFunctor.dgMap_apply] at e v z
  exact component_cast _ (e.trans (v.symm.trans (heq_of_eq z.symm)))

variable {f : A ⟶ B}

-- Retain the given enriched restriction on closed degree-zero maps.
private def pull (R : RestrictionModel f) : RightModule k B ⥤ RightModule k A where
  obj := R.functor.obj
  map := restrictNativeModuleMap R
  map_id X := by
    apply (DGFunctor.homEquivDGCycles k _ _).injective
    apply Subtype.ext
    unfold restrictNativeModuleMap
    simp only [Equiv.apply_symm_apply, DGFunctor.homEquivDGCycles_id, EnrichedFunctor.dgMap_dgId]
  map_comp a b := by
    apply (DGFunctor.homEquivDGCycles k _ _).injective
    apply Subtype.ext
    unfold restrictNativeModuleMap
    simp only [Equiv.apply_symm_apply, DGFunctor.homEquivDGCycles_comp, dgCompZero_def,
      EnrichedFunctor.dgMap_dgComp]

open CochainComplex.HomComplex

/-- Use `DGNatTrans.ext_dgApp` and `Cochain.ext₀` for modules over a commutative ring. -/
private theorem module_ext {M N : RightModule k A} {a b : M ⟶ N}
    (h : ∀ x, moduleComponent a x = moduleComponent b x) : a = b := by
  apply DGNatTrans.ext_dgApp
  intro x
  apply Cochain.ext₀
  intro i
  exact congrArg (fun z => z.f i) (h x)

private theorem cast_cochain {X Y X' Y' : Cochains k} (e : X = X') (d : Y = Y')
    {a : Cochain X Y 0} {b : Cochain X' Y' 0} (h : HEq a b) (i : ℤ) :
    a.v i i (add_zero _) = (eqToHom e).f i ≫ b.v i i (add_zero _) ≫ (eqToHom d.symm).f i := by
  subst X' Y'
  simp [eq_of_heq h]

/-- Extend `restrictModule_value` from objects to evaluation functors using the
component normalization of the restriction model. -/
private theorem eval_pull (R : RestrictionModel f) (x : Aᵒᵖ) :
    pull R ⋙ moduleEvaluationFunctor x =
      moduleEvaluationFunctor (k := k) (op (f.obj x.unop)) := by
  have h (M : RightModule k B) := (congrArg
    (fun V : RightModule k A => V.toEnrichedFunctor.obj x) (R.object_eq M)).trans
      (restrictModule_value f M x)
  refine CategoryTheory.Functor.ext h ?_
  intro M N a
  have he : HEq ((restrictNativeModuleMap R a).dgApp x) (a.dgApp (op (f.obj x.unop))) := by
    rw [DGNatTrans.dgApp_eq_dgClosedHom, DGNatTrans.dgApp_eq_dgClosedHom,
      ← DGFunctor.dgApp_homEquivDGCycles_apply, ← DGFunctor.dgApp_homEquivDGCycles_apply]
    unfold restrictNativeModuleMap
    rw [Equiv.apply_symm_apply]
    exact R.component_eq M N _ _ _
  ext1 i
  exact cast_cochain (h M) (h N) he i

private theorem pull_ext {H K : RightModule k B ⥤ RightModule k A}
    (h : ∀ M, H.obj M = K.obj M)
    (e : ∀ x, H ⋙ moduleEvaluationFunctor x = K ⋙ moduleEvaluationFunctor x) : H = K := by
  refine CategoryTheory.Functor.ext h ?_
  intro M N a
  apply module_ext
  intro x
  change _ = (moduleEvaluationFunctor x).map _
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom (e x) a

private theorem pull_comp {g : B ⟶ C} {h : A ⟶ C}
    (R : RestrictionModel f) (S : RestrictionModel g) (U : RestrictionModel h)
    (e : f ≫ g = h) : pull S ⋙ pull R = pull U := by
  subst h
  apply pull_ext
  · intro M
    change R.functor.obj (S.functor.obj M) = U.functor.obj M
    rw [R.object_eq, S.object_eq, U.object_eq]
    exact DGFunctor.ext_iff.mpr rfl
  · intro x
    rw [Functor.assoc, eval_pull, eval_pull, eval_pull]
    rfl

private theorem pull_id {g : B ⟶ A} (R : RestrictionModel f) (S : RestrictionModel g)
    (e : f ≫ g = 𝟙 A) : pull S ⋙ pull R = 𝟭 _ := by
  apply pull_ext
  · intro M
    change R.functor.obj (S.functor.obj M) = M
    rw [R.object_eq, S.object_eq]
    change restrictModule (f ≫ g) M = M
    rw [e]
    exact congrArg DGFunctor.mk (EnrichedFunctor.id_comp M.toEnrichedFunctor)
  · intro x
    rw [Functor.assoc, eval_pull, eval_pull]
    exact congrArg (fun p : A ⟶ A => moduleEvaluationFunctor (k := k) (op (p.obj x.unop))) e

private theorem pull_trivial (R : RestrictionModel f) {M N : RightModule k B} (a : M ⟶ N)
    (h : IsModuleTrivialFibration a) : IsModuleTrivialFibration ((pull R).map a) := by
  intro x
  change QuasiIso ((pull R ⋙ moduleEvaluationFunctor x).map a) ∧
    ∀ i, Function.Surjective (((pull R ⋙ moduleEvaluationFunctor x).map a).f i)
  rw [eval_pull]
  exact h _

private theorem identity_hom {g : B ⟶ A} {e : f ≫ g = 𝟙 A}
    {R : RestrictionModel f} {S : RestrictionModel g}
    (I : RestrictionCompositeIdentity f g e R S) (M : RightModule k A) :
    (I.iso M).hom = eqToHom (Functor.congr_obj (pull_id R S e) M) := by
  apply module_ext
  intro x
  rw [I.component_eq]
  exact (eqToHom_map (moduleEvaluationFunctor x) _).symm

private def unitMap {R : RestrictionModel f} (E : ExtensionModel f R)
    (M : DGDerivedModules k A) : M.obj ⟶ (pull R).obj (E.functor.obj M).obj :=
  (DGFunctor.homEquivDGCycles k _ _).symm
    ⟨E.unit M, (mem_dgCycles k).mpr (E.unit_closed M)⟩

-- The inverse Hom isomorphism preserves closed elements. Its degree-zero
-- formula recovers the desired factorization through the actual unit.
private theorem exists_mate {R : RestrictionModel f} (E : ExtensionModel f R)
    (M : DGDerivedModules k A) (V : RightModule k B) (w : M.obj ⟶ (pull R).obj V) :
    ∃ b : (E.functor.obj M).obj ⟶ V, unitMap E M ≫ (pull R).map b = w := by
  let t := DGFunctor.homEquivDGCycles k M.obj (R.functor.obj V) w
  let u := ((E.homIso M V).inv.f 0).hom t.val
  have hu : u ∈ dgCycles k _ _ := by
    apply (mem_dgCycles k).mpr
    have h := ConcreteCategory.congr_hom ((E.homIso M V).inv.comm 0 1) t.val
    change dgDifferential k 0 u = _ at h
    rw [h]
    change ((E.homIso M V).inv.f 1).hom (dgDifferential k 0 t.val) = _
    rw [(mem_dgCycles k).mp t.property, map_zero]
  refine ⟨(DGFunctor.homEquivDGCycles k _ _).symm ⟨u, hu⟩, ?_⟩
  apply (DGFunctor.homEquivDGCycles k _ _).injective
  apply Subtype.ext
  simp only [unitMap, pull, restrictNativeModuleMap, DGFunctor.homEquivDGCycles_comp,
    dgCompZero_def, Equiv.apply_symm_apply]
  rw [← E.hom_formula]
  exact ConcreteCategory.congr_hom (congrArg (fun z => z.f 0) (E.homIso M V).inv_hom_id) t.val

-- Only one lift is needed for a given face, simultaneously for all its vertices.
private theorem exists_comparison {r : B ⟶ A} {s : C ⟶ A} {g : B ⟶ C}
    {R : RestrictionModel r} {S : RestrictionModel s}
    (E : ExtensionModel r R) (E' : ExtensionModel s S) (H : RestrictionModel g)
    (d : g ≫ s = r) {U : RightModule k B} {V : RightModule k C}
    (e : U = (pull H).obj V) (P : ModuleReplacement U) (Q : ModuleReplacement V) :
    ∃ (l : P.module ⟶ (pull H).obj Q.module)
      (c : (E.functor.obj ⟨P.module, P.cofibrant⟩).obj ⟶
        (E'.functor.obj ⟨Q.module, Q.cofibrant⟩).obj),
      l ≫ (pull H).map Q.augmentation = P.augmentation ≫ eqToHom e ∧
      unitMap E ⟨P.module, P.cofibrant⟩ ≫ (pull R).map c =
        l ≫ (pull H).map (unitMap E' ⟨Q.module, Q.cofibrant⟩) ≫
          eqToHom (Functor.congr_obj (pull_comp H S R d) _) := by
  obtain ⟨l, hl⟩ := P.cofibrant _ _ _ (pull_trivial H Q.augmentation Q.trivialFibration)
    (P.augmentation ≫ eqToHom e)
  obtain ⟨c, hc⟩ := exists_mate E ⟨P.module, P.cofibrant⟩ _
    (l ≫ (pull H).map (unitMap E' ⟨Q.module, Q.cofibrant⟩) ≫
      eqToHom (Functor.congr_obj (pull_comp H S R d) _))
  exact ⟨l, c, hl, hc⟩

section Squares

variable {X Y Z : Type*} [Category X] [Category Y] [Category Z]
    {T : Z ⥤ Y} {J : Y ⥤ X} {K : Z ⥤ X} {P U : Y} {Q V : Z} {W W' : X}

-- Apply the endpoint functor to the lift equation, keeping the given
-- identifications with the two vertex modules.
private theorem augmentation_square (t : T ⋙ J = K)
    {a : P ⟶ U} {b : Q ⟶ V} {l : P ⟶ T.obj Q} {e : U = T.obj V}
    (h : l ≫ T.map b = a ≫ eqToHom e)
    (d : J.obj U = W) (d' : K.obj V = W') (z : W = W') :
    (J.map a ≫ eqToHom d) ≫ eqToHom z =
      (J.map l ≫ eqToHom (Functor.congr_obj t Q)) ≫ K.map b ≫ eqToHom d' := by
  subst K
  have hh := congrArg J.map h
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map] at hh
  simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.assoc,
    eqToHom_trans, ← Category.assoc (J.map l), hh]

private theorem unit_square {R : X ⥤ Y} {S : X ⥤ Z} (t : T ⋙ J = K)
    (u : R ⋙ J = 𝟭 X) (v : S ⋙ K = 𝟭 X) {r : S ⋙ T = R}
    {a : P ⟶ R.obj W} {b : Q ⟶ S.obj W'} {l : P ⟶ T.obj Q} {c : W ⟶ W'}
    (h : a ≫ R.map c = l ≫ T.map b ≫ eqToHom (Functor.congr_obj r W')) :
    (J.map a ≫ eqToHom (Functor.congr_obj u W)) ≫ c =
      (J.map l ≫ eqToHom (Functor.congr_obj t Q)) ≫ K.map b ≫
        eqToHom (Functor.congr_obj v W') := by
  subst K R
  have hh := congrArg J.map h
  rw [Functor.map_comp, Functor.map_comp, eqToHom_refl, Category.comp_id] at hh
  have hc := Functor.congr_hom u c
  simp only [Functor.comp_map, Functor.id_map] at hc
  rw [Functor.comp_map, hc] at hh
  rw [eqToHom_refl, Category.comp_id, Functor.comp_map, ← Category.assoc (J.map l), ← hh]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Squares

section Faces

variable {T : DGCat k} (F : DGFrame k (oppositeCategory T))
    {N : ShuffleAlgebraFunctor k} {S : AffineScalarSystem N}
    (P : StrictPerfectSystem N S) (A₀ : CommAlgCat.{u} k)
    (M : ModuliSimplexModuleSources F P A₀)
    {m n : SimplexCategory} (θ : m ⟶ n)
    (e : ((underivedModuliFunctor F P).obj A₀).obj (op m))
    (s : ((underivedModuliFunctor F P).obj A₀).obj (op n))

/-- Apply `Functor.map_comp` to the face map and the inclusion of a vertex. -/
private theorem face_vertex (h : e = ((underivedModuliFunctor F P).obj A₀).map θ.op s)
    (i : Fin (m.len + 1)) :
    moduliSimplexVertex F P A₀ m e i = moduliSimplexVertex F P A₀ n s (θ.toOrderHom i) := by
  subst e
  unfold moduliSimplexVertex
  exact (ConcreteCategory.congr_hom (((underivedModuliFunctor F P).obj A₀).map_comp
    θ.op (SimplexCategory.const ⦋0⦌ m i).op) s).symm

private theorem face_module (h : e = ((underivedModuliFunctor F P).obj A₀).map θ.op s)
    (U : EnvelopingModuleModel (simplexBimodule F P (ordinaryAlgebras.obj A₀) m e))
    (V : EnvelopingModuleModel (simplexBimodule F P (ordinaryAlgebras.obj A₀) n s)) :
    U.module = restrictModule (envelopeMap (coefficientCategory N (ordinaryAlgebras.obj A₀))
      (F.diagram.map θ)) V.module := by
  subst e
  refine uncurried_restrict (F.diagram.map θ) U V ?_
  let u := P.realization (ordinaryAlgebras.obj A₀)
  let v := perfectToRaw (coefficientCategory N (ordinaryAlgebras.obj A₀))
  have t := EnrichedFunctor.comp_assoc (F.diagram.map θ) s u
  exact congrArg DGFunctor.mk ((congrArg (fun z => z.comp (Cochains k) v) t).trans
    (EnrichedFunctor.comp_assoc (F.diagram.map θ) (s.comp (Cochains k) u) v))

/-- Restriction along a vertex inclusion gives the vertex module, even when the
uncurrying models for the simplex and the vertex were chosen independently. -/
private theorem endpoint_module (i : Fin (n.len + 1))
    (B : SimplexEnvelopeRetraction F (N := N) (ordinaryAlgebras.obj A₀) n)
    (R : RestrictionModel (B.endpoint i).functor)
    (U : EnvelopingModuleModel (vertexBimodule F P (ordinaryAlgebras.obj A₀)
      (moduliSimplexVertex F P A₀ n s i)))
    (V : EnvelopingModuleModel (simplexBimodule F P (ordinaryAlgebras.obj A₀) n s)) :
    R.functor.obj V.module = U.module := by
  rw [R.object_eq, envelopeMap_eq (simplexEndpoint F n i) (B.endpoint i)]
  exact (face_module F P A₀ (SimplexCategory.const ⦋0⦌ n i) _ s rfl U V).symm

private theorem endpoint_obj (i : Fin (n.len + 1)) :
    (pull (M.endpoint n s i)).obj (M.simplex n s).uncurried.module =
      (M.vertex (moduliSimplexVertex F P A₀ n s i)).module :=
  endpoint_module F P A₀ s i (M.envelope n s) (M.endpoint n s i) (M.vertex _)
    (M.simplex n s).uncurried

private theorem endpoint_hom (i : Fin (n.len + 1)) :
    (M.endpointIso n s i).hom = eqToHom (endpoint_obj F P A₀ M s i) := by
  apply module_ext
  rintro ⟨⟨⟨x⟩, y⟩⟩
  exact (M.endpointNormalized n s i x (op y)).trans
    (eqToHom_map (moduleEvaluationFunctor (moduleIndex _ _ x (op y))) _).symm

private abbrev faceMap :=
  envelopeMap (coefficientCategory N (ordinaryAlgebras.obj A₀)) (F.diagram.map θ)

private theorem face_endpoint (i : Fin (m.len + 1)) :
    ((M.envelope m e).endpoint i).functor ≫ faceMap F (N := N) A₀ θ =
      ((M.envelope n s).endpoint (θ.toOrderHom i)).functor := by
  rw [envelopeMap_eq (simplexEndpoint F m i) ((M.envelope m e).endpoint i),
    envelopeMap_eq (simplexEndpoint F n _) ((M.envelope n s).endpoint _), faceMap,
    envelopeMap_comp, simplexEndpoint, simplexEndpoint, ← Functor.map_comp,
    SimplexCategory.const_comp]

private theorem face_retraction :
    faceMap F (N := N) A₀ θ ≫ (M.envelope n s).retraction.functor =
      (M.envelope m e).retraction.functor := by
  rw [envelopeMap_eq (simplexRetraction F m) (M.envelope m e).retraction,
    envelopeMap_eq (simplexRetraction F n) (M.envelope n s).retraction, faceMap,
    envelopeMap_comp, simplexRetraction, simplexRetraction, ← Functor.map_comp]
  rfl

private abbrev replacement (s : ((underivedModuliFunctor F P).obj A₀).obj (op n)) :
    DGDerivedModules k (enveloping (F.diagram.obj n) (coefficientCategory N
      (ordinaryAlgebras.obj A₀))) :=
  ⟨(M.simplex n s).replacement.module, (M.simplex n s).replacement.cofibrant⟩

private abbrev apex :=
  simplexInduction F (ordinaryAlgebras.obj A₀) n (M.envelope n s) (M.restriction n s)
    (M.extension n s) (replacement F P A₀ M s)

private abbrev leftLeg (i : Fin (n.len + 1)) :=
  restrictNativeModuleMap (M.endpoint n s i) (M.simplex n s).replacement.augmentation ≫
    (M.endpointIso n s i).hom

private abbrev rightLeg (i : Fin (n.len + 1)) :=
  simplexInductionUnit F (ordinaryAlgebras.obj A₀) n (M.envelope n s) (M.restriction n s)
    (M.extension n s) (M.endpoint n s) (M.identity n s) (replacement F P A₀ M s) i

private theorem rightLeg_eq (i : Fin (n.len + 1)) :
    rightLeg F P A₀ M s i =
      (pull (M.endpoint n s i)).map (unitMap (M.extension n s) (replacement F P A₀ M s)) ≫
        eqToHom (Functor.congr_obj (pull_id (M.endpoint n s i) (M.restriction n s)
          ((M.envelope n s).commutes i)) (apex F P A₀ M s)) := by
  unfold rightLeg simplexInductionUnit
  rw [identity_hom]
  simp only [pull, unitMap, restrictNativeModuleMap, Equiv.apply_symm_apply]

-- Both legs of every vertex span compare with the same map of induced modules.
-- The map between the restricted replacements need not be invertible here.
private theorem face_spans (h : e = ((underivedModuliFunctor F P).obj A₀).map θ.op s) :
    ∃ c : apex F P A₀ M e ⟶ apex F P A₀ M s, ∀ i,
      ∃ w : (M.endpoint m e i).functor.obj (M.simplex m e).replacement.module ⟶
          (M.endpoint n s (θ.toOrderHom i)).functor.obj (M.simplex n s).replacement.module,
        leftLeg F P A₀ M e i ≫ eqToHom (congrArg (fun x => (M.vertex x).module)
          (face_vertex F P A₀ θ e s h i)) = w ≫ leftLeg F P A₀ M s (θ.toOrderHom i) ∧
        rightLeg F P A₀ M e i ≫ c = w ≫ rightLeg F P A₀ M s (θ.toOrderHom i) := by
  let H := enriched_dg_module_restriction k _ _ (faceMap F (N := N) A₀ θ)
  have hu : (M.simplex m e).uncurried.module = (pull H).obj (M.simplex n s).uncurried.module :=
    (face_module F P A₀ θ e s h (M.simplex m e).uncurried (M.simplex n s).uncurried).trans
      (H.object_eq _).symm
  obtain ⟨l, c, hl, hc⟩ := exists_comparison (M.extension m e) (M.extension n s) H
    (face_retraction F P A₀ M θ e s) hu (M.simplex m e).replacement (M.simplex n s).replacement
  refine ⟨c, fun i => ?_⟩
  have t := pull_comp (M.endpoint m e i) H (M.endpoint n s (θ.toOrderHom i))
    (face_endpoint F P A₀ M θ e s i)
  refine ⟨(pull (M.endpoint m e i)).map l ≫ eqToHom (Functor.congr_obj t _), ?_, ?_⟩
  · unfold leftLeg
    rw [endpoint_hom, endpoint_hom]
    exact augmentation_square t hl (endpoint_obj F P A₀ M e i)
      (endpoint_obj F P A₀ M s (θ.toOrderHom i)) _
  · rw [rightLeg_eq, rightLeg_eq]
    exact unit_square t
      (pull_id (M.endpoint m e i) (M.restriction m e) ((M.envelope m e).commutes i))
      (pull_id (M.endpoint n s _) (M.restriction n s) ((M.envelope n s).commutes _))
      (r := pull_comp H (M.restriction n s) (M.restriction m e)
        (face_retraction F P A₀ M θ e s)) hc

end Faces

section Realization

variable {X Y : Type*} [Category X] [Category Y]

/-- Once both legs are inverted, use `CommSq.horiz_inv` and `CommSq.horiz_comp` to
compare the spans without inverting the map between replacements. -/
private theorem map_span (W : X ⥤ Y) {A₀ A₁ B₀ B₁ P Q : X}
    {a : A₀ ⟶ B₀} {b : A₀ ⟶ P} {a' : A₁ ⟶ B₁} {b' : A₁ ⟶ Q}
    [IsIso (W.map a)] [IsIso (W.map b)] [IsIso (W.map a')] [IsIso (W.map b')]
    {w : A₀ ⟶ A₁} {c : P ⟶ Q} {p : B₀ = B₁}
    (ha : a ≫ eqToHom p = w ≫ a') (hb : b ≫ c = w ≫ b') :
    ((asIso (W.map a)).symm ≪≫ asIso (W.map b)).hom ≫ W.map c =
      eqToHom (congrArg W.obj p) ≫ ((asIso (W.map a')).symm ≪≫ asIso (W.map b')).hom := by
  have h : CommSq (asIso (W.map a)).hom (W.map w) (eqToHom (congrArg W.obj p))
      (asIso (W.map a')).hom :=
    ⟨by simpa only [Functor.map_comp, eqToHom_map, asIso_hom] using congrArg W.map ha⟩
  have k : CommSq (W.map b) (W.map w) (W.map c) (W.map b') :=
    ⟨by simpa only [Functor.map_comp] using congrArg W.map hb⟩
  exact (h.horiz_inv.horiz_comp k).w

end Realization

end MathlibExt.AlgebraicGeometry.RealizationFaceTriangles

end

noncomputable section

namespace WantedExt.AlgebraicGeometry.ProperOrdinaryRealizationWanted

open _root_.CategoryTheory _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DGFrameAllSimplexUnits
open MathlibExt.AlgebraicGeometry.ProperOrdinaryModuleRealization
open MathlibExt.AlgebraicGeometry.ProperOrdinaryGlueableRealization
open MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport
open MathlibExt.AlgebraicGeometry.SpaceCoefficientPullbackCoherence
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open scoped Simplicial

universe u
attribute [local instance] HasDerivedCategory.standard

section Sources

open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.RealizationFaceTriangles
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open MathlibExt.AlgebraicGeometry.DGFrameEndpointUnits
open WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted (native_moduli_simplex_module)

/-- Construct all original simplex/envelope/common-degeneracy units and canonical coefficient restrictions together. -/
public def native_moduli_simplex_module_sources (k : Type u) [CommRing k]
    (T : DGCat k) (F : DGFrame k (oppositeCategory T))
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N) (P : StrictPerfectSystem N S)
    (A : CommAlgCat.{u} k) : ModuliSimplexModuleSources F P A := by
  let V := native_moduli_simplex_module k T F N S P (ordinaryAlgebras.obj A)
  let B := simplexEnvelopeRetraction F N (ordinaryAlgebras.obj A)
  let R (n : SimplexCategory) := enriched_dg_module_restriction k _ _ (B n).retraction.functor
  let E (n : SimplexCategory) := cofibrant_dg_module_scalar_extension k _ _ _ (R n)
  let H (n : SimplexCategory) (i : Fin (n.len + 1)) :=
    enriched_dg_module_restriction k _ _ ((B n).endpoint i).functor
  let I (n : SimplexCategory) (i : Fin (n.len + 1)) :=
    native_restriction_composite_identity k _ _ _ _ ((B n).commutes i) (H n i) (R n)
  have h (n : SimplexCategory) (s : ((underivedModuliFunctor F P).obj A).obj (op n))
      (i : Fin (n.len + 1)) : (H n i).functor.obj (V n s).uncurried.module =
        (V ⦋0⦌ (moduliSimplexVertex F P A n s i)).uncurried.module := by
    exact endpoint_module F P A s i (B n) (H n i)
      (V ⦋0⦌ (moduliSimplexVertex F P A n s i)).uncurried (V n s).uncurried
  refine
    { vertex := fun e => (V ⦋0⦌ e).uncurried
      simplex := V
      envelope := fun n _ => B n
      restriction := fun n _ => R n
      extension := fun n _ => E n
      endpoint := fun n _ => H n
      identity := fun n _ => I n
      endpointIso := fun n s i => eqToIso (h n s i)
      endpointValue := fun n s i x y =>
        congrArg (moduleEvaluationFunctor (moduleIndex _ _ x y)).obj (h n s i)
      endpointNormalized := fun n s i x y =>
        eqToHom_map (moduleEvaluationFunctor (moduleIndex _ _ x y)) (h n s i)
      endpointWeak := by
        intro n s i x
        rw [moduleComponent_comp]
        have ha := pull_trivial (H n i) _ (V n s).replacement.trivialFibration x
        exact quasiIso_comp _ _ (hφ := ha.1)
          (hφ' := quasiIso_of_isIso ((moduleEvaluationFunctor x).map (eqToIso (h n s i)).hom))
      unitWeak := by
        intro n s i x
        exact quasiIso_simplexInductionUnit F (ordinaryAlgebras.obj A) n (B n) (R n) (E n)
          (H n) (I n) ⟨(V n s).replacement.module, (V n s).replacement.cofibrant⟩ i x }

end Sources

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (SB : ScalarLinearitySource B.ring (affineProperProjection D B)) (UL : CochainLiftModel B.ring)
    (T : SmallPerfectTestModel O L J C SB UL) (F : DGFrame B.ring (oppositeCategory T.category))
    {N : ShuffleAlgebraFunctor B.ring} {S : AffineScalarSystem N} (P : StrictPerfectSystem N S)
    (Q : PullbackSystem.{u}) (FB : NativeFramePerfectTests O L J C D B SB UL T F)

section

open MathlibExt.AlgebraicGeometry.RealizationFaceTriangles

variable (A : CommAlgCat.{u} B.ring)
    (G : OrdinaryCoefficientGeometry O L J C D B SB UL T F (N := N) Q FB A)
    (R : OrdinaryModuleRealization O L J C D B SB UL T F Q FB A G)
    (M : ModuliSimplexModuleSources F P A)

local notation "V" => realizedVertex O L J C D B SB UL T F P Q FB A G R M
local notation "leg" => realizedSimplexLeg O L J C D B SB UL T F P Q FB A G R M

-- Transport the endpoints of the edge to the two vertices of the ambient
-- simplex. The resulting ratio uses the ambient legs at both vertices.
private theorem realized_face {x y : ((underivedModuliFunctor F P).obj A) _⦋0⦌}
    (e : SSet.Edge x y) (s : ((underivedModuliFunctor F P).obj A) _⦋2⦌)
    (θ : ⦋1⦌ ⟶ ⦋2⦌) (h : e.edge = ((underivedModuliFunctor F P).obj A).map θ.op s) :
    realizedEdgeIso O L J C D B SB UL T F P Q FB A G R M e =
      eqToIso (congrArg V ((moduliEdgeSource F P A e).symm.trans
        (face_vertex F P A θ e.edge s h 0))) ≪≫
      leg ⦋2⦌ s (θ.toOrderHom 0) ≪≫ (leg ⦋2⦌ s (θ.toOrderHom 1)).symm ≪≫
      eqToIso (congrArg V ((face_vertex F P A θ e.edge s h 1).symm.trans
        (moduliEdgeTarget F P A e))) := by
  let q := moduleQ (fun x : (ordinaryEnvelope F N A)ᵒᵖ => canonicalEvaluation (k := B.ring) x)
  have invert {U W : RightModule B.ring (ordinaryEnvelope F N A)} (a : U ⟶ W)
      (ha : ∀ x, QuasiIso (moduleComponent a x)) : IsIso ((q ⋙ R.functor).map a) := by
    have : IsIso (q.map a) := moduleMap_isIso (ordinaryEnvelope F N A) a ha
    exact Functor.map_isIso R.functor (q.map a)
  obtain ⟨c, hc⟩ := face_spans F P A M θ e.edge s h
  have compare (i : Fin 2) :
      (leg ⦋1⦌ e.edge i).hom ≫ R.functor.map (q.map c) =
        eqToHom (congrArg V (face_vertex F P A θ e.edge s h i)) ≫
          (leg ⦋2⦌ s (θ.toOrderHom i)).hom := by
    obtain ⟨w, ha, hb⟩ := hc i
    have := invert (leftLeg F P A M e.edge i) (M.endpointWeak _ _ _)
    have := invert (rightLeg F P A M e.edge i) (M.unitWeak _ _ _)
    have := invert (leftLeg F P A M s (θ.toOrderHom i))
      (M.endpointWeak _ _ _)
    have := invert (rightLeg F P A M s (θ.toOrderHom i))
      (M.unitWeak _ _ _)
    exact map_span (q ⋙ R.functor) ha hb
  -- Paste the two squares along the comparison of induced modules.
  have sq := ((CommSq.mk (compare 0)).horiz_comp (CommSq.mk (compare 1)).horiz_inv).w
  have transported := congrArg (fun z =>
    eqToHom (congrArg V (moduliEdgeSource F P A e)).symm ≫ z ≫
    eqToHom (congrArg V ((face_vertex F P A θ e.edge s h 1).symm.trans
      (moduliEdgeTarget F P A e)))) sq
  apply Iso.ext
  simpa only [realizedEdgeIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc] using transported

end

@[expose] public section

/-- The triangle proof concerns the computed same-unit span images and native two-simplex, not arbitrary edge maps. -/
def native_ordinary_realization_triangles (A : CommAlgCat.{u} B.ring)
    (G : OrdinaryCoefficientGeometry O L J C D B SB UL T F (N := N) Q FB A)
    (R : OrdinaryModuleRealization O L J C D B SB UL T F Q FB A G)
    (M : ModuliSimplexModuleSources F P A) :
    OrdinaryRealizationTriangles O L J C D B SB UL T F P Q FB A G R M where
  triangle {x₀ x₁ x₂} {e₀₁ e₁₂ e₀₂} t := by
    rw [realized_face O L J C D B SB UL T F P Q FB A G R M e₀₁ t.simplex
          (SimplexCategory.δ 2) t.d₂.symm,
        realized_face O L J C D B SB UL T F P Q FB A G R M e₁₂ t.simplex
          (SimplexCategory.δ 0) t.d₀.symm,
        realized_face O L J C D B SB UL T F P Q FB A G R M e₀₂ t.simplex
          (SimplexCategory.δ 1) t.d₁.symm]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    -- The two occurrences of the middle leg are at δ₂(1) and δ₀(0).
    erw [Iso.inv_hom_id_assoc]
    rfl

end

end WantedExt.AlgebraicGeometry.ProperOrdinaryRealizationWanted

end
