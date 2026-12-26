/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.ArtinHilbertMaps
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Algebra.Module.Submodule.Union

/-!
# One affine open for a family of points and its deformations

A linear form can avoid the finite support of a family over a point.
Pullback along a surjective parameter map preserves the image in the
ambient scheme, so the same affine open works over infinitesimal thickenings.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X S T : Over (Spec (.of k))} {n : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial in
/-- Over an infinite field each finite set of points of projective space lies in
a basic affine open of degree one, by `Submodule.exists_forall_notMem_of_forall_ne_top`. -/
private lemma affine_of_finite_proj [Infinite k] (m : ℕ)
    (s : Set (Proj (homogeneousSubmodule (Fin m) k))) (hs : s.Finite) :
    ∃ U : (Proj (homogeneousSubmodule (Fin m) k)).Opens, IsAffineOpen U ∧ s ⊆ U := by
  let 𝒜 := homogeneousSubmodule (Fin m) k
  have hx (i : Fin m) : MvPolynomial.X i ∈ 𝒜 1 :=
    (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X _ _)
  have hgen : Algebra.adjoin (𝒜 0) (Set.range (MvPolynomial.X : Fin m → MvPolynomial _ k)) =
      ⊤ := by
    apply top_unique
    intro f hf
    clear hf
    induction f using MvPolynomial.induction_on with
    | C a =>
      exact Subalgebra.algebraMap_mem _
        (⟨MvPolynomial.C a, (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_C _ _)⟩ : 𝒜 0)
    | add _ _ hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))
  have hcov := Proj.iSup_basicOpen_eq_top' 𝒜 MvPolynomial.X (fun i ↦ ⟨1, hx i⟩) hgen
  have : Finite s := hs
  let bad (x : s) : Subspace k (𝒜 1) :=
    (x.val.asHomogeneousIdeal.toIdeal.restrictScalars k).comap (𝒜 1).subtype
  have hne (x : s) : bad x ≠ ⊤ := by
    intro htop
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x.val ∈ ⨆ i, Proj.basicOpen 𝒜 (MvPolynomial.X i) by rw [hcov]; trivial)
    apply (Proj.mem_basicOpen _ _ _).mp hi
    exact show (⟨_, hx i⟩ : 𝒜 1) ∈ bad x by rw [htop]; trivial
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hne
  refine ⟨_, Proj.isAffineOpen_basicOpen 𝒜 f.val f.property zero_lt_one, ?_⟩
  intro x hx
  exact (Proj.mem_basicOpen _ _ _).mpr (hf ⟨x, hx⟩)

/-- A finite set on a projective scheme over an infinite field is contained
in one affine open, pulled back from projective space. -/
lemma exists_affine_of_projective [Infinite k] (hproj : IsProjective X)
    (s : Set X.left) (hs : s.Finite) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ s ⊆ U := by
  obtain ⟨m, i, hi, _⟩ := hproj
  obtain ⟨U, hU, h⟩ := affine_of_finite_proj m (i '' s) (hs.image i)
  exact ⟨_, hU.preimage i, Set.image_subset_iff.mp h⟩

/-- A family over a parameter scheme with finitely many points has finite
image in the ambient scheme, by `Scheme.Hom.finite_preimage`. -/
lemma PointSubscheme.finite_range_ambient [Finite S.left] (F : PointSubscheme X S n) :
    (Set.range F.ambient).Finite := by
  have h : (Set.univ : Set F.Z).Finite := by
    simpa using F.projection.finite_preimage (Set.finite_univ (α := S.left))
  simpa using h.image F.ambient

/-- Base change along a surjective map of parameters preserves the set of points
in the ambient image of the classified family. -/
lemma HilbertPointsModel.range_ambient_eq (M : HilbertPointsModel X n)
    (F : PointSubscheme X S n) (G : PointSubscheme X T n)
    (g : S ⟶ T) [Surjective g.left] (h : M.classify F = g ≫ M.classify G) :
    Set.range F.ambient = Set.range G.ambient := by
  obtain ⟨a, ha, he⟩ := (M.classify_eq_comp_iff F G g).mp h
  have : Surjective a := MorphismProperty.of_isPullback ha.flip inferInstance
  rw [← he]
  exact Function.Surjective.range_comp this.surj G.ambient

/-- A projective ambient scheme over an infinite field has an affine chart through
the support of a family over finitely many points. The affine coordinate ring
carries the algebra structure induced by the given structural map. -/
lemma PointSubscheme.exists_affine_chart [Infinite k] [Finite S.left] (F : PointSubscheme X S n)
    (hproj : IsProjective X) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (j : Spec (.of A) ⟶ X.left),
      IsOpenImmersion j ∧ j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧
      Set.range F.ambient ⊆ Set.range j := by
  obtain ⟨U, hU, hs⟩ := exists_affine_of_projective hproj _ F.finite_range_ambient
  let r := (Scheme.Spec.preimage (hU.fromSpec ≫ X.hom)).unop
  refine ⟨Γ(X.left, U), inferInstance, r.hom.toAlgebra, hU.fromSpec, inferInstance,
    (Scheme.Spec.map_preimage (hU.fromSpec ≫ X.hom)).symm, ?_⟩
  rwa [hU.range_fromSpec]

/-- The affine test scheme of a `k`-algebra as an object over `Spec k`. -/
abbrev testSpec (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    Over (Spec (.of k)) :=
  Over.mk (Spec.algebraMap k R)

variable {A R : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]

/-- An affine presentation of the total space of a family on a chart `j`.
The equations record both structure maps of the given closed immersion. -/
structure AffinePresentation (j : Spec (.of A) ⟶ X.left)
    (F : PointSubscheme X (testSpec k R) n) where
  /-- The coordinate ring of the total space. -/
  B : Type u
  [ring : CommRing B]
  [base : Algebra R B]
  [scalar : Algebra k B]
  [tower : IsScalarTower k R B]
  [finite : Module.Finite R B]
  [free : Module.Free R B]
  /-- The module rank over the base ring. -/
  rank : Module.finrank R B = n
  /-- Restriction of functions from the affine chart to the family. -/
  restrict : A →ₐ[k] B
  /-- The spectrum of the algebra is the total space. -/
  iso : Spec (.of B) ≅ F.Z
  /-- The parameter map is induced by the algebra structure. -/
  projection : iso.hom ≫ F.projection = Spec.map (CommRingCat.ofHom (algebraMap R B))
  /-- The ambient map is induced by restriction from the chart. -/
  ambient : iso.hom ≫ F.ambient = Spec.map (CommRingCat.ofHom restrict.toRingHom) ≫ j

attribute [instance] AffinePresentation.ring AffinePresentation.base AffinePresentation.scalar
  AffinePresentation.tower AffinePresentation.finite AffinePresentation.free

/-- Over a local base a family contained in the chart `j` has a finite free
presentation, by `Module.free_of_flat_of_isLocalRing`. Its rank is read using
`Scheme.Hom.finrank_SpecMap_algebraMap`. -/
lemma PointSubscheme.affinePresentation_nonempty [IsLocalRing R]
    (F : PointSubscheme X (testSpec k R) n)
    (j : Spec (.of A) ⟶ X.left) [IsOpenImmersion j]
    (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (h : Set.range F.ambient ⊆ Set.range j) :
    Nonempty (AffinePresentation j F) := by
  have : IsAffine (testSpec k R).left := inferInstanceAs (IsAffine (Spec (.of R)))
  have : IsAffine F.Z := isAffine_of_isAffineHom F.projection
  let B := Γ(F.Z, ⊤)
  let e : Spec B ≅ F.Z := F.Z.isoSpec.symm
  let r := (Scheme.Spec.preimage (e.hom ≫ F.projection)).unop
  let : Algebra R B := r.hom.toAlgebra
  let : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
  have hr : e.hom ≫ F.projection = Spec.map (CommRingCat.ofHom (algebraMap R B)) :=
    (Scheme.Spec.map_preimage _).symm
  have : Module.Finite R B := by
    rw [← RingHom.finite_algebraMap]
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mp
    rw [← hr]
    infer_instance
  have : Module.Flat R B := by
    rw [← RingHom.flat_algebraMap_iff]
    apply (Flat.SpecMap_iff (f := CommRingCat.ofHom (algebraMap R B))).mp
    rw [← hr]
    infer_instance
  have : Module.Free R B := Module.free_of_flat_of_isLocalRing
  let p := IsOpenImmersion.lift j F.ambient h
  let a := (Scheme.Spec.preimage (e.hom ≫ p)).unop
  have ha : Spec.map a ≫ j = e.hom ≫ F.ambient := by
    have : Spec.map a = e.hom ≫ p := Scheme.Spec.map_preimage _
    rw [this, Category.assoc, IsOpenImmersion.lift_fac]
  have hw : (CommRingCat.ofHom (algebraMap k A)) ≫ a =
      CommRingCat.ofHom (algebraMap k B) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hj, ← Category.assoc, ha, Category.assoc]
    change _ = Spec.map (CommRingCat.ofHom (algebraMap k R) ≫
      CommRingCat.ofHom (algebraMap R B))
    rw [Spec.map_comp, ← hr, Category.assoc e.hom F.projection]
    congr 1
    change F.ambient ≫ X.hom = F.projection ≫ (testSpec k R).hom
    unfold ambient projection
    rw [Category.assoc, Category.assoc F.i, Over.w, Over.w]
  let f : A →ₐ[k] B :=
    { a.hom with
      commutes' := fun x ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hw) x }
  refine ⟨⟨B, ?_, f, e, hr, ha.symm⟩⟩
  let x : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have hx : (e.hom ≫ F.projection).finrank x = n := by
    rw [Scheme.Hom.finrank_comp_left_of_isIso]
    exact F.length _
  rw [hr, Scheme.Hom.finrank_SpecMap_algebraMap R B,
    Module.rankAtStalk_eq_finrank_of_free] at hx
  exact hx

/-- Over the ground field, the closed immersion gives a quotient of the
coordinate ring of the chart by `IsClosedImmersion.isAffine_surjective_of_isAffine`. -/
lemma AffinePresentation.restrict_surjective {F : PointSubscheme X (testSpec k k) n}
    {j : Spec (.of A) ⟶ X.left} (P : AffinePresentation j F) :
    Function.Surjective P.restrict := by
  have h : IsIso (testSpec k k).hom := by
    change IsIso (Spec.map (𝟙 (.of k)))
    rw [Spec.map_id]
    infer_instance
  have : IsIso (prod.fst : prod X (testSpec k k) ⟶ X).left :=
    (Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd)
      (prodIsProd X (testSpec k k))).isIso_fst_of_isIso h
  let f := CommRingCat.ofHom P.restrict.toRingHom
  have : IsClosedImmersion (Spec.map f ≫ j) := by
    dsimp only [f]
    rw [← P.ambient]
    unfold PointSubscheme.ambient
    infer_instance
  have : IsClosedImmersion (Spec.map f) := IsClosedImmersion.of_comp _ j
  exact (RingHom.surjective_respectsIso.arrow_mk_iso_iff (arrowIsoΓSpecOfIsAffine f)).mpr
    (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2

variable {B : Type u} [CommRing B] [Algebra R B] [Algebra k B]

omit [Algebra k R] in
/-- Functions from the chart and the base determine maps to a generated
algebra's spectrum, by `ext_to_Spec` and `Algebra.adjoin_induction`. -/
private lemma hom_ext_of_adjoin (a : A →ₐ[k] B) (gen : Algebra.adjoin R (Set.range a) = ⊤)
    {Y : Scheme.{u}} (f g : Y ⟶ Spec (.of B))
    (ha : f ≫ Spec.map (CommRingCat.ofHom a.toRingHom) =
      g ≫ Spec.map (CommRingCat.ofHom a.toRingHom))
    (hr : f ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap R B))) : f = g := by
  apply ext_to_Spec
  have eq {C : CommRingCat.{u}} (p : C ⟶ .of B) (h : f ≫ Spec.map p = g ≫ Spec.map p) :
      p ≫ (Scheme.ΓSpecIso _).inv ≫ f.appTop =
      p ≫ (Scheme.ΓSpecIso _).inv ≫ g.appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.ΓSpecIso_inv_naturality_assoc]
    exact congrArg (fun t ↦ (Scheme.ΓSpecIso C).inv ≫ t.appTop) h
  ext b
  have hb : b ∈ Algebra.adjoin R (Set.range a) := by rw [gen]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨x, rfl⟩ := hb
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (eq _ ha)) x
  | algebraMap r =>
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (eq _ hr)) r
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- Let the ambient scheme be separated over the field. On an affine
open, a restriction map to a finite free algebra of rank `n` over a
Noetherian base defines a length-`n` family if the scalars are compatible
and the image generates over the base. Its map into the product is closed
by `IsClosedImmersion.iff_isFinite_and_mono`. -/
lemma exists_family_of_adjoin [IsSeparated X.hom] [IsNoetherianRing R]
    [IsScalarTower k R B] [Module.Finite R B] [Module.Free R B]
    (rank : Module.finrank R B = n) (j : Spec (.of A) ⟶ X.left) [IsOpenImmersion j]
    (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A))) (a : A →ₐ[k] B)
    (gen : Algebra.adjoin R (Set.range a) = ⊤) :
    ∃ (F : PointSubscheme X (testSpec k R) n) (e : Spec (.of B) ≅ F.Z),
      e.hom ≫ F.projection = Spec.map (CommRingCat.ofHom (algebraMap R B)) ∧
      e.hom ≫ F.ambient = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j := by
  let T := testSpec k R
  have pb : IsPullback (prod.fst : prod X T ⟶ X).left (prod.snd : prod X T ⟶ T).left
      X.hom T.hom := Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd)
        (prodIsProd X T)
  let p := Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j
  let r := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have w : p ≫ X.hom = r ≫ T.hom := by
    dsimp only [p, r, T, testSpec, Over.mk_hom]
    rw [Category.assoc, hj, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact congrArg (fun t ↦ Spec.map (CommRingCat.ofHom t)) (RingHom.ext a.commutes)
  let i := pb.lift p r w
  have hf : i ≫ (prod.fst : prod X T ⟶ X).left = p := pb.lift_fst _ _ _
  have hs : i ≫ (prod.snd : prod X T ⟶ T).left = r := pb.lift_snd _ _ _
  have hm : Mono i := by
    refine ⟨fun {Y} f g he ↦ hom_ext_of_adjoin a gen f g ?_ ?_⟩
    · apply (cancel_mono j).mp
      rw [Category.assoc, Category.assoc, ← show i ≫ _ = _ ≫ j from hf,
        ← Category.assoc, ← Category.assoc, he]
    · rw [← show i ≫ _ = Spec.map _ from hs, ← Category.assoc, ← Category.assoc, he]
  have : IsSeparated (prod.snd : prod X T ⟶ T).left :=
    MorphismProperty.of_isPullback pb inferInstance
  have : IsFinite (i ≫ (prod.snd : prod X T ⟶ T).left) := by
    rw [hs]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsClosedImmersion i := (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨IsFinite.of_comp i (prod.snd : prod X T ⟶ T).left, hm⟩
  let F : PointSubscheme X T n :=
    { Z := Spec (.of B)
      i := i
      flat := by
        rw [hs]
        exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
      finitePresentation := by
        rw [hs]
        exact (LocallyOfFinitePresentation.SpecMap_iff _).mpr
          (RingHom.finitePresentation_algebraMap.mpr
            (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
      length := fun t ↦ by
        rw [hs]
        refine (Scheme.Hom.finrank_SpecMap_algebraMap R B t).trans ?_
        rw [Module.rankAtStalk_eq_finrank_of_free]
        exact rank }
  exact ⟨F, Iso.refl _, (Category.id_comp _).trans hs, (Category.id_comp _).trans hf⟩

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
