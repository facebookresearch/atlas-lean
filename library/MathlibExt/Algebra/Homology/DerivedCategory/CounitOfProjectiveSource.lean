/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.Derived.CounitOfResolution
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import MathlibExt.Algebra.Homology.DerivedCategory.Opposite
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# A left derived functor on bounded above complexes with terms in a resolving class

Let `F : M ⥤ N` be an additive functor between abelian categories, and let `a : A ⥤ M` be an exact
functor with a right inverse from an abelian category with enough projectives. If `F` preserves
quasi-isomorphisms between bounded above complexes with terms in a class of objects that contains
the images under `a` of the projective objects, then the left derived functor of `F` on cochain
complexes is computed by `F` on bounded above complexes with terms in this class.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u₁ v₁ u₂ v₂ u₃ v₃ w w'

namespace CochainComplex

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

private theorem exists_projective_quasiIso [EnoughProjectives A] (K : CochainComplex A ℤ) (n : ℤ)
    [K.IsStrictlyLE n] :
    ∃ (P : CochainComplex A ℤ) (π : P ⟶ K),
      P.IsStrictlyLE n ∧ (∀ i, Projective (P.X i)) ∧ QuasiIso π := by
  let E := CochainComplex.opEquivalence A
  let L := E.functor.obj (op K)
  have : L.IsStrictlyGE (-n) := CochainComplex.isStrictlyGE_opEquivalence_obj A K n
  obtain ⟨I, i, hi, hI, _⟩ := Plus.modelCategoryQuillen.exists_quasiIso_injective L (-n)
  let P := unop (E.inverse.obj I)
  have hP : P.IsStrictlyLE n := CochainComplex.isStrictlyLE_opEquivalence_inverse_obj A I n
  have : QuasiIso (E.inverse.map i).unop :=
    DerivedCategory.Opposite.cochain_inverse_map_quasiIso A i hi
  let e : unop (E.inverse.obj L) ≅ K := (E.unitIso.app (op K)).unop
  refine ⟨P, (E.inverse.map i).unop ≫ e.hom, hP, fun j => ?_, inferInstance⟩
  change Projective (unop (I.X (-j)))
  infer_instance

private theorem isIso_Qh_map [HasDerivedCategory.{w} A] {K L : CochainComplex A ℤ} (s : K ⟶ L)
    [QuasiIso s] :
    IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map s)) :=
  (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) s).2 inferInstance

private theorem quasiIso_of_isIso_Qh_map [HasDerivedCategory.{w} A] {K L : CochainComplex A ℤ}
    (s : K ⟶ L)
    (hs : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map s))) :
    QuasiIso s :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso (C := A) s).1
    ((NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) s).1 hs)

/-- Postcomposition with a quasi-isomorphism is a bijection on homotopy classes of maps from a
K-projective complex. -/
private theorem postcomp_bijective (P : CochainComplex A ℤ) [P.IsKProjective]
    {K L : CochainComplex A ℤ} (s : K ⟶ L) [QuasiIso s] :
    Function.Bijective (fun p : (HomotopyCategory.quotient A (.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient A (.up ℤ)).obj K =>
        p ≫ (HomotopyCategory.quotient A _).map s) := by
  let := HasDerivedCategory.standard A
  have hs := isIso_Qh_map s
  have h := IsKProjective.Qh_map_bijective P
  rw [← Function.Bijective.of_comp_iff' (h _)]
  have : (DerivedCategory.Qh.map ∘ fun p : (HomotopyCategory.quotient A (.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient A (.up ℤ)).obj K => p ≫ (HomotopyCategory.quotient A _).map s) =
      (fun p => p ≫ DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map s)) ∘
        DerivedCategory.Qh.map := by
    ext p
    simp
  rw [this]
  exact ((asIso (DerivedCategory.Qh.map
    ((HomotopyCategory.quotient A (.up ℤ)).map s))).homToEquiv.bijective).comp (h _)

end CochainComplex

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [EnoughProjectives A]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] {N : Type u₃} [Category.{v₃} N] [Abelian N]

section resolution

variable (n : ℤ)

/-- The canonical truncation of cochain complexes in degrees at most `n`, as a functor. -/
private noncomputable def truncFunctor : CochainComplex M ℤ ⥤ CochainComplex M ℤ where
  obj K := K.truncLE n
  map f := CochainComplex.truncLEMap f n
  map_id K := HomologicalComplex.truncLEMap_id K _
  map_comp f g := HomologicalComplex.truncLEMap_comp f g _

/-- The canonical map from the truncation of a cochain complex. -/
private noncomputable def truncι : truncFunctor n ⟶ 𝟭 (CochainComplex M ℤ) where
  app K := K.ιTruncLE n
  naturality _ _ f := CochainComplex.ιTruncLE_naturality f n

private theorem quasiIso_truncι (K : CochainComplex M ℤ) [K.IsStrictlyLE n] :
    QuasiIso ((truncι n).app K) :=
  (inferInstance : QuasiIso (K.ιTruncLE n))

private theorem quasiIso_truncFunctor_map {K L : CochainComplex M ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((truncFunctor n).map f) :=
  (CochainComplex.quasiIso_truncLEMap_iff f n).2 fun _ _ => inferInstance

variable (r : M ⥤ A) [r.Additive]

/-- The image under `r` of the truncation of a cochain complex. -/
private noncomputable abbrev truncImage : CochainComplex M ℤ ⥤ CochainComplex A ℤ :=
  truncFunctor n ⋙ r.mapHomologicalComplex (.up ℤ)

private instance (K : CochainComplex M ℤ) : ((truncImage n r).obj K).IsStrictlyLE n := by
  dsimp [truncFunctor]
  infer_instance

/-- A projective resolution of the image under `r` of the truncation of `K`. -/
private noncomputable def res (K : CochainComplex M ℤ) : CochainComplex A ℤ :=
  (CochainComplex.exists_projective_quasiIso ((truncImage n r).obj K) n).choose

/-- The augmentation of the projective resolution `res`. -/
private noncomputable def resπ (K : CochainComplex M ℤ) : res n r K ⟶ (truncImage n r).obj K :=
  (CochainComplex.exists_projective_quasiIso ((truncImage n r).obj K) n).choose_spec.choose

private instance (K : CochainComplex M ℤ) : (res n r K).IsStrictlyLE n :=
  (CochainComplex.exists_projective_quasiIso ((truncImage n r).obj K) n).choose_spec.choose_spec.1

private instance (K : CochainComplex M ℤ) (i : ℤ) : Projective ((res n r K).X i) :=
  (CochainComplex.exists_projective_quasiIso
    ((truncImage n r).obj K) n).choose_spec.choose_spec.2.1 i

private instance (K : CochainComplex M ℤ) : QuasiIso (resπ n r K) :=
  (CochainComplex.exists_projective_quasiIso ((truncImage n r).obj K) n).choose_spec.choose_spec.2.2

private instance (K : CochainComplex M ℤ) : (res n r K).IsKProjective :=
  CochainComplex.isKProjective_of_projective _ n

private theorem resMap_exists {K L : CochainComplex M ℤ} (f : K ⟶ L) :
    ∃ p : (HomotopyCategory.quotient A (.up ℤ)).obj (res n r K) ⟶
      (HomotopyCategory.quotient A (.up ℤ)).obj (res n r L),
      p ≫ (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r L) =
        (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r K ≫ (truncImage n r).map f) :=
  (CochainComplex.postcomp_bijective (res n r K) (resπ n r L)).2 _

private theorem res_hom_ext {K L : CochainComplex M ℤ}
    {p p' : (HomotopyCategory.quotient A (.up ℤ)).obj (res n r K) ⟶
      (HomotopyCategory.quotient A (.up ℤ)).obj (res n r L)}
    (h : p ≫ (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r L) =
      p' ≫ (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r L)) : p = p' :=
  (CochainComplex.postcomp_bijective (res n r K) (resπ n r L)).1 h

/-- The projective resolution `res`, as a functor to the homotopy category. -/
private noncomputable def resFunctor : CochainComplex M ℤ ⥤ HomotopyCategory A (.up ℤ) where
  obj K := (HomotopyCategory.quotient A (.up ℤ)).obj (res n r K)
  map f := (resMap_exists n r f).choose
  map_id K := by
    apply res_hom_ext
    rw [(resMap_exists n r (𝟙 K)).choose_spec, Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp {K L P} f g := by
    apply res_hom_ext
    have hf := (resMap_exists n r f).choose_spec
    have hg := (resMap_exists n r g).choose_spec
    rw [(resMap_exists n r (f ≫ g)).choose_spec, Category.assoc, hg,
      Functor.map_comp _ (resπ n r L), reassoc_of% hf]
    simp only [Functor.map_comp, Category.assoc]
    rfl

/-- The augmentation of the projective resolution `resFunctor`. -/
private noncomputable def resNatTrans :
    resFunctor n r ⟶ truncImage n r ⋙ HomotopyCategory.quotient A (.up ℤ) where
  app K := (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r K)
  naturality K L f := by
    refine ((resMap_exists n r f).choose_spec).trans ?_
    rw [Functor.map_comp]
    rfl

end resolution

open DerivedCategory

variable [HasDerivedCategory.{w} M] [HasDerivedCategory.{w'} N]

-- Let `F : M ⥤ N` be an additive functor between abelian categories, and let `LF` be a left derived
-- functor of the functor induced by `F` on cochain complexes, with counit `α`. Let `a : A ⥤ M` be
-- an exact functor from an abelian category with enough projectives, with an additive functor `r :
-- M ⥤ A` such that `r ⋙ a` is isomorphic to the identity. Let `good` be a property of objects of
-- `M` that holds for `a.obj P` with `P` projective, and assume that `F` preserves
-- quasi-isomorphisms between bounded above complexes with good terms. Then `α` is an isomorphism on
-- every bounded above complex with good terms.
public theorem isIso_leftDerivedCounit_of_projective_source
    (a : A ⥤ M) [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
    (r : M ⥤ A) [r.Additive] (c : r ⋙ a ≅ 𝟭 M) (F : M ⥤ N) [F.Additive]
    {LF : DerivedCategory M ⥤ DerivedCategory N}
    (α : Q ⋙ LF ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ Q)
    [LF.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso M (.up ℤ))]
    (good : ObjectProperty M) (hgood : ∀ P : A, Projective P → good (a.obj P))
    (hF : ∀ ⦃K L : CochainComplex M ℤ⦄ (f : K ⟶ L) (n : ℤ) [K.IsStrictlyLE n] [L.IsStrictlyLE n],
      (∀ i, good (K.X i)) → (∀ i, good (L.X i)) → QuasiIso f →
        QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f))
    (R : CochainComplex M ℤ) (n : ℤ) [R.IsStrictlyLE n] (hR : ∀ i, good (R.X i)) :
    IsIso (α.app R) := by
  let q := HomotopyCategory.quotient M (.up ℤ)
  let Φ := F.mapHomotopyCategory (.up ℤ) ⋙ Qh
  let e : q ⋙ Qh ≅ Q := quotientCompQhIso M
  let e' : q ⋙ Φ ≅ F.mapHomologicalComplex (.up ℤ) ⋙ Q :=
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) (quotientCompQhIso N)
  obtain ⟨ε, hε⟩ : ∃ ε : Qh ⋙ LF ⟶ Φ, Functor.whiskerLeft q ε =
      Functor.whiskerRight e.hom LF ≫ α ≫ e'.inv :=
    ((Functor.whiskeringLeft _ _ (DerivedCategory N)).obj q).map_surjective _
  let S : CochainComplex M ℤ ⥤ HomotopyCategory M (.up ℤ) :=
    resFunctor n r ⋙ a.mapHomotopyCategory (.up ℤ)
  let aC := a.mapHomologicalComplex (.up ℤ)
  let τ : CochainComplex M ℤ ⥤ CochainComplex M ℤ := truncFunctor n
  let ι (K : CochainComplex M ℤ) : τ.obj K ⟶ K := (truncι n).app K
  have ι_nat {K L : CochainComplex M ℤ} (f : K ⟶ L) : τ.map f ≫ ι L = ι K ≫ f :=
    (truncι n).naturality f
  let κ : r.mapHomologicalComplex (.up ℤ) ⋙ aC ≅ 𝟭 _ :=
    NatIso.mapHomologicalComplex c (.up ℤ) ≪≫ Functor.mapHomologicalComplexIdIso M (.up ℤ)
  let γ (K : CochainComplex M ℤ) : aC.obj (res n r K) ⟶ τ.obj K :=
    aC.map (resπ n r K) ≫ κ.hom.app (τ.obj K)
  have hγ (K : CochainComplex M ℤ) : QuasiIso (γ K) := by
    dsimp only [γ, aC]
    infer_instance
  have key {K L : CochainComplex M ℤ} (f : K ⟶ L) : ∃ g : res n r K ⟶ res n r L,
      S.map f = q.map (aC.map g) ∧ q.map (aC.map g ≫ γ L) = q.map (γ K ≫ τ.map f) := by
    obtain ⟨g, hg⟩ := (HomotopyCategory.quotient A (.up ℤ)).map_surjective ((resFunctor n r).map f)
    refine ⟨g, congrArg (a.mapHomotopyCategory (.up ℤ)).map hg.symm, ?_⟩
    have h : (HomotopyCategory.quotient A (.up ℤ)).map (g ≫ resπ n r L) =
        (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r K ≫ (truncImage n r).map f) := by
      rw [Functor.map_comp, Functor.map_comp, hg]
      exact (resNatTrans n r).naturality f
    have h' : q.map (aC.map (g ≫ resπ n r L)) =
        q.map (aC.map (resπ n r K ≫ (truncImage n r).map f)) :=
      congrArg (a.mapHomotopyCategory (.up ℤ)).map h
    have h₁ : aC.map g ≫ γ L = aC.map (g ≫ resπ n r L) ≫ κ.hom.app (τ.obj L) := by
      simp only [γ, aC.map_comp, Category.assoc]
    have h₂ : γ K ≫ τ.map f =
        aC.map (resπ n r K ≫ (truncImage n r).map f) ≫ κ.hom.app (τ.obj L) := by
      have := κ.hom.naturality (τ.map f)
      simp only [γ, aC.map_comp, Category.assoc]
      exact congrArg (aC.map (resπ n r K) ≫ ·) this.symm
    rw [h₁, h₂, q.map_comp, h', ← q.map_comp]
  let σ : S ⟶ q :=
    { app K := q.map (γ K ≫ ι K)
      naturality K L f := by
        obtain ⟨g, hg, h⟩ := key f
        have h₁ : (γ K ≫ ι K) ≫ f = (γ K ≫ τ.map f) ≫ ι L := by
          rw [Category.assoc (γ K), Category.assoc (γ K), ι_nat]
        have h₂ : q.map (aC.map g ≫ γ L ≫ ι L) = q.map ((γ K ≫ ι K) ≫ f) := by
          rw [h₁, ← Category.assoc, q.map_comp, h, ← q.map_comp]
        exact (congrArg (· ≫ q.map (γ L ≫ ι L)) hg).trans
          ((q.map_comp _ _).symm.trans (h₂.trans (q.map_comp _ _))) }
  have hS (K : CochainComplex M ℤ) (i : ℤ) : good ((aC.obj (res n r K)).X i) :=
    hgood _ inferInstance
  have hle (K : CochainComplex M ℤ) : CochainComplex.IsStrictlyLE (aC.obj (res n r K)) n := by
    dsimp only [aC]
    infer_instance
  have hQ' {K L : CochainComplex M ℤ} (f : K ⟶ L) (hf : QuasiIso f) (g : res n r K ⟶ res n r L)
      (h : q.map (aC.map g ≫ γ L) = q.map (γ K ≫ τ.map f)) : QuasiIso (aC.map g) := by
    have h₁ : QuasiIso (τ.map f) := quasiIso_truncFunctor_map n f
    have h₂ : IsIso (Qh.map (q.map (aC.map g ≫ γ L))) := by
      rw [h]
      exact CochainComplex.isIso_Qh_map _
    have h₃ := CochainComplex.quasiIso_of_isIso_Qh_map _ h₂
    exact quasiIso_of_comp_right (aC.map g) (γ L)
  have hQ : (HomologicalComplex.quasiIso M (.up ℤ)).IsInvertedBy (S ⋙ Qh) := by
    intro K L f hf
    obtain ⟨g, hg, h⟩ := key f
    have := hQ' f hf g h
    change IsIso (Qh.map (S.map f))
    rw [hg]
    exact CochainComplex.isIso_Qh_map _
  have hΦ : (HomologicalComplex.quasiIso M (.up ℤ)).IsInvertedBy (S ⋙ Φ) := by
    intro K L f hf
    obtain ⟨g, hg, h⟩ := key f
    have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map (aC.map g)) :=
      hF (aC.map g) n (hS K) (hS L) (hQ' f hf g h)
    change IsIso (Φ.map (S.map f))
    rw [hg]
    exact CochainComplex.isIso_Qh_map ((F.mapHomologicalComplex (.up ℤ)).map (aC.map g))
  have hι : QuasiIso (ι R) := quasiIso_truncι n R
  have hσ : QuasiIso (γ R ≫ ι R) := quasiIso_comp (γ R) (ι R)
  have h₁ : IsIso (Qh.map (σ.app R)) := CochainComplex.isIso_Qh_map (γ R ≫ ι R)
  have h₂ : IsIso (Φ.map (σ.app R)) := by
    have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map (γ R ≫ ι R)) :=
      hF (γ R ≫ ι R) n (hS R) hR hσ
    exact CochainComplex.isIso_Qh_map ((F.mapHomologicalComplex (.up ℤ)).map (γ R ≫ ι R))
  refine Functor.isIso_leftDerivedCounit_of_resolution
    (W := HomologicalComplex.quasiIso M (.up ℤ)) α e e' ε (fun K => ?_) σ hQ hΦ R
  have h : ε.app (q.obj K) = LF.map (e.hom.app K) ≫ α.app K ≫ e'.inv.app K := congr_app hε K
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  exact congrArg (LF.map (e.hom.app K) ≫ ·) (Category.comp_id (α.app K))

end CategoryTheory
