/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FourierMukai.Internal.DerivedFunctors
public import Mathlib.Algebra.Homology.Monoidal

/-!
# Composition of Fourier–Mukai functors, flat case

Let `X ⟶ S`, `Y ⟶ S` and `Z ⟶ S` be quasi-compact, quasi-separated and flat morphisms of schemes,
and let `K` on `X ×_S Y` and `K'` on `Y ×_S Z` be complexes with quasi-coherent cohomology. On the
complexes on `X` with quasi-coherent cohomology, the composite of the Fourier–Mukai functors of `K`
and `K'` is isomorphic to the Fourier–Mukai functor of their convolution
(`fourierMukai_comp_of_flat`). The file also contains flat base change (`derivedBaseChangeIso`) and
the projection formula for a flat morphism (`derivedProjectionFormulaIso`). The derived functors are
assumed to exist, and no complex is assumed to be bounded.

The instance `CategoryTheory.catToReflQuiver` is removed from instance search in this file, so that
the morphisms in the statements are those of the category structures.

## References

* The Stacks Project, Tags 0FYS (composition), 08IB (derived base change) and 08EU (projection
  formula).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite TopologicalSpace
  AlgebraicGeometry HomologicalComplex

universe u

attribute [-instance] CategoryTheory.catToReflQuiver

namespace MathlibExt.AlgebraicGeometry.FourierMukai

open Internal TensorSheaf CellularResolution CellularPullback BifunctorColimits KernelComparison

noncomputable section

attribute [local instance] HasDerivedCategory.standard

/-- The composition of computations of derived functors on complexes. -/
private def compD {X Y Z : Scheme.{u}} {G₁ : D X ⥤ D Y} {G₂ : D Y ⥤ D Z}
    {M₁ : Cochains X ⥤ Cochains Y} {M₂ : Cochains Y ⥤ Cochains Z} (e₁ : QQ X ⋙ G₁ ≅ M₁ ⋙ QQ Y)
    (e₂ : M₁ ⋙ QQ Y ⋙ G₂ ≅ M₁ ⋙ M₂ ⋙ QQ Z) : QQ X ⋙ G₁ ⋙ G₂ ≅ (M₁ ⋙ M₂) ⋙ QQ Z :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ G₂ ≪≫ Functor.associator _ _ _ ≪≫
    e₂ ≪≫ (Functor.associator _ _ _).symm

section Pullback

variable [HasDerivedPullbacks.{u}] {T V T' V' : Scheme.{u}} (p : T ⟶ V) (q : T' ⟶ T) (p' : T' ⟶ V')
  (v : V' ⟶ V) (comm : q ≫ p = p' ≫ v) [Flat p] [Flat q] [Flat p'] [Flat v]

/-- **Composition of derived pullbacks along flat morphisms.** -/
private def pullCompD :
    derivedPullback p ⋙ derivedPullback q ≅ derivedPullback v ⋙ derivedPullback p' :=
  descendIso (compD (pullD p) (Functor.isoWhiskerLeft (PC p) (pullD q)))
    (compD (pullD v) (Functor.isoWhiskerLeft (PC v) (pullD p')))
    (NatIso.mapHomologicalComplex (swapIso p q p' v comm) (ComplexShape.up ℤ))

end Pullback

section Pushforward

variable [HasDerivedPushforwards.{u}] {X Y : Scheme.{u}}

/-- The derived direct image, on K-injective resolutions. -/
private def pushR (f : X ⟶ Y) : QQ X ⋙ derivedPushforward f ≅ (RX X ⋙ pushC f) ⋙ QQ Y :=
  Functor.isoWhiskerRight (RXIso X) (derivedPushforward f) ≪≫ Functor.associator _ _ _ ≪≫
    pushD f (RX X) (fun _ => inferInstance)

variable {T V T' V' : Scheme.{u}} (p : T ⟶ V) (q : T' ⟶ T) (p' : T' ⟶ V')
  (v : V' ⟶ V) (comm : q ≫ p = p' ≫ v) [Flat q] [Flat p']

omit [HasDerivedPushforwards.{u}] [Flat q] [Flat p'] in
/-- Direct images of complexes along a commutative square. -/
private def pushIsoC : pushC p' ⋙ pushC v ≅ pushC q ⋙ pushC p :=
  NatIso.mapHomologicalComplex (pushIso p q p' v comm) (ComplexShape.up ℤ)

/-- **Composition of derived direct images.** -/
private def pushCompD :
    derivedPushforward p' ⋙ derivedPushforward v ≅ derivedPushforward q ⋙ derivedPushforward p :=
  descendIso
    (compD (pushR p') (pushD v (RX T' ⋙ pushC p') fun _ => isKInjective_pushC p' _))
    (compD (pushR q) (pushD p (RX T' ⋙ pushC q) fun _ => isKInjective_pushC q _))
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (RX T') (pushIsoC p q p' v comm) ≪≫
      (Functor.associator _ _ _).symm)

end Pushforward

section Representatives

variable {X : Scheme.{u}}

/-- A complex that represents an object of the derived category. -/
private def repr (K : D X) : Cochains X := (QQ X).objPreimage K

/-- The object of the derived category represented by a complex. -/
private def reprIso (K : D X) : (QQ X).obj (repr K) ≅ K := (QQ X).objObjPreimageIso K

/-- A cellular complex that represents an object of the derived category. -/
private def reprC (K : D X) : Cochains X := (cX X).obj ((RX X).obj (repr K))

/-- The object of the derived category represented by a cellular complex. -/
private def reprCIso (K : D X) : (QQ X).obj (reprC K) ≅ K :=
  (cXIso X).app _ ≪≫ (RXIso X).symm.app _ ≪≫ reprIso K

private lemma cell_reprC (K : D X) : Cell (GG X) (reprC K) := cell_res (GG X) _

private lemma qcoh_repr {K : D X} (hK : quasicoherent X K) : QCoh (repr K) :=
  (quasicoherent_Q_iff _).1 ((quasicoherent X).prop_of_iso (reprIso K).symm hK)

private lemma hasCellModels_reprC {K : D X} (hK : quasicoherent X K) :
    HasCellModels (reprC K) := hasCellModels_res _ (qcoh_RX (qcoh_repr hK))

end Representatives

section Tensor

variable [HasDerivedTensors.{u}] {X Y : Scheme.{u}}

/-- The derived tensor product with isomorphic objects. -/
private def tensCongr {K K' : D X} (e : K ≅ K') :
    tensorRightDerived X K ≅ tensorRightDerived X K' :=
  (derivedTensor X).flip.mapIso e

/-- **Compatibility of derived pullback along a flat morphism with derived tensor products.** -/
private def pullTensorD [HasDerivedPullbacks.{u}] (f : X ⟶ Y) [Flat f] (K : D Y) :
    tensorRightDerived Y K ⋙ derivedPullback f ≅
      derivedPullback f ⋙ tensorRightDerived X ((derivedPullback f).obj K) :=
  Functor.isoWhiskerRight (tensCongr (reprCIso K).symm) (derivedPullback f) ≪≫
    descendIso
      (compD (tensD₂ (cell_reprC K)) (Functor.isoWhiskerLeft _ (pullD f)))
      (compD (pullD f) (Functor.isoWhiskerLeft (PC f) (tensD₂ (cell_pullback f (cell_reprC K)))))
      (pullTNat f (reprC K)) ≪≫
    Functor.isoWhiskerLeft (derivedPullback f) (tensCongr ((pullD f).symm.app (reprC K) ≪≫
      (derivedPullback f).mapIso (reprCIso K)))

omit [HasDerivedTensors.{u}] in
/-- The associativity of total tensor products, with two fixed factors. -/
private def assocC (A : Cochains X ⥤ Cochains X) (a b : Cochains X) :
    (A ⋙ T₁ (curriedTensor X.Modules) a) ⋙ T₁ (curriedTensor X.Modules) b ≅
      A ⋙ T₁ (curriedTensor X.Modules) (TX a b) :=
  NatIso.ofComponents (fun E => HomologicalComplex.associator (A.obj E) a b) fun g =>
    MonoidalCategory.associator_naturality_left (C := CochainComplex X.Modules ℤ) (A.map g) a b

/-- **Associativity of the derived tensor product.** -/
private def tensorAssocD (K₁ K₂ : D X) : tensorRightDerived X K₁ ⋙ tensorRightDerived X K₂ ≅
    tensorRightDerived X (((derivedTensor X).obj K₁).obj K₂) :=
  Functor.isoWhiskerRight (tensCongr (reprCIso K₁).symm) _ ≪≫
    Functor.isoWhiskerLeft _ (tensCongr (reprCIso K₂).symm) ≪≫
    descendIso
      (compD (M₁ := cX X ⋙ T₁ (curriedTensor X.Modules) (reprC K₁))
        (Functor.isoWhiskerRight (cXIso X).symm _ ≪≫ Functor.associator _ _ _ ≪≫
          tensD₁ (cX X) (cell_res (GG X)) (reprC K₁))
        (Functor.isoWhiskerLeft _ (tensD₂ (cell_reprC K₂))))
      (Functor.isoWhiskerRight (cXIso X).symm _ ≪≫ Functor.associator _ _ _ ≪≫
          tensD₁ (cX X) (cell_res (GG X)) (TX (reprC K₁) (reprC K₂)))
      (assocC (cX X) (reprC K₁) (reprC K₂)) ≪≫
    tensCongr ((tensD₂ (cell_reprC K₂)).symm.app (reprC K₁) ≪≫
      (tensorRightDerived X _).mapIso (reprCIso K₁) ≪≫ (tensCongr (reprCIso K₂)).app K₁)

/-- The derived tensor product preserves quasi-coherent cohomology. -/
private lemma quasicoherent_tensor {M K : D X} (hM : quasicoherent X M) (hK : quasicoherent X K) :
    quasicoherent X ((tensorRightDerived X K).obj M) := by
  let I := (RX X).obj (repr M)
  let c := reprC K
  let e : (QQ X).obj (TX c I) ≅ (tensorRightDerived X K).obj M :=
    (QQ X).mapIso ((braidT c).symm.app I) ≪≫ (tensD₂ (cell_reprC K)).symm.app I ≪≫
      (tensorRightDerived X _).mapIso ((RXIso X).symm.app _ ≪≫ reprIso M) ≪≫
        (tensCongr (reprCIso K)).app M
  refine (quasicoherent X).prop_of_iso e ((quasicoherent_Q_iff _).2 ?_)
  exact qcoh_tensor (hasCellModels_reprC hK) I (qcoh_RX (qcoh_repr hM))

omit [HasDerivedTensors.{u}] in
/-- The derived pullback along a flat morphism preserves quasi-coherent cohomology. -/
private lemma quasicoherent_pullback [HasDerivedPullbacks.{u}] (f : X ⟶ Y) [Flat f] {M : D Y}
    (hM : quasicoherent Y M) : quasicoherent X ((derivedPullback f).obj M) :=
  (quasicoherent X).prop_of_iso ((pullD f).symm.app (repr M) ≪≫
    (derivedPullback f).mapIso (reprIso M))
      ((quasicoherent_Q_iff _).2 (qcoh_pullC f (qcoh_repr hM)))

end Tensor

section BaseChange

variable [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] {T V T' V' : Scheme.{u}}
  {q : T' ⟶ T} {p' : T' ⟶ V'} {p : T ⟶ V} {v : V' ⟶ V} (H : IsPullback q p' p v)

omit [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] in
/-- The base change morphism on K-injective resolutions. -/
private def bcNat : (RX T ⋙ pushC p) ⋙ PC v ⟶ (RX T ⋙ PC q) ⋙ RX T' ⋙ pushC p' where
  app E := bcC H ((iX T').app ((PC q).obj ((RX T).obj E)))
  naturality _ _ f := bcC_naturality H _ _ ((RX T).map f)
    ((RX T').map ((PC q).map ((RX T).map f)))
      ((iX T').naturality ((PC q).map ((RX T).map f)))

/-- **Unbounded flat base change.** Consider a cartesian square of schemes with sides
$q : T' \to T$, $p' : T' \to V'$, $p : T \to V$ and $v : V' \to V$, where $p$ is quasi-compact and
quasi-separated and $v$ is flat. This is an isomorphism $Lv^*(Rp_* M) \cong Rp'_*(Lq^* M)$, natural
in the complexes $M \in D(T)$ with quasi-coherent cohomology sheaves. Here $D$ is the unbounded
derived category of sheaves of modules, and derived pullback and pushforward are the total derived
functors, assumed to exist (`HasDerivedPullbacks`, `HasDerivedPushforwards`).

Source: Stacks 08IB (flat case); formalized here. -/
def derivedBaseChangeIso [QuasiCompact p] [QuasiSeparated p] [Flat v] :
    (quasicoherent T).ι ⋙ derivedPushforward p ⋙ derivedPullback v ≅
      (quasicoherent T).ι ⋙ derivedPullback q ⋙ derivedPushforward p' :=
  haveI : Flat q := MorphismProperty.of_isPullback H.flip inferInstance
  descend (quasicoherent T) (compD (pushR p) (Functor.isoWhiskerLeft _ (pullD v)))
    (compD (M₁ := RX T ⋙ PC q) (Functor.isoWhiskerRight (RXIso T) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (RX T) (pullD q))
        (Functor.isoWhiskerLeft _ (pushR p'))) (bcNat H) fun E hE =>
      quasiIso_bcC H _ (qcoh_RX ((quasicoherent_Q_iff E).1 hE))
        (qcoh_RX (qcoh_pullC q (qcoh_RX ((quasicoherent_Q_iff E).1 hE))))

end BaseChange

section Projection

variable [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] [HasDerivedTensors.{u}]
  {T V : Scheme.{u}} (p : T ⟶ V)

/-- The derived tensor product with a fixed cellular complex, as a first factor. -/
private def tensT₂ {L : Cochains V} (hL : Cell (GG V) L) :
    QQ V ⋙ tensorRightDerived V ((QQ V).obj L) ≅ T₂ (curriedTensor V.Modules) L ⋙ QQ V :=
  tensD₂ hL ≪≫ Functor.isoWhiskerRight (braidT L) (QQ V)

omit [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] [HasDerivedTensors.{u}] in
/-- The projection morphism on K-injective resolutions, with a fixed complex on the base. -/
private def projNat₁ (c : Cochains V) : (RX T ⋙ pushC p) ⋙ T₂ (curriedTensor V.Modules) c ⟶
    (RX T ⋙ T₂ (curriedTensor T.Modules) ((PC p).obj c)) ⋙ RX T ⋙ pushC p where
  app E := projγ p ((iX T).app (TX ((PC p).obj c) ((RX T).obj E)))
  naturality E E' f := by
    let b := (RX T).map f
    refine projγ_naturality p ((iX T).app (TX ((PC p).obj c) ((RX T).obj E)))
      ((iX T).app (TX ((PC p).obj c) ((RX T).obj E'))) (𝟙 c) b
        ((RX T).map (Tmap (curriedTensor T.Modules) (𝟙 ((PC p).obj c)) b)) ?_
    rw [CategoryTheory.Functor.map_id]
    exact (iX T).naturality (Tmap (curriedTensor T.Modules) (𝟙 ((PC p).obj c)) b)

/-- **Unbounded projection formula for a flat morphism.** Let $p : T \to V$ be a flat, quasi-compact
and quasi-separated morphism of schemes and let $K \in D(V)$ have quasi-coherent cohomology sheaves
(`hK`). This is an isomorphism $Rp_* M \otimes^L K \cong Rp_*(M \otimes^L Lp^* K)$, natural in the
complexes $M \in D(T)$ with quasi-coherent cohomology sheaves. Here $D$ is the unbounded derived
category of sheaves of modules, and derived pullback, pushforward and tensor product are the total
derived functors, assumed to exist (`HasDerivedPullbacks`, `HasDerivedPushforwards`,
`HasDerivedTensors`).

Source: Stacks 08EU (flat case); formalized here. -/
def derivedProjectionFormulaIso [Flat p] [QuasiCompact p] [QuasiSeparated p] (K : D V)
    (hK : quasicoherent V K) :
    (quasicoherent T).ι ⋙ derivedPushforward p ⋙ tensorRightDerived V K ≅
      (quasicoherent T).ι ⋙ tensorRightDerived T ((derivedPullback p).obj K) ⋙
        derivedPushforward p :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (tensCongr (reprCIso K).symm)) ≪≫
    descend (quasicoherent T)
      (compD (pushR p) (Functor.isoWhiskerLeft _ (tensT₂ (cell_reprC K))))
      (compD (M₁ := RX T ⋙ T₂ (curriedTensor T.Modules) ((PC p).obj (reprC K)))
        (Functor.isoWhiskerRight (RXIso T) _ ≪≫ Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (RX T) (tensT₂ (cell_pullback p (cell_reprC K))))
        (Functor.isoWhiskerLeft _ (pushR p))) (projNat₁ p (reprC K)) (fun E hE => by
        have hI : QCoh ((RX T).obj E) := qcoh_RX ((quasicoherent_Q_iff E).1 hE)
        have hc := hasCellModels_reprC hK
        let γ : TX ((PC p).obj (reprC K)) ((RX T).obj E) ⟶ (RX T).obj _ := (iX T).app _
        have h1 : QuasiIso γ :=
          CochainComplex.kInjectiveResolutionInclusion_quasiIso.{u} T.Modules _
        exact quasiIso_projγ p γ hc hI (qcoh_RX (qcoh_tensor_pull p hc _ hI))) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensCongr ((pullD p).symm.app (reprC K) ≪≫
      (derivedPullback p).mapIso (reprCIso K))) (derivedPushforward p))

omit [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] [HasDerivedTensors.{u}] in
/-- The projection morphism on cellular resolutions, with a fixed complex on the source. -/
private def projNat₂ (C : Cochains V ⥤ Cochains V) (I : Cochains T) :
    C ⋙ T₁ (curriedTensor V.Modules) ((pushC p).obj I) ⟶
      (C ⋙ PC p) ⋙ T₁ (curriedTensor T.Modules) I ⋙ RX T ⋙ pushC p where
  app E := projγ p ((iX T).app (TX ((PC p).obj (C.obj E)) I))
  naturality E E' f := by
    let a := C.map f
    have h1 := projγ_naturality p ((iX T).app (TX ((PC p).obj (C.obj E)) I))
      ((iX T).app (TX ((PC p).obj (C.obj E')) I)) a (𝟙 I)
        ((RX T).map (Tmap (curriedTensor T.Modules) ((PC p).map a) (𝟙 I)))
          ((iX T).naturality (Tmap (curriedTensor T.Modules) ((PC p).map a) (𝟙 I)))
    rw [CategoryTheory.Functor.map_id] at h1
    exact h1

/-- A K-injective complex that represents an object of the derived category. -/
private def reprI {X : Scheme.{u}} (K : D X) : Cochains X := (RX X).obj (repr K)

omit [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] [HasDerivedTensors.{u}] in
/-- The object of the derived category represented by a K-injective complex. -/
private def reprIIso {X : Scheme.{u}} (K : D X) : (QQ X).obj (reprI K) ≅ K :=
  (RXIso X).symm.app _ ≪≫ reprIso K

/-- Cellular resolutions of K-injective resolutions. -/
private abbrev CX (X : Scheme.{u}) : Cochains X ⥤ Cochains X := RX X ⋙ cX X

omit [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] [HasDerivedTensors.{u}] in
/-- Cellular resolutions of K-injective resolutions are the identity on the derived category. -/
private def CXIso (X : Scheme.{u}) : QQ X ≅ CX X ⋙ QQ X :=
  RXIso X ≪≫ Functor.isoWhiskerLeft (RX X) (cXIso X).symm ≪≫ (Functor.associator _ _ _).symm

/-- The derived tensor product with a K-injective complex followed by the derived direct image, on
cellular complexes. -/
private def tensPushD (A : Cochains V ⥤ Cochains T) (hA : ∀ E, Cell (GG T) (A.obj E))
    (I : Cochains T) : A ⋙ QQ T ⋙ tensorRightDerived T ((QQ T).obj I) ⋙ derivedPushforward p ≅
      A ⋙ (T₁ (curriedTensor T.Modules) I ⋙ RX T ⋙ pushC p) ⋙ QQ V :=
  let e₁ : (A ⋙ QQ T ⋙ tensorRightDerived T ((QQ T).obj I)) ⋙ derivedPushforward p ≅
      (A ⋙ T₁ (curriedTensor T.Modules) I ⋙ QQ T) ⋙ derivedPushforward p :=
    Functor.isoWhiskerRight (tensD₁ A hA I) (derivedPushforward p)
  let e₂ : (A ⋙ T₁ (curriedTensor T.Modules) I) ⋙ QQ T ⋙ derivedPushforward p ≅
      (A ⋙ T₁ (curriedTensor T.Modules) I) ⋙ (RX T ⋙ pushC p) ⋙ QQ V :=
    Functor.isoWhiskerLeft (A ⋙ T₁ (curriedTensor T.Modules) I) (pushR p)
  Iso.refl _ ≪≫ e₁ ≪≫ Iso.refl _ ≪≫ e₂ ≪≫ Iso.refl _

/-- **The projection formula, with a fixed object `N` on the source.** An isomorphism of functors
between `Rp_* (Lp^* M ⊗ᴸ N)` and `M ⊗ᴸ Rp_* N`, for `M` with quasi-coherent cohomology. -/
private def projectionD' [Flat p] [QuasiCompact p] [QuasiSeparated p] (N : D T)
    (hN : quasicoherent T N) :
    (quasicoherent V).ι ⋙ derivedPullback p ⋙ tensorRightDerived T N ⋙ derivedPushforward p ≅
      (quasicoherent V).ι ⋙ tensorRightDerived V ((derivedPushforward p).obj N) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (tensCongr (reprIIso N).symm) _)) ≪≫
    (descend (quasicoherent V)
      (M := CX V ⋙ T₁ (curriedTensor V.Modules) ((pushC p).obj (reprI N)))
      (Functor.isoWhiskerRight (CXIso V) _ ≪≫ Functor.associator _ _ _ ≪≫
        tensD₁ (CX V) (fun _ => cell_res (GG V) _) ((pushC p).obj (reprI N)))
      (compD (M₁ := CX V ⋙ PC p) (Functor.isoWhiskerRight (CXIso V) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (CX V) (pullD p))
          (tensPushD p (CX V ⋙ PC p) (fun _ => cell_pullback p (cell_res (GG V) _)) (reprI N)))
      (projNat₂ p (CX V) (reprI N)) (fun E hE => by
        have hc : HasCellModels ((CX V).obj E) :=
          hasCellModels_res _ (qcoh_RX ((quasicoherent_Q_iff E).1 hE))
        have hI : QCoh (reprI N) := qcoh_RX (qcoh_repr hN)
        let γ : TX ((PC p).obj ((CX V).obj E)) (reprI N) ⟶ (RX T).obj _ := (iX T).app _
        have h1 : QuasiIso γ :=
          CochainComplex.kInjectiveResolutionInclusion_quasiIso.{u} T.Modules _
        have h2 : (reprI N).IsKInjective := inferInstanceAs ((RX T).obj (repr N)).IsKInjective
        have h3 : ∀ n, Injective ((reprI N).X n) := fun n =>
          inferInstanceAs (Injective (((RX T).obj (repr N)).X n))
        exact quasiIso_projγ p γ hc hI (qcoh_RX (qcoh_tensor_pull p hc _ hI)))).symm ≪≫
    Functor.isoWhiskerLeft _ (tensCongr ((pushD p (RX T) (fun _ => inferInstance)).symm.app (repr N)
      ≪≫ (derivedPushforward p).mapIso (reprIIso N)))

end Projection

section Squares

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

private lemma isPullback_pr12_pr23 :
    IsPullback (pr12 f g h) (pr23 f g h) (pullback.snd f g) (pullback.fst g h) := by
  have h1 : IsPullback (pr23 f g h ≫ pullback.snd g h) (pr12 f g h) h (pullback.snd f g ≫ g) := by
    rw [pr23, pullback.lift_snd, ← pullback.condition (f := f) (g := g)]
    exact (IsPullback.of_hasPullback (pullback.fst f g ≫ f) h).flip
  exact (IsPullback.of_right h1 (by rw [pr23, pullback.lift_fst])
    (IsPullback.of_hasPullback g h).flip).flip

private lemma isPullback_pr12_pr13 :
    IsPullback (pr12 f g h) (pr13 f g h) (pullback.fst f g) (pullback.fst f h) := by
  have h1 : IsPullback (pr13 f g h ≫ pullback.snd f h) (pr12 f g h) h (pullback.fst f g ≫ f) := by
    rw [pr13, pullback.lift_snd]
    exact (IsPullback.of_hasPullback (pullback.fst f g ≫ f) h).flip
  exact (IsPullback.of_right h1 (by rw [pr13, pullback.lift_fst])
    (IsPullback.of_hasPullback f h).flip).flip

private lemma pr13_snd : pr13 f g h ≫ pullback.snd f h = pr23 f g h ≫ pullback.snd g h := by
  rw [pr13, pr23, pullback.lift_snd, pullback.lift_snd]

end Squares

end

end MathlibExt.AlgebraicGeometry.FourierMukai

namespace WantedExt.AlgebraicGeometry.FourierMukaiWanted

open MathlibExt.AlgebraicGeometry.FourierMukai

attribute [local instance] HasDerivedCategory.standard

/-- **Composition of Fourier–Mukai functors, flat case.** Let $f : X \to S$, $g : Y \to S$
and $h : Z \to S$ be quasi-compact, quasi-separated, flat morphisms of schemes, and let
$K \in D(X \times_S Y)$ and $K' \in D(Y \times_S Z)$ have quasi-coherent cohomology sheaves.
Then there is an isomorphism $\Phi_{K'}(\Phi_K(M)) \cong \Phi_{K \star K'}(M)$, natural in the
complexes $M \in D(X)$ with quasi-coherent cohomology sheaves, where $\Phi$ is the Fourier–Mukai
functor `fourierMukai` and
$K \star K' = R\mathrm{pr}_{13,*}(L\mathrm{pr}_{12}^* K \otimes^L L\mathrm{pr}_{23}^* K')$ is the
convolution `convolution` on $X \times_S Z$. Here $D$ is the unbounded derived category of sheaves
of modules, and derived pullback, pushforward and tensor product are the total derived functors,
assumed to exist (`HasDerivedPullbacks`, `HasDerivedPushforwards`, `HasDerivedTensors`).

Source: Stacks 0FYS (flat case), 08IB and 08EU. -/
theorem fourierMukai_comp_of_flat {S X Y Z : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    [QuasiCompact h] [QuasiSeparated h] [Flat f] [Flat g] [Flat h]
    (K : D (pullback f g)) (K' : D (pullback g h))
    (hK : quasicoherent (pullback f g) K)
    (hK' : quasicoherent (pullback g h) K')
    [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] [HasDerivedTensors.{u}] :
    Nonempty
      ((quasicoherent X).ι ⋙ fourierMukai f g K ⋙ fourierMukai g h K' ≅
        (quasicoherent X).ι ⋙ fourierMukai f h (convolution f g h K K')) := by
  have H₁ := isPullback_pr12_pr23 f g h
  have H₂ := isPullback_pr12_pr13 f g h
  have i₁ : Flat (pr12 f g h) := inferInstanceAs (Flat (pullback.fst (pullback.fst f g ≫ f) h))
  have i₂ : Flat (pr23 f g h) := MorphismProperty.of_isPullback H₁ inferInstance
  have i₃ : QuasiCompact (pr23 f g h) := MorphismProperty.of_isPullback H₁ inferInstance
  have i₄ : QuasiSeparated (pr23 f g h) := MorphismProperty.of_isPullback H₁ inferInstance
  have i₅ : Flat (pr13 f g h) := MorphismProperty.of_isPullback H₂ inferInstance
  have i₆ : QuasiCompact (pr13 f g h) := MorphismProperty.of_isPullback H₂ inferInstance
  have i₇ : QuasiSeparated (pr13 f g h) := MorphismProperty.of_isPullback H₂ inferInstance
  have hK₁ := quasicoherent_pullback (pr12 f g h) hK
  have hN : quasicoherent (tripleProduct f g h) (convolutionTensor f g h K K') :=
    quasicoherent_tensor hK₁ (quasicoherent_pullback (pr23 f g h) hK')
  exact ⟨fourierMukaiCompIsoOfComparisons f g h K K'
    (fun M => quasicoherent_tensor (quasicoherent_pullback (pullback.fst f g) M.property) hK)
    (fun M => quasicoherent_tensor (quasicoherent_pullback (pr12 f g h)
      (quasicoherent_pullback (pullback.fst f g) M.property)) hK₁)
    (fun M => quasicoherent_pullback (pullback.fst f h) M.property)
    (derivedBaseChangeIso H₁) (pullTensorD (pr12 f g h) K)
    (derivedProjectionFormulaIso (pr23 f g h) K' hK') (tensorAssocD _ _)
    (pullCompD (pullback.fst f g) (pr12 f g h) (pr13 f g h) (pullback.fst f h) H₂.w)
    (pushCompD (pullback.snd f h) (pr13 f g h) (pr23 f g h) (pullback.snd g h) (pr13_snd f g h))
    (projectionD' (pr13 f g h) _ hN)⟩

end WantedExt.AlgebraicGeometry.FourierMukaiWanted
