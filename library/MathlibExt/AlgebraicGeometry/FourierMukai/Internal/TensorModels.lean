/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import MathlibExt.AlgebraicGeometry.FourierMukai.Internal.AffineModels
public import MathlibExt.AlgebraicGeometry.FourierMukai.Internal.TotalMaps
public import MathlibExt.AlgebraicGeometry.Modules.TensorPowSectionSupport
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CellularPullback

/-!
# Tensor products of affine models

For a commutative ring `R`, the sheaf on `Spec R` associated to a tensor product of modules is the
tensor product of the associated sheaves (`isIso_tildeTensor`). The total tensor product of affine
models of two complexes of module sheaves, the first of which is cellular with a cellular model, is
an affine model of their total tensor product (`IsModel.tensor`). The cellular resolution of a
K-injective complex of module sheaves with injective terms and quasi-coherent cohomology has
cellular affine models over all affine open subsets (`hasCellModels_res`). The total tensor product
of a cellular complex with such models and a K-injective complex with injective terms and
quasi-coherent cohomology has quasi-coherent cohomology (`qcoh_tensor`). Pullback commutes with
total tensor products (`pullTNat`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite TopologicalSpace
  AlgebraicGeometry HomologicalComplex
open scoped ZeroObject

universe u

namespace MathlibExt.AlgebraicGeometry.FourierMukai.Internal

open PullbackSections FlatBaseChange TensorSheaf CellularResolution CellularFlat CellularPullback
  SectionExt BifunctorColimits BifunctorComparison DerivedAdjunction AffineVanishing
  CoherentClosure
open KernelComparison (PC)

noncomputable section

section TildeTensor

section Colimit

/-- A natural transformation between functors that preserve a colimit is an isomorphism at the
colimit if it is one on the diagram. -/
private lemma isIso_app_pt {J C D : Type*} [Category* J] [Category* C] [Category* D] {F G : C ⥤ D}
    (τ : F ⟶ G) {K : J ⥤ C} {c : Cocone K} (hc : IsColimit c) [PreservesColimit K F]
    [PreservesColimit K G] (h : ∀ j, IsIso (τ.app (K.obj j))) : IsIso (τ.app c.pt) := by
  let e : K ⋙ F ≅ K ⋙ G := NatIso.ofComponents (fun j => asIso (τ.app (K.obj j)))
    (fun f => τ.naturality (K.map f))
  let i := (isColimitOfPreserves F hc).coconePointsIsoOfNatIso (isColimitOfPreserves G hc) e
  have h1 : τ.app c.pt = i.hom := by
    apply (isColimitOfPreserves F hc).hom_ext
    intro j
    exact (τ.naturality (c.ι.app j)).trans
      (IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimitOfPreserves F hc)
        (isColimitOfPreserves G hc) e j).symm
  rw [h1]
  infer_instance

/-- **Colimit-preserving functors on modules.** A natural transformation between functors on modules
that preserve small colimits is an isomorphism if it is one at the ring. -/
private theorem isIso_app_of_self {R : CommRingCat.{u}} {D : Type*} [Category* D]
    {F G : ModuleCat.{u} R ⥤ D} [PreservesColimitsOfSize.{u, u} F]
    [PreservesColimitsOfSize.{u, u} G] (τ : F ⟶ G) (h : IsIso (τ.app (ModuleCat.of R R)))
    (M : ModuleCat.{u} R) : IsIso (τ.app M) := by
  have h1 : ∀ ι : Type u, IsIso (τ.app (ModuleCat.of R (ι →₀ R))) := fun ι =>
    isIso_app_pt τ (ModuleCat.finsuppCoconeIsColimit R R ι) fun _ => h
  let g : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hg : Function.Surjective g := fun x => ⟨Finsupp.single x 1, by simp [g]⟩
  let k : (LinearMap.ker g →₀ R) →ₗ[R] (M →₀ R) := Finsupp.linearCombination R Subtype.val
  have hk : Function.Exact k g := by
    rw [LinearMap.exact_iff, Finsupp.range_linearCombination, Subtype.range_coe_subtype]
    exact (Submodule.span_eq (LinearMap.ker g)).symm
  have : PreservesFiniteColimits F := PreservesColimitsOfSize.preservesFiniteColimits F
  have : PreservesFiniteColimits G := PreservesColimitsOfSize.preservesFiniteColimits G
  refine isIso_app_pt τ (ModuleCat.isColimitCokernelCofork (ModuleCat.ofHom k) (ModuleCat.ofHom g)
    hk hg) fun j => ?_
  cases j with
  | zero => exact h1 _
  | one => exact h1 _

end Colimit

section Pairing

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (W : X.Opens) (ψ : A ⟶ Γ(X, W))

/-- The pairing of sections `Γ(F, W) ⊗ Γ(G, W) ⟶ Γ(F ⊗ G, W)`, as a map of `A`-modules. -/
def pairM (F G : X.Modules) : (secM W ψ).obj F ⊗ (secM W ψ).obj G ⟶ (secM W ψ).obj (F ⊗ G) :=
  ModuleCat.ofHom (X := TensorProduct A (SecT W ψ F) (SecT W ψ G)) (Y := SecT W ψ (F ⊗ G))
    (TensorProduct.lift (LinearMap.mk₂ A
      (fun (s : SecT W ψ F) (t : SecT W ψ G) => (Scheme.Modules.tensorSections (U := W) s t :
        SecT W ψ (F ⊗ G)))
      (fun s s' t => Scheme.Modules.tensorSections_add_left s s' t)
      (fun a s t => Scheme.Modules.tensorSections_smul_left (ψ a) s t)
      (fun s t t' => Scheme.Modules.tensorSections_add_right s t t')
      (fun a s t => Scheme.Modules.tensorSections_smul_right (ψ a) s t)))

private lemma pairM_naturality {F F' G G' : X.Modules} (f : F ⟶ F') (g : G ⟶ G') :
    ((secM W ψ).map f ⊗ₘ (secM W ψ).map g) ≫ pairM W ψ F' G' =
      pairM W ψ F G ≫ (secM W ψ).map (f ⊗ₘ g) := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro s t
  exact (Scheme.Modules.tensorHom_app_tensorSections f g s t).symm

private lemma pairM_naturality_left {F F' : X.Modules} (f : F ⟶ F') (G : X.Modules) :
    (secM W ψ).map f ▷ (secM W ψ).obj G ≫ pairM W ψ F' G =
      pairM W ψ F G ≫ (secM W ψ).map (f ▷ G) := by
  have h1 := pairM_naturality W ψ f (𝟙 G)
  rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h1

private lemma pairM_naturality_right (F : X.Modules) {G G' : X.Modules} (g : G ⟶ G') :
    (secM W ψ).obj F ◁ (secM W ψ).map g ≫ pairM W ψ F G' =
      pairM W ψ F G ≫ (secM W ψ).map (F ◁ g) := by
  have h1 := pairM_naturality W ψ (𝟙 F) g
  rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h1

end Pairing

section Tilde

variable {R : CommRingCat.{u}}

/-- Morphisms out of the sheaf associated to a tensor product. -/
private lemma tilde_tensor_hom_ext {N M : ModuleCat.{u} R} {G : (Spec R).Modules}
    {f g : (tilde.functor R).obj (N ⊗ M) ⟶ G}
    (h : ∀ (y : N) (x : M), f.app ⊤ (tilde.toOpen (N ⊗ M) ⊤ (y ⊗ₜ[R] x)) =
      g.app ⊤ (tilde.toOpen (N ⊗ M) ⊤ (y ⊗ₜ[R] x))) : f = g := by
  apply (tilde.adjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro y x
  exact h y x

private lemma top_smul (G : (Spec R).Modules) (c : R) (z : Γ(G, ⊤)) :
    c • z = (Scheme.ΓSpecIso R).inv c • z :=
  (Scheme.Modules.smul_Spec_def (M := G) c z).trans
    (congrArg (· • z) congr($((Spec R).presheaf.map_id _) ((Scheme.ΓSpecIso R).inv c)))

/-- Global sections with the two descriptions of their module structure. -/
private def topIso : secM (⊤ : (Spec R).Opens) (Scheme.ΓSpecIso R).inv ⟶ moduleSpecΓFunctor where
  app G := ModuleCat.ofHom (X := SecT (⊤ : (Spec R).Opens) (Scheme.ΓSpecIso R).inv G)
    (Y := moduleSpecΓFunctor.obj G)
    { toFun := fun z => z
      map_add' := fun _ _ => rfl
      map_smul' := fun c z => (top_smul G c z).symm }

/-- Global sections of the sheaf associated to a module, as a linear map. -/
private def unitTop (N : ModuleCat.{u} R) :
    N ⟶ (secM (⊤ : (Spec R).Opens) (Scheme.ΓSpecIso R).inv).obj ((tilde.functor R).obj N) :=
  ModuleCat.ofHom (X := N) (Y := SecT (⊤ : (Spec R).Opens) (Scheme.ΓSpecIso R).inv
      ((tilde.functor R).obj N))
    { toFun := fun y => tilde.toOpen N ⊤ y
      map_add' := fun x y => map_add (tilde.toOpen N ⊤).hom x y
      map_smul' := fun c x => (map_smul (tilde.toOpen N ⊤).hom c x).trans
        (top_smul ((tilde.functor R).obj N) c _) }

/-- **The sheaf associated to a tensor product.** -/
private def tildeTensor (N M : ModuleCat.{u} R) :
    (tilde.functor R).obj (N ⊗ M) ⟶ (tilde.functor R).obj N ⊗ (tilde.functor R).obj M :=
  (tilde.adjunction.homEquiv _ _).symm
    ((unitTop N ⊗ₘ unitTop M) ≫ pairM _ _ _ _ ≫ topIso.app _)

private lemma tildeTensor_toOpen (N M : ModuleCat.{u} R) (y : N) (x : M) :
    (tildeTensor N M).app ⊤ (tilde.toOpen (N ⊗ M) ⊤ (y ⊗ₜ[R] x)) =
      Scheme.Modules.tensorSections (L := (tilde.functor R).obj N) (M := (tilde.functor R).obj M)
        (U := ⊤) (tilde.toOpen N ⊤ y) (tilde.toOpen M ⊤ x) := by
  have h1 := (tilde.adjunction.homEquiv_unit (f := tildeTensor N M)).symm.trans
    (Equiv.apply_symm_apply _ _)
  exact congr($h1 (y ⊗ₜ[R] x))

private lemma tilde_map_toOpen {N N' : ModuleCat.{u} R} (f : N ⟶ N') (y : N) :
    ((tilde.functor R).map f).app ⊤ (tilde.toOpen N ⊤ y) = tilde.toOpen N' ⊤ (f y) :=
  congr($(tilde.toOpen_map_app f ⊤) y)

private lemma tildeTensor_naturality {N N' M M' : ModuleCat.{u} R} (f : N ⟶ N') (g : M ⟶ M') :
    (tilde.functor R).map (f ⊗ₘ g) ≫ tildeTensor N' M' =
      tildeTensor N M ≫ ((tilde.functor R).map f ⊗ₘ (tilde.functor R).map g) := by
  apply tilde_tensor_hom_ext
  intro y x
  refine (congrArg ((tildeTensor N' M').app ⊤) (tilde_map_toOpen (f ⊗ₘ g) (y ⊗ₜ[R] x))).trans ?_
  refine (tildeTensor_toOpen N' M' (f y) (g x)).trans ?_
  refine Eq.trans ?_ (congrArg (((tilde.functor R).map f ⊗ₘ (tilde.functor R).map g).app ⊤)
    (tildeTensor_toOpen N M y x)).symm
  refine Eq.trans ?_ (Scheme.Modules.tensorHom_app_tensorSections _ _ _ _).symm
  rw [tilde_map_toOpen, tilde_map_toOpen]

private lemma inv_tildeTensor_naturality_left {N N' : ModuleCat.{u} R} (f : N ⟶ N')
    (M : ModuleCat.{u} R) [IsIso (tildeTensor N M)] [IsIso (tildeTensor N' M)] :
    (tilde.functor R).map f ▷ (tilde.functor R).obj M ≫ inv (tildeTensor N' M) =
      inv (tildeTensor N M) ≫ (tilde.functor R).map (f ▷ M) := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  have h1 := tildeTensor_naturality f (𝟙 M)
  rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h1
  exact h1.symm

private lemma inv_tildeTensor_naturality_right (N : ModuleCat.{u} R) {M M' : ModuleCat.{u} R}
    (g : M ⟶ M') [IsIso (tildeTensor N M)] [IsIso (tildeTensor N M')] :
    (tilde.functor R).obj N ◁ (tilde.functor R).map g ≫ inv (tildeTensor N M') =
      inv (tildeTensor N M) ≫ (tilde.functor R).map (N ◁ g) := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  have h1 := tildeTensor_naturality (𝟙 N) g
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h1
  exact h1.symm

/-- `tildeTensor` as a natural transformation of functors of the first variable. -/
private def tildeTensorNat (M : ModuleCat.{u} R) : tensorRight M ⋙ tilde.functor R ⟶
    tilde.functor R ⋙ tensorRight ((tilde.functor R).obj M) where
  app N := tildeTensor N M
  naturality N N' f := by
    have h1 := tildeTensor_naturality f (𝟙 M)
    rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h1
    exact h1

/-- Tensoring with a module on the right is a left adjoint. -/
instance instIsLeftAdjointTensorRightModuleCat (M : ModuleCat.{u} R) :
    (tensorRight M).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight M)

/-- The unit constraint for the structure sheaf, seen as the sheaf associated to the ring. -/
private def lamR (M : ModuleCat.{u} R) : (tilde.functor R).obj (𝟙_ (ModuleCat.{u} R)) ⊗
    (tilde.functor R).obj M ⟶ (tilde.functor R).obj M :=
  (λ_ ((tilde.functor R).obj M)).hom

private instance isIso_lamR (M : ModuleCat.{u} R) : IsIso (lamR M) :=
  inferInstanceAs (IsIso (λ_ ((tilde.functor R).obj M)).hom)

private lemma tildeTensor_unit (M : ModuleCat.{u} R) :
    tildeTensor (𝟙_ (ModuleCat.{u} R)) M ≫ lamR M =
      (tilde.functor R).map (λ_ M).hom := by
  apply tilde_tensor_hom_ext
  intro y x
  refine Eq.trans ?_ (tilde_map_toOpen (λ_ M).hom (y ⊗ₜ[R] x)).symm
  refine (congrArg ((lamR M).app ⊤) (tildeTensor_toOpen (𝟙_ _) M y x)).trans ?_
  let r : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv (show R from y)
  refine (Scheme.Modules.leftUnitor_hom_app_tensorSections r (tilde.toOpen M ⊤ x)).trans ?_
  refine (top_smul ((tilde.functor R).obj M) (show R from y) _).symm.trans ?_
  exact (map_smul (tilde.toOpen M ⊤).hom (show R from y) x).symm

/-- **The sheaf associated to a tensor product of modules.** For modules `N` and `M` over a
commutative ring `R`, the canonical morphism from the sheaf on `Spec R` associated to `N ⊗ M` to the
tensor product of the sheaves associated to `N` and `M` is an isomorphism. -/
private theorem isIso_tildeTensor (N M : ModuleCat.{u} R) : IsIso (tildeTensor N M) := by
  refine isIso_app_of_self (tildeTensorNat M) ?_ N
  have h1 := tildeTensor_unit M
  have h2 : IsIso (tildeTensor (𝟙_ (ModuleCat.{u} R)) M ≫ lamR M) := by
    rw [h1]
    infer_instance
  exact IsIso.of_isIso_comp_right (tildeTensor (𝟙_ (ModuleCat.{u} R)) M) (lamR M)

end Tilde

section PullbackTensor

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The comparison of pullbacks and tensor products, on pulled back tensors of sections. -/
lemma pullbackTensorObjIso_pull {W : Y.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ W) (F G : Y.Modules)
    (s : Γ(F, W)) (t : Γ(G, W)) :
    (Scheme.Modules.pullbackTensorObjIso f F G).hom.app U
        (pull f h (F ⊗ G) (Scheme.Modules.tensorSections s t)) =
      Scheme.Modules.tensorSections (pull f h F s) (pull f h G t) := by
  let e := (Scheme.Modules.pullbackTensorObjIso f F G).hom
  have h1 := Scheme.Modules.pullbackTensorObjIso_hom_app_localPullback f s t
  have h2 := congr($(e.mapPresheaf.naturality (homOfLE h).op)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (F ⊗ G)).app W
      (Scheme.Modules.tensorSections s t)))
  refine h2.trans ((congrArg _ h1).trans ?_)
  exact Scheme.Modules.map_homOfLE_tensorSections h _ _

/-- The inverse of the comparison of pullbacks and tensor products, on sections. -/
private lemma pullbackTensorObjIso_inv_pull {W : Y.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ W)
    (F G : Y.Modules) (s : Γ(F, W)) (t : Γ(G, W)) :
    (Scheme.Modules.pullbackTensorObjIso f F G).inv.app U
        (Scheme.Modules.tensorSections (pull f h F s) (pull f h G t)) =
      pull f h (F ⊗ G) (Scheme.Modules.tensorSections s t) := by
  rw [← pullbackTensorObjIso_pull]
  exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c U)
    (Scheme.Modules.pullbackTensorObjIso f F G).hom_inv_id)
      (pull f h (F ⊗ G) (Scheme.Modules.tensorSections s t)))

variable {V : Y.Opens} (hV : IsAffineOpen V)

/-- **Tensor products of sections on the affine chart.** -/
private lemma theta₀_pairM {N M : ModuleCat.{u} Γ(Y, V)} {F G : Y.Modules}
    (n : N ⟶ (secM V (𝟙 _)).obj F) (m : M ⟶ (secM V (𝟙 _)).obj G) :
    theta₀ hV ((n ⊗ₘ m) ≫ pairM V (𝟙 _) F G) = tildeTensor N M ≫ (theta₀ hV n ⊗ₘ theta₀ hV m) ≫
      (Scheme.Modules.pullbackTensorObjIso hV.fromSpec F G).inv := by
  apply tilde_tensor_hom_ext
  intro y x
  refine (theta₀_toOpen hV _ _).trans ?_
  symm
  refine (congrArg (fun z => (Scheme.Modules.pullbackTensorObjIso hV.fromSpec F G).inv.app ⊤
    ((theta₀ hV n ⊗ₘ theta₀ hV m).app ⊤ z)) (tildeTensor_toOpen N M y x)).trans ?_
  refine (congrArg ((Scheme.Modules.pullbackTensorObjIso hV.fromSpec F G).inv.app ⊤)
    (Scheme.Modules.tensorHom_app_tensorSections (theta₀ hV n) (theta₀ hV m) _ _)).trans ?_
  rw [theta₀_toOpen, theta₀_toOpen]
  exact pullbackTensorObjIso_inv_pull hV.fromSpec hV.fromSpec_preimage_self.ge F G (n y) (m x)

end PullbackTensor

end TildeTensor

section TensorModel

section Instances

variable (X : Scheme.{u})

/-- The tensor product of module sheaves on a scheme is additive in both variables. -/
instance instMonoidalPreadditiveModules : MonoidalPreadditive X.Modules :=
  haveI (M : X.Modules) : (tensorLeft M).Additive := additive_of_isLeftAdjoint _
  haveI (M : X.Modules) : (tensorRight M).Additive := additive_of_isLeftAdjoint _
  { whiskerLeft_zero := fun {M _ _} => (tensorLeft M).map_zero _ _
    zero_whiskerRight := fun {M _ _} => (tensorRight M).map_zero _ _
    whiskerLeft_add := fun {M _ _} _ _ => (tensorLeft M).map_add
    add_whiskerRight := fun {M _ _} _ _ => (tensorRight M).map_add }

/-- Tensoring with a module sheaf on the left preserves small colimits. -/
private instance instPreservesColimitsTensorObj (M : X.Modules) :
    PreservesColimitsOfSize.{u, u} ((curriedTensor X.Modules).flip.flip.obj M) :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u} (tensorLeft M))

/-- Tensoring with `Zf U` on the right preserves finite limits. -/
private instance instPreservesFiniteLimitsTensorFlipZf (U : X.Opens) :
    PreservesFiniteLimits ((curriedTensor X.Modules).flip.obj (Zf U)) :=
  preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (Zf U))

variable {X} in
/-- Total tensor products of quasi-isomorphisms, with cellular first factors. -/
private lemma quasiIso_Tmap {K K' L L' : CochainComplex X.Modules ℤ} (hK : Cell (GG X) K)
    (hK' : Cell (GG X) K') (f : K ⟶ K') (g : L ⟶ L') [QuasiIso f] [QuasiIso g] :
    QuasiIso (Tmap (curriedTensor X.Modules) f g) := by
  have h3 : QuasiIso (Tmap (curriedTensor X.Modules) f (𝟙 L)) :=
    quasiIso_of_cell_left (curriedTensor X.Modules) (G' := GG X)
      (fun q h => epi_of_sections q h) hK hK' f _
  have h4 : QuasiIso (Tmap (curriedTensor X.Modules) (𝟙 K') g) :=
    quasiIso_of_cell (curriedTensor X.Modules) hK' g
  have h5 : Tmap (curriedTensor X.Modules) f (𝟙 L) ≫ Tmap (curriedTensor X.Modules) (𝟙 K') g =
      Tmap (curriedTensor X.Modules) f g := mapBifunctorMap_split (curriedTensor X.Modules) f g
  rw [← h5]
  exact quasiIso_comp _ _

end Instances

/-- The total tensor product of complexes of module sheaves. -/
abbrev TX {X : Scheme.{u}} (K L : CochainComplex X.Modules ℤ) : CochainComplex X.Modules ℤ :=
  T (curriedTensor X.Modules) K L

/-- The total tensor product of complexes of modules. -/
abbrev TR {R : CommRingCat.{u}} (N M : CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ := T (curriedTensor (ModuleCat.{u} R)) N M

section Pairing

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (W : X.Opens) (ψ : A ⟶ Γ(X, W))
  {N M : CochainComplex (ModuleCat.{u} A) ℤ} {K L : CochainComplex X.Modules ℤ}
  (n : N ⟶ ((secM W ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  (m : M ⟶ ((secM W ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj L)

/-- The components of the pairing of complexes of sections. -/
private abbrev pairT (p q : ℤ) : ((curriedTensor (ModuleCat.{u} A)).obj (N.X p)).obj (M.X q) ⟶
    (secM W ψ).obj (((curriedTensor X.Modules).obj (K.X p)).obj (L.X q)) :=
  (n.f p ⊗ₘ m.f q) ≫ pairM W ψ (K.X p) (L.X q)

private lemma isBiMap_pairT : IsBiMap (F₁ := curriedTensor (ModuleCat.{u} A))
    (F₂ := curriedTensor X.Modules) (S := secM W ψ) (K₁ := N) (L₁ := M) (K₂ := K) (L₂ := L)
      (pairT W ψ n m) where
  h₁ p q := by
    change N.d p (p + 1) ▷ M.X q ≫ (n.f (p + 1) ⊗ₘ m.f q) ≫ pairM W ψ _ _ =
      ((n.f p ⊗ₘ m.f q) ≫ pairM W ψ _ _) ≫ (secM W ψ).map (K.d p (p + 1) ▷ L.X q)
    rw [Category.assoc, ← pairM_naturality_left, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ pairM W ψ _ _) (whisker_aux₂ _ _ _ _ _ (n.comm p (p + 1)).symm)
  h₂ p q := by
    change N.X p ◁ M.d q (q + 1) ≫ (n.f p ⊗ₘ m.f (q + 1)) ≫ pairM W ψ _ _ =
      ((n.f p ⊗ₘ m.f q) ≫ pairM W ψ _ _) ≫ (secM W ψ).map (K.X p ◁ L.d q (q + 1))
    rw [Category.assoc, ← pairM_naturality_right, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ pairM W ψ _ _) (whisker_aux₁ _ _ _ _ _ (m.comm q (q + 1)).symm)

/-- The pairing `N ⊗ M ⟶ Γ(K ⊗ L, W)` of complexes given by `N ⟶ Γ(K, W)` and `M ⟶ Γ(L, W)`. -/
@[no_expose]
def pairC : TR N M ⟶ ((secM W ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj (TX K L) :=
  tmap (isBiMap_pairT W ψ n m)

/-- The components of the pairing of complexes of sections. -/
lemma ι_pairC (p q i : ℤ) (h : p + q = i) :
    ιMapBifunctor N M (curriedTensor (ModuleCat.{u} A)) (ComplexShape.up ℤ) p q i h ≫
      (pairC W ψ n m).f i = ((n.f p ⊗ₘ m.f q) ≫ pairM W ψ (K.X p) (L.X q)) ≫
        (secM W ψ).map (ιMapBifunctor K L (curriedTensor X.Modules) (ComplexShape.up ℤ) p q i h) :=
  ι_tmap (isBiMap_pairT W ψ n m) p q i h

end Pairing

section PullbackTotal

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

private lemma isBiMap_pullT (K L : CochainComplex Y.Modules ℤ) :
    IsBiMap (F₁ := curriedTensor X.Modules) (F₂ := curriedTensor Y.Modules)
      (S := Scheme.Modules.pullback f) (K₁ := (PC f).obj K) (L₁ := (PC f).obj L) (K₂ := K)
      (L₂ := L) (fun p q => (Scheme.Modules.pullbackTensorObjIso f (K.X p) (L.X q)).inv) where
  h₁ p q :=
    Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.pullback f) (K.d p (p + 1)) (L.X q)
  h₂ p q :=
    Functor.LaxMonoidal.μ_natural_right (Scheme.Modules.pullback f) (K.X p) (L.d q (q + 1))

/-- **Pullback commutes with total tensor products.** -/
private def pullT (K L : CochainComplex Y.Modules ℤ) :
    TX ((PC f).obj K) ((PC f).obj L) ≅ (PC f).obj (TX K L) :=
  haveI : IsIso (tmap (isBiMap_pullT f K L)) := isIso_tmap _ fun _ _ => inferInstance
  asIso (tmap (isBiMap_pullT f K L))

private lemma ι_pullT (K L : CochainComplex Y.Modules ℤ) (p q i : ℤ) (h : p + q = i) :
    ιMapBifunctor ((PC f).obj K) ((PC f).obj L) (curriedTensor X.Modules)
        (ComplexShape.up ℤ) p q i h ≫ (pullT f K L).hom.f i =
      (Scheme.Modules.pullbackTensorObjIso f (K.X p) (L.X q)).inv ≫ (Scheme.Modules.pullback f).map
        (ιMapBifunctor K L (curriedTensor Y.Modules) (ComplexShape.up ℤ) p q i h) :=
  ι_tmap (isBiMap_pullT f K L) p q i h

private lemma pullT_naturality {K K' L L' : CochainComplex Y.Modules ℤ} (a : K ⟶ K') (b : L ⟶ L') :
    Tmap (curriedTensor X.Modules) ((PC f).map a) ((PC f).map b) ≫ (pullT f K' L').hom =
      (pullT f K L).hom ≫ (PC f).map (Tmap (curriedTensor Y.Modules) a b) := by
  refine tmap_naturality (isBiMap_pullT f K L) (isBiMap_pullT f K' L') ((PC f).map a)
    ((PC f).map b) a b fun p q => ?_
  have h1 := Functor.LaxMonoidal.μ_natural (Scheme.Modules.pullback f) (a.f p) (b.f q)
  rw [tensorHom_def, tensorHom_def, Category.assoc] at h1
  exact h1

private lemma pullT_inv_naturality {K K' : CochainComplex Y.Modules ℤ} (a : K ⟶ K')
    (L : CochainComplex Y.Modules ℤ) :
    (PC f).map (Tmap (curriedTensor Y.Modules) a (𝟙 L)) ≫ (pullT f K' L).inv =
      (pullT f K L).inv ≫
        Tmap (curriedTensor X.Modules) ((PC f).map a) (𝟙 ((PC f).obj L)) := by
  have h1 := pullT_naturality f a (𝟙 L)
  rw [CategoryTheory.Functor.map_id] at h1
  rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]

/-- Pullback commutes with total tensor products with a fixed second factor. -/
@[no_expose]
def pullTNat (L : CochainComplex Y.Modules ℤ) : T₁ (curriedTensor Y.Modules) L ⋙ PC f ≅
    PC f ⋙ T₁ (curriedTensor X.Modules) ((PC f).obj L) :=
  NatIso.ofComponents (fun K => (pullT f K L).symm) fun a => pullT_inv_naturality f a L

end PullbackTotal

section CellularFunctors

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ] {ι ι' : Type*}
  {g : ι → 𝒜} {g' : ι' → ℬ} (S : ℬ ⥤ 𝒜) [S.Additive] (σ : ι → ι')
  (e : ∀ (i : ι) (Y : ℬ), (g i ⟶ S.obj Y) ≃ (g' (σ i) ⟶ Y))
  (he : ∀ (i : ι) {Y Y' : ℬ} (a : g i ⟶ S.obj Y) (f : Y ⟶ Y'), e i Y' (a ≫ S.map f) = e i Y a ≫ f)

include he in
/-- A functor represented on generators preserves the lifting property against the generating
cellular morphisms. -/
private lemma rlp_map {E B : CochainComplex ℬ ℤ} {p : E ⟶ B} (hp : (gens g').rlp p) :
    (gens g).rlp ((S.mapHomologicalComplex (ComplexShape.up ℤ)).map p) := by
  have he₀ : ∀ i Y, e i Y 0 = 0 := fun i Y => by
    have h1 := he i (0 : g i ⟶ S.obj Y) (0 : Y ⟶ Y)
    rwa [comp_zero, zero_comp] at h1
  apply rlp_of_exists_lift
  intro i n a b ha hab
  change g i ⟶ S.obj (E.X (n + 1)) at a
  change g i ⟶ S.obj (B.X n) at b
  have ha' : a ≫ S.map (E.d (n + 1) (n + 2)) = 0 := ha
  have hab' : a ≫ S.map (p.f (n + 1)) = b ≫ S.map (B.d n (n + 1)) := hab
  obtain ⟨l, h1, h2⟩ := exists_lift_of_rlp g' hp (σ i) n (e i _ a) (e i _ b)
    (by rw [← he, ha', he₀]) (by rw [← he, ← he, hab'])
  refine ⟨(e i _).symm l, ?_, ?_⟩
  · apply (e i _).injective
    exact (he i _ _).trans (by rw [Equiv.apply_symm_apply, h1])
  · apply (e i _).injective
    exact (he i _ _).trans (by rw [Equiv.apply_symm_apply, h2])

variable {S} {F : 𝒜 ⥤ ℬ} [F.Additive] (adj : F ⊣ S)

include adj he in
/-- A left adjoint that sends generators to generators preserves cellular complexes. -/
private lemma cell_map {K : CochainComplex 𝒜 ℤ} (hK : Cell g K) :
    Cell g' ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  let Q := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let P := S.mapHomologicalComplex (ComplexShape.up ℤ)
  let adj' : Q ⊣ P := adjC adj
  intro E B p hp
  have h1 : HasLiftingProperty (0 : (0 : CochainComplex 𝒜 ℤ) ⟶ K) (P.map p) :=
    hK _ (rlp_map S σ e he hp)
  have h2 : HasLiftingProperty (Q.map (0 : (0 : CochainComplex 𝒜 ℤ) ⟶ K)) p :=
    (adj'.hasLiftingProperty_iff _ _).2 h1
  have h3 : IsZero (Q.obj (0 : CochainComplex 𝒜 ℤ)) := Q.map_isZero (isZero_zero _)
  have e : CategoryTheory.Arrow.mk (Q.map (0 : (0 : CochainComplex 𝒜 ℤ) ⟶ K)) ≅
      CategoryTheory.Arrow.mk (0 : (0 : CochainComplex ℬ ℤ) ⟶ Q.obj K) :=
    Arrow.isoMk (h3.iso (isZero_zero _)) (Iso.refl _) (h3.eq_of_src _ _)
  exact HasLiftingProperty.of_arrow_iso_left e p

end CellularFunctors

section Cells

variable {R : CommRingCat.{u}}

/-- The ring, as a generator of its category of modules. -/
abbrev GR (R : CommRingCat.{u}) : PUnit.{u + 1} → ModuleCat.{u} R := fun _ => ModuleCat.of R R

private lemma epi_of_GR {M N : ModuleCat.{u} R} (q : M ⟶ N)
    (h : ∀ i (x : GR R i ⟶ N), ∃ y, y ≫ q = x) : Epi q := by
  refine (ModuleCat.epi_iff_surjective _).2 fun z => ?_
  obtain ⟨y, hy⟩ := h ⟨⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton R N z))
  refine ⟨y (1 : R), (congr($hy (1 : R))).trans ?_⟩
  exact one_smul R z

/-- Morphisms from the ring to a module are the elements of the module. -/
private def homOne {A : CommRingCat.{u}} (M : ModuleCat.{u} A) : (ModuleCat.of A A ⟶ M) ≃ M where
  toFun a := a (1 : A)
  invFun x := ModuleCat.ofHom (LinearMap.toSpanSingleton A M x)
  left_inv a := by
    ext
    exact one_smul A _
  right_inv x := one_smul A x

private lemma homOne_symm_comp {A : CommRingCat.{u}} {M M' : ModuleCat.{u} A} (x : M) (g : M ⟶ M') :
    (homOne M).symm x ≫ g = (homOne M').symm (g x) := by
  ext
  exact map_smul g.hom (1 : A) x

private lemma secEquiv_symm_comp {X : Scheme.{u}} {W : X.Opens} {F G : X.Modules} (x : Γ(F, W))
    (g : F ⟶ G) : (secEquiv W F).symm x ≫ g = (secEquiv W G).symm (g.app W x) := by
  apply (secEquiv W G).injective
  rw [secEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private instance additive_moduleSpecΓFunctor : (moduleSpecΓFunctor (R := R)).Additive :=
  tilde.adjunction.right_adjoint_additive

/-- **Sheaves associated to cellular complexes of modules are cellular.** -/
private theorem cell_tildeC {N : CochainComplex (ModuleCat.{u} R) ℤ} (hN : Cell (GR R) N) :
    Cell (GG (Spec R)) ((tildeC R).obj N) :=
  cell_map (fun _ => ⊤) (fun _ F => (homOne (moduleSpecΓFunctor.obj F)).trans (secEquiv ⊤ F).symm)
    (fun _ _ _ a g => (secEquiv_symm_comp (homOne (moduleSpecΓFunctor.obj _) a) g).symm)
    tilde.adjunction hN

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (W : X.Opens) (ψ : A ⟶ Γ(X, W))

/-- Sections preserve the lifting property against the generating cellular morphisms. -/
private lemma rlp_secM {E B : CochainComplex X.Modules ℤ} {p : E ⟶ B} (hp : (gens (GG X)).rlp p) :
    (gens (GR A)).rlp (((secM W ψ).mapHomologicalComplex (ComplexShape.up ℤ)).map p) :=
  rlp_map (secM W ψ) (fun _ => W)
    (fun _ F => (homOne ((secM W ψ).obj F)).trans (secEquiv W F).symm)
    (fun _ _ _ a g => (secEquiv_symm_comp (homOne ((secM W ψ).obj _) a) g).symm) hp

/-- Extension of scalars preserves cellular complexes. -/
lemma cell_extC {A B : CommRingCat.{u}} (φ : A ⟶ B) {N : CochainComplex (ModuleCat.{u} A) ℤ}
    (hN : Cell (GR A) N) : Cell (GR B) ((extC φ).obj N) :=
  cell_map (fun i => i)
    (fun _ M => (homOne ((ModuleCat.restrictScalars φ.hom).obj M)).trans (homOne M).symm)
    (fun _ M _ a g => (homOne_symm_comp (M := M)
      (homOne ((ModuleCat.restrictScalars φ.hom).obj M) a) g).symm)
    (ModuleCat.extendRestrictScalarsAdj φ.hom) hN

end Cells

section Model

variable {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
  {N M : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ} {K L : CochainComplex X.Modules ℤ}

/-- The comparison of the sheaf associated to a total tensor product. -/
private def tildeT (N M : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ) :
    TX ((tildeC _).obj N) ((tildeC _).obj M) ⟶ (tildeC _).obj (TR N M) :=
  tmap (F₁ := curriedTensor (Spec Γ(X, V)).Modules) (F₂ := curriedTensor (ModuleCat.{u} Γ(X, V)))
    (S := tilde.functor Γ(X, V)) (K₁ := (tildeC _).obj N) (L₁ := (tildeC _).obj M) (K₂ := N)
    (L₂ := M) (t := fun p q => haveI := isIso_tildeTensor (N.X p) (M.X q)
      inv (tildeTensor (N.X p) (M.X q)))
    { h₁ := fun p q =>
        haveI := isIso_tildeTensor (N.X p) (M.X q)
        haveI := isIso_tildeTensor (N.X (p + 1)) (M.X q)
        inv_tildeTensor_naturality_left (N.d p (p + 1)) (M.X q)
      h₂ := fun p q =>
        haveI := isIso_tildeTensor (N.X p) (M.X q)
        haveI := isIso_tildeTensor (N.X p) (M.X (q + 1))
        inv_tildeTensor_naturality_right (N.X p) (M.d q (q + 1)) }

private instance isIso_tildeT (N M : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ) :
    IsIso (tildeT N M) := by
  apply isIso_tmap
  intro p q
  have := isIso_tildeTensor (N.X p) (M.X q)
  infer_instance

private lemma theta_pairC (n : N ⟶ (secMC V).obj K) (m : M ⟶ (secMC V).obj L) :
    tildeT N M ≫ theta hV (pairC V (𝟙 _) n m) =
      Tmap (curriedTensor (Spec Γ(X, V)).Modules) (theta hV n) (theta hV m) ≫
        (pullT hV.fromSpec K L).hom := by
  ext i : 1
  apply mapBifunctor.hom_ext
  intro p q h
  have i₁ := isIso_tildeTensor (N.X p) (M.X q)
  have h1 : ιMapBifunctor N M (curriedTensor (ModuleCat.{u} Γ(X, V))) (ComplexShape.up ℤ) p q i h ≫
      (pairC V (𝟙 _) n m).f i = pairT V (𝟙 _) n m p q ≫ (secM V (𝟙 _)).map
        (ιMapBifunctor K L (curriedTensor X.Modules) (ComplexShape.up ℤ) p q i h) :=
    ι_pairC V (𝟙 _) n m p q i h
  have h2 : ιMapBifunctor ((tildeC _).obj N) ((tildeC _).obj M)
      (curriedTensor (Spec Γ(X, V)).Modules) (ComplexShape.up ℤ) p q i h ≫ (tildeT N M).f i =
      inv (tildeTensor (N.X p) (M.X q)) ≫ (tilde.functor _).map
        (ιMapBifunctor N M (curriedTensor (ModuleCat.{u} Γ(X, V))) (ComplexShape.up ℤ) p q i h) :=
    ι_tmap _ p q i h
  have h3 := ι_pullT hV.fromSpec K L p q i h
  have h4 : ιMapBifunctor ((tildeC _).obj N) ((tildeC _).obj M)
      (curriedTensor (Spec Γ(X, V)).Modules) (ComplexShape.up ℤ) p q i h ≫
        (Tmap (curriedTensor (Spec Γ(X, V)).Modules) (theta hV n) (theta hV m)).f i =
      (theta₀ hV (n.f p) ⊗ₘ theta₀ hV (m.f q)) ≫ ιMapBifunctor ((chartC hV).obj K)
        ((chartC hV).obj L) (curriedTensor (Spec Γ(X, V)).Modules) (ComplexShape.up ℤ) p q i h := by
    refine (ι_mapBifunctorMap _ _ _ _ _ _ _ _).trans ?_
    rw [tensorHom_def, Category.assoc]
    rfl
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc, ← Category.assoc, h2,
    h4, Category.assoc, Category.assoc, h3]
  have h5 : (tilde.functor _).map (ιMapBifunctor N M (curriedTensor (ModuleCat.{u} Γ(X, V)))
      (ComplexShape.up ℤ) p q i h) ≫ (theta hV (pairC V (𝟙 _) n m)).f i =
      theta₀ hV (pairT V (𝟙 _) n m p q) ≫ (Scheme.Modules.pullback hV.fromSpec).map
        (ιMapBifunctor K L (curriedTensor X.Modules) (ComplexShape.up ℤ) p q i h) := by
    refine (theta₀_comp_left hV _ _).symm.trans ?_
    refine (congrArg (theta₀ hV) h1).trans ?_
    exact theta₀_comp_right hV _ _
  rw [h5, pairT, theta₀_pairM, IsIso.inv_comp_eq]
  simp only [Category.assoc]

/-- For cellular `N` and `K`, the tensor product of models of `K` and `L` is a model of `K ⊗ L`. -/
theorem IsModel.tensor (hN : Cell (GR Γ(X, V)) N)
    (hK : Cell (GG X) K) {n : N ⟶ (secMC V).obj K} (hn : IsModel hV n) {m : M ⟶ (secMC V).obj L}
    (hm : IsModel hV m) : IsModel hV (pairC V (𝟙 _) n m) := by
  have h1 : QuasiIso (theta hV n) := hn
  have h2 : QuasiIso (theta hV m) := hm
  have hN' : Cell (GG (Spec Γ(X, V))) ((tildeC _).obj N) := cell_tildeC hN
  have hK' : Cell (GG (Spec Γ(X, V))) ((chartC hV).obj K) := cell_pullback hV.fromSpec hK
  have h5 := quasiIso_Tmap hN' hK' (theta hV n) (theta hV m)
  have h6 : QuasiIso (tildeT N M ≫ theta hV (pairC V (𝟙 _) n m)) := by
    rw [theta_pairC]
    exact quasiIso_comp _ _
  exact quasiIso_of_comp_left (tildeT N M) _

end Model

end TensorModel

section CellModel

variable {X : Scheme.{u}}

/-- A cellular complex of module sheaves with a cellular model over every affine open subset. -/
structure HasCellModels (c : CochainComplex X.Modules ℤ) : Prop where
  /-- the complex is cellular -/
  cell : Cell (GG X) c
  /-- the complex has cellular models -/
  exists_model : ∀ ⦃V : X.Opens⦄ (hV : IsAffineOpen V),
    ∃ (P : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ) (n : P ⟶ (secMC V).obj c),
      Cell (GR Γ(X, V)) P ∧ IsModel hV n

/-- The cellular resolution of a K-injective `I` of injectives with `QCoh I` has cellular models. -/
theorem hasCellModels_res (I : CochainComplex X.Modules ℤ) [I.IsKInjective]
    [∀ n, Injective (I.X n)] (hI : QCoh I) : HasCellModels ((res (GG X)).obj I) where
  cell := cell_res (GG X) I
  exists_model V hV := by
    let c := (res (GG X)).obj I
    let r : c ⟶ I := (ρ (GG X)).app I
    have hr : QuasiIso r := quasiIso_ρ (GG X) epi_of_sections I
    have hr' : (gens (GG X)).rlp r := (fact (GG X)).hp (zeroArrow.obj I)
    let Γ₀ := (secMC V).obj I
    let P := (res (GR Γ(X, V))).obj Γ₀
    let s : P ⟶ Γ₀ := (ρ (GR Γ(X, V))).app Γ₀
    have hs : QuasiIso s := quasiIso_ρ (GR Γ(X, V)) epi_of_GR Γ₀
    have hP : Cell (GR Γ(X, V)) P := cell_res (GR Γ(X, V)) Γ₀
    have h1 : HasLiftingProperty (0 : (0 : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ) ⟶ P)
        ((secMC V).map r) := hP _ (rlp_secM V (𝟙 _) hr')
    have sq : CommSq (0 : (0 : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ) ⟶ (secMC V).obj c)
        (0 : (0 : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ) ⟶ P) ((secMC V).map r) s :=
      ⟨(isZero_zero _).eq_of_src _ _⟩
    refine ⟨P, sq.lift, hP, ?_⟩
    have h2 : sq.lift ≫ (secMC V).map r = s := sq.fac_right
    have h3 : IsModel hV (sq.lift ≫ (secMC V).map r) := by
      rw [h2]
      have h4 := (isModel_id hV I hI).comp_left s
      rwa [Category.comp_id] at h4
    have h5 : QuasiIso (theta hV sq.lift ≫ (chartC hV).map r) := by
      rw [← theta_comp_right]
      exact h3
    exact quasiIso_of_comp_right (theta hV sq.lift) ((chartC hV).map r)

/-- The cohomology of a complex with an affine model is quasi-coherent over the affine open
subset. -/
private lemma qc_of_isModel {V : X.Opens} {hV : IsAffineOpen V}
    {M : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ} {F : CochainComplex X.Modules ℤ}
    {m : M ⟶ (secMC V).obj F} (hm : IsModel hV m) (n : ℤ) :
    qc _ ((Scheme.Modules.pullback hV.fromSpec).obj (F.homology n)) := by
  have h1 : QuasiIso (theta hV m) := hm
  have h2 : IsIso (homologyMap (theta hV m) n) := inferInstance
  exact ⟨M.homology n, ⟨((M.sc n).mapHomologyIso (tilde.functor _)).symm ≪≫
    asIso (homologyMap (theta hV m) n) ≪≫
      (F.sc n).mapHomologyIso (Scheme.Modules.pullback hV.fromSpec)⟩⟩

/-- A module sheaf is quasi-coherent if it comes from modules on the charts of an affine cover. -/
lemma isQuasicoherent_of_charts (F : X.Modules) (h : ∀ x : X, ∃ (V : X.Opens) (hV : IsAffineOpen V),
    x ∈ V ∧ qc _ ((Scheme.Modules.pullback hV.fromSpec).obj F)) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F := by
  choose V hV hx hq using h
  let D : SheafOfModules.QuasicoherentData.{u} (R := X.ringCatSheaf) F :=
    { I := X
      X := fun x => V x
      coversTop := by
        rw [Opens.coversTop_iff]
        exact eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hx x⟩
      presentation := fun x => (nonempty_presentation_over F (hV x)
        ((tilde.functor _).essImage.prop_of_iso
          ((Scheme.Modules.restrictFunctorIsoPullback (hV x).fromSpec).app F).symm (hq x))).some }
  exact D.isQuasicoherent

/-- A complex with models over an affine open cover has quasi-coherent cohomology. -/
lemma qcoh_of_models (F : CochainComplex X.Modules ℤ)
    (h : ∀ x : X, ∃ (V : X.Opens) (hV : IsAffineOpen V), x ∈ V ∧
      ∃ (M : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ) (m : M ⟶ (secMC V).obj F), IsModel hV m) :
    QCoh F := by
  intro n
  apply isQuasicoherent_of_charts
  intro x
  obtain ⟨V, hV, hxV, M, m, hm⟩ := h x
  exact ⟨V, hV, hxV, qc_of_isModel hm n⟩

/-- For `HasCellModels c` and K-injective `I` of injectives with `QCoh I`, `QCoh (TX c I)` holds. -/
theorem qcoh_tensor {c : CochainComplex X.Modules ℤ} (hc : HasCellModels c)
    (I : CochainComplex X.Modules ℤ) [I.IsKInjective] [∀ n, Injective (I.X n)] (hI : QCoh I) :
    QCoh (TX c I) := by
  apply qcoh_of_models
  intro x
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨P, n, hP, hn⟩ := hc.exists_model hV
  exact ⟨V, hV, hx, _, _, hn.tensor hV hP hc.cell (isModel_id hV I hI)⟩

end CellModel

end

end MathlibExt.AlgebraicGeometry.FourierMukai.Internal
