/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.BundleCopies

@[expose] public noncomputable section

/-!
# Matrices with coefficients in global functions
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.UniversalBundleObstruction
open MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)

open MathlibExt.AlgebraicGeometry.CoherentClosure (appLin)

universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules}

-- Restrict a global function to an open set.
abbrev onOpen (a : Γ(X, ⊤)) (O : X.Opens) : Γ(X, O) :=
  X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op a

-- The section map after multiplication by a global function.
def wlin (a : Γ(X, ⊤)) (f : M ⟶ N) (O : X.Opens) : Γ(M, O) →ₗ[Γ(X, O)] Γ(N, O) :=
  onOpen a O • appLin f O

-- Multiply a sheaf morphism by a global function. This is `a • f` for the linear structure
-- `SchemeModuleLinear.modulesLinear Γ(X, ⊤) (Over.mk X.toSpecΓ)`.
def weightedMap (a : Γ(X, ⊤)) (f : M ⟶ N) : M ⟶ N :=
  have hmap {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
      wlin a f V (M.presheaf.map i.op s) = N.presheaf.map i.op (wlin a f U s) := by
    change onOpen a V • f.app V (M.presheaf.map i.op s) =
      N.presheaf.map i.op (onOpen a U • f.app U s)
    have hr := ModulesCohomology.app_rs f (leOfHom i) s
    unfold ModulesCohomology.rs at hr
    erw [Scheme.Modules.map_smul, hr]
    exact congrArg (fun c : Γ(X, V) ↦ c • N.presheaf.map i.op (f.app U s))
      (ModulesCohomology.res_res' (homOfLE le_top) i (homOfLE le_top) a).symm
  ⟨PresheafOfModules.homMk
    { app := fun O ↦ AddCommGrpCat.ofHom (wlin a f O.unop).toAddMonoidHom
      naturality := fun O O' i ↦ by ext s; exact hmap i.unop s }
    (fun O r s ↦ (wlin a f O.unop).map_smul r s)⟩

-- Section formula for a weighted map.
theorem weightedMap_app (a : Γ(X, ⊤)) (f : M ⟶ N) (O : X.Opens) (s : Γ(M, O)) :
    (weightedMap a f).app O s = onOpen a O • f.app O s := rfl

-- Multiplying weights on composition.
theorem weightedMap_comp (a b : Γ(X, ⊤)) (f : M ⟶ N) (g : N ⟶ P) :
    weightedMap a f ≫ weightedMap b g = weightedMap (b * a) (f ≫ g) := by
  ext O s
  rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, weightedMap_app, weightedMap_app,
    Scheme.Modules.Hom.app_smul, smul_smul, weightedMap_app,
    show onOpen (b * a) O = onOpen b O * onOpen a O from map_mul _ b a]
  rfl

-- A weight can be moved past postcomposition.
theorem weightedMap_post (a : Γ(X, ⊤)) (f : M ⟶ N) (g : N ⟶ P) :
    weightedMap a f ≫ g = weightedMap a (f ≫ g) := by
  ext O s
  rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, weightedMap_app,
    Scheme.Modules.Hom.app_smul, weightedMap_app]
  rfl

-- A weight can be moved past precomposition.
theorem weightedMap_pre (a : Γ(X, ⊤)) (f : M ⟶ N) (g : N ⟶ P) :
    f ≫ weightedMap a g = weightedMap a (f ≫ g) := rfl

-- Weight one.
private theorem weightedMap_one (f : M ⟶ N) : weightedMap 1 f = f := by
  ext O s
  rw [weightedMap_app, onOpen, map_one, one_smul]

-- Weight zero.
theorem weightedMap_zero (f : M ⟶ N) : weightedMap 0 f = 0 := by
  ext O s
  rw [weightedMap_app, onOpen, map_zero, zero_smul]
  rfl

-- Weight of a finite sum.
theorem weightedMap_sum {I : Type} (S : Finset I) (a : I → Γ(X, ⊤)) (f : M ⟶ N) :
    weightedMap (∑ i ∈ S, a i) f = ∑ i ∈ S, weightedMap (a i) f := by
  ext O s
  rw [sum_app, weightedMap_app, onOpen, map_sum, Finset.sum_smul]
  rfl

-- Pulling a coefficient to the base-changed sheaf.
theorem pullback_weightedMap (g : Y ⟶ X) (a : Γ(X, ⊤)) (f : M ⟶ N) :
    (Scheme.Modules.pullback g).map (weightedMap a f) =
      weightedMap (g.appTop a) ((Scheme.Modules.pullback g).map f) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  apply (adj.homEquiv M _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit]
  ext O s
  change ((Scheme.Modules.pullback g).map (weightedMap a f)).app (g ⁻¹ᵁ O)
      (localPullback g M O s) = (weightedMap (g.appTop a) ((Scheme.Modules.pullback g).map f)).app
        (g ⁻¹ᵁ O) (localPullback g M O s)
  rw [StableBundleModuli.Internal.localPullback_naturality, weightedMap_app,
    ModulesCohomology.localPullback_smul, weightedMap_app,
      StableBundleModuli.Internal.localPullback_naturality]
  congr 1
  exact ConcreteCategory.congr_hom (g.naturality (homOfLE (le_top : O ≤ ⊤)).op) a

attribute [local instance] Abelian.hasFiniteBiproducts

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

-- A scalar matrix acting on copies of a sheaf.
def scalarArray (V : X.Modules) (A : Matrix I J Γ(X, ⊤)) : copies J V ⟶ copies I V :=
  arrayMap (fun i j ↦ weightedMap (A i j) (𝟙 V))

-- Matrix multiplication corresponds to composition of scalar arrays.
theorem scalarArray_mul (V : X.Modules) (A : Matrix K I Γ(X, ⊤)) (B : Matrix I J Γ(X, ⊤)) :
    scalarArray V B ≫ scalarArray V A = scalarArray V (A * B) := by
  apply arrayMap_ext
  intro i j
  unfold scalarArray
  rw [Category.assoc, arrayMap_comp_entry, arrayMap_entry, Matrix.mul_apply, weightedMap_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [weightedMap_comp, Category.id_comp]

-- The identity matrix acts as the identity.
theorem scalarArray_one [DecidableEq I] (V : X.Modules) :
    scalarArray V (1 : Matrix I I Γ(X, ⊤)) = 𝟙 _ := by
  apply arrayMap_ext
  intro i j
  rw [scalarArray, arrayMap_entry, Category.id_comp, Matrix.one_apply]
  by_cases h : i = j
  · subst i; simp [inj, pr, weightedMap_one]
  · rw [ite_eq_right h, weightedMap_zero, biproduct.ι_π_ne _ (Ne.symm h)]

-- A matrix over the global sections with a two-sided inverse yields a bundle isomorphism.
def scalarArrayIso [DecidableEq I] (V : X.Modules) (A B : Matrix I I Γ(X, ⊤))
    (hAB : A * B = 1) (hBA : B * A = 1) : copies I V ≅ copies I V where
  hom := scalarArray V A
  inv := scalarArray V B
  hom_inv_id := by rw [scalarArray_mul, hBA, scalarArray_one]
  inv_hom_id := by rw [scalarArray_mul, hAB, scalarArray_one]

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
