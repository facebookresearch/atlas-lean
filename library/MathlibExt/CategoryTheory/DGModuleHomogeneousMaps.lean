/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleCone
public import MathlibExt.CategoryTheory.DGModuleStablePart

/-!
# Homogeneous maps of DG modules in coordinates

A homogeneous element of the Hom complex of two right DG modules is a family of linear maps
between their graded pieces, compatible with the DG action up to the Koszul sign. This file
records the coordinates of such an element, their behaviour under the differential and under
composition, and builds an element from its coordinates.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels (moduleCycle moduleComponent_dgMap)
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleHomogeneousMaps

universe u

variable {k : Type u} [CommRing k] {C : DGCat k} {M N P : RightModule k C}

/-! ### The action in coordinates -/

theorem act_add {x y : Cᵒᵖ} {p i j : ℤ} (a b : DGHom k p x y) (h : i + p = j)
    (m : Fiber M x i) : act M (a + b) h m = act M a h m + act M b h m := by
  unfold act; rw [map_add]; rfl

theorem act_smul {x y : Cᵒᵖ} {p i j : ℤ} (c : k) (a : DGHom k p x y) (h : i + p = j)
    (m : Fiber M x i) : act M (c • a) h m = c • act M a h m := by
  unfold act; rw [map_smul]; rfl

theorem act_id {x : Cᵒᵖ} {i : ℤ} (m : Fiber M x i) : act M (dgId k x) (add_zero i) m = m := by
  unfold act
  rw [EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex]
  rfl

/-! ### Homogeneous maps in coordinates -/

/-- The component of a homogeneous map of right DG modules on one graded piece. -/
abbrev mapAt {n : ℤ} (η : DGHom k n M N) (x : Cᵒᵖ) {i j : ℤ} (h : i + n = j) :
    Fiber M x i →ₗ[k] Fiber N x j :=
  ((DGFunctor.dgApp k n x η : Cochain _ _ n).v i j h).hom

/-- Homogeneous maps of right DG modules with the same components are equal. -/
theorem ext_mapAt {n : ℤ} {η θ : DGHom k n M N}
    (H : ∀ (x : Cᵒᵖ) (i j : ℤ) (h : i + n = j) (m : Fiber M x i),
      mapAt η x h m = mapAt θ x h m) : η = θ :=
  DGFunctor.dgHom_ext k fun x => Cochain.ext _ _ fun i j h =>
    ModuleCat.hom_ext (LinearMap.ext fun m => H x i j h m)

@[simp]
theorem mapAt_zero {n i j : ℤ} (x : Cᵒᵖ) (h : i + n = j) (m : Fiber M x i) :
    mapAt (0 : DGHom k n M N) x h m = 0 := by
  unfold mapAt; rw [map_zero]; rfl

theorem mapAt_sub {n i j : ℤ} (η θ : DGHom k n M N) (x : Cᵒᵖ) (h : i + n = j) (m : Fiber M x i) :
    mapAt (η - θ) x h m = mapAt η x h m - mapAt θ x h m := by
  unfold mapAt; rw [map_sub]; rfl

/-- The components of a homogeneous map commute with the action up to the Koszul sign. -/
theorem mapAt_act {n : ℤ} (η : DGHom k n M N) {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y)
    {i j i' j' : ℤ} (h : i + p = i') (e : i' + n = j') (f : i + n = j) (g : j + p = j')
    (m : Fiber M x i) :
    mapAt η y e (act M a h m) = (p * n).negOnePow • act N a g (mapAt η x f m) := by
  have key := DGFunctor.dgComp_dgMap_dgApp k η a (m := p + n) rfl (add_comm n p)
  have hl := dgComp_v k (M.toEnrichedFunctor.dgMap p a) (DGFunctor.dgApp k n y η) rfl i i' j' h e
  have hr := dgComp_v k (DGFunctor.dgApp k n x η) (N.toEnrichedFunctor.dgMap p a)
    (add_comm n p) i j j' f g
  have hk := congrArg (fun z : Cochain (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj y)
    (p + n) => (z.v i j' (by omega)).hom m) key
  have hk' : (((dgComp k (M.toEnrichedFunctor.dgMap p a) (DGFunctor.dgApp k n y η) rfl :
      Cochain _ _ (p + n)).v i j' (by omega)).hom m) =
      (p * n).negOnePow • ((dgComp k (DGFunctor.dgApp k n x η) (N.toEnrichedFunctor.dgMap p a)
        (add_comm n p) : Cochain _ _ (p + n)).v i j' (by omega)).hom m := hk
  rw [hl, hr] at hk'
  have h1 : (p * n).negOnePow • mapAt η y e (act M a h m) =
      (p * n).negOnePow • ((n * p).negOnePow • act N a g (mapAt η x f m)) := hk'
  rw [mul_comm n p] at h1
  exact (smul_left_cancel _ h1)

/-- The components of the differential of a homogeneous map. -/
theorem mapAt_dgDifferential {n : ℤ} (η : DGHom k n M N) (x : Cᵒᵖ) {i i' j j' : ℤ}
    (h : i + (n + 1) = j') (e : i + n = j) (f : i' + n = j') (m : Fiber M x i) :
    mapAt (dgDifferential k n η) x h m =
      (N.toEnrichedFunctor.obj x).d j j' (mapAt η x e m) +
        (n + 1).negOnePow • mapAt η x f ((M.toEnrichedFunctor.obj x).d i i' m) := by
  have key := (DGFunctor.dgApp_dgDifferential k η x).trans
    (dgDifferential_linearHomComplex k n (DGFunctor.dgApp k n x η))
  have hk := congrArg (fun z : Cochain (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x)
    (n + 1) => (z.v i j' h).hom m) key
  refine hk.trans ?_
  rw [δ_v n (n + 1) rfl _ i j' h j i' (by omega) (by omega)]
  rfl

/-- The components of a composite of homogeneous maps. -/
theorem mapAt_dgComp {n n' q : ℤ} (η : DGHom k n M N) (θ : DGHom k n' N P) (e : n + n' = q)
    (x : Cᵒᵖ) {i j l : ℤ} (h : i + q = l) (h₁ : i + n = j) (h₂ : j + n' = l) (m : Fiber M x i) :
    mapAt (dgComp k η θ e) x h m = (n * n').negOnePow • mapAt θ x h₂ (mapAt η x h₁ m) := by
  have key := DGFunctor.dgApp_dgComp k η θ e x
  have hk := congrArg (fun z : Cochain (M.toEnrichedFunctor.obj x) (P.toEnrichedFunctor.obj x)
    q => (z.v i l h).hom m) key
  refine hk.trans ?_
  rw [dgComp_v k _ _ e i j l h₁ h₂]
  rfl

theorem dgDifferential_moduleCycle (g : M ⟶ N) : dgDifferential k 0 (moduleCycle g) = 0 :=
  (mem_dgCycles k).1 (DGFunctor.homEquivDGCycles k M N g).2

/-- Every closed homogeneous map of degree zero comes from a morphism of right DG modules. -/
theorem exists_moduleCycle_eq (η : DGHom k 0 M N) (hη : dgDifferential k 0 η = 0) :
    ∃ g : M ⟶ N, moduleCycle g = η :=
  ⟨(DGFunctor.homEquivDGCycles k M N).symm ⟨η, (mem_dgCycles k).2 hη⟩,
    congrArg Subtype.val ((DGFunctor.homEquivDGCycles k M N).apply_symm_apply _)⟩

theorem mapAt_moduleCycle (g : M ⟶ N) (x : Cᵒᵖ) (i : ℤ) (m : Fiber M x i) :
    mapAt (moduleCycle g) x (add_zero i) m = (moduleComponent g x).f i m := by
  unfold mapAt moduleCycle
  rw [DGFunctor.dgApp_homEquivDGCycles_apply, ← g.dgApp_eq_dgClosedHom]
  rfl

/-- The components of a morphism of right DG modules commute with the action. -/
theorem moduleComponent_act (g : M ⟶ N) {x y : Cᵒᵖ} {p i j : ℤ} (a : DGHom k p x y)
    (h : i + p = j) (m : Fiber M x i) :
    (moduleComponent g y).f j (act M a h m) = act N a h ((moduleComponent g x).f i m) :=
  ConcreteCategory.congr_hom (moduleComponent_dgMap g a i j h) m

/-- A homogeneous map of right DG modules from linear maps on the graded pieces that commute with
the action up to the Koszul sign. -/
def ofMapAt {n : ℤ} (φ : ∀ (x : Cᵒᵖ) (i j : ℤ), i + n = j → (Fiber M x i →ₗ[k] Fiber N x j))
    (nat : ∀ {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) {i j i' j' : ℤ} (h : i + p = i')
      (e : i' + n = j') (f : i + n = j) (g : j + p = j') (m : Fiber M x i),
      φ y i' j' e (act M a h m) = (p * n).negOnePow • act N a g (φ x i j f m)) :
    DGHom k n M N :=
  (DGFunctor.dgHomEquiv k M N n).symm
    ⟨fun x => (Cochain.mk fun i j h => ModuleCat.ofHom (φ x i j h) : Cochain _ _ n), by
      refine DGFunctor.mem_natTransSubmodule.2 ((DGFunctor.isNatural_iff (F := M) (G := N)).2 ?_)
      intro x y p a
      refine Cochain.ext _ _ fun i j' h => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
      have hl := dgComp_v k (M.toEnrichedFunctor.dgMap p a)
        (Cochain.mk fun i j h => ModuleCat.ofHom (φ y i j h) : DGHom k n
          (M.toEnrichedFunctor.obj y) (N.toEnrichedFunctor.obj y)) rfl i (i + p) j' rfl
          (by omega)
      have hr := dgComp_v k (Cochain.mk fun i j h => ModuleCat.ofHom (φ x i j h) : DGHom k n
          (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x))
        (N.toEnrichedFunctor.dgMap p a) (add_comm n p) i (i + n) j' rfl (by omega)
      have h₁ := congrArg (fun f => f.hom m) hl
      have h₂ := congrArg (fun f => (p * n).negOnePow • f.hom m) hr
      refine h₁.trans (Eq.trans ?_ h₂.symm)
      have := nat a (i := i) (j := i + n) (i' := i + p) (j' := j') rfl (by omega) rfl
        (by omega) m
      change (p * n).negOnePow • φ y (i + p) j' _ (act M a rfl m) =
        (p * n).negOnePow • (n * p).negOnePow • act N a _ (φ x i (i + n) rfl m)
      rw [this, mul_comm n p]⟩

@[simp]
theorem mapAt_ofMapAt {n : ℤ}
    (φ : ∀ (x : Cᵒᵖ) (i j : ℤ), i + n = j → (Fiber M x i →ₗ[k] Fiber N x j))
    (nat : ∀ {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) {i j i' j' : ℤ} (h : i + p = i')
      (e : i' + n = j') (f : i + n = j) (g : j + p = j') (m : Fiber M x i),
      φ y i' j' e (act M a h m) = (p * n).negOnePow • act N a g (φ x i j f m))
    (x : Cᵒᵖ) {i j : ℤ} (h : i + n = j) (m : Fiber M x i) :
    mapAt (ofMapAt φ nat) x h m = φ x i j h m := by
  unfold mapAt ofMapAt
  rw [DGFunctor.dgApp_dgHomEquiv_symm_apply]
  rfl

end MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
