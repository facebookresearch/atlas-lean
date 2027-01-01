/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.InverseLimitCategorical.ModuleReadout
public import MathlibExtTest.Algebra.Homology.InverseLimitIntegerPairNativeGroups
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# The native integer-module inverse limit and its readout

The native full forgetful functor lifts the original integer-pair maps to
their actual bundled integer modules. Its preserved-limit comparison retains
the original group limit. The computed integer chart lifts through the same
native fully faithful functor. Finite stages have actual module sections,
while the actual chosen module-limit readout retains the even range and is
not an epimorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.InverseLimitIntegerPairNativeModules

open CategoryTheory CategoryTheory.Limits Opposite AdditiveInverseTower
open InverseLimitIntegerPairObstruction

/-- The native fully faithful forgetful functor for integer modules. -/
abbrev U : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ (ModuleCat ℤ) AddCommGrpCat

/-- The original pair group with its actual bundled integer-module structure. -/
abbrev M (n : ℕ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (A n)

/-- Native fullness lifts the original transition without changing its additive map. -/
def stepMap (n : ℕ) : M (n + 1) ⟶ M n :=
  U.preimage (AddCommGrpCat.ofHom (step n))

/-- The actual lifted transition as a linear map. -/
def stepLinear (n : ℕ) : A (n + 1) →ₗ[ℤ] A n := (stepMap n).hom

/-- Forgetting the lifted transition gives the original integer-pair map. -/
@[simp] theorem forget_stepMap (n : ℕ) :
    U.map (stepMap n) = AddCommGrpCat.ofHom (step n) :=
  Functor.map_preimage U _

/-- The underlying additive transition is the original map exactly. -/
@[simp] theorem stepLinear_underlying (n : ℕ) :
    (stepLinear n).toAddMonoidHom = step n :=
  congrArg AddCommGrpCat.Hom.hom (forget_stepMap n)

/-- The full lifted additive tower is the original tower. -/
theorem additiveStep_eq : ModuleCategorical.additiveStep stepLinear = step := by
  funext n
  exact stepLinear_underlying n

/-- Native fullness lifts each original finite readout to the actual integer modules. -/
def finiteMap (n : ℕ) : M n ⟶ ModuleCat.of ℤ ℤ :=
  U.preimage (AddCommGrpCat.ofHom (finiteReadout n))

/-- Its actual native linear map. -/
def finiteLinear (n : ℕ) : A n →ₗ[ℤ] ℤ := (finiteMap n).hom

/-- Forgetting the finite readout retains the original additive component. -/
@[simp] theorem forget_finiteMap (n : ℕ) :
    U.map (finiteMap n) = AddCommGrpCat.ofHom (finiteReadout n) :=
  Functor.map_preimage U _

/-- The actual finite linear component has the original underlying additive map. -/
@[simp] theorem finiteLinear_underlying (n : ℕ) :
    (finiteLinear n).toAddMonoidHom = finiteReadout n :=
  congrArg AddCommGrpCat.Hom.hom (forget_finiteMap n)

/-- The lifted components retain the original compatible readout square. -/
def linearReadouts : ModuleCategorical.CompatibleLinearReadout stepLinear ℤ where
  component := finiteLinear
  compatible n := by
    apply LinearMap.ext
    intro x
    change (finiteLinear n).toAddMonoidHom ((stepLinear n).toAddMonoidHom x) =
      (finiteLinear (n + 1)).toAddMonoidHom x
    rw [finiteLinear_underlying, stepLinear_underlying, finiteLinear_underlying]
    exact congrArg (fun f : A (n + 1) →+ ℤ => f x) (readouts.compatible n)

/-- The actual native inverse-system functor of integer modules. -/
abbrev D : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ := ModuleCategorical.diagram stepLinear

/-- Its actual chosen module limit. -/
abbrev L : ModuleCat.{0} ℤ := limit D

/-- The actual native module-limit readout. -/
abbrev nativeReadout : L ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCategorical.readout stepLinear linearReadouts

/-- The lifted additive diagram is canonically the original group diagram. -/
def groupDiagramIso :
    Categorical.diagram (ModuleCategorical.additiveStep stepLinear) ≅
      Categorical.diagram step := by
  let F := Categorical.diagram (ModuleCategorical.additiveStep stepLinear)
  let G := Categorical.diagram step
  let α : F ⟶ G := NatTrans.ofOpSequence (F := F) (G := G)
    (fun n => 𝟙 (AddCommGrpCat.of (A n))) (by
      intro n
      apply AddCommGrpCat.ext
      intro x
      have hSource := congrArg (fun g : F.obj (op (n + 1)) ⟶ F.obj (op n) => g.hom' x)
        (Categorical.diagram_map_succ (ModuleCategorical.additiveStep stepLinear) n)
      have hTarget := congrArg (fun g : G.obj (op (n + 1)) ⟶ G.obj (op n) => g.hom' x)
        (Categorical.diagram_map_succ step n)
      have hStep := congrArg (fun g : A (n + 1) →+ A n => g x) (stepLinear_underlying n)
      change F.map (homOfLE (Nat.le_add_right n 1)).op x =
        G.map (homOfLE (Nat.le_add_right n 1)).op x
      exact hSource.trans (hStep.trans hTarget.symm))
  exact NatIso.ofComponents (F := F) (G := G)
    (fun j => Iso.refl (AddCommGrpCat.of (A j.unop))) (fun f => α.naturality f)

/-- Native limit preservation identifies the forgotten module limit with the original group limit. -/
def groupLimitIso : U.obj L ≅ InverseLimitIntegerPairNativeGroups.L :=
  ModuleCategorical.forgetLimitIso stepLinear ≪≫ HasLimit.isoOfNatIso groupDiagramIso

/-- This comparison retains the actual original projection at every stage. -/
@[reassoc (attr := simp)] theorem groupLimitIso_hom_π (n : ℕ) :
    groupLimitIso.hom ≫ limit.π InverseLimitIntegerPairNativeGroups.D (op n) =
      U.map (limit.π D (op n)) := by
  apply AddCommGrpCat.ext
  intro x
  let F := Categorical.diagram (ModuleCategorical.additiveStep stepLinear)
  let G := InverseLimitIntegerPairNativeGroups.D
  let preserved := ModuleCategorical.forgetLimitIso stepLinear
  let induced := HasLimit.isoOfNatIso groupDiagramIso
  have hPreserved := congrArg (fun g : U.obj L ⟶ F.obj (op n) => g.hom' x)
    (ModuleCategorical.forgetLimitIso_hom_π stepLinear n)
  have hInduced := congrArg
    (fun g : (limit F : AddCommGrpCat.{0}) ⟶ G.obj (op n) => g.hom' (preserved.hom x))
    (HasLimit.isoOfNatIso_hom_π groupDiagramIso (op n))
  change limit.π F (op n) (preserved.hom x) = U.map (limit.π D (op n)) x at hPreserved
  change limit.π G (op n) (induced.hom (preserved.hom x)) =
    limit.π F (op n) (preserved.hom x) at hInduced
  change limit.π G (op n) (induced.hom (preserved.hom x)) = U.map (limit.π D (op n)) x
  exact hInduced.trans hPreserved

/-- The actual computed group chart lifts through native full faithfulness. -/
def limitIntegerIso : L ≅ ModuleCat.of ℤ ℤ :=
  U.preimageIso (groupLimitIso ≪≫ InverseLimitIntegerPairNativeGroups.limitIntegerIso)

/-- Forgetting its forward map gives the constructed original group chart. -/
@[simp] theorem forget_limitIntegerIso_hom :
    U.map limitIntegerIso.hom =
      (groupLimitIso ≪≫ InverseLimitIntegerPairNativeGroups.limitIntegerIso).hom :=
  Functor.map_preimage U _

/-- Forgetting its inverse gives the inverse of that same constructed group chart. -/
@[simp] theorem forget_limitIntegerIso_inv :
    U.map limitIntegerIso.inv =
      (groupLimitIso ≪≫ InverseLimitIntegerPairNativeGroups.limitIntegerIso).inv :=
  Functor.map_preimage U _

/-- Forgetting the linear component wrapper retains the original finite readout. -/
@[simp] theorem forget_finiteLinear (n : ℕ) :
    U.map (ModuleCat.ofHom (finiteLinear n)) = AddCommGrpCat.ofHom (finiteReadout n) :=
  forget_finiteMap n

/-- The actual module-limit readout agrees with the original native group readout. -/
@[reassoc] theorem forget_nativeReadout :
    U.map nativeReadout = groupLimitIso.hom ≫ InverseLimitIntegerPairNativeGroups.nativeReadout := by
  apply AddCommGrpCat.ext
  intro x
  have hπ := congrArg
    (fun g : U.obj L ⟶ InverseLimitIntegerPairNativeGroups.D.obj (op 0) => g.hom' x)
    (groupLimitIso_hom_π 0)
  change Categorical.limitEvaluation step 0 (groupLimitIso.hom x) =
    ModuleCategorical.limitEvaluation stepLinear 0 x at hπ
  change ModuleCategorical.readoutLinear stepLinear linearReadouts x =
    Categorical.readoutHom step readouts (groupLimitIso.hom x)
  calc
    _ = finiteReadout 0 (ModuleCategorical.limitEvaluation stepLinear 0 x) :=
      congrArg (fun g : A 0 →+ ℤ => g (ModuleCategorical.limitEvaluation stepLinear 0 x))
        (finiteLinear_underlying 0)
    _ = finiteReadout 0 (Categorical.limitEvaluation step 0 (groupLimitIso.hom x)) :=
      congrArg (finiteReadout 0) hπ.symm
    _ = _ :=
      (congrArg (fun g : InverseLimitIntegerPairNativeGroups.L.carrier →+ ℤ =>
        g (groupLimitIso.hom x)) (Categorical.readoutHom_eq_component step readouts 0)).symm

/-- The underlying module readout has the original native group readout range. -/
theorem nativeReadout_range_group :
    nativeReadout.hom.toAddMonoidHom.range =
      InverseLimitIntegerPairNativeGroups.nativeReadout.hom.range := by
  ext z
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨groupLimitIso.hom x, ?_⟩
    have h := congrArg (fun f : U.obj L ⟶ AddCommGrpCat.of ℤ => f x) forget_nativeReadout
    exact h.symm.trans hx
  · rintro ⟨y, hy⟩
    refine ⟨groupLimitIso.inv y, ?_⟩
    have h := congrArg (fun f : U.obj L ⟶ AddCommGrpCat.of ℤ => f (groupLimitIso.inv y))
      forget_nativeReadout
    have hInv := congrArg
      (fun f : InverseLimitIntegerPairNativeGroups.L ⟶ InverseLimitIntegerPairNativeGroups.L =>
        f.hom' y)
      groupLimitIso.inv_hom_id
    change groupLimitIso.hom (groupLimitIso.inv y) = y at hInv
    exact h.trans ((congrArg InverseLimitIntegerPairNativeGroups.nativeReadout hInv).trans hy)

/-- The actual native module-limit readout retains the original even subgroup. -/
theorem nativeReadout_range_doubling : nativeReadout.hom.toAddMonoidHom.range = doubling.range :=
  nativeReadout_range_group.trans InverseLimitIntegerPairNativeGroups.nativeReadout_range

/-- The actual native chosen-module-limit readout is not an epimorphism. -/
theorem nativeReadout_not_epi : ¬ Epi nativeReadout := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective nativeReadout).mp h (1 : ℤ)
  have hm : (1 : ℤ) ∈ nativeReadout.hom.toAddMonoidHom.range := ⟨x, hx⟩
  rw [nativeReadout_range_group] at hm
  exact InverseLimitIntegerPairNativeGroups.one_not_mem_nativeReadout_range hm

/-- Native fullness lifts the original finite section. -/
def finiteSectionMap (n : ℕ) : ModuleCat.of ℤ ℤ ⟶ M n :=
  U.preimage (AddCommGrpCat.ofHom (finiteSection n))

/-- Forgetting the section retains its original additive map. -/
@[simp] theorem forget_finiteSectionMap (n : ℕ) :
    U.map (finiteSectionMap n) = AddCommGrpCat.ofHom (finiteSection n) :=
  Functor.map_preimage U _

/-- Every actual finite module component has the original native section. -/
@[reassoc] theorem finiteSectionMap_comp (n : ℕ) :
    finiteSectionMap n ≫ finiteMap n = 𝟙 (ModuleCat.of ℤ ℤ) := by
  apply U.map_injective
  calc
    _ = U.map (finiteSectionMap n) ≫ U.map (finiteMap n) := U.map_comp _ _
    _ = AddCommGrpCat.ofHom (finiteSection n) ≫ AddCommGrpCat.ofHom (finiteReadout n) := by
      rw [forget_finiteSectionMap, forget_finiteMap]
    _ = 𝟙 (AddCommGrpCat.of ℤ) := InverseLimitIntegerPairNativeGroups.finiteSectionMap_comp n
    _ = _ := (U.map_id (ModuleCat.of ℤ ℤ)).symm

/-- Every finite readout is an epimorphism in the actual module category. -/
theorem finiteMap_epi (n : ℕ) : Epi (finiteMap n) := by
  apply (ModuleCat.epi_iff_surjective (finiteMap n)).mpr
  intro z
  refine ⟨finiteSectionMap n z, ?_⟩
  exact congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f z)
    (finiteSectionMap_comp n)

/-- Native fullness lifts the original doubling map on integers. -/
def doublingMap : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  U.preimage (AddCommGrpCat.ofHom doubling)

/-- The lifted doubling retains its actual original additive map. -/
@[simp] theorem forget_doublingMap : U.map doublingMap = AddCommGrpCat.ofHom doubling :=
  Functor.map_preimage U _

/-- The computed module chart retains the same original doubling readout. -/
@[reassoc] theorem limitIntegerIso_inv_comp_readout :
    limitIntegerIso.inv ≫ nativeReadout = doublingMap := by
  apply U.map_injective
  rw [Functor.map_comp, forget_limitIntegerIso_inv, forget_nativeReadout, forget_doublingMap]
  simpa only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc] using
    InverseLimitIntegerPairNativeGroups.limitIntegerIso_inv_comp_readout

end MathlibExtTest.InverseLimitIntegerPairNativeModules
