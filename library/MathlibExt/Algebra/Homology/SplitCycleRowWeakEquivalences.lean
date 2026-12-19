/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRowHomotopyModel
public import Mathlib.CategoryTheory.Iso

/-!
# Weak equivalences of split-cycle-row complexes

For zero-differential complexes, cycle inclusions and homology projections identify the degree
maps with homology maps, so a quasi-isomorphism is an isomorphism. Conjugating a quasi-
isomorphism of split-cycle-row complexes by their homology sections and projections gives a
homotopy inverse whose forward map is the given map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}

/-- A quasi-isomorphism between zero-differential complexes is an isomorphism.

Source: derived here. -/
lemma isIso_of_quasiIso_of_zeroDifferentials (f : K ⟶ L) [QuasiIso f]
    (hK : HomologicalComplex.ZeroDifferential K)
    (hL : HomologicalComplex.ZeroDifferential L) : IsIso f := by
  haveI (i : ι) : IsIso (f.f i) := by
    letI := HomologicalComplex.ZeroDifferential.isIso_cycles hK i
    letI := HomologicalComplex.ZeroDifferential.isIso_cycles hL i
    letI := HomologicalComplex.ZeroDifferential.isIso_projection hK i
    letI := HomologicalComplex.ZeroDifferential.isIso_projection hL i
    letI : IsIso (homologyMap f i) :=
      (quasiIsoAt_iff_isIso_homologyMap f i).mp (inferInstance : QuasiIsoAt f i)
    have hf : f.f i = inv (K.iCycles i) ≫ K.homologyπ i ≫ homologyMap f i ≫
        inv (L.homologyπ i) ≫ L.iCycles i := by
      calc
        f.f i = inv (K.iCycles i) ≫ (K.iCycles i ≫ f.f i) := by simp
        _ = inv (K.iCycles i) ≫ (cyclesMap f i ≫ L.iCycles i) := by
          rw [cyclesMap_i]
        _ = inv (K.iCycles i) ≫
            ((cyclesMap f i ≫ L.homologyπ i) ≫ inv (L.homologyπ i) ≫ L.iCycles i) := by
          simp [Category.assoc]
        _ = inv (K.iCycles i) ≫
            ((K.homologyπ i ≫ homologyMap f i) ≫ inv (L.homologyπ i) ≫ L.iCycles i) := by
          rw [← homologyπ_naturality]
        _ = inv (K.iCycles i) ≫ K.homologyπ i ≫ homologyMap f i ≫
            inv (L.homologyπ i) ≫ L.iCycles i := by simp only [Category.assoc]
    rw [hf]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components f

namespace SplitCycleRows

variable {eK eL : ι ≃ ι} (RK : SplitCycleRows K eK) (RL : SplitCycleRows L eL)

/-- A quasi-isomorphism between split-cycle-row complexes has a homotopy inverse obtained from their
homology models.

Source: derived here. -/
def homotopyEquivOfQuasiIso (f : K ⟶ L) [QuasiIso f] : HomotopyEquiv K L := by
  let M := RK.homologySection ≫ f ≫ RL.homologyProjection
  letI : QuasiIso RK.homologySection := RK.quasiIso_homologySection
  letI : QuasiIso RL.homologyProjection := RL.quasiIso_homologyProjection
  letI : QuasiIso M := by dsimp [M]; infer_instance
  letI : IsIso M :=
    isIso_of_quasiIso_of_zeroDifferentials M (fun _ _ => rfl) (fun _ _ => rfl)
  let EK := RK.homotopyEquiv
  let EL := RL.homotopyEquiv
  let E : HomotopyEquiv K L := (EK.trans (HomotopyEquiv.ofIso (asIso M))).trans EL.symm
  have he : E.hom = (EK.hom ≫ EK.inv) ≫ f ≫ (EL.hom ≫ EL.inv) := by
    change (RK.homologyProjection ≫ M) ≫ RL.homologySection =
      (RK.homologyProjection ≫ RK.homologySection) ≫ f ≫
        (RL.homologyProjection ≫ RL.homologySection)
    dsimp [M]
    simp only [Category.assoc]
  have h₁ : Homotopy ((EK.hom ≫ EK.inv) ≫ f ≫ (EL.hom ≫ EL.inv))
      (f ≫ (EL.hom ≫ EL.inv)) :=
    EK.homotopyHomInvId.compRightId (f ≫ (EL.hom ≫ EL.inv))
  have h₂ : Homotopy (f ≫ (EL.hom ≫ EL.inv)) f :=
    EL.homotopyHomInvId.compLeftId f
  exact E.copy ((Homotopy.ofEq he).trans (h₁.trans h₂))

/-- The forward map of the constructed homotopy equivalence is the given quasi-isomorphism.

Source: derived here. -/
lemma homotopyEquivOfQuasiIso_hom (f : K ⟶ L) [QuasiIso f] :
    (RK.homotopyEquivOfQuasiIso RL f).hom = f := rfl

end SplitCycleRows

end HomologicalComplex
