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
# Actual weak equivalences between split-cycle rows

A quasi-isomorphism between zero-differential complexes is an actual
isomorphism: the native cycles and homology projections identify each
term with its homology. For actual split-cycle rows, conjugating a given
quasi-isomorphism by the constructed row maps gives that situation.
Native homotopy composition then constructs a homotopy equivalence whose
forward morphism is the original map. No boundedness or expected inverse
is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}

/-- An actual quasi-isomorphism between zero-differential complexes is an
isomorphism in any complex shape. Native cycles/homology isomorphisms factor
each original term map through its actual homology map. -/
lemma isIso_of_quasiIso_of_zeroDifferentials (f : K ⟶ L) [QuasiIso f]
    (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0) : IsIso f := by
  haveI (i : ι) : IsIso (f.f i) := by
    letI := K.isIso_iCycles i (c.next i) rfl (hK i (c.next i))
    letI := L.isIso_iCycles i (c.next i) rfl (hL i (c.next i))
    letI := K.isIso_homologyπ (c.prev i) i rfl (hK (c.prev i) i)
    letI := L.isIso_homologyπ (c.prev i) i rfl (hL (c.prev i) i)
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

/-- An actual quasi-isomorphism between the two split rows has a constructed
native homotopy inverse. The actual model map is section_K, original f,
projection_L; its isomorphism follows from the proved zero-differential
criterion and native quasi-isomorphism composition. -/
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

/-- The native homotopy equivalence constructed from the original weak
equivalence retains that exact original map as its forward morphism. -/
lemma homotopyEquivOfQuasiIso_hom (f : K ⟶ L) [QuasiIso f] :
    (RK.homotopyEquivOfQuasiIso RL f).hom = f := rfl

end SplitCycleRows

end HomologicalComplex
