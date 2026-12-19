/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartFunctorCoherence
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityModSixTests

/-! # Nonzero coefficient maps after successive native infinity restarts

The original single complex has coefficient module `ZMod 6`, and its native
spectral-sequence morphism multiplies by two. The actual one-step and two-step
restart comparisons retain that nonzero, nonmonic map. The original nonzero
three-torsion class is killed, while the original unit class has image two.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence.NativeInfinityRestartModSix

open CategoryTheory.SpectralSequence.NativeInfinityModSix

/-- The original native spectral sequence, restricted to its actual later start. -/
abbrev restartedSequence (N : ℕ) :
    SpectralSequence C (fun _ => ComplexShape.up ℕ) ((0 : ℤ) + (N : ℤ)) :=
  originalSequence.restrictStart (r₁ := (0 : ℤ) + (N : ℤ)) (by omega)

/-- The same original coefficient morphism on the actually restarted native sequence. -/
def restartedTwoMap (N : ℕ) : restartedSequence N ⟶ restartedSequence N :=
  restrictStartMap (r₁ := (0 : ℤ) + (N : ℤ)) originalTwoMap (by omega)

/-- The original coefficient coordinate, transported by the actual earned restart comparison. -/
def restartedReadout (N : ℕ) : nativeInfinityPage (restartedSequence N) 0 ≅ coefficient :=
  (nativeInfinityRestrictStartIso originalSequence 0 N).symm ≪≫ infinityReadout

/-- Two actual successive starting-page changes of the same original native sequence. -/
abbrev twiceRestartedSequence (N M : ℕ) :
    SpectralSequence C (fun _ => ComplexShape.up ℕ) (((0 : ℤ) + (N : ℤ)) + (M : ℤ)) :=
  (restartedSequence N).restrictStart
    (r₁ := ((0 : ℤ) + (N : ℤ)) + (M : ℤ)) (by omega)

/-- The original coefficient morphism restricted twice, with no change to its page components. -/
def twiceRestartedTwoMap (N M : ℕ) :
    twiceRestartedSequence N M ⟶ twiceRestartedSequence N M :=
  restrictStartMap (r₁ := ((0 : ℤ) + (N : ℤ)) + (M : ℤ))
    (restartedTwoMap N) (by omega)

/-- The original coefficient coordinate through the actual two successive infinity comparisons. -/
def twiceRestartedReadout (N M : ℕ) :
    nativeInfinityPage (twiceRestartedSequence N M) 0 ≅ coefficient :=
  (nativeInfinityRestrictStartIso (restartedSequence N) 0 M).symm ≪≫ restartedReadout N

/-- Every actual finite restart retains multiplication by two in the original coefficient module. -/
theorem restartedTwoMap_readout (N : ℕ) :
    nativeInfinityMap (restartedTwoMap N) 0 ≫ (restartedReadout N).hom =
      (restartedReadout N).hom ≫ scalarTwo := by
  simp only [restartedReadout, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  change nativeInfinityMap
      (restrictStartMap (r₁ := (0 : ℤ) + (N : ℤ)) originalTwoMap (by omega)) 0 ≫
        (nativeInfinityRestrictStartIso originalSequence 0 N).inv ≫ infinityReadout.hom =
    (nativeInfinityRestrictStartIso originalSequence 0 N).inv ≫
      infinityReadout.hom ≫ scalarTwo
  rw [nativeInfinityRestrictStartIso_inv_naturality_assoc, infinityTwoMap_readout]

/-- Two actual finite changes retain the same original nonidentity coefficient morphism. -/
theorem twiceRestartedTwoMap_readout (N M : ℕ) :
    nativeInfinityMap (twiceRestartedTwoMap N M) 0 ≫ (twiceRestartedReadout N M).hom =
      (twiceRestartedReadout N M).hom ≫ scalarTwo := by
  simp only [twiceRestartedReadout, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  change nativeInfinityMap
      (restrictStartMap (r₁ := ((0 : ℤ) + (N : ℤ)) + (M : ℤ))
        (restartedTwoMap N) (by omega)) 0 ≫
          (nativeInfinityRestrictStartIso (restartedSequence N) 0 M).inv ≫
            (restartedReadout N).hom =
    (nativeInfinityRestrictStartIso (restartedSequence N) 0 M).inv ≫
      (restartedReadout N).hom ≫ scalarTwo
  rw [nativeInfinityRestrictStartIso_inv_naturality_assoc, restartedTwoMap_readout]

/-- The original two-step coefficient readout is the direct summed-offset readout,
through the actual arithmetic equality of the two final quotient objects. -/
theorem twiceRestartedReadout_eq_direct (N M : ℕ) :
    eqToIso (nativeRestartAddPageEq originalSequence 0 N M) ≪≫
        restartedReadout (N + M) = twiceRestartedReadout N M := by
  apply Iso.ext
  simp only [Iso.trans_hom, restartedReadout, twiceRestartedReadout, Iso.symm_hom,
    Category.assoc]
  change eqToHom (nativeRestartAddPageEq originalSequence 0 N M) ≫
      (nativeInfinityRestrictStartIso originalSequence 0 (N + M)).inv ≫
        infinityReadout.hom =
    (nativeInfinityRestrictStartIso (restartedSequence N) 0 M).inv ≫
      (nativeInfinityRestrictStartIso originalSequence 0 N).inv ≫ infinityReadout.hom
  rw [nativeInfinityRestrictStartIso_trans_inv]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Conjugation through the original one-step coefficient coordinate gives the actual scalar two. -/
theorem restartedTwoMap_conjugate (N : ℕ) :
    (restartedReadout N).inv ≫ nativeInfinityMap (restartedTwoMap N) 0 ≫
      (restartedReadout N).hom = scalarTwo := by
  rw [restartedTwoMap_readout, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Conjugation through the actual two-step coordinate gives that same original scalar. -/
theorem twiceRestartedTwoMap_conjugate (N M : ℕ) :
    (twiceRestartedReadout N M).inv ≫ nativeInfinityMap (twiceRestartedTwoMap N M) 0 ≫
      (twiceRestartedReadout N M).hom = scalarTwo := by
  rw [twiceRestartedTwoMap_readout, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The original nonzero infinity coefficient map remains nonzero after every finite restart. -/
theorem restartedTwoMap_ne_zero (N : ℕ) :
    nativeInfinityMap (restartedTwoMap N) 0 ≠ 0 := by
  intro h
  have hc := restartedTwoMap_conjugate N
  simp only [h, comp_zero, zero_comp] at hc
  exact scalarTwo_ne_zero hc.symm

/-- The coefficient map remains nonmonic after every finite restart. -/
theorem restartedTwoMap_not_mono (N : ℕ) :
    ¬ Mono (nativeInfinityMap (restartedTwoMap N) 0) := by
  intro h
  letI := h
  have h₂ : Mono scalarTwo := by
    rw [← restartedTwoMap_conjugate N]
    infer_instance
  exact scalarTwo_not_mono h₂

/-- Two finite changes preserve the same nonzero infinity coefficient map. -/
theorem twiceRestartedTwoMap_ne_zero (N M : ℕ) :
    nativeInfinityMap (twiceRestartedTwoMap N M) 0 ≠ 0 := by
  intro h
  have hc := twiceRestartedTwoMap_conjugate N M
  simp only [h, comp_zero, zero_comp] at hc
  exact scalarTwo_ne_zero hc.symm

/-- Two finite changes preserve the original failure of monicity. -/
theorem twiceRestartedTwoMap_not_mono (N M : ℕ) :
    ¬ Mono (nativeInfinityMap (twiceRestartedTwoMap N M) 0) := by
  intro h
  letI := h
  have h₂ : Mono scalarTwo := by
    rw [← twiceRestartedTwoMap_conjugate N M]
    infer_instance
  exact scalarTwo_not_mono h₂

/-- The original unit class in the actual two-step infinity quotient. -/
def twiceClassOne (N M : ℕ) : nativeInfinityPage (twiceRestartedSequence N M) 0 :=
  (twiceRestartedReadout N M).inv.hom (1 : ZMod 6)

/-- The original three-torsion class in the same actual quotient. -/
def twiceClassThree (N M : ℕ) : nativeInfinityPage (twiceRestartedSequence N M) 0 :=
  (twiceRestartedReadout N M).inv.hom (3 : ZMod 6)

/-- The actual unit class has the original unit coordinate. -/
theorem twiceClassOne_readout (N M : ℕ) :
    (twiceRestartedReadout N M).hom.hom (twiceClassOne N M) = (1 : ZMod 6) := by
  have h := congrArg (fun f : coefficient ⟶ coefficient => f.hom (1 : ZMod 6))
    (Iso.inv_hom_id (twiceRestartedReadout N M))
  exact h

/-- The actual three-torsion class has its original nonzero coordinate. -/
theorem twiceClassThree_readout (N M : ℕ) :
    (twiceRestartedReadout N M).hom.hom (twiceClassThree N M) = (3 : ZMod 6) := by
  have h := congrArg (fun f : coefficient ⟶ coefficient => f.hom (3 : ZMod 6))
    (Iso.inv_hom_id (twiceRestartedReadout N M))
  exact h

/-- This is an actual nonzero class in the genuine restarted infinity quotient. -/
theorem twiceClassThree_ne_zero (N M : ℕ) : twiceClassThree N M ≠ 0 := by
  intro h
  have hx := twiceClassThree_readout N M
  rw [h] at hx
  have hz : (0 : ZMod 6) = 3 := by simpa only [map_zero] using hx
  exact (by decide : (3 : ZMod 6) ≠ 0) hz.symm

/-- The actual nonzero three-torsion class is killed by the original coefficient map. -/
theorem twiceClassThree_killed (N M : ℕ) :
    (nativeInfinityMap (twiceRestartedTwoMap N M) 0).hom (twiceClassThree N M) = 0 := by
  have hi : Function.Injective (twiceRestartedReadout N M).hom.hom :=
    (ModuleCat.mono_iff_injective (twiceRestartedReadout N M).hom).1 inferInstance
  apply hi
  have hw := congrArg
    (fun f : nativeInfinityPage (twiceRestartedSequence N M) 0 ⟶ coefficient =>
      f.hom (twiceClassThree N M)) (twiceRestartedTwoMap_readout N M)
  change (twiceRestartedReadout N M).hom.hom
      ((nativeInfinityMap (twiceRestartedTwoMap N M) 0).hom (twiceClassThree N M)) =
    scalarTwo.hom ((twiceRestartedReadout N M).hom.hom (twiceClassThree N M)) at hw
  rw [twiceClassThree_readout] at hw
  have hs : scalarTwo.hom (3 : ZMod 6) = 0 := by decide
  simpa only [hs, map_zero] using hw

/-- The unit class has image two in the original coefficient coordinate. -/
theorem twiceClassOne_image_readout (N M : ℕ) :
    (twiceRestartedReadout N M).hom.hom
      ((nativeInfinityMap (twiceRestartedTwoMap N M) 0).hom (twiceClassOne N M)) =
        (2 : ZMod 6) := by
  have hw := congrArg
    (fun f : nativeInfinityPage (twiceRestartedSequence N M) 0 ⟶ coefficient =>
      f.hom (twiceClassOne N M)) (twiceRestartedTwoMap_readout N M)
  change (twiceRestartedReadout N M).hom.hom
      ((nativeInfinityMap (twiceRestartedTwoMap N M) 0).hom (twiceClassOne N M)) =
    scalarTwo.hom ((twiceRestartedReadout N M).hom.hom (twiceClassOne N M)) at hw
  rw [twiceClassOne_readout] at hw
  exact hw.trans (by decide : scalarTwo.hom (1 : ZMod 6) = 2)

/-- Starting at one and then two retains an actual nonzero native infinity map. -/
example : nativeInfinityMap (twiceRestartedTwoMap 1 2) 0 ≠ 0 :=
  twiceRestartedTwoMap_ne_zero 1 2

/-- The same two finite changes preserve the original nonmonic coefficient behavior. -/
example : ¬ Mono (nativeInfinityMap (twiceRestartedTwoMap 1 2) 0) :=
  twiceRestartedTwoMap_not_mono 1 2

/-- The actual nonzero three-torsion class survives the restart comparison and is then killed. -/
example : twiceClassThree 1 2 ≠ 0 ∧
    (nativeInfinityMap (twiceRestartedTwoMap 1 2) 0).hom (twiceClassThree 1 2) = 0 :=
  ⟨twiceClassThree_ne_zero 1 2, twiceClassThree_killed 1 2⟩

/-- Reversing the two offsets still gives the actual image two of the original unit class. -/
example :
    (twiceRestartedReadout 2 1).hom.hom
      ((nativeInfinityMap (twiceRestartedTwoMap 2 1) 0).hom (twiceClassOne 2 1)) =
        (2 : ZMod 6) :=
  twiceClassOne_image_readout 2 1

end CategoryTheory.SpectralSequence.NativeInfinityRestartModSix

