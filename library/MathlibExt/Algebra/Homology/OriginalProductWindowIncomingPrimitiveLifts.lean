/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OriginalProductWindowModuleTermAssembly
public import MathlibExt.Algebra.Homology.CompatibleWindowHomologyRepresentativeCorrection

/-!
# Actual original finite-band maps lift incoming boundary primitives

For the given original countable-product cochain complex, the actual window
bonding map forgets only the upper part of an original finite band. In the
computed module tuples, zero extension to that larger band is an explicit linear
right inverse. Transport through the actual native module-product comparisons
gives a linear incoming-term lift for the original cochain bonding component.

Thus finite-stage incoming-boundary compatibility of original window homology
classes yields compatible original cycle representatives by recursive boundary
correction. The actual original product-window assembly lifts these cycles to
an original tail cycle, retaining every prescribed original quotient class.
The finite-stage boundary condition remains explicit; no infinity identification
or coefficient exactness is asserted.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uR uM

namespace HomologicalComplex

variable {R : Type uR} [Ring R]
  (K : CochainComplex (ModuleCat.{uM} R) ℤ)
  (X : ℤ → ℕ → ModuleCat.{uM} R) [∀ n, HasProduct (X n)]
  (χ : ∀ n, K.X n ≅ ∏ᶜ X n)
  (b : ∀ n m i, X n i ⟶ X m i)
  (a : ∀ n m i, (j : Fin i) → X n j.val ⟶ X m i)
  (hrow : ∀ n m i, K.d n m ≫ (χ m).hom ≫ Pi.π (X m) i =
    (χ n).hom ≫ (Pi.π (X n) i ≫ b n m i +
      ∑ j : Fin i, Pi.π (X n) j.val ≫ a n m i j))
  (p : ℕ)

local notation "W" => originalProductWindowSystem K X χ b a hrow p
local notation "bond" => originalProductWindowBond K X χ b a hrow p
local notation "q" => originalProductWindowCut K X χ b a hrow p
local notation "T" => kernel (countableProductPrefixProjection K X χ b a hrow p)
local notation "B" r n => ∀ i : Pi.finiteBandIndex p (p + r + 1), X n i.val.val

/-- **Original finite-band primitive zero extension.** Retain every coordinate
below the smaller upper cutoff and put zero in the extra upper coordinates.
This is a linear map of the actual original finite-band tuples.

Source: derived here. -/
def originalFiniteBandPrimitiveZeroExtension (r : ℕ) (n : ℤ) :
    B r n →ₗ[R] B (r + 1) n where
  toFun x i := if hi : i.val.val < p + r + 1 then
    x ⟨⟨i.val.val, hi⟩, i.property⟩ else 0
  map_add' x y := by
    funext i
    dsimp
    split_ifs <;> simp
  map_smul' c x := by
    funext i
    dsimp
    split_ifs <;> simp

/-- **Actual original restriction after primitive zero extension is identity.**
Every smaller-band coordinate lies strictly below its original upper cutoff.

Source: derived here. -/
lemma originalFiniteBandPrimitiveZeroExtension_restriction (r : ℕ) (n : ℤ) :
    (LinearMap.actualFiniteBandRestriction (fun i => X n i) p r).comp
        (originalFiniteBandPrimitiveZeroExtension X p r n) = LinearMap.id := by
  ext x i
  change (if hi : i.val.val < p + r + 1 then
    x ⟨⟨i.val.val, hi⟩, i.property⟩ else 0) = x i
  rw [dif_pos i.val.isLt]

/-- **The actual original incoming-term lift.** Apply original finite-band zero
extension between the computed smaller and larger module tuples, using the
actual native window-term isomorphisms in both directions.

Source: derived here. -/
def originalProductWindowIncomingTermLift (r : ℕ) (n : ℤ) :
    (W r).X n →ₗ[R] (W (r + 1)).X n :=
  ((originalProductWindowTermTupleIso K X χ b a hrow p (r + 1) n)
    .toLinearEquiv.symm.toLinearMap).comp
    ((originalFiniteBandPrimitiveZeroExtension X p r n).comp
      (originalProductWindowTermTupleIso K X χ b a hrow p r n).toLinearEquiv.toLinearMap)

/-- **Original incoming-term lifting preserves the prescribed original value.**
The actual bonding component applied to the computed lift is the identity on
its smaller original window term.

Source: derived here. -/
lemma originalProductWindowIncomingTermLift_bond (r : ℕ) (n : ℤ) (x : (W r).X n) :
    (bond r).f n (originalProductWindowIncomingTermLift K X χ b a hrow p r n x) = x := by
  apply (originalProductWindowTermTupleIso K X χ b a hrow p r n).toLinearEquiv.injective
  change (originalProductWindowTermTupleIso K X χ b a hrow p r n).hom
      ((bond r).f n (originalProductWindowIncomingTermLift K X χ b a hrow p r n x)) =
    (originalProductWindowTermTupleIso K X χ b a hrow p r n).hom x
  rw [originalProductWindowBond_tuple]
  let eS := originalProductWindowTermTupleIso K X χ b a hrow p r n
  let eL := originalProductWindowTermTupleIso K X χ b a hrow p (r + 1) n
  change LinearMap.actualFiniteBandRestriction (fun i => X n i) p r
      (eL.toLinearEquiv (eL.toLinearEquiv.symm
        (originalFiniteBandPrimitiveZeroExtension X p r n (eS.toLinearEquiv x)))) =
    eS.toLinearEquiv x
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (fun f : B r n →ₗ[R] B r n => f (eS.toLinearEquiv x))
    (originalFiniteBandPrimitiveZeroExtension_restriction X p r n)

/-- **The actual original incoming-term component is surjective.** Every
smaller-band term has the explicit computed original zero-extension lift above.

Source: derived here. -/
lemma originalProductWindowBond_term_surjective (r : ℕ) (n : ℤ) :
    Function.Surjective ((bond r).f n) :=
  fun x => ⟨originalProductWindowIncomingTermLift K X χ b a hrow p r n x,
    originalProductWindowIncomingTermLift_bond K X χ b a hrow p r n x⟩

/-- **Original finite-stage boundary compatibility lifts prescribed classes.**
For classes $c_r$ of the actual original windows, assume any two consecutive
representatives have an original incoming-boundary difference under the actual
bonding map. The earned incoming-term lifts correct their representatives;
actual original term assembly gives a tail cycle attaining every class.

Source: derived here. -/
lemma originalProductWindowClasses_lift_of_boundaryCompatibility
    (n : ℤ) (c : ∀ r, originalModuleCycleHomology (W r) n)
    (hboundary : ∀ r (x : originalModuleCycles (W r) n)
        (y : originalModuleCycles (W (r + 1)) n),
      originalModuleCycleHomologyProjection (W r) n x = c r →
      originalModuleCycleHomologyProjection (W (r + 1)) n y = c (r + 1) →
        (bond r).f n y.val - x.val ∈ originalModuleBoundaries (W r) n) :
    ∃ z : originalModuleCycles T n, ∀ r,
      ∃ w : originalModuleCycles (W r) n, (q r).f n z.val = w.val ∧
        originalModuleCycleHomologyProjection (W r) n w = c r := by
  obtain ⟨w, hc, hw⟩ := compatibleOriginalWindowCycleRepresentatives_exist W bond n c
    (fun r => originalProductWindowBond_term_surjective K X χ b a hrow p r
      ((ComplexShape.up ℤ).prev n)) hboundary
  obtain ⟨z, hz⟩ := compatibleOriginalProductWindowCycles_lift K X χ b a hrow p n w hw
  exact ⟨z, fun r => ⟨w r, hz r, hc r⟩⟩

end HomologicalComplex
