/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TestPresentationObstructionClass
public import Mathlib.Tactic.Abel

/-!
# Complete correction and quotient-lift fibers

Fix an actual stage lift on the middle object of a short-exact presentation.
Every kernel correction with the required restriction descends through the native
cokernel to a quotient-object lift. Conversely, an actual quotient-object lift
determines its unique correction relative to that stage lift. These constructions
are inverse and retain the signed difference of any two corrections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  (S : ShortComplex D) {U V : D} (B : U ⟶ V)

/-- An actual kernel correction descends the corrected stage lift through the presentation
cokernel. -/
def presentationCorrectedLift (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (k : S.X₂ ⟶ kernel B) (hk : S.f ≫ k = S.presentationKernelRestriction B y z hz) :
    S.X₃ ⟶ U := by
  letI : Epi S.g := hS.epi_g
  exact hS.exact.gIsCokernel.desc (CokernelCofork.ofπ (z - k ≫ kernel.ι B) (by
    rw [Preadditive.comp_sub, ← Category.assoc, hk,
      S.presentationKernelRestriction_ι, sub_self]))

/-- The descended quotient lift retains exactly the corrected original stage map. -/
@[reassoc]
theorem presentationCorrectedLift_g (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (k : S.X₂ ⟶ kernel B) (hk : S.f ≫ k = S.presentationKernelRestriction B y z hz) :
    S.g ≫ S.presentationCorrectedLift B hS y z hz k hk = z - k ≫ kernel.ι B := by
  letI : Epi S.g := hS.epi_g
  exact hS.exact.gIsCokernel.fac _ WalkingParallelPair.one

/-- The native cokernel descent is an actual lift through the target map. -/
@[reassoc]
theorem presentationCorrectedLift_comp (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (k : S.X₂ ⟶ kernel B) (hk : S.f ≫ k = S.presentationKernelRestriction B y z hz) :
    S.presentationCorrectedLift B hS y z hz k hk ≫ B = y := by
  letI : Epi S.g := hS.epi_g
  apply (cancel_epi S.g).1
  rw [← Category.assoc, S.presentationCorrectedLift_g, Preadditive.sub_comp,
    Category.assoc, kernel.condition, comp_zero, sub_zero, hz]

/-- A quotient-object lift determines its complete kernel correction relative to the stage lift. -/
def presentationCorrectionOfLift (y : S.X₃ ⟶ V)
    (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) (q : S.X₃ ⟶ U) (hq : q ≫ B = y) :
    S.X₂ ⟶ kernel B :=
  kernel.lift B (z - S.g ≫ q) (by
    rw [Preadditive.sub_comp, Category.assoc, hq, hz, sub_self])

/-- The correction's original kernel inclusion is the stage lift minus its quotient lift. -/
@[reassoc]
theorem presentationCorrectionOfLift_ι (y : S.X₃ ⟶ V)
    (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) (q : S.X₃ ⟶ U) (hq : q ≫ B = y) :
    S.presentationCorrectionOfLift B y z hz q hq ≫ kernel.ι B = z - S.g ≫ q :=
  kernel.lift_ι _ _ _

/-- Every quotient lift gives the exact restriction required for descent. -/
theorem presentationCorrectionOfLift_restrict (y : S.X₃ ⟶ V)
    (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) (q : S.X₃ ⟶ U) (hq : q ≫ B = y) :
    S.f ≫ S.presentationCorrectionOfLift B y z hz q hq =
      S.presentationKernelRestriction B y z hz := by
  apply (cancel_mono (kernel.ι B)).1
  rw [Category.assoc, S.presentationCorrectionOfLift_ι,
    S.presentationKernelRestriction_ι, Preadditive.comp_sub,
    ← Category.assoc, S.zero, zero_comp, sub_zero]

/-- Descending the correction of an actual quotient lift returns that original lift. -/
theorem presentationCorrectedLift_of_lift (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (q : S.X₃ ⟶ U) (hq : q ≫ B = y) :
    S.presentationCorrectedLift B hS y z hz (S.presentationCorrectionOfLift B y z hz q hq)
        (S.presentationCorrectionOfLift_restrict B y z hz q hq) = q := by
  letI : Epi S.g := hS.epi_g
  apply (cancel_epi S.g).1
  rw [S.presentationCorrectedLift_g, S.presentationCorrectionOfLift_ι]
  abel

/-- The correction of a descended lift returns the entire original correction. -/
theorem presentationCorrectionOfLift_corrected (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (k : S.X₂ ⟶ kernel B) (hk : S.f ≫ k = S.presentationKernelRestriction B y z hz) :
    S.presentationCorrectionOfLift B y z hz (S.presentationCorrectedLift B hS y z hz k hk)
        (S.presentationCorrectedLift_comp B hS y z hz k hk) = k := by
  apply (cancel_mono (kernel.ι B)).1
  rw [S.presentationCorrectionOfLift_ι, S.presentationCorrectedLift_g]
  abel

/-- All compatible kernel corrections are in canonical bijection with all actual quotient lifts. -/
def presentationCorrectionLiftEquiv (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    {k : S.X₂ ⟶ kernel B // S.f ≫ k = S.presentationKernelRestriction B y z hz} ≃
      {q : S.X₃ ⟶ U // q ≫ B = y} where
  toFun k := ⟨S.presentationCorrectedLift B hS y z hz k.val k.property,
    S.presentationCorrectedLift_comp B hS y z hz k.val k.property⟩
  invFun q := ⟨S.presentationCorrectionOfLift B y z hz q.val q.property,
    S.presentationCorrectionOfLift_restrict B y z hz q.val q.property⟩
  left_inv k := Subtype.ext (S.presentationCorrectionOfLift_corrected B hS y z hz
    k.val k.property)
  right_inv q := Subtype.ext (S.presentationCorrectedLift_of_lift B hS y z hz
    q.val q.property)

/-- The difference of quotient lifts is the negative of the corresponding correction difference. -/
theorem presentationCorrectedLift_difference (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (k k' : S.X₂ ⟶ kernel B)
    (hk : S.f ≫ k = S.presentationKernelRestriction B y z hz)
    (hk' : S.f ≫ k' = S.presentationKernelRestriction B y z hz) :
    S.g ≫ (S.presentationCorrectedLift B hS y z hz k hk -
        S.presentationCorrectedLift B hS y z hz k' hk') =
      (k' - k) ≫ kernel.ι B := by
  rw [Preadditive.comp_sub, S.presentationCorrectedLift_g,
    S.presentationCorrectedLift_g, Preadditive.sub_comp]
  abel

end CategoryTheory.ShortComplex
