/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.BocksteinLiftClasses
public import MathlibExt.Algebra.Homology.MixedComplex.ZeroDifferentialBockstein
public import MathlibExtTest.Algebra.Homology.MixedBClosedLiftModFourRow

/-!
# A nonzero obstruction despite a vanishing Bockstein

For the nonsplit ZMod 4 to ZMod 2 row, every chain differential is zero.
The ordinary Bockstein therefore vanishes. In degree one, the quotient
kills every B-closed middle class, while the third class of one is B-closed
and nonzero. It has an ordinary homology lift and a nonzero obstruction to
choosing a B-closed lift.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MixedComplex MixedBClosedLiftModFourRow

namespace MixedBClosedLiftModFourObstruction

/-- The ordinary Bockstein of the nonsplit mixed row vanishes. -/
lemma connecting_zero (n : ℕ) :
    MixedComplex.NonsplitConnecting.connecting mixedRow mixedRow_shortExact n = 0 :=
  zeroDifferential_connecting mixedRow mixedRow_shortExact
    (mixed_d V) (mixed_d W) n

/-- The Bockstein restricted to B-closed homology also vanishes. -/
lemma bocksteinHomologyKernel_zero (n : ℕ) :
    bocksteinHomologyKernel mixedRow mixedRow_shortExact n = 0 :=
  zeroDifferential_bocksteinHomologyKernel mixedRow mixedRow_shortExact
    (mixed_d V) (mixed_d W) n

/-- The degree-one quotient is zero on B-closed homology. -/
lemma middle_homologyBKernelMap_zero :
    homologyBKernelMap mixedRow.g 1 = 0 := by
  apply (cancel_mono (kernel.ι ((mixed W).homologyB 1))).1
  rw [homologyBKernelMap_ι, zero_comp]
  apply (cancel_epi (zeroDifferentialBKernelIso (mixed V) (mixed_d V) 1).hom).1
  rw [← Category.assoc, zeroDifferentialBKernelIso_hom_ι,
    Category.assoc, ← zeroDifferentialHomologyIso_naturality
      (mixed_d V) (mixed_d W) (mixedMap quotient) 1,
    ← Category.assoc, middle_B_kernel_quotient, zero_comp, comp_zero]

/-- The B-closed lift into the Bockstein kernel is zero. -/
lemma bocksteinKernelLift_zero :
    bocksteinKernelLift mixedRow mixedRow_shortExact 0 = 0 := by
  apply (cancel_mono
    (kernel.ι (bocksteinHomologyKernel mixedRow mixedRow_shortExact 0))).1
  rw [bocksteinKernelLift_ι, middle_homologyBKernelMap_zero, zero_comp]

/-- The coefficient class of one is in the third B kernel. -/
def thirdRawOne : kernel ((mixed W).B 1) :=
  (kernel.lift ((mixed W).B 1) (𝟙 _) (by
    rw [third_B_one_zero, comp_zero])) (1 : ZMod 2)

/-- The chosen coefficient-kernel point has value one. -/
lemma thirdRawOne_ι : kernel.ι ((mixed W).B 1) thirdRawOne = (1 : ZMod 2) := by
  exact congrArg (fun f : W ⟶ W => f (1 : ZMod 2))
    (kernel.lift_ι ((mixed W).B 1) (𝟙 _) (by
      rw [third_B_one_zero, comp_zero]))

/-- The third B-closed homology class corresponding to one. -/
def thirdBClosedOne : homologyBKernel (mixed W) 1 :=
  (zeroDifferentialBKernelIso (mixed W) (mixed_d W) 1).hom thirdRawOne

/-- The third homology class has coefficient coordinate one. -/
lemma thirdBClosedOne_ι :
    kernel.ι ((mixed W).homologyB 1) thirdBClosedOne =
      (zeroDifferentialHomologyIso (mixed W) (mixed_d W) 1).hom (1 : ZMod 2) := by
  have h := congrArg (fun f => f thirdRawOne)
    (zeroDifferentialBKernelIso_hom_ι (mixed W) (mixed_d W) 1)
  change kernel.ι ((mixed W).homologyB 1) thirdBClosedOne =
    (zeroDifferentialHomologyIso (mixed W) (mixed_d W) 1).hom
      (kernel.ι ((mixed W).B 1) thirdRawOne) at h
  exact h.trans (congrArg
    (zeroDifferentialHomologyIso (mixed W) (mixed_d W) 1).hom thirdRawOne_ι)

/-- The third B-closed homology class is nonzero. -/
lemma thirdBClosedOne_ne_zero : thirdBClosedOne ≠ 0 := by
  intro h
  have hv := thirdBClosedOne_ι
  rw [h, map_zero] at hv
  have hi := (ModuleCat.mono_iff_injective
    (zeroDifferentialHomologyIso (mixed W) (mixed_d W) 1).hom).mp
      (by infer_instance)
  have hone : (1 : ZMod 2) = 0 := hi (hv.symm.trans (map_zero _).symm)
  norm_num at hone

/-- The class of one determines a Bockstein-kernel point. -/
def oneBocksteinKernel : bocksteinKernelCycles mixedRow mixedRow_shortExact 0 :=
  (kernel.lift (bocksteinHomologyKernel mixedRow mixedRow_shortExact 0)
    (𝟙 _) (by rw [bocksteinHomologyKernel_zero, comp_zero])) thirdBClosedOne

/-- The Bockstein-kernel point projects to the third B-closed class of one. -/
lemma oneBocksteinKernel_ι :
    kernel.ι (bocksteinHomologyKernel mixedRow mixedRow_shortExact 0)
      oneBocksteinKernel = thirdBClosedOne := by
  exact congrArg (fun f => f thirdBClosedOne)
    (kernel.lift_ι (bocksteinHomologyKernel mixedRow mixedRow_shortExact 0)
      (𝟙 _) (by rw [bocksteinHomologyKernel_zero, comp_zero]))

/-- The Bockstein-kernel point itself is nonzero. -/
lemma oneBocksteinKernel_ne_zero : oneBocksteinKernel ≠ 0 := by
  intro h
  have hv := oneBocksteinKernel_ι
  rw [h, map_zero] at hv
  exact thirdBClosedOne_ne_zero hv.symm

/-- The middle class of one is an ordinary homology lift of the chosen point. -/
lemma oneBocksteinKernel_ordinary_lift :
    HomologicalComplex.homologyMap mixedRow.g.underlying 1
        ((zeroDifferentialHomologyIso (mixed V) (mixed_d V) 1).hom (1 : ZMod 4)) =
      bocksteinKernelClass mixedRow mixedRow_shortExact 0 oneBocksteinKernel := by
  change HomologicalComplex.homologyMap (mixedMap quotient).underlying 1
      ((zeroDifferentialHomologyIso (mixed V) (mixed_d V) 1).hom (1 : ZMod 4)) =
    kernel.ι ((mixed W).homologyB 1)
      (kernel.ι (bocksteinHomologyKernel mixedRow mixedRow_shortExact 0)
        oneBocksteinKernel)
  rw [oneBocksteinKernel_ι, thirdBClosedOne_ι]
  have h := congrArg (fun f => f (1 : ZMod 4))
    (zeroDifferentialHomologyIso_naturality (mixed_d V) (mixed_d W)
      (mixedMap quotient) 1)
  change (zeroDifferentialHomologyIso (mixed W) (mixed_d W) 1).hom
      (quotient (1 : ZMod 4)) =
    HomologicalComplex.homologyMap (mixedMap quotient).underlying 1
      ((zeroDifferentialHomologyIso (mixed V) (mixed_d V) 1).hom (1 : ZMod 4)) at h
  rw [quotient_one] at h
  exact h.symm

/-- The point has no lift inside B-closed middle-term homology. -/
lemma oneBocksteinKernel_not_BClosed_liftable :
    ¬ BocksteinBClosedLiftable mixedRow mixedRow_shortExact 0 oneBocksteinKernel := by
  rintro ⟨y, hy⟩
  rw [bocksteinKernelLift_zero, map_zero] at hy
  exact oneBocksteinKernel_ne_zero hy.symm

/-- The B-closed lifting obstruction contains a nonzero class. -/
lemma bockstein_lifting_obstruction_nonzero :
    cokernel.π (bocksteinKernelLift mixedRow mixedRow_shortExact 0)
      oneBocksteinKernel ≠ 0 := by
  intro h
  exact oneBocksteinKernel_not_BClosed_liftable
    ((bocksteinKernelLiftingDefect_eq_zero_iff_liftable
      mixedRow mixedRow_shortExact 0 oneBocksteinKernel).mp h)

/-- Ordinary Bockstein vanishing does not make the B-closed lifting defect zero. -/
lemma bockstein_lifting_defect_not_isZero :
    ¬ IsZero (bocksteinKernelLiftingDefect mixedRow mixedRow_shortExact 0) := by
  intro h
  have hp : cokernel.π (bocksteinKernelLift mixedRow mixedRow_shortExact 0) = 0 :=
    h.eq_of_tgt _ _
  have hv := congrArg (fun f => f oneBocksteinKernel) hp
  exact bockstein_lifting_obstruction_nonzero (by simpa only [map_zero] using hv)

end MixedBClosedLiftModFourObstruction
