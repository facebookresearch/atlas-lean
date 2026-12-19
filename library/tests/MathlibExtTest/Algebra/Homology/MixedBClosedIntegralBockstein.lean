/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.BocksteinHomologyKernels
public import MathlibExt.Algebra.Homology.MixedComplex.BocksteinExact

/-!
# A nonzero integral Bockstein on B-closed homology

Use the unbounded coordinate model for the nonsplit coefficient row
Z to Z to ZMod 3. The degree-two right cycle with coordinate (0,0,1,0)
is killed by B. Its divided boundary is the degree-one integral cycle
(1,0), also killed by B. The first-coordinate reader modulo three
detects the resulting nonzero restricted Bockstein.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MixedComplex
open MixedComplex.BocksteinModel

namespace MixedBClosedIntegralBockstein

/-- The first and middle mixed complex over the integers. -/
abbrev L := MixedComplex.BocksteinModel.mixed integers

/-- The third mixed complex over ZMod 3. -/
abbrev R := MixedComplex.BocksteinModel.mixed modThree

/-- The mixed short exact row induced by multiplication by three and reduction. -/
abbrev row := bocksteinSequence

/-- Short exactness of the underlying chain row. -/
lemma row_shortExact :
    (row.map (MixedComplex.underlyingFunctor (ModuleCat ℤ))).ShortExact :=
  bocksteinSequence_shortExact

/-- The B-closed degree-two cycle in the third term. -/
def rightCycle : integers ⟶ R.underlying.X 2 := ModuleCat.ofHom
  { toFun z := ((0, 0), ((z : ZMod 3), 0))
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro a z; ext <;> simp [smul_eq_mul, zsmul_eq_mul] }

/-- An integral middle-term lift of the right cycle. -/
def middleLift : integers ⟶ L.underlying.X 2 := ModuleCat.ofHom
  { toFun z := ((0, 0), (z, 0))
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro a z; ext <;> simp }

/-- The divided boundary in the first term. -/
def firstCycle : integers ⟶ L.underlying.X 1 := ModuleCat.ofHom
  { toFun z := (z, 0)
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro a z; ext <;> simp }

/-- The right vector is a chain cycle. -/
lemma rightCycle_d : rightCycle ≫ R.underlying.d 2 1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  ext <;> simp [rightCycle, MixedComplex.BocksteinModel.mixed, complex,
    ChainComplex.of_d, differential, projection, smul_eq_mul, zsmul_eq_mul]

/-- The right cycle is killed by the mixed operator. -/
lemma rightCycle_B : rightCycle ≫ R.B 2 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  ext <;> simp [rightCycle, MixedComplex.BocksteinModel.mixed, operator, Q]

/-- The integral vector in degree one is a chain cycle. -/
lemma firstCycle_d : firstCycle ≫ L.underlying.d 1 0 = 0 := by
  simp [MixedComplex.BocksteinModel.mixed, complex, ChainComplex.of_d, differential]

/-- The divided boundary is also killed by B. -/
lemma firstCycle_B : firstCycle ≫ L.B 1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  ext <;> simp [firstCycle, MixedComplex.BocksteinModel.mixed, operator, τ, inclusion]

/-- Reduction of the middle lift is the prescribed right cycle. -/
lemma middleLift_g : middleLift ≫ row.g.underlying.f 2 = rightCycle := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- The first integral cycle maps to the boundary of the middle lift. -/
lemma firstCycle_f :
    firstCycle ≫ row.f.underlying.f 1 = middleLift ≫ L.underlying.d 2 1 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  ext <;> simp [firstCycle, middleLift, row, bocksteinSequence, coefficientSequence,
    coefficientThree, coefficientFunctor, coefficientMap, coefficientComponent,
    multiplyThree, MixedComplex.BocksteinModel.mixed, complex, ChainComplex.of_d,
    differential, projection, smul_eq_mul, zsmul_eq_mul]

/-- The third homology class defined by the right cycle. -/
def rightClassMap : integers ⟶ R.underlying.homology 2 :=
  MixedComplex.NonsplitConnecting.cycleClass R.underlying 2 rightCycle rightCycle_d

/-- The first homology class defined by the divided integral boundary. -/
def firstClassMap : integers ⟶ L.underlying.homology 1 :=
  MixedComplex.NonsplitConnecting.cycleClass L.underlying 1 firstCycle firstCycle_d

/-- The right homology class is B-closed. -/
lemma rightClassMap_B : rightClassMap ≫ R.homologyB 2 = 0 := by
  rw [rightClassMap, MixedComplex.NonsplitConnecting.cycleClass_homologyB]
  have hz : R.underlying.liftCycles (rightCycle ≫ R.B 2) 2 rfl
      (MixedComplex.NonsplitConnecting.cycle_B_isCycle R 2 rightCycle rightCycle_d) = 0 := by
    apply (cancel_mono (R.underlying.iCycles 3)).1
    rw [HomologicalComplex.liftCycles_i, rightCycle_B, zero_comp]
  unfold MixedComplex.NonsplitConnecting.cycleClass
  rw [hz, zero_comp]

/-- The divided-boundary homology class is B-closed. -/
lemma firstClassMap_B : firstClassMap ≫ L.homologyB 1 = 0 := by
  rw [firstClassMap, MixedComplex.NonsplitConnecting.cycleClass_homologyB]
  have hz : L.underlying.liftCycles (firstCycle ≫ L.B 1) 1 rfl
      (MixedComplex.NonsplitConnecting.cycle_B_isCycle L 1 firstCycle firstCycle_d) = 0 := by
    apply (cancel_mono (L.underlying.iCycles 2)).1
    rw [HomologicalComplex.liftCycles_i, firstCycle_B, zero_comp]
  unfold MixedComplex.NonsplitConnecting.cycleClass
  rw [hz, zero_comp]

/-- The third B-closed homology class map. -/
def rightClosedClassMap : integers ⟶ homologyBKernel R 2 :=
  kernel.lift (R.homologyB 2) rightClassMap rightClassMap_B

/-- The first B-closed homology class map. -/
def firstClosedClassMap : integers ⟶ homologyBKernel L 1 :=
  kernel.lift (L.homologyB 1) firstClassMap firstClassMap_B

/-- The restricted Bockstein sends the right class to its divided boundary. -/
lemma rightClosedClassMap_bockstein :
    rightClosedClassMap ≫ bocksteinHomologyKernel row row_shortExact 1 =
      firstClosedClassMap := by
  apply (cancel_mono (kernel.ι (L.homologyB 1))).1
  rw [Category.assoc, bocksteinHomologyKernel_ι, ← Category.assoc,
    rightClosedClassMap, kernel.lift_ι, firstClosedClassMap, kernel.lift_ι]
  exact MixedComplex.NonsplitConnecting.connecting_cycleClass row row_shortExact 1
    rightCycle rightCycle_d middleLift middleLift_g firstCycle firstCycle_f firstCycle_d

/-- Reading the first integral coordinate modulo three. -/
def firstReader : L.underlying.X 1 ⟶ modThree := ModuleCat.ofHom
  { toFun p := (p.1 : ZMod 3)
    map_add' := by intro p q; simp
    map_smul' := by intro a p; simp [smul_eq_mul, zsmul_eq_mul] }

/-- The reader kills all incoming integral boundaries. -/
lemma boundary_firstReader : L.underlying.d 2 1 ≫ firstReader = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  simp [firstReader, MixedComplex.BocksteinModel.mixed, complex, ChainComplex.of_d,
    differential, projection, smul_eq_mul, zsmul_eq_mul]

/-- The first-coordinate reader descends to integral homology. -/
def homologyReader : L.underlying.homology 1 ⟶ modThree :=
  MixedComplex.NonsplitConnecting.classReadout L.underlying 1 firstReader boundary_firstReader

/-- The divided-boundary class has nonzero first-coordinate readout. -/
lemma firstClosedClassMap_readout :
    firstClosedClassMap ≫ kernel.ι (L.homologyB 1) ≫ homologyReader = reduction := by
  rw [firstClosedClassMap, kernel.lift_ι_assoc]
  change firstClassMap ≫ homologyReader = reduction
  rw [firstClassMap, homologyReader,
    MixedComplex.NonsplitConnecting.cycleClass_readout]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- The first B-closed homology class is nonzero. -/
lemma firstClosedClassMap_one_ne_zero : firstClosedClassMap (1 : ℤ) ≠ 0 := by
  intro h
  have hr := congrArg (fun f : integers ⟶ modThree => f (1 : ℤ))
    firstClosedClassMap_readout
  change homologyReader (kernel.ι (L.homologyB 1) (firstClosedClassMap (1 : ℤ))) =
    (1 : ZMod 3) at hr
  rw [h, map_zero, map_zero] at hr
  norm_num at hr

/-- The restricted integral Bockstein has a nonzero value on a B-closed class. -/
lemma bocksteinHomologyKernel_one :
    bocksteinHomologyKernel row row_shortExact 1 (rightClosedClassMap (1 : ℤ)) =
      firstClosedClassMap (1 : ℤ) :=
  congrArg (fun f => f (1 : ℤ)) rightClosedClassMap_bockstein

/-- The restricted Bockstein of the nonsplit integral row is nonzero. -/
lemma bocksteinHomologyKernel_ne_zero :
    bocksteinHomologyKernel row row_shortExact 1 ≠ 0 := by
  intro h
  have hv := bocksteinHomologyKernel_one
  rw [h, map_zero] at hv
  exact firstClosedClassMap_one_ne_zero hv.symm

end MixedBClosedIntegralBockstein
