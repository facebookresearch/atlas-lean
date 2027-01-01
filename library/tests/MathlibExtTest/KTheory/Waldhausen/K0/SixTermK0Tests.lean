/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Isomorphisms
import MathlibExt.KTheory.Waldhausen.K0.SixTermK0

/-! A sign-sensitive and nonsplit client of the native kernel–cokernel sequence. -/

noncomputable section

namespace SixTermSignTests

open CategoryTheory CategoryTheory.Limits

private abbrev R := ZMod 27

private def mod9 : R →+* ZMod 9 := ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9)

local instance : Module R (ZMod 9) := Module.compHom (ZMod 9) mod9

private def reduce : R →ₗ[R] ZMod 9 := Module.compHom.toLinearMap mod9

private def f : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (LinearMap.lsmul R R 9)

private def g : ModuleCat.of R R ⟶ ModuleCat.of R (ZMod 9) :=
  ModuleCat.ofHom (reduce.comp (LinearMap.lsmul R R 3))

private abbrev I : Submodule R R := LinearMap.ker g.hom
private abbrev J : Submodule R R := LinearMap.range f.hom

private lemma nine_mem_J : (9 : R) ∈ J := by
  refine ⟨1, ?_⟩
  change (9 : R) * 1 = 9
  rw [mul_one]

private lemma J_le_I : J ≤ I := by
  rintro _ ⟨a, rfl⟩
  change mod9 ((3 : R) * ((9 : R) * a)) = 0
  rw [← mul_assoc, show (3 : R) * 9 = 0 by decide, zero_mul, map_zero]

example : f ≫ g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change g.hom (f.hom x) = 0
  exact J_le_I (LinearMap.mem_range_self f.hom x)

set_option maxRecDepth 4096 in
/-- The middle term really is the principal submodule `(3)` in `ZMod 27`. -/
private lemma I_eq_range_three : I = (LinearMap.lsmul R R 3).range := by
  apply Submodule.ext
  intro x
  change mod9 ((3 : R) * x) = 0 ↔ ∃ a : R, (3 : R) * a = x
  constructor
  · intro hx
    have finite : ∀ n : Fin 27, mod9 ((3 : R) * (n.val : R)) = 0 →
        (3 : R) * ((n.val / 3 : ℕ) : R) = (n.val : R) := by
      decide
    have hn := finite ⟨x.val, ZMod.val_lt x⟩
    change mod9 ((3 : R) * (x.val : R)) = 0 →
      (3 : R) * ((x.val / 3 : ℕ) : R) = (x.val : R) at hn
    rw [ZMod.natCast_zmod_val] at hn
    exact ⟨((x.val / 3 : ℕ) : R), hn hx⟩
  · rintro ⟨a, rfl⟩
    rw [← mul_assoc, map_mul, show mod9 ((3 : R) * 3) = 0 by decide, zero_mul]

private def threeInI : I := ⟨3, by
  change mod9 ((3 : R) * 3) = 0
  decide⟩

/-- Reduction modulo nine descends through the actual cokernel quotient. -/
private def readQ : (R ⧸ J) →ₗ[R] ZMod 9 :=
  J.liftQ reduce (by
    rintro _ ⟨a, rfl⟩
    change mod9 ((9 : R) * a) = 0
    rw [map_mul, show mod9 9 = 0 by decide, zero_mul])

private def signed : I →ₗ[R] R ⧸ J := -(J.mkQ.comp I.subtype)

private lemma readQ_signed (x : I) : readQ (signed x) = -mod9 (x : R) := by
  change readQ (-(J.mkQ (x : R))) = -mod9 (x : R)
  rw [map_neg]
  rfl

private abbrev ek := ModuleCat.kernelIsoKer g
private abbrev ec := ModuleCat.cokernelIsoRangeQuotient f

/-- In the stock submodule and quotient models, the native map is the negative quotient. -/
private lemma native_delta :
    ek.inv ≫ kernelCokernelCompSequence.δ f g ≫ ec.hom = ModuleCat.ofHom signed := by
  calc
    _ = -((ek.inv ≫ kernel.ι g) ≫ (cokernel.π f ≫ ec.hom)) := by
      simp only [kernelCokernelCompSequence.δ_fac, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.assoc]
    _ = _ := by
      rw [ModuleCat.kernelIsoKer_inv_kernel_ι,
        ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
      rfl

/-- The actual native connecting map sends the class represented by three to six, not three. -/
example :
    readQ (ec.hom (kernelCokernelCompSequence.δ f g (ek.inv threeInI))) = (6 : ZMod 9) ∧
    readQ (ec.hom (kernelCokernelCompSequence.δ f g (ek.inv threeInI))) ≠ (3 : ZMod 9) := by
  have h := congrArg (fun k : ModuleCat.of R I ⟶ ModuleCat.of R (R ⧸ J) => k threeInI)
    native_delta
  change ec.hom (kernelCokernelCompSequence.δ f g (ek.inv threeInI)) = signed threeInI at h
  rw [h, readQ_signed]
  change -mod9 (3 : R) = (6 : ZMod 9) ∧ -mod9 (3 : R) ≠ (3 : ZMod 9)
  decide

example : (kernelCokernelCompSequence f g).Exact := kernelCokernelCompSequence_exact f g

/-- The kernel of the transported native arrow is the copy of `(9)` inside `ker g`. -/
private lemma ker_signed : signed.ker = J.comap I.subtype := by
  ext x
  change -(J.mkQ (x : R)) = 0 ↔ (x : R) ∈ J
  rw [neg_eq_zero]
  exact Submodule.Quotient.mk_eq_zero J

/-- The native arrow corestricted to its actual linear image is surjective. -/
private lemma surj_corestrict : Function.Surjective signed.rangeRestrict := by
  rintro ⟨_, ⟨x, rfl⟩⟩
  exact ⟨x, rfl⟩

private abbrev row : ShortComplex (ModuleCat R) := signed.rangeRestrict.shortComplexKer

example : LinearMap.ker signed.rangeRestrict = J.comap I.subtype := by
  rw [LinearMap.ker_rangeRestrict, ker_signed]

/-- The kernel–image row of the native connecting map is short exact. -/
example : row.ShortExact := LinearMap.shortExact_shortComplexKer surj_corestrict

/-- The row's left term is `(9)` and its right term is the quotient by that copy of `(9)`. -/
example : Nonempty ((I ⧸ J.comap I.subtype) ≃ₗ[R] signed.range) := by
  rw [← ker_signed]
  exact ⟨LinearMap.quotKerEquivRange signed⟩

private def gen : signed.range := signed.rangeRestrict threeInI

private lemma kill_gen : (3 : R) • gen = 0 := by
  apply Subtype.ext
  change (3 : R) • signed threeInI = 0
  rw [← signed.map_smul]
  change -(J.mkQ ((3 : R) * 3)) = 0
  rw [show (3 : R) * 3 = 9 by decide, neg_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero J).2 nine_mem_J

/-- Any lift of three modulo nine is sent to nine by multiplication by three. -/
private lemma mul_three_of_reduce_eq_three (x : R) (h : mod9 x = 3) : (3 : R) * x = 9 := by
  have finite : ∀ n : Fin 27, mod9 (n.val : R) = 3 → (3 : R) * (n.val : R) = 9 := by
    decide
  have hn := finite ⟨x.val, ZMod.val_lt x⟩
  change mod9 (x.val : R) = 3 → (3 : R) * (x.val : R) = 9 at hn
  rw [ZMod.natCast_zmod_val] at hn
  exact hn h

/-- A section would lift the element killed by three to an element not killed by three. -/
example : IsEmpty row.Splitting := by
  refine ⟨fun split => ?_⟩
  have h := congrArg (fun k : row.X₃ ⟶ row.X₃ => k gen) split.s_g
  change signed.rangeRestrict (split.s gen) = gen at h
  have hread := congrArg (fun z : signed.range => readQ (z : R ⧸ J)) h
  change readQ (signed (split.s gen)) = readQ (signed threeInI) at hread
  simp only [readQ_signed] at hread
  have hreduce := congrArg (fun z : ZMod 9 => -z) hread
  simp only [neg_neg] at hreduce
  change mod9 ((split.s gen : I) : R) = mod9 (3 : R) at hreduce
  rw [show mod9 (3 : R) = 3 by decide] at hreduce
  have hkill := (split.s.hom.map_smul (3 : R) gen).symm
  rw [kill_gen, map_zero] at hkill
  have hz := congrArg (fun y : I => (y : R)) hkill
  change (3 : R) * ((split.s gen : I) : R) = 0 at hz
  rw [mul_three_of_reduce_eq_three _ hreduce] at hz
  exact (by decide : (9 : R) ≠ 0) hz

section NativeK0Use

open WaldhausenKTheory ZeroObject

/-- For this fixture only, use monomorphisms and isomorphisms as the two classes. -/
local instance nativeK0Waldhausen : WaldhausenCategoryWithoutGluing (ModuleCat.{0} R) where
  cofibrations := MorphismProperty.monomorphisms _
  weakEquivalences := MorphismProperty.isomorphisms _
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration := by
    intro X i
    change Mono i
    constructor
    intro T a b _
    exact (isZero_zero (ModuleCat.{0} R)).eq_of_tgt a b
  cofibration_pushout := by
    intro X Y i hi X' j
    have : Mono i := hi
    exact ⟨pushout j i, pushout.inl j i, pushout.inr j i, IsPushout.of_hasPushout j i,
      Abelian.mono_pushout_of_mono_g j i⟩

/-- Consume the six-term relation on the very maps used by the sign and nonsplitting tests. -/
example :
    (K0.mk (kernel f) : K0 (ModuleCat.{0} R)) - K0.mk (kernel (f ≫ g)) + K0.mk (kernel g) -
      K0.mk (cokernel f) + K0.mk (cokernel (f ≫ g)) - K0.mk (cokernel g) = 0 := by
  exact K0.mk_kernelCokernelCompSequence f g (fun i hi => by
    change Mono i
    exact hi)

end NativeK0Use

end SixTermSignTests
