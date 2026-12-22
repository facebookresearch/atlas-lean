/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.HomotopyCategory.RawCokernelShiftGenerator
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Signed recovery of a non-closed cokernel cochain

Multiplication by three acts on the integer complex concentrated in degree zero.
Reduction modulo three is a degree-one cochain into a complex with identity differential
from degree one to degree two. It annihilates the source map, but its differential is nonzero.
The actual shifted cokernel generator has value `-1`; the signed component and differential
recoveries both have value `+1`. Omitting the differential recovery sign gives `-1` instead.
-/

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex
open scoped ZeroObject

namespace MathlibExtTest.RawCokernelShiftGeneratorSigned

noncomputable section

private abbrev IntModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev ResidueModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 3)

private abbrev sourceObject (i : ℤ) : ModuleCat.{0} ℤ :=
  if i = 0 then IntModule else 0

private abbrev source : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of sourceObject (fun _ => 0) (by intros; simp)

private lemma source_d (p q : ℤ) : source.d p q = 0 := by
  simp [source, CochainComplex.of.d]

private abbrev targetObject (i : ℤ) : ModuleCat.{0} ℤ :=
  if i = 1 ∨ i = 2 then ResidueModule else 0

private def targetDifferential (i : ℤ) : targetObject i ⟶ targetObject (i + 1) :=
  if hi : i = 1 then by
    subst i
    exact 𝟙 ResidueModule
  else 0

private abbrev target : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of targetObject targetDifferential (by
    intro i
    by_cases hi : i = 1
    · subst i
      simp [targetDifferential]
    · simp [targetDifferential, hi])

private lemma target_d_one_two : target.d 1 2 = 𝟙 ResidueModule := by
  simp [target, CochainComplex.of.d, targetDifferential]

private instance : CommRing (source.X 0) := by
  change CommRing ℤ
  infer_instance

private instance : CommRing (target.X 1) := by
  change CommRing (ZMod 3)
  infer_instance

private instance : CommRing (target.X 2) := by
  change CommRing (ZMod 3)
  infer_instance

private def etaComponent (i : ℤ) : source.X i ⟶ source.X i :=
  if hi : i = 0 then by
    subst i
    exact ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  else 0

private def eta : source ⟶ source :=
  CochainComplex.ofHom etaComponent (by
    intro i
    simp [CochainComplex.of.d])

private lemma eta_zero : eta.f 0 =
    ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := rfl

private def reduction : source.X 0 ⟶ target.X 1 :=
  ModuleCat.ofHom
    { toFun := fun n : ℤ => (n : ZMod 3)
      map_add' := fun x y => Int.cast_add x y
      map_smul' := fun n z => map_zsmul (Int.castAddHom (ZMod 3)) n z }

private def tau : Cochain source target 1 :=
  Cochain.single (p := 0) (q := 1) reduction 1

private lemma tau_zero_one : tau.v 0 1 rfl = reduction := by
  exact Cochain.single_v reduction 1 rfl

private lemma reduction_value (n : ℤ) : reduction n = (n : ZMod 3) := rfl

private lemma tau_annihilates : (Cochain.ofHom eta).comp tau (zero_add 1) = 0 := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.zero_v]
  by_cases hp : p = 0
  · subst p
    obtain rfl : q = 1 := by omega
    rw [tau_zero_one, eta_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro n
    change Int.castAddHom (ZMod 3) ((3 : ℤ) • (n : ℤ)) = 0
    exact (map_zsmul (Int.castAddHom (ZMod 3)) (3 : ℤ) (n : ℤ)).trans
      ((by decide : ∀ z : ZMod 3, (3 : ℤ) • z = 0) (Int.castAddHom (ZMod 3) (n : ℤ)))
  · rw [show tau.v p q hpq = 0 from
      Cochain.single_v_eq_zero reduction 1 p q hpq hp]
    exact comp_zero

private lemma delta_tau_zero_two : (δ 1 2 tau).v 0 2 rfl = reduction := by
  rw [δ_v 1 2 rfl tau 0 2 rfl 1 1 rfl rfl]
  rw [tau_zero_one, target_d_one_two, source_d]
  simp only [zero_comp, smul_zero, add_zero]
  change (reduction : sourceObject 0 ⟶ ResidueModule) ≫ 𝟙 ResidueModule =
    (reduction : sourceObject 0 ⟶ ResidueModule)
  exact Category.comp_id (X := sourceObject 0) (Y := ResidueModule) reduction

local instance : HasCokernel eta :=
  HomologicalComplex.hasCokernel_of_hasCokernel_f eta

private abbrev quotient := cokernel eta

private def generator : Cochain (quotient⟦(-1 : ℤ)⟧) target 0 :=
  Cochain.cokernelShiftGenerator eta 1 tau tau_annihilates

private def shiftedOne : (quotient⟦(-1 : ℤ)⟧).X 1 :=
  (quotient.shiftFunctorObjXIso (-1) 1 0 (by decide)).inv ((cokernel.π eta).f 0 1)

private def generatorValue : ZMod 3 :=
  generator.v 1 1 (add_zero 1) shiftedOne

private lemma generator_value : generatorValue = -1 := by
  have h := Cochain.cokernelShiftGenerator_recover_v_degree_one eta tau tau_annihilates 0
  dsimp only at h
  change tau.v 0 1 rfl = _ at h
  rw [tau_zero_one] at h
  have hv := congrArg (fun f : source.X 0 ⟶ target.X 1 => f 1) h
  change (1 : ZMod 3) = -generatorValue at hv
  have hn := congrArg Neg.neg hv
  simpa only [neg_neg] using hn.symm

private def recoveredTau : Cochain source target 1 :=
  (Cochain.ofHom (cokernel.π eta)).comp
    (generator.leftUnshift 1 (add_neg_cancel 1)) (zero_add 1)

private lemma recovered_tau : recoveredTau = tau :=
  Cochain.cokernelShiftGenerator_recover eta 1 tau tau_annihilates

private def rawDifferentialRecovery : Cochain source target 2 :=
  (Cochain.ofHom (cokernel.π eta)).comp
    ((δ 0 1 generator).leftUnshift 2 (by decide)) (zero_add 2)

private def recoveredDifferential : Cochain source target 2 :=
  -rawDifferentialRecovery

private lemma recovered_differential : recoveredDifferential = δ 1 2 tau := by
  exact (Cochain.cokernelShiftGenerator_δ_degree_one eta tau tau_annihilates).symm

private lemma raw_differential_value : rawDifferentialRecovery.v 0 2 rfl 1 = -1 := by
  have h := Cochain.cokernelShiftGenerator_δ_degree_one eta tau tau_annihilates
  have hv := congrArg (fun z : Cochain source target 2 => z.v 0 2 rfl 1) h
  change (δ 1 2 tau).v 0 2 rfl 1 = -(rawDifferentialRecovery.v 0 2 rfl 1) at hv
  rw [delta_tau_zero_two] at hv
  change (1 : ZMod 3) = -(rawDifferentialRecovery.v 0 2 rfl 1) at hv
  have hn := congrArg Neg.neg hv
  simpa only [neg_neg] using hn.symm

example : eta.f 0 1 = (3 : ℤ) := rfl

example : tau.v 0 1 rfl 1 = (1 : ZMod 3) := rfl

example : (Cochain.ofHom eta).comp tau (zero_add 1) = 0 := tau_annihilates

example : (δ 1 2 tau).v 0 2 rfl 1 = (1 : ZMod 3) := by
  rw [delta_tau_zero_two]
  rfl

example : δ 1 2 tau ≠ 0 := by
  intro h
  have hv := congrArg (fun z : Cochain source target 2 => z.v 0 2 rfl 1) h
  rw [delta_tau_zero_two] at hv
  change (1 : ZMod 3) = 0 at hv
  norm_num at hv

example : generatorValue = (-1 : ZMod 3) := generator_value

example : generatorValue ≠ (1 : ZMod 3) := by
  rw [generator_value]
  exact (by decide : (-1 : ZMod 3) ≠ 1)

example : recoveredTau.v 0 1 rfl 1 = (1 : ZMod 3) := by
  rw [recovered_tau, tau_zero_one]
  rfl

example : -(generator.v 1 1 (add_zero 1) shiftedOne) = (1 : ZMod 3) := by
  change -generatorValue = (1 : ZMod 3)
  rw [generator_value, neg_neg]

example : rawDifferentialRecovery.v 0 2 rfl 1 = (-1 : ZMod 3) :=
  raw_differential_value

example : rawDifferentialRecovery.v 0 2 rfl 1 ≠ (1 : ZMod 3) := by
  rw [raw_differential_value]
  exact (by decide : (-1 : ZMod 3) ≠ 1)

example : recoveredDifferential.v 0 2 rfl 1 = (1 : ZMod 3) := by
  rw [recovered_differential, delta_tau_zero_two]
  rfl

end

end MathlibExtTest.RawCokernelShiftGeneratorSigned
