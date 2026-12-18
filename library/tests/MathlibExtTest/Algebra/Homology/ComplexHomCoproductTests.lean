/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.HomologicalComplexRescaling
import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexReducedComplex
import MathlibExt.Algebra.Homology.HomotopyCategory.RawCochainCoproduct
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Component and reconstruction tests for complex Hom constructions

An integral differential ×3 detects the alternating signs in rescaling and negation.
For zero-differential complexes on ℤ², evaluation at (1,0) descends through actual Hom
cohomology and distinguishes the two orders of noncommuting source and target maps.
Multiplication by two on ℤ/4 supplies a nonzero two-sided annihilator cochain; its
cokernel-kernel factor reconstructs the value two. A two-summand coproduct has distinct
negative-degree components ×3 and ×5, with an empty-family control.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex CochainComplex.HomComplex.Cochain

namespace MathlibExtTest.ComplexHomCoproduct

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ

private def zeroComplex (M : C) : CochainComplex C ℤ where
  X _ := M
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

attribute [local reducible] zeroComplex

section Rescaling

private def K : ChainComplex C ℕ where
  X _ := Z
  d i j := if i = 1 ∧ j = 0 then (3 : ℕ) • 𝟙 Z else 0
  shape i j hij := by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact (hij (by decide)).elim
    · rfl
  d_comp_d' i j k _ _ := by
    by_cases h : i = 1 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      have hk : ¬ (0 = (1 : ℕ) ∧ k = 0) := by
        rintro ⟨hzero, _⟩
        cases hzero
      rw [if_neg hk, comp_zero]
    · simp [h]

attribute [local reducible] K

private def signs (n : ℕ) : ℤˣ := (-1) ^ n

example : ((rescale ℤ K signs).d 1 0).hom (2 : ℤ) = (-6 : ℤ) := by
  rw [rescale_d]
  norm_num [signs, K, nsmul_eq_mul]

example : ((rescaleIso ℤ K signs).hom.f 0).hom (2 : ℤ) = (2 : ℤ) := by
  simp [rescaleIso_hom_f, signs]

example : ((rescaleIso ℤ K signs).hom.f 1).hom (2 : ℤ) = (-2 : ℤ) := by
  simp [rescaleIso_hom_f, signs]

example : ((rescaleIso ℤ K signs).inv.f 1).hom
    (((rescaleIso ℤ K signs).hom.f 1).hom (2 : ℤ)) = (2 : ℤ) := by
  simp [rescaleIso_hom_f, rescaleIso_inv_f, signs]

example : ((negateDifferentials K).d 1 0).hom (2 : ℤ) = (-6 : ℤ) := by
  norm_num [negateDifferentials_d, K, nsmul_eq_mul]

example : ((ChainComplex.negationIso K).hom.f 1).hom (2 : ℤ) = (-2 : ℤ) := by
  simp [ChainComplex.negationIso_hom_f, ChainComplex.degreeSign]

example : ((ChainComplex.negationIso K).hom.f 0).hom (2 : ℤ) = (2 : ℤ) := by
  simp [ChainComplex.negationIso_hom_f, ChainComplex.degreeSign]

example : ((ChainComplex.negationIso K).inv.f 1).hom
    (((ChainComplex.negationIso K).hom.f 1).hom (2 : ℤ)) = (2 : ℤ) := by
  simp [ChainComplex.negationIso_hom_f, ChainComplex.negationIso_inv_f,
    ChainComplex.degreeSign]

example : negateDifferentials (negateDifferentials K) = K :=
  negateDifferentials_twice K

end Rescaling

section CohomologyActions

private abbrev Q : C := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev P := zeroComplex Q

private def projection : P ⟶ P where
  f _ := ModuleCat.ofHom ((LinearMap.fst ℤ ℤ ℤ).prod (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ))
  comm' _ _ _ := by simp [P, zeroComplex]

private def swap : P ⟶ P where
  f _ := ModuleCat.ofHom ((LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ))
  comm' _ _ _ := by simp [P, zeroComplex]

private def cocycleReader : Cocycle P P 0 →+ (ℤ × ℤ) where
  toFun z := ((z : Cochain P P 0).v 0 0 rfl).hom (1, 0)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma reader_boundary : coboundaries P P 0 ≤ cocycleReader.ker := by
  rintro z ⟨m, _hm, b, hb⟩
  have hd : δ m 0 b = 0 := by
    apply Cochain.ext
    intro p q hpq
    simp [δ, P, zeroComplex, Cochain.zero_v]
  have hz : (z : Cochain P P 0) = 0 := hb.symm.trans hd
  change ((z : Cochain P P 0).v 0 0 rfl).hom (1, 0) = 0
  rw [hz]
  rfl

private def reader : CohomologyClass P P 0 →+ (ℤ × ℤ) :=
  CohomologyClass.descAddMonoidHom cocycleReader reader_boundary

private abbrev identityClass : CohomologyClass P P 0 :=
  CohomologyClass.mk (Cocycle.ofHom (𝟙 P))

private lemma reader_pre_post (f g : P ⟶ P) :
    reader (CohomologyClass.precomp f (CohomologyClass.postcomp g identityClass)) =
      ((f ≫ g).f 0).hom (1, 0) := by
  rw [CohomologyClass.postcomp_mk, CohomologyClass.precomp_mk]
  rfl

example : reader (CohomologyClass.precomp projection
    (CohomologyClass.postcomp swap identityClass)) = (0, 1) :=
  reader_pre_post projection swap

example : reader (CohomologyClass.precomp swap
    (CohomologyClass.postcomp projection identityClass)) = (0, 0) :=
  reader_pre_post swap projection

example : CohomologyClass.precomp projection
    (CohomologyClass.postcomp swap identityClass) ≠ 0 := by
  intro h
  have hd := reader_pre_post projection swap
  rw [h, map_zero] at hd
  exact (by decide : (0 : ℤ × ℤ) ≠ (0, 1)) hd

example : CohomologyClass.precomp projection
    (CohomologyClass.postcomp swap identityClass) =
      CohomologyClass.postcomp swap
        (CohomologyClass.precomp projection identityClass) := by
  exact congrArg (fun a : CohomologyClass P P 0 →+ CohomologyClass P P 0 =>
    a identityClass) (CohomologyClass.precomp_postcomp projection swap)

example : CohomologyClass.precomp (K := P) (n := 0) (projection ≫ swap) =
    (CohomologyClass.precomp projection).comp (CohomologyClass.precomp swap) :=
  CohomologyClass.precomp_comp projection swap

example : CohomologyClass.postcomp (F := P) (n := 0) (projection ≫ swap) =
    (CohomologyClass.postcomp swap).comp (CohomologyClass.postcomp projection) :=
  CohomologyClass.postcomp_comp projection swap

example : reader (CohomologyClass.precomp (𝟙 P) identityClass) = (1, 0) := by
  rw [CohomologyClass.precomp_id]
  rfl

example : reader (CohomologyClass.postcomp (𝟙 P) identityClass) = (1, 0) := by
  rw [CohomologyClass.postcomp_id]
  rfl

example : CohomologyClass.precomp (0 : P ⟶ P) identityClass = 0 := by
  simp [identityClass]

end CohomologyActions

section ReducedReconstruction

private abbrev M : C := ModuleCat.of ℤ (ZMod 4)
private abbrev R := zeroComplex M

private def twice : R ⟶ R where
  f _ := (2 : ℕ) • 𝟙 M
  comm' _ _ _ := by simp [R, zeroComplex]

private lemma twice_comp_twice : twice ≫ twice = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℕ) • ((2 : ℕ) • (x : ZMod 4)) = 0
  norm_num [nsmul_eq_mul, ← mul_assoc]

private def tau : annihilator twice twice 0 :=
  ⟨Cochain.ofHom twice, by
    constructor <;> rw [← Cochain.ofHom_comp, twice_comp_twice, Cochain.ofHom_zero]⟩

private instance instTwiceHasCokernel : HasCokernel twice :=
  HomologicalComplex.hasCokernel_of_hasCokernel_f twice

private instance instTwiceHasKernel : HasKernel twice :=
  HomologicalComplex.hasKernel_of_hasKernel_f twice

private abbrev E := cokernelKernelAddEquiv twice twice 0
private abbrev factor := E.symm tau

private abbrev reconstruction : Cochain R R 0 :=
  ((Cochain.ofHom (cokernel.π twice)).comp factor rfl).comp
    (Cochain.ofHom (kernel.ι twice)) rfl

private lemma reconstruction_eq : reconstruction = Cochain.ofHom twice :=
  cokernelKernelAddEquiv_symm_reconstruct twice twice 0 tau

example : (reconstruction.v 0 0 rfl).hom (1 : ZMod 4) = (2 : ZMod 4) := by
  rw [reconstruction_eq]
  norm_num [twice, Cochain.ofHom, nsmul_eq_mul]

example : reconstruction ≠ 0 := by
  intro h
  have he := congrArg (fun z : Cochain R R 0 => (z.v 0 0 rfl).hom (1 : ZMod 4)) h
  rw [reconstruction_eq] at he
  exact (by decide : (2 : ZMod 4) ≠ 0) he

example : E factor = tau := E.apply_symm_apply tau

example : E.symm (E factor) = factor := E.symm_apply_apply factor

example : (((annihilatorComplex twice twice).d 0 1) tau).val = 0 := by
  rw [annihilatorComplex_d_apply]
  exact δ_ofHom twice

example : (((annihilatorComplex twice twice).d 0 (-1)) tau).val = 0 := by
  rw [annihilatorComplex_d_apply]
  exact δ_ofHom twice

example : ((cokernelKernelHomComplexIso twice twice).inv.f 0) tau = factor :=
  cokernelKernelHomComplexIso_inv_f_apply twice twice 0 tau

example : ((((cokernelKernelHomComplexIso twice twice).hom.f 0) factor :
    annihilator twice twice 0).val.v 0 0 rfl).hom (1 : ZMod 4) = (2 : ZMod 4) := by
  rw [cokernelKernelHomComplexIso_hom_f_apply]
  change (reconstruction.v 0 0 rfl).hom (1 : ZMod 4) = 2
  rw [reconstruction_eq]
  norm_num [twice, Cochain.ofHom, nsmul_eq_mul]

end ReducedReconstruction

section CoproductDescent

private abbrev ZK := zeroComplex Z
private def family (_ : Fin 2) : CochainComplex C ℤ := ZK
private def coefficient (j : Fin 2) : ℕ := if j = 0 then 3 else 5
private def pieces (j : Fin 2) : Cochain (family j) ZK (-1) :=
  Cochain.mk (fun _ _ _ => coefficient j • 𝟙 Z)
private abbrev descent := coproductDesc family (-1) pieces

example : ((Sigma.ι family 0).f 0 ≫ descent.v 0 (-1) rfl).hom (2 : ℤ) = (6 : ℤ) := by
  rw [coproductDesc_ι_v]
  norm_num [pieces, coefficient, nsmul_eq_mul]

example : ((Sigma.ι family 1).f 0 ≫ descent.v 0 (-1) rfl).hom (2 : ℤ) = (10 : ℤ) := by
  rw [coproductDesc_ι_v]
  norm_num [pieces, coefficient, nsmul_eq_mul]

example : descent ≠ 0 := by
  intro h
  have hd : ((Sigma.ι family 0).f 0 ≫ descent.v 0 (-1) rfl).hom (2 : ℤ) = (6 : ℤ) := by
    rw [coproductDesc_ι_v]
    norm_num [pieces, coefficient, nsmul_eq_mul]
  rw [h] at hd
  simp only [Cochain.zero_v, comp_zero, ModuleCat.hom_zero, LinearMap.zero_apply] at hd
  norm_num at hd

example : coproductCochainEquiv family ZK (-1) descent 1 = pieces 1 := by
  rw [coproductCochainEquiv_apply, coproductDesc_ι]

example : (coproductCochainEquiv family ZK (-1)).symm
    (coproductCochainEquiv family ZK (-1) descent) = descent :=
  (coproductCochainEquiv family ZK (-1)).symm_apply_apply descent

example : coproductDesc family (-1)
    (fun j => (Cochain.ofHom (Sigma.ι family j)).comp descent (zero_add (-1))) = descent :=
  coproductDesc_precomp family (-1) descent

example : coproductDesc family 0
    (fun j => Cochain.ofHom (coefficient j • 𝟙 ZK)) =
      Cochain.ofHom (Sigma.desc (fun j => coefficient j • 𝟙 ZK)) :=
  coproductDesc_ofHom family (fun j => coefficient j • 𝟙 ZK)

private def emptyFamily : PEmpty → CochainComplex C ℤ := PEmpty.elim

example : coproductDesc emptyFamily (A := ZK) (-1) (fun j => PEmpty.elim j) = 0 := by
  apply ext_of_precomp_sigma_ι
  intro j
  exact PEmpty.elim j

end CoproductDescent

end MathlibExtTest.ComplexHomCoproduct
