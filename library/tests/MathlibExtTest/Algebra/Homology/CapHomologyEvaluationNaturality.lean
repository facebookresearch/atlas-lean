/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.LinearHomCochainEvaluation
import MathlibExt.Algebra.Homology.LinearHomCochainChainPairingCoefficientNaturality
import MathlibExt.Algebra.Homology.LinearHomCochainChainPairingLeftNaturality
import MathlibExt.Algebra.Homology.LinearHomCochainChainPairingNaturality
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Nonzero cap evaluation and genuine scalar naturality

Over ZMod 6, the only nonzero differential is multiplication by three from
degree one to degree zero. The literal degree-one element two is a cycle,
and the identity degree-one cochain is closed. Their actual homology
evaluation is two. Multiplication by two on the source or coefficient
changes that evaluation to four; multiplication by three kills the cycle.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory Opposite
open scoped TensorProduct

namespace CapHomologyEvaluationNaturality

private abbrev R := ZMod 6
private abbrev M : ModuleCat.{0} R := ModuleCat.of R R
private def scalar (r : R) : M ⟶ M := ModuleCat.ofHom (LinearMap.lsmul R R r)
private def d : ∀ _ : ℕ, M ⟶ M
  | 0 => scalar 3
  | _ + 1 => 0
private abbrev K : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun _ => M) d (by
    intro n
    cases n <;> exact zero_comp)
private abbrev C := (linearHomCochainComplexFunctor R (ModuleCat.{0} R) M).obj (op K)

private def x : K.X 1 := (2 : R)
private def phi : C.X 1 := 𝟙 M
private theorem x_closed : (K.d 1 0).hom x = 0 := by
  rw [ChainComplex.of_d]
  change (3 : R) * 2 = 0
  decide
private theorem phi_closed : (C.d 1 2).hom phi = 0 := by
  change K.d 2 1 ≫ (𝟙 M) = 0
  rw [ChainComplex.of_d]
  exact zero_comp

private def cycleX : K.cycles 1 := K.cyclesMk x 0 (ChainComplex.next_nat_succ 0) x_closed
private def cyclePhi : C.cycles 1 := C.cyclesMk phi 2 (CochainComplex.next ℕ 1) phi_closed
private def hX : K.homology 1 := (K.homologyπ 1).hom cycleX
private def hPhi : C.homology 1 := (C.homologyπ 1).hom cyclePhi

private theorem cycleX_i : (K.iCycles 1).hom cycleX = x := K.i_cyclesMk _ _ _ _
private theorem cyclePhi_i : (C.iCycles 1).hom cyclePhi = phi := C.i_cyclesMk _ _ _ _

private theorem evaluation :
    (linearHomCochainEvaluationHomology R K M 1).hom (hPhi ⊗ₜ[R] hX) = (2 : R) := by
  have h := linearHomCochainEvaluationHomology_π_apply R K M 1 cyclePhi cycleX
  rw [cyclePhi_i, cycleX_i] at h
  exact h

private def sourceScale (r : R) : K ⟶ K where
  f _ := scalar r
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    rw [ChainComplex.of_d]
    cases j with
    | zero =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change (3 : R) * (r * z) = r * (3 * z)
      rw [← mul_assoc, mul_comm (3 : R) r, mul_assoc]
    | succ j => exact (comp_zero).trans zero_comp.symm

private def sourceTwo := sourceScale (2 : R)
private def coefficientTwo : M ⟶ M := scalar 2
private def cochainSourceTwo : C ⟶ C :=
  (linearHomCochainComplexFunctor R (ModuleCat.{0} R) M).map sourceTwo.op
private def cochainCoefficientTwo : C ⟶ C :=
  ((linearHomCochainComplexBifunctor R (ModuleCat.{0} R)).map coefficientTwo).app (op K)

private def cycleTwiceX : K.cycles 1 := (HomologicalComplex.cyclesMap sourceTwo 1).hom cycleX
private def cycleTwicePhi : C.cycles 1 :=
  (HomologicalComplex.cyclesMap cochainCoefficientTwo 1).hom cyclePhi

private theorem twiceX_i : (K.iCycles 1).hom cycleTwiceX = (4 : R) := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i sourceTwo 1) cycleX
  rw [cycleX_i] at h
  change (K.iCycles 1).hom cycleTwiceX = (2 : R) * 2 at h
  exact h.trans (by decide : (2 : R) * 2 = 4)

private theorem twicePhi_i : (C.iCycles 1).hom cycleTwicePhi = phi ≫ coefficientTwo := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i cochainCoefficientTwo 1) cyclePhi
  rw [cyclePhi_i] at h
  exact h

private theorem source_evaluation :
    (linearHomCochainEvaluationHomology R K M 1).hom
      (hPhi ⊗ₜ[R] (HomologicalComplex.homologyMap sourceTwo 1).hom hX) = (4 : R) := by
  have hc := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality sourceTwo 1)
    cycleX
  change (HomologicalComplex.homologyMap sourceTwo 1).hom hX =
    (K.homologyπ 1).hom cycleTwiceX at hc
  rw [hc]
  have h := linearHomCochainEvaluationHomology_π_apply R K M 1 cyclePhi cycleTwiceX
  rw [cyclePhi_i, twiceX_i] at h
  exact h

private theorem coefficient_evaluation :
    (linearHomCochainEvaluationHomology R K M 1).hom
      ((HomologicalComplex.homologyMap cochainCoefficientTwo 1).hom hPhi ⊗ₜ[R] hX) =
      (4 : R) := by
  have hc := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality cochainCoefficientTwo 1) cyclePhi
  change (HomologicalComplex.homologyMap cochainCoefficientTwo 1).hom hPhi =
    (C.homologyπ 1).hom cycleTwicePhi at hc
  rw [hc]
  have h := linearHomCochainEvaluationHomology_π_apply R K M 1 cycleTwicePhi cycleX
  rw [twicePhi_i, cycleX_i] at h
  change (linearHomCochainEvaluationHomology R K M 1).hom
      ((C.homologyπ 1).hom cycleTwicePhi ⊗ₜ[R] hX) = (2 : R) * 2 at h
  exact h.trans (by decide : (2 : R) * 2 = 4)

private abbrev T := HomologicalComplex.tensorObj K K
private def action (q : ℕ) : M ⊗ K.X q ⟶ K.X q := (λ_ (K.X q)).hom
private def cap (p q : ℕ) := linearHomCochainChainPair R (𝟙 T) action p q

private theorem actionCoefficient (q : ℕ) :
    action q ≫ sourceTwo.f q = (coefficientTwo ⊗ₘ 𝟙 (K.X q)) ≫ action q := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a z
  change (2 : R) * (a * z) = (2 * a) * z
  rw [mul_assoc]

private theorem actionRight (q : ℕ) :
    action q ≫ sourceTwo.f q = (𝟙 M ⊗ₘ sourceTwo.f q) ≫ action q := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a z
  change (2 : R) * (a * z) = a * (2 * z)
  rw [← mul_assoc, mul_comm (2 : R) a, mul_assoc]

example : (cochainCoefficientTwo.f 1 ⊗ₘ 𝟙 (T.X 1)) ≫ cap 1 0 =
    cap 1 0 ≫ sourceTwo.f 0 := by
  exact linearHomCochainChainPair_coefficient_naturality R (𝟙 T)
    coefficientTwo sourceTwo action action actionCoefficient 1 0

example : (cochainSourceTwo.f 1 ⊗ₘ 𝟙 (T.X 1)) ≫ cap 1 0 =
    (𝟙 (C.X 1) ⊗ₘ (tensorHom sourceTwo (𝟙 K)).f 1) ≫ cap 1 0 := by
  simpa only [Category.id_comp, Category.comp_id] using
    linearHomCochainChainPair_naturality_left
      (R := R) (A := M) (𝟙 T) (𝟙 T)
      sourceTwo (tensorHom sourceTwo (𝟙 K)) action (by simp) 1 0

example : cap 1 0 ≫ sourceTwo.f 0 =
    (𝟙 (C.X 1) ⊗ₘ (tensorHom (𝟙 K) sourceTwo).f 1) ≫ cap 1 0 := by
  exact linearHomCochainChainPair_naturality_right R K M
    (𝟙 T) (𝟙 T) sourceTwo (tensorHom (𝟙 K) sourceTwo) sourceTwo
    action action (by simp) actionRight 1 0

example : (linearHomCochainEvaluationHomology R K M 1).hom (hPhi ⊗ₜ[R] hX) = (2 : R) :=
  evaluation

example : (linearHomCochainEvaluationHomology R K M 1).hom (hPhi ⊗ₜ[R] hX) ≠ 0 := by
  rw [evaluation]
  decide

example : hX ≠ 0 := by
  intro h
  have he := evaluation
  rw [h, TensorProduct.tmul_zero, map_zero] at he
  exact (by decide : (0 : R) ≠ 2) he

example : hPhi ≠ 0 := by
  intro h
  have he := evaluation
  rw [h, TensorProduct.zero_tmul, map_zero] at he
  exact (by decide : (0 : R) ≠ 2) he

example : (linearHomCochainEvaluationHomology R K M 1).hom
    (hPhi ⊗ₜ[R] (HomologicalComplex.homologyMap sourceTwo 1).hom hX) = (4 : R) :=
  source_evaluation

example : (linearHomCochainEvaluationHomology R K M 1).hom
    ((HomologicalComplex.homologyMap cochainCoefficientTwo 1).hom hPhi ⊗ₜ[R] hX) =
    coefficientTwo.hom ((linearHomCochainEvaluationHomology R K M 1).hom (hPhi ⊗ₜ[R] hX)) := by
  rw [coefficient_evaluation, evaluation]
  change (4 : R) = 2 * 2
  decide

example : (sourceScale 3).f 1 x = (0 : R) := by
  change (3 : R) * 2 = 0
  decide

end CapHomologyEvaluationNaturality
