/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic
import MathlibExt.AlgebraicTopology.SimplicialSet.ChainComplexFreeModule
import MathlibExt.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic
import MathlibExt.RepresentationTheory.Homological.GroupHomology.NerveComparison
meta import Mathlib.Tactic.Abel
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Nonzero group homology, nerve and free-chain coordinates

Infinite-cyclic classes are formed from native cycles before their oriented comparison.
The pair (g, a) distinguishes inversion from reversal in degree-two direct-nerve chains;
directWord has boundary coefficient -3 and is not a cycle. Separately, parity detects the
degree-one homology class of the transposition a. Raw free-simplex injections test ULift and
coefficient-shrink presentations with distinct generators and nonidentity maps.
-/

noncomputable section

open CategoryTheory groupHomology

namespace GroupHomologyReviewClients.InfiniteCyclicH1

private abbrev G := Multiplicative ℤ
private abbrev A : Rep ℤ G := Rep.trivial ℤ G ℤ
private abbrev orientation : G ≃* Multiplicative ℤ := MulEquiv.refl G

private def rawCycle (g : G) (a : ℤ) : cycles₁ A :=
  ⟨Finsupp.single g a, by
    rw [cycles₁_eq_top_of_isTrivial]
    exact Submodule.mem_top⟩

private def rawClass (g : G) (a : ℤ) : groupHomology A 1 := H1π A (rawCycle g a)

private lemma rawCycle_coordinate (g : G) (a : ℤ) :
    rawCycle g a = (cycles₁IsoOfIsTrivial A).inv (Finsupp.single g a) := by
  apply Subtype.ext
  exact (cycles₁IsoOfIsTrivial_inv_apply (A := A) (Finsupp.single g a)).symm

private lemma actual_H1_coordinate (g : G) (a : ℤ) :
    (H1IsoOfMulEquivInt ℤ G orientation).hom (rawClass g a) = g.toAdd • a := by
  rw [rawClass, rawCycle_coordinate]
  exact H1IsoOfMulEquivInt_hom_H1π_single ℤ G orientation g a

private lemma value_n (n a : ℤ) :
    (H1IsoOfMulEquivInt ℤ G orientation).hom (rawClass (Multiplicative.ofAdd n) a) =
      n * a := by
  rw [actual_H1_coordinate]
  rfl

/-- The raw class supported at the third power of the positive generator has coordinate three. -/
example : (H1IsoOfMulEquivInt ℤ G orientation).hom
    (rawClass (Multiplicative.ofAdd 3) 1) = 3 ∧
      rawClass (Multiplicative.ofAdd 3) 1 ≠ 0 := by
  have hv := value_n 3 1
  norm_num at hv
  refine ⟨hv, ?_⟩
  intro hz
  rw [hz, map_zero] at hv
  norm_num at hv

/-- The multiplicative identity represents a boundary and is sent to zero. -/
example : (H1IsoOfMulEquivInt ℤ G orientation).hom (rawClass (1 : G) 1) = 0 ∧
    rawClass (1 : G) 1 = 0 := by
  have hv : (H1IsoOfMulEquivInt ℤ G orientation).hom (rawClass (1 : G) 1) = 0 := by
    exact value_n 0 1
  refine ⟨hv, ?_⟩
  change H1π A (rawCycle (1 : G) 1) = 0
  rw [H1π_eq_zero_iff]
  exact single_one_mem_boundaries₁ (A := A) 1

/-- The chosen positive generator is ofAdd one, while its inverse gives the opposite coordinate. -/
example : Multiplicative.ofAdd (1 : ℤ) ≠ (1 : G) ∧
    (H1IsoOfMulEquivInt ℤ G orientation).hom
      (rawClass (Multiplicative.ofAdd 1) 1) = 1 ∧
    (H1IsoOfMulEquivInt ℤ G orientation).hom
      (rawClass (Multiplicative.ofAdd (-1)) 1) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h
    norm_num at hc
  · exact value_n 1 1
  · exact value_n (-1) 1

end GroupHomologyReviewClients.InfiniteCyclicH1

end

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial

namespace GroupHomologyReviewClients.NerveOrderThree

private abbrev G := Equiv.Perm (Fin 3)
private abbrev a : G := Equiv.swap 0 1
private abbrev b : G := Equiv.swap 1 2
private abbrev g : G := a * b

private def word : Fin 2 → G := ![g, a]
private def inverseWord : Fin 2 → G := ![g⁻¹, a⁻¹]
private def reversedInverseWord : Fin 2 → G := ![a⁻¹, g⁻¹]

private abbrev A := Rep.trivial ℤ G ℤ
private abbrev C := groupHomology.inhomogeneousChains A
private abbrev N := CategoryTheory.nerve (SingleObj G)
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev D := N.chainComplex Z

-- Neither the raw word nor the expected simplex is chosen from a comparison inverse.
private def sourceWord : C.X 2 := Finsupp.single word (3 : ℤ)
private def directSimplex : N _⦋2⦌ :=
  (CategoryTheory.nerve.singleObjEquiv G 2).symm inverseWord
private def wrongInverseSimplex : N _⦋2⦌ :=
  (CategoryTheory.nerve.singleObjEquiv G 2).symm word
private def wrongOrderSimplex : N _⦋2⦌ :=
  (CategoryTheory.nerve.singleObjEquiv G 2).symm reversedInverseWord
private def directWord : D.X 2 := (N.ιChainComplex (R := Z) directSimplex).hom 3
private def wrongInverseWord : D.X 2 := (N.ιChainComplex (R := Z) wrongInverseSimplex).hom 3
private def wrongOrderWord : D.X 2 := (N.ιChainComplex (R := Z) wrongOrderSimplex).hom 3
private abbrev e := groupHomology.trivialNerveChainIso ℤ G

private theorem inverseWord_eq : (fun i => (word i)⁻¹) = inverseWord := by
  funext i
  fin_cases i <;> rfl

private theorem sourceWord_nonzero : sourceWord ≠ 0 := by
  intro h
  have hv := congrArg (fun x : (Fin 2 → G) →₀ ℤ => x word) h
  norm_num [sourceWord] at hv

private theorem chainComparison_word : (e.hom.f 2).hom sourceWord = directWord := by
  have h := ConcreteCategory.congr_hom
    (groupHomology.trivialNerveChainIso_generator ℤ G 2 word) (3 : ℤ)
  rw [inverseWord_eq] at h
  exact h

private theorem chainComparison_inverse : (e.inv.f 2).hom directWord = sourceWord := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom e.hom_inv_id 2) sourceWord
  change (e.inv.f 2).hom ((e.hom.f 2).hom sourceWord) = sourceWord at h
  rw [chainComparison_word] at h
  exact h

private theorem directWord_coordinates :
    (SSet.chainComplexFreeIso N ℤ 2).hom.hom directWord =
      Finsupp.single directSimplex (3 : ℤ) := by
  exact ConcreteCategory.congr_hom
    (SSet.ιChainComplex_comp_chainComplexFreeIso_hom N ℤ 2 directSimplex) (3 : ℤ)

private theorem wrongInverseWord_coordinates :
    (SSet.chainComplexFreeIso N ℤ 2).hom.hom wrongInverseWord =
      Finsupp.single wrongInverseSimplex (3 : ℤ) := by
  exact ConcreteCategory.congr_hom
    (SSet.ιChainComplex_comp_chainComplexFreeIso_hom N ℤ 2 wrongInverseSimplex) (3 : ℤ)

private theorem wrongOrderWord_coordinates :
    (SSet.chainComplexFreeIso N ℤ 2).hom.hom wrongOrderWord =
      Finsupp.single wrongOrderSimplex (3 : ℤ) := by
  exact ConcreteCategory.congr_hom
    (SSet.ιChainComplex_comp_chainComplexFreeIso_hom N ℤ 2 wrongOrderSimplex) (3 : ℤ)

private theorem simplex_not_uninverted : directSimplex ≠ wrongInverseSimplex := by
  intro h
  have ht := congrArg (CategoryTheory.nerve.singleObjEquiv G 2) h
  simp only [directSimplex, wrongInverseSimplex, Equiv.apply_symm_apply] at ht
  have hi := congrArg (fun t : Fin 2 → G => t 0) ht
  exact (by decide : g⁻¹ ≠ g) hi

private theorem simplex_not_reversed : directSimplex ≠ wrongOrderSimplex := by
  intro h
  have ht := congrArg (CategoryTheory.nerve.singleObjEquiv G 2) h
  simp only [directSimplex, wrongOrderSimplex, Equiv.apply_symm_apply] at ht
  have hi := congrArg (fun t : Fin 2 → G => t 0) ht
  exact (by decide : g⁻¹ ≠ a⁻¹) hi

private theorem directWord_not_uninverted : directWord ≠ wrongInverseWord := by
  intro h
  have hF := congrArg (SSet.chainComplexFreeIso N ℤ 2).hom.hom h
  rw [directWord_coordinates, wrongInverseWord_coordinates] at hF
  have hv := congrArg (fun x : (N _⦋2⦌) →₀ ℤ => x directSimplex) hF
  norm_num [Finsupp.single_apply, simplex_not_uninverted, Ne.symm simplex_not_uninverted] at hv

private theorem directWord_not_reversed : directWord ≠ wrongOrderWord := by
  intro h
  have hF := congrArg (SSet.chainComplexFreeIso N ℤ 2).hom.hom h
  rw [directWord_coordinates, wrongOrderWord_coordinates] at hF
  have hv := congrArg (fun x : (N _⦋2⦌) →₀ ℤ => x directSimplex) hF
  norm_num [Finsupp.single_apply, simplex_not_reversed, Ne.symm simplex_not_reversed] at hv

private theorem directWord_nonzero : directWord ≠ 0 := by
  intro h
  have hi := chainComparison_inverse
  rw [h, (e.inv.f 2).hom.map_zero] at hi
  exact sourceWord_nonzero hi.symm

private def oneSimplex (x : G) : N _⦋1⦌ :=
  (CategoryTheory.nerve.singleObjEquiv G 1).symm (fun _ => x)
private def oneNerveChain (x : G) : D.X 1 := (N.ιChainComplex (R := Z) (oneSimplex x)).hom 3

private theorem degreeOne_generator (x : G) :
    ModuleCat.ofHom (X := Z) (Y := C.X 1)
        (Finsupp.lsingle (fun _ : Fin 1 => x) (R := ℤ) (M := ℤ)) ≫ e.hom.f 1 =
      N.ιChainComplex (R := Z) (oneSimplex x⁻¹) := by
  exact groupHomology.trivialNerveChainIso_generator ℤ G 1 (fun _ => x)

private theorem oneComparison (x : G) :
    (e.hom.f 1).hom (Finsupp.single (fun _ : Fin 1 => x) (3 : ℤ)) =
      oneNerveChain x⁻¹ := by
  have h := congrArg (fun f : Z ⟶ D.X 1 => f.hom (3 : ℤ)) (degreeOne_generator x)
  exact h

private theorem source_boundary :
    (C.d 2 1).hom sourceWord =
      Finsupp.single (fun _ : Fin 1 => a) (3 : ℤ) -
        Finsupp.single (fun _ : Fin 1 => g * a) (3 : ℤ) +
        Finsupp.single (fun _ : Fin 1 => g) (3 : ℤ) := by
  change groupHomology.inhomogeneousChains.d A 1 (Finsupp.single word (3 : ℤ)) = _
  rw [groupHomology.inhomogeneousChains.d_single]
  have ht : (fun i : Fin 1 => word i.succ) = fun _ => a := by
    funext i
    fin_cases i
    rfl
  have h0 : Fin.contractNth (0 : Fin 2) (· * ·) word = fun _ : Fin 1 => g * a := by
    funext i
    fin_cases i
    rfl
  have h1 : Fin.contractNth (1 : Fin 2) (· * ·) word = fun _ : Fin 1 => g := by
    funext i
    fin_cases i
    rfl
  rw [ht, Representation.isTrivial_apply, Fin.sum_univ_two, h0, h1]
  change Finsupp.single (fun _ : Fin 1 => a) 3 +
    ((-1 : ℤ) • Finsupp.single (fun _ : Fin 1 => g * a) 3 +
      (1 : ℤ) • Finsupp.single (fun _ : Fin 1 => g) 3) = _
  simp only [neg_smul, one_smul, sub_eq_add_neg, add_assoc]

private theorem direct_boundary :
    (D.d 2 1).hom directWord =
      oneNerveChain a⁻¹ - oneNerveChain (g * a)⁻¹ + oneNerveChain g⁻¹ := by
  have h := ConcreteCategory.congr_hom (e.hom.comm 2 1) sourceWord
  change (D.d 2 1).hom ((e.hom.f 2).hom sourceWord) =
    (e.hom.f 1).hom ((C.d 2 1).hom sourceWord) at h
  rw [chainComparison_word, source_boundary] at h
  rw [(e.hom.f 1).hom.map_add, (e.hom.f 1).hom.map_sub, oneComparison,
    oneComparison, oneComparison] at h
  exact h

private theorem direct_boundary_coefficient :
    ((SSet.chainComplexFreeIso N ℤ 1).hom.hom ((D.d 2 1).hom directWord))
      (oneSimplex (g * a)⁻¹) = (-3 : ℤ) := by
  have hc (x : G) :
      (SSet.chainComplexFreeIso N ℤ 1).hom.hom (oneNerveChain x) =
        Finsupp.single (oneSimplex x) (3 : ℤ) :=
    ConcreteCategory.congr_hom
      (SSet.ιChainComplex_comp_chainComplexFreeIso_hom N ℤ 1 (oneSimplex x)) (3 : ℤ)
  have h₁ : oneSimplex a⁻¹ ≠ oneSimplex (g * a)⁻¹ := by
    intro h
    have hw := congrArg (CategoryTheory.nerve.singleObjEquiv G 1) h
    simp only [oneSimplex, Equiv.apply_symm_apply] at hw
    have hv := congrArg (fun t : Fin 1 → G => t 0) hw
    exact (by decide : a⁻¹ ≠ (g * a)⁻¹) hv
  have h₂ : oneSimplex g⁻¹ ≠ oneSimplex (g * a)⁻¹ := by
    intro h
    have hw := congrArg (CategoryTheory.nerve.singleObjEquiv G 1) h
    simp only [oneSimplex, Equiv.apply_symm_apply] at hw
    have hv := congrArg (fun t : Fin 1 → G => t 0) hw
    exact (by decide : g⁻¹ ≠ (g * a)⁻¹) hv
  rw [direct_boundary, (SSet.chainComplexFreeIso N ℤ 1).hom.hom.map_add,
    (SSet.chainComplexFreeIso N ℤ 1).hom.hom.map_sub, hc, hc, hc]
  simp only [Finsupp.add_apply, Finsupp.sub_apply]
  have hz₁ : (Finsupp.single (oneSimplex a⁻¹) (3 : ℤ))
      (oneSimplex (g * a)⁻¹) = 0 := Finsupp.single_eq_of_ne h₁.symm
  have hz₂ : (Finsupp.single (oneSimplex g⁻¹) (3 : ℤ))
      (oneSimplex (g * a)⁻¹) = 0 := Finsupp.single_eq_of_ne h₂.symm
  rw [hz₁, hz₂, Finsupp.single_eq_same]
  norm_num

-- Sign modulo two is a real detector out of the native homology cokernel.
private def parity (x : G) : ZMod 2 := if Equiv.Perm.sign x = 1 then 0 else 1

private theorem parity_mul (x y : G) : parity (x * y) = parity x + parity y := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign x) with hx | hx <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign y) with hy | hy <;>
    norm_num [parity, Equiv.Perm.sign_mul, hx, hy]
  exact (ZMod.natCast_self 2).symm

private def parityLinear (x : G) : ℤ →ₗ[ℤ] ZMod 2 :=
  ({ toFun := fun n => n • parity x
     map_zero' := by simp
     map_add' := fun n m => add_smul n m _ } : ℤ →+ ZMod 2).toIntLinearMap

private def rawDetector : C.X 1 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Finsupp.lsum ℤ (fun t : Fin 1 → G => parityLinear (t 0)))

private theorem rawDetector_single (x : G) (n : ℤ) :
    rawDetector.hom (Finsupp.single (fun _ : Fin 1 => x) n) = n • parity x := by
  change Finsupp.lsum ℤ (fun t : Fin 1 → G => parityLinear (t 0))
    (Finsupp.single (fun _ : Fin 1 => x) n) = _
  rw [Finsupp.lsum_single]
  rfl

private theorem rawDetector_boundary : C.d 2 1 ≫ rawDetector = 0 := by
  apply groupHomology.inhomogeneousChains.ext
  intro t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  change rawDetector.hom (groupHomology.inhomogeneousChains.d A 1 (Finsupp.single t n)) = 0
  rw [groupHomology.inhomogeneousChains.d_single, Representation.isTrivial_apply,
    Fin.sum_univ_two]
  have ht : (fun i : Fin 1 => t i.succ) = fun _ => t 1 := by
    funext i
    fin_cases i
    rfl
  have h0 : Fin.contractNth (0 : Fin 2) (· * ·) t =
      fun _ : Fin 1 => t 0 * t 1 := by
    funext i
    fin_cases i
    rfl
  have h1 : Fin.contractNth (1 : Fin 2) (· * ·) t = fun _ : Fin 1 => t 0 := by
    funext i
    fin_cases i
    rfl
  rw [ht, h0, h1]
  change rawDetector.hom (Finsupp.single (fun _ : Fin 1 => t 1) n +
    ((-1 : ℤ) • Finsupp.single (fun _ : Fin 1 => t 0 * t 1) n +
      (1 : ℤ) • Finsupp.single (fun _ : Fin 1 => t 0) n)) = 0
  rw [neg_one_zsmul, one_smul, rawDetector.hom.map_add, rawDetector.hom.map_add,
    rawDetector.hom.map_neg, rawDetector_single, rawDetector_single, rawDetector_single,
    parity_mul, smul_add]
  abel

private def cycleDetector : C.cycles 1 ⟶ ModuleCat.of ℤ (ZMod 2) := C.iCycles 1 ≫ rawDetector

private theorem cycleDetector_boundary : C.toCycles 2 1 ≫ cycleDetector = 0 := by
  rw [cycleDetector, ← Category.assoc, C.toCycles_i, rawDetector_boundary]

private def homologyDetector : C.homology 1 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  (C.homologyIsCokernel (i := 2) (j := 1) (ChainComplex.prev ℕ 1)).desc
    (CokernelCofork.ofπ cycleDetector cycleDetector_boundary)

private theorem detector_projection : C.homologyπ 1 ≫ homologyDetector = cycleDetector :=
  (C.homologyIsCokernel (i := 2) (j := 1) (ChainComplex.prev ℕ 1)).fac
    (CokernelCofork.ofπ cycleDetector cycleDetector_boundary) WalkingParallelPair.one

private def cycleChain (x : G) : C.X 1 := Finsupp.single (fun _ : Fin 1 => x) (1 : ℤ)

private theorem cycleChain_closed (x : G) : (C.d 1 0).hom (cycleChain x) = 0 := by
  rw [groupHomology.inhomogeneousChains.d_def]
  change groupHomology.inhomogeneousChains.d A 0 (Finsupp.single (fun _ => x) (1 : ℤ)) = 0
  rw [groupHomology.inhomogeneousChains.d_single, Representation.isTrivial_apply, Fin.sum_univ_one]
  change Finsupp.single (fun _ : Fin 0 => x) (1 : ℤ) +
    (-1 : ℤ) • Finsupp.single (Fin.contractNth (0 : Fin 1) (· * ·) (fun _ => x)) (1 : ℤ) = 0
  have ht : (fun _ : Fin 0 => x) = Fin.contractNth (0 : Fin 1) (· * ·) (fun _ => x) :=
    Subsingleton.elim _ _
  rw [ht, neg_one_zsmul, add_neg_cancel]

private def cycle (x : G) : C.cycles 1 :=
  groupHomology.cyclesMk 1 0 (ChainComplex.next_nat_succ 0) (cycleChain x) (cycleChain_closed x)
private def cycleClass (x : G) : C.homology 1 := (C.homologyπ 1).hom (cycle x)

private theorem cycle_inclusion (x : G) : (C.iCycles 1).hom (cycle x) = cycleChain x :=
  groupHomology.iCycles_mk (ChainComplex.next_nat_succ 0)
    (cycleChain x) (cycleChain_closed x)

private theorem class_detected (x : G) : homologyDetector.hom (cycleClass x) = parity x := by
  have h := ConcreteCategory.congr_hom detector_projection (cycle x)
  change homologyDetector.hom (cycleClass x) = rawDetector.hom ((C.iCycles 1).hom (cycle x)) at h
  rw [cycle_inclusion, cycleChain, rawDetector_single, one_smul] at h
  exact h

private theorem transposition_class_nonzero : cycleClass a ≠ 0 := by
  intro h
  have hd := class_detected a
  rw [h, homologyDetector.hom.map_zero] at hd
  norm_num [parity, Equiv.Perm.sign_swap', show (0 : Fin 3) ≠ 1 by decide] at hd

private def nerveCycleChain (x : G) : D.X 1 :=
  (N.ιChainComplex (R := Z) (oneSimplex x⁻¹)).hom (1 : ℤ)

private theorem cycleComparison (x : G) : (e.hom.f 1).hom (cycleChain x) = nerveCycleChain x := by
  have h := congrArg (fun f : Z ⟶ D.X 1 => f.hom (1 : ℤ)) (degreeOne_generator x)
  exact h

private theorem nerveCycleChain_closed (x : G) : (D.d 1 0).hom (nerveCycleChain x) = 0 := by
  have h := ConcreteCategory.congr_hom (e.hom.comm 1 0) (cycleChain x)
  change (D.d 1 0).hom ((e.hom.f 1).hom (cycleChain x)) =
    (e.hom.f 0).hom ((C.d 1 0).hom (cycleChain x)) at h
  rw [cycleComparison, cycleChain_closed, (e.hom.f 0).hom.map_zero] at h
  exact h

private def nerveCycle (x : G) : D.cycles 1 :=
  D.cyclesMk (nerveCycleChain x) 0 (ChainComplex.next_nat_succ 0) (nerveCycleChain_closed x)
private def nerveClass (x : G) : D.homology 1 := (D.homologyπ 1).hom (nerveCycle x)
private def hIso := groupHomology.trivialNerveHomologyIso ℤ G 1

private theorem nerveCycle_inclusion (x : G) :
    (D.iCycles 1).hom (nerveCycle x) = nerveCycleChain x :=
  D.i_cyclesMk _ 0 (ChainComplex.next_nat_succ 0) _

private theorem homologyComparison (x : G) : hIso.hom.hom (cycleClass x) = nerveClass x := by
  have hc : (HomologicalComplex.cyclesMap e.hom 1).hom (cycle x) = nerveCycle x := by
    apply (ModuleCat.mono_iff_injective (D.iCycles 1)).mp inferInstance
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i e.hom 1) (cycle x)
    change (D.iCycles 1).hom ((HomologicalComplex.cyclesMap e.hom 1).hom (cycle x)) =
      (e.hom.f 1).hom ((C.iCycles 1).hom (cycle x)) at h
    rw [cycle_inclusion, cycleComparison] at h
    exact h.trans (nerveCycle_inclusion x).symm
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality e.hom 1)
    (cycle x)
  change hIso.hom.hom (cycleClass x) =
    (D.homologyπ 1).hom ((HomologicalComplex.cyclesMap e.hom 1).hom (cycle x)) at h
  rw [hc] at h
  exact h

private theorem nerve_transposition_nonzero : nerveClass a ≠ 0 := by
  intro h
  have hi := ConcreteCategory.congr_hom hIso.hom_inv_id (cycleClass a)
  change hIso.inv.hom (hIso.hom.hom (cycleClass a)) = cycleClass a at hi
  rw [homologyComparison, h, hIso.inv.hom.map_zero] at hi
  exact transposition_class_nonzero hi.symm

private def conjugation : G →* G := (MulAut.conj g).toMonoidHom
private def coefficientIdentity : A ⟶ Rep.res conjugation A :=
  (𝟙 (Rep.trivial ℤ G ℤ) : Rep.trivial ℤ G ℤ ⟶ Rep.res conjugation (Rep.trivial ℤ G ℤ))
private def conjugationChains : C ⟶ C :=
  groupHomology.chainsMap conjugation coefficientIdentity
private def conjugationNerve : N ⟶ N := CategoryTheory.nerveMap (SingleObj.mapHom _ _ conjugation)

private theorem conjugationChains_word :
    (conjugationChains.f 2).hom sourceWord =
      Finsupp.single (conjugation ∘ word) (3 : ℤ) :=
  groupHomology.chainsMap_f_single conjugation coefficientIdentity 2 word (3 : ℤ)

private def conjugatedSimplex : N _⦋2⦌ :=
  (CategoryTheory.nerve.singleObjEquiv G 2).symm (fun i => (conjugation (word i))⁻¹)
private def conjugatedWord : D.X 2 :=
  (N.ιChainComplex (R := Z) conjugatedSimplex).hom (3 : ℤ)

private theorem naturality_word_value :
    ((SSet.chainComplexMap conjugationNerve Z).f 2).hom directWord = conjugatedWord := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom
      (groupHomology.trivialNerveChainIso_hom_naturality ℤ G conjugation) 2) sourceWord
  change (e.hom.f 2).hom ((conjugationChains.f 2).hom sourceWord) =
    ((SSet.chainComplexMap conjugationNerve Z).f 2).hom ((e.hom.f 2).hom sourceWord) at h
  rw [chainComparison_word, conjugationChains_word] at h
  have hc := ConcreteCategory.congr_hom
    (groupHomology.trivialNerveChainIso_generator ℤ G 2 (conjugation ∘ word)) (3 : ℤ)
  exact h.symm.trans hc

private theorem homologyConjugation_class (x : G) :
    (groupHomology.map conjugation coefficientIdentity 1).hom (cycleClass x) =
      cycleClass (conjugation x) := by
  have hc : (HomologicalComplex.cyclesMap conjugationChains 1).hom (cycle x) =
      cycle (conjugation x) := by
    apply (ModuleCat.mono_iff_injective (C.iCycles 1)).mp inferInstance
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i conjugationChains 1)
      (cycle x)
    change (C.iCycles 1).hom
        ((HomologicalComplex.cyclesMap conjugationChains 1).hom (cycle x)) =
      (conjugationChains.f 1).hom ((C.iCycles 1).hom (cycle x)) at h
    rw [cycle_inclusion] at h
    have hm := groupHomology.chainsMap_f_single conjugation coefficientIdentity 1
      (fun _ : Fin 1 => x) (1 : ℤ)
    change (conjugationChains.f 1).hom (cycleChain x) = cycleChain (conjugation x) at hm
    rw [hm] at h
    exact h.trans (cycle_inclusion (conjugation x)).symm
  have h := ConcreteCategory.congr_hom
    (groupHomology.π_map conjugation coefficientIdentity 1) (cycle x)
  change (groupHomology.map conjugation coefficientIdentity 1).hom (cycleClass x) =
    (C.homologyπ 1).hom ((HomologicalComplex.cyclesMap conjugationChains 1).hom (cycle x)) at h
  rw [hc] at h
  exact h

private theorem naturality_class_value :
    (SSet.homologyMap conjugationNerve Z 1).hom (nerveClass a) =
      nerveClass (conjugation a) := by
  have h := ConcreteCategory.congr_hom
    (groupHomology.trivialNerveHomologyIso_hom_naturality ℤ G conjugation 1) (cycleClass a)
  change hIso.hom.hom ((groupHomology.map conjugation coefficientIdentity 1).hom (cycleClass a)) =
    (SSet.homologyMap conjugationNerve Z 1).hom (hIso.hom.hom (cycleClass a)) at h
  rw [homologyConjugation_class, homologyComparison, homologyComparison] at h
  exact h.symm

example : g ^ 3 = 1 := by decide

example : g ≠ g⁻¹ := by decide

example : g * a ≠ a * g := by decide

example : (CategoryTheory.nerve.singleObjEquiv G 2) directSimplex 0 = g⁻¹ := by
  exact congrArg (fun t : Fin 2 → G => t 0) (Equiv.apply_symm_apply _ inverseWord)

example : (CategoryTheory.nerve.singleObjEquiv G 2) directSimplex 1 = a⁻¹ := by
  exact congrArg (fun t : Fin 2 → G => t 1) (Equiv.apply_symm_apply _ inverseWord)

example : (e.hom.f 2).hom sourceWord = directWord := chainComparison_word

example : (e.inv.f 2).hom directWord = sourceWord := chainComparison_inverse

example : directWord ≠ 0 := directWord_nonzero

example : (e.hom.f 2).hom sourceWord ≠ wrongInverseWord := by
  rw [chainComparison_word]
  exact directWord_not_uninverted

example : (e.hom.f 2).hom sourceWord ≠ wrongOrderWord := by
  rw [chainComparison_word]
  exact directWord_not_reversed

example :
    ((SSet.chainComplexFreeIso N ℤ 1).hom.hom ((D.d 2 1).hom directWord))
      (oneSimplex (g * a)⁻¹) = (-3 : ℤ) := direct_boundary_coefficient

example : (D.d 2 1).hom directWord ≠ 0 := by
  intro h
  have hc := direct_boundary_coefficient
  rw [h, (SSet.chainComplexFreeIso N ℤ 1).hom.hom.map_zero, Finsupp.zero_apply] at hc
  norm_num at hc

example : homologyDetector.hom (cycleClass a) = (1 : ZMod 2) := by
  rw [class_detected]
  norm_num [parity, Equiv.Perm.sign_swap', show (0 : Fin 3) ≠ 1 by decide]

example : cycleClass a ≠ 0 := transposition_class_nonzero

example : hIso.hom.hom (cycleClass a) = nerveClass a := homologyComparison a

example : nerveClass a ≠ 0 := nerve_transposition_nonzero

example : conjugation a ≠ a := by decide

example : ((SSet.chainComplexMap conjugationNerve Z).f 2).hom directWord = conjugatedWord :=
  naturality_word_value

example : (SSet.homologyMap conjugationNerve Z 1).hom (nerveClass a) =
    nerveClass (conjugation a) := naturality_class_value

example : homologyDetector.hom
    ((groupHomology.map conjugation coefficientIdentity 1).hom (cycleClass a)) = (1 : ZMod 2) := by
  rw [homologyConjugation_class, class_detected]
  have hs : Equiv.Perm.sign (conjugation a) = Equiv.Perm.sign a := by
    change Equiv.Perm.sign (g * a * g⁻¹) = _
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, map_inv]
    rw [mul_comm (Equiv.Perm.sign g) (Equiv.Perm.sign a), mul_assoc,
      mul_inv_cancel, mul_one]
  norm_num [parity, hs, Equiv.Perm.sign_swap', show (0 : Fin 3) ≠ 1 by decide]

end GroupHomologyReviewClients.NerveOrderThree

end

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace GroupHomologyReviewClients.FreeChainCoefficientWorlds

private abbrev I := Fin 3
private abbrev turn : Equiv.Perm I := Equiv.swap 0 1 * Equiv.swap 1 2

private abbrev Small : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj I
private abbrev Large : SSet.{1} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{1} I)
private abbrev QSmall : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev QLarge : ModuleCat.{1} ℤ := ModuleCat.of ℤ (ULift.{1} ℤ)

private def smallTurn : Small ⟶ Small :=
  (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom fun q : I => turn q)

private def largeTurn : Large ⟶ Large :=
  (Functor.const SimplexCategoryᵒᵖ).map
    (TypeCat.ofHom fun q : ULift.{1} I => ULift.up (turn q.down))

private abbrev smallChainTurn := SSet.chainComplexMap smallTurn QSmall
private abbrev largeChainTurn := SSet.chainComplexMap largeTurn QLarge
private abbrev eSmall := SSet.chainComplexFreeIsoShrink Small ℤ 1
private abbrev eLarge := SSet.chainComplexFreeIsoULift Large ℤ 1

private def smallPoint (q : I) (a : ℤ) : (Small.chainComplex QSmall).X 1 :=
  (Small.ιChainComplex (R := QSmall) q).hom a

private def largePoint (q : I) (a : ℤ) : (Large.chainComplex QLarge).X 1 :=
  (Large.ιChainComplex (R := QLarge) (ULift.up q)).hom (ULift.up a)

private def shrinkIndex (q : I) : Shrink.{0} (Small _⦋1⦌) :=
  equivShrink (Small _⦋1⦌) q

private def smallCoefficient (q : I) := SSet.chainComplexCoefficientShrink Small ℤ 1 q

private lemma large_coordinates (q : I) (a : ℤ) :
    eLarge.hom.hom (largePoint q a) =
      Finsupp.single (ULift.up q : ULift.{1} I) a := by
  have h := ConcreteCategory.congr_hom
    (SSet.ιChainComplex_comp_chainComplexFreeIsoULift_hom Large ℤ 1 (ULift.up q))
    (ULift.up a)
  change eLarge.hom.hom (largePoint q a) =
    Finsupp.single (ULift.up q : ULift.{1} I) a at h
  exact h

private lemma small_coordinates (q : I) (a : ℤ) :
    eSmall.hom.hom (smallPoint q a) = Finsupp.single (shrinkIndex q) a := by
  have h := ConcreteCategory.congr_hom
    (SSet.ιChainComplex_comp_chainComplexFreeIsoShrink_hom Small ℤ 1 q) a
  change eSmall.hom.hom (smallPoint q a) = Finsupp.single (shrinkIndex q) a at h
  exact h

private lemma small_inverse (q : I) (a : ℤ) :
    eSmall.inv.hom (Finsupp.single (shrinkIndex q) a) = smallPoint q a := by
  have h := ConcreteCategory.congr_hom
    (SSet.chainComplexFreeIsoShrink_inv_single Small ℤ 1 q) a
  change eSmall.inv.hom (Finsupp.single (shrinkIndex q) a) = smallPoint q a at h
  exact h

private lemma large_map_point (q : I) (a : ℤ) :
    (largeChainTurn.f 1).hom (largePoint q a) = largePoint (turn q) a := by
  have h := ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f (X := Large) (Y := Large) (f := largeTurn)
      (R := QLarge) (n := 1) (ULift.up q))
    (ULift.up a)
  change (largeChainTurn.f 1).hom (largePoint q a) = largePoint (turn q) a at h
  exact h

private lemma small_map_point (q : I) (a : ℤ) :
    (smallChainTurn.f 1).hom (smallPoint q a) = smallPoint (turn q) a := by
  have h := ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f (X := Small) (Y := Small) (f := smallTurn)
      (R := QSmall) (n := 1) q) a
  change (smallChainTurn.f 1).hom (smallPoint q a) = smallPoint (turn q) a at h
  exact h

private lemma large_turn_coordinates :
    eLarge.hom.hom ((largeChainTurn.f 1).hom (largePoint 0 2)) =
      Finsupp.single (ULift.up (1 : I) : ULift.{1} I) (2 : ℤ) := by
  rw [large_map_point, show turn (0 : I) = 1 by decide, large_coordinates]

private lemma coefficient_same (q : I) (a : ℤ) :
    (smallCoefficient q).hom (smallPoint q a) = a := by
  classical
  have h := SSet.ιChainComplex_comp_chainComplexCoefficientShrink Small ℤ 1 q q
  rw [if_pos rfl] at h
  have hv := ConcreteCategory.congr_hom h a
  change (smallCoefficient q).hom (smallPoint q a) = a at hv
  exact hv

private lemma coefficient_other (x y : I) (a : ℤ) (hxy : y ≠ x) :
    (smallCoefficient x).hom (smallPoint y a) = 0 := by
  classical
  have h := SSet.ιChainComplex_comp_chainComplexCoefficientShrink Small ℤ 1 x y
  rw [if_neg hxy] at h
  have hv := ConcreteCategory.congr_hom h a
  change (smallCoefficient x).hom (smallPoint y a) = 0 at hv
  exact hv

private def coefficientThree : QSmall ⟶ QSmall :=
  ModuleCat.ofHom (X := QSmall) (Y := QSmall)
    ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

example : turn (0 : I) = 1 ∧ turn⁻¹ (0 : I) = 2 ∧ turn ^ 3 = 1 := by decide

example : turn ≠ turn⁻¹ := by
  intro h
  have hv := congrArg (fun f : Equiv.Perm I => f 0) h
  have hfirst : turn (0 : I) = 1 := by decide
  have hinverse : turn⁻¹ (0 : I) = 2 := by decide
  rw [hfirst, hinverse] at hv
  exact (by decide : (1 : I) ≠ 2) hv

example : (1 : I) ≠ 0 := by decide

example : eLarge.hom.hom (largePoint 0 2) =
    Finsupp.single (ULift.up (0 : I) : ULift.{1} I) (2 : ℤ) := large_coordinates 0 2

example : (eLarge.hom.hom (largePoint 0 2)) (ULift.up (0 : I)) = 2 := by
  rw [large_coordinates, Finsupp.single_eq_same]

example : (eLarge.hom.hom (largePoint 0 2)) (ULift.up (1 : I)) = 0 := by
  classical
  rw [large_coordinates]
  exact Finsupp.single_eq_of_ne (by
    intro h
    have hv := congrArg (fun x : ULift.{1} I => x.down.val) h
    norm_num at hv)

example : largePoint 0 2 ≠ 0 := by
  intro h
  have hv : (eLarge.hom.hom (largePoint 0 2)) (ULift.up (0 : I)) = 2 := by
    rw [large_coordinates, Finsupp.single_eq_same]
  rw [h, map_zero, Finsupp.zero_apply] at hv
  norm_num at hv

example : eLarge.hom.hom ((largeChainTurn.f 1).hom (largePoint 0 2)) =
    Finsupp.single (ULift.up (1 : I) : ULift.{1} I) (2 : ℤ) := large_turn_coordinates

example :
    (eLarge.hom.hom ((largeChainTurn.f 1).hom (largePoint 0 2))) (ULift.up (1 : I)) = 2 ∧
    (eLarge.hom.hom ((largeChainTurn.f 1).hom (largePoint 0 2))) (ULift.up (0 : I)) = 0 ∧
    (eLarge.hom.hom ((largeChainTurn.f 1).hom (largePoint 0 2))) (ULift.up (2 : I)) = 0 := by
  classical
  constructor
  · rw [large_turn_coordinates]
    exact Finsupp.single_eq_same
  · constructor
    · rw [large_turn_coordinates]
      exact Finsupp.single_eq_of_ne (by
        intro h
        have hv := congrArg (fun x : ULift.{1} I => x.down.val) h
        norm_num at hv)
    · rw [large_turn_coordinates]
      exact Finsupp.single_eq_of_ne (by
        intro h
        have hv := congrArg (fun x : ULift.{1} I => x.down.val) h
        norm_num at hv)

example : (largeChainTurn.f 1).hom (largePoint 0 2) ≠ largePoint 0 2 := by
  intro h
  have hv := congrArg (fun p => (eLarge.hom.hom p) (ULift.up (1 : I))) h
  rw [large_turn_coordinates, large_coordinates, Finsupp.single_eq_same] at hv
  have hzero : (Finsupp.single (ULift.up (0 : I) : ULift.{1} I) (2 : ℤ))
      (ULift.up (1 : I)) = 0 := Finsupp.single_eq_of_ne (by decide)
  rw [hzero] at hv
  norm_num at hv

example :
    (largeChainTurn.f 1) ≫ eLarge.hom = eLarge.hom ≫
      ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (largeTurn.app (op (SimplexCategory.mk 1)))) :=
  SSet.chainComplexMap_comp_chainComplexFreeIsoULift_hom Large ℤ largeTurn 1

example : eSmall.hom.hom (smallPoint 0 2) = Finsupp.single (shrinkIndex 0) (2 : ℤ) :=
  small_coordinates 0 2

example : eSmall.inv.hom (Finsupp.single (shrinkIndex 0) (2 : ℤ)) = smallPoint 0 2 :=
  small_inverse 0 2

example : (smallCoefficient 0).hom (smallPoint 0 2) = 2 := coefficient_same 0 2

example : (smallCoefficient 0).hom (smallPoint 1 2) = 0 :=
  coefficient_other 0 1 2 (by decide)

example : smallPoint 0 2 ≠ 0 := by
  intro h
  have hv := coefficient_same (0 : I) (2 : ℤ)
  rw [h, map_zero] at hv
  norm_num at hv

example :
    (smallCoefficient 1).hom ((smallChainTurn.f 1).hom (smallPoint 0 2)) = 2 ∧
    (smallCoefficient 0).hom ((smallChainTurn.f 1).hom (smallPoint 0 2)) = 0 ∧
    (smallCoefficient 2).hom ((smallChainTurn.f 1).hom (smallPoint 0 2)) = 0 := by
  have h := small_map_point (0 : I) (2 : ℤ)
  rw [show turn (0 : I) = 1 by decide] at h
  constructor
  · rw [h]
    exact coefficient_same 1 2
  · constructor
    · rw [h]
      exact coefficient_other 0 1 2 (by decide)
    · rw [h]
      exact coefficient_other 2 1 2 (by decide)

example : (smallChainTurn.f 1).hom (smallPoint 0 2) ≠ smallPoint 0 2 := by
  intro h
  have hv := congrArg (smallCoefficient 1).hom h
  rw [small_map_point, show turn (0 : I) = 1 by decide, coefficient_same] at hv
  have hzero := coefficient_other (1 : I) (0 : I) (2 : ℤ) (by decide)
  rw [hzero] at hv
  norm_num at hv

example : (smallCoefficient 0 ≫ coefficientThree).hom (smallPoint 0 2) = 6 := by
  change coefficientThree.hom ((smallCoefficient 0).hom (smallPoint 0 2)) = 6
  rw [coefficient_same]
  change (3 : ℤ) • (2 : ℤ) = 6
  norm_num

end GroupHomologyReviewClients.FreeChainCoefficientWorlds

end
