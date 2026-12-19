/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.NormalizedBar.Basic
import MathlibExt.RepresentationTheory.Homological.GroupHomology.NerveComparison
import Mathlib.GroupTheory.Perm.Finite
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Noncommuting bar symbols and their nerve chains

The permutations a=(0 1) and b=(1 2) do not commute. The homogeneous vertices
(1,a,ab) give the nondegenerate tuple (a,b) with coefficient -2 at the identity.
The normalization projection retains this symbol and kills the nonzero symbol (1,b).

With trivial integer coefficients, the degree-two boundary is
-2[b] + 2[ab] - 2[a]. Its coefficient at ab detects a nonzero boundary. The actual
bar-to-opposite-nerve chain isomorphism carries the symbol and this boundary to nerve chains.
-/

noncomputable section

open CategoryTheory
open scoped Simplicial MonoidAlgebra

namespace MathlibExtTest.NormalizedBarNerveChain

private abbrev G := Equiv.Perm (Fin 3)
private abbrev a : G := Equiv.swap 0 1
private abbrev b : G := Equiv.swap 1 2
private def word : Fin 2 → G := ![a, b]
private def degenerateWord : Fin 2 → G := ![1, b]
private def vertices : Fin 3 → G := ![1, a, a * b]

private theorem word_nondegenerate : Rep.NormalizedBar.IsNondegenerate G word := by
  intro i
  fin_cases i <;> decide

private theorem degenerateWord_not_nondegenerate :
    ¬ Rep.NormalizedBar.IsNondegenerate G degenerateWord := by
  intro h
  exact h 0 rfl

private def good : Rep.NormalizedBar.Tuple G 2 := ⟨word, word_nondegenerate⟩
private def fullSymbol : (Rep.NormalizedBar.fullDegree ℤ G 2).V :=
  Finsupp.single word (MonoidAlgebra.single (1 : G) (-2 : ℤ))
private def goodSymbol : (Rep.NormalizedBar.degree ℤ G 2).V :=
  Finsupp.single good (MonoidAlgebra.single (1 : G) (-2 : ℤ))
private def badSymbol : (Rep.NormalizedBar.fullDegree ℤ G 2).V :=
  Finsupp.single degenerateWord (MonoidAlgebra.single (1 : G) (-2 : ℤ))

private theorem goodSymbol_nonzero : goodSymbol ≠ 0 := by
  intro h
  have hv := congrArg
    (fun f : Rep.NormalizedBar.Tuple G 2 →₀ ℤ[G] => (f good).coeff 1) h
  norm_num [goodSymbol, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero] at hv

private theorem projection_value :
    (Rep.NormalizedBar.rawProjection ℤ G 2).hom fullSymbol = goodSymbol := by
  have h := Rep.NormalizedBar.rawProjection_single_single ℤ G 2 word 1 (-2)
  rw [dite_eq_left word_nondegenerate] at h
  exact h

private theorem projection_bad_zero :
    (Rep.NormalizedBar.rawProjection ℤ G 2).hom badSymbol = 0 := by
  have h := Rep.NormalizedBar.rawProjection_single_single ℤ G 2 degenerateWord 1 (-2)
  rw [dite_eq_right degenerateWord_not_nondegenerate] at h
  exact h

private theorem vertex_quotients :
    (fun i : Fin 2 => (vertices i.castSucc)⁻¹ * vertices i.succ) = word := by
  funext i
  fin_cases i <;> simp [vertices, word, mul_assoc]

private theorem basis_value :
    (Rep.NormalizedBar.basisIso ℤ G 2).hom.hom
      (Rep.NormalizedBar.standardSymbol ℤ G 2 vertices (-2)) = fullSymbol := by
  have h := Rep.NormalizedBar.basisIso_hom_single ℤ G 2 vertices (-2)
  rw [vertex_quotients] at h
  exact h

example : a * b ≠ b * a := by decide

example : (Rep.NormalizedBar.rawProjection ℤ G 2).hom fullSymbol = goodSymbol :=
  projection_value

example : (Rep.NormalizedBar.rawProjection ℤ G 2).hom badSymbol = 0 :=
  projection_bad_zero

example : badSymbol ≠ 0 := by
  intro h
  have hv := congrArg (fun f : (Fin 2 → G) →₀ ℤ[G] => (f degenerateWord).coeff 1) h
  norm_num [badSymbol, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero] at hv

example : badSymbol ∈ Rep.NormalizedBar.degenerateDegree ℤ G 2 :=
  (Rep.NormalizedBar.rawProjection_eq_zero_iff ℤ G 2 badSymbol).mp projection_bad_zero

example : (Rep.NormalizedBar.rawProjection ℤ G 2).hom fullSymbol ≠ 0 := by
  rw [projection_value]
  exact goodSymbol_nonzero

example : (Rep.NormalizedBar.rawInclusion ℤ G 2).hom goodSymbol = fullSymbol :=
  Rep.NormalizedBar.rawInclusion_single_single ℤ G 2 good 1 (-2)

example : (Rep.NormalizedBar.standardProjection ℤ G 2).hom
    (Rep.NormalizedBar.standardSymbol ℤ G 2 vertices (-2)) = goodSymbol := by
  change (Rep.NormalizedBar.rawProjection ℤ G 2).hom
    ((Rep.NormalizedBar.basisIso ℤ G 2).hom.hom
      (Rep.NormalizedBar.standardSymbol ℤ G 2 vertices (-2))) = goodSymbol
  rw [basis_value]
  exact projection_value

example : (Rep.NormalizedBar.tupleEquiv G 2).symm (word, 1) 2 = a * b := by
  have h : Rep.NormalizedBar.tupleEquiv G 2 vertices = (word, 1) := by
    rw [Rep.NormalizedBar.tupleEquiv_apply, vertex_quotients]
    rfl
  have hi : (Rep.NormalizedBar.tupleEquiv G 2).symm (word, 1) = vertices :=
    (congrArg (Rep.NormalizedBar.tupleEquiv G 2).symm h).symm.trans
      (Equiv.symm_apply_apply _ _)
  exact congrArg (fun v : Fin 3 → G => v 2) hi

example : (Rep.NormalizedBar.tupleEquiv G 2).symm (word, 1) 2 ≠ b * a := by
  have h : Rep.NormalizedBar.tupleEquiv G 2 vertices = (word, 1) := by
    rw [Rep.NormalizedBar.tupleEquiv_apply, vertex_quotients]
    rfl
  have hi : (Rep.NormalizedBar.tupleEquiv G 2).symm (word, 1) = vertices :=
    (congrArg (Rep.NormalizedBar.tupleEquiv G 2).symm h).symm.trans
      (Equiv.symm_apply_apply _ _)
  rw [hi]
  decide

private abbrev A := Rep.trivial ℤ G ℤ
private abbrev C := groupHomology.inhomogeneousChains A
private abbrev N := CategoryTheory.nerve (SingleObj Gᵐᵒᵖ)
private abbrev Q := ModuleCat.of ℤ ℤ
private def chainSymbol : C.X 2 := Finsupp.single word (-2 : ℤ)
private def simplex : N _⦋2⦌ := (CategoryTheory.nerve.singleObjOppEquiv G 2).symm word
private def nerveSymbol : (N.chainComplex Q).X 2 :=
  (N.ιChainComplex (R := Q) simplex).hom (-2 : ℤ)
private def e := groupHomology.trivialOppositeNerveChainIso ℤ G

private theorem chainSymbol_nonzero : chainSymbol ≠ 0 := by
  intro h
  have hv := congrArg (fun f : (Fin 2 → G) →₀ ℤ => f word) h
  norm_num [chainSymbol] at hv

private theorem nerve_value : (e.hom.f 2).hom chainSymbol = nerveSymbol := by
  have h := ConcreteCategory.congr_hom
    (groupHomology.trivialOppositeNerveChainObjIso_generator ℤ G 2 word) (-2 : ℤ)
  change (groupHomology.trivialOppositeNerveChainObjIso ℤ G 2).hom.hom chainSymbol =
    nerveSymbol at h
  simpa only [e, groupHomology.trivialOppositeNerveChainIso_hom_f] using h

private theorem inverse_nerve_value : (e.inv.f 2).hom nerveSymbol = chainSymbol := by
  have h := ConcreteCategory.congr_hom
    (groupHomology.trivialOppositeNerveChainObjIso_inv_generator ℤ G 2 word) (-2 : ℤ)
  change (groupHomology.trivialOppositeNerveChainObjIso ℤ G 2).inv.hom nerveSymbol =
    chainSymbol at h
  simpa only [e, groupHomology.trivialOppositeNerveChainIso_inv_f] using h

private theorem chain_boundary :
    (C.d 2 1).hom chainSymbol =
      Finsupp.single (fun _ : Fin 1 => b) (-2 : ℤ) -
        Finsupp.single (fun _ : Fin 1 => a * b) (-2 : ℤ) +
        Finsupp.single (fun _ : Fin 1 => a) (-2 : ℤ) := by
  change groupHomology.inhomogeneousChains.d A 1 (Finsupp.single word (-2 : ℤ)) = _
  rw [groupHomology.inhomogeneousChains.d_single]
  have ht : (fun i : Fin 1 => word i.succ) = fun _ => b := by
    funext i
    fin_cases i
    rfl
  have h0 : Fin.contractNth (0 : Fin 2) (· * ·) word = fun _ : Fin 1 => a * b := by
    funext i
    fin_cases i
    rfl
  have h1 : Fin.contractNth (1 : Fin 2) (· * ·) word = fun _ : Fin 1 => a := by
    funext i
    fin_cases i
    rfl
  rw [ht, Representation.isTrivial_apply, Fin.sum_univ_two, h0, h1]
  change Finsupp.single (fun _ : Fin 1 => b) (-2 : ℤ) +
    ((-1 : ℤ) • Finsupp.single (fun _ : Fin 1 => a * b) (-2 : ℤ) +
      (1 : ℤ) • Finsupp.single (fun _ : Fin 1 => a) (-2 : ℤ)) = _
  simp only [neg_smul, one_smul, sub_eq_add_neg, add_assoc]

private theorem boundary_coefficient :
    ((C.d 2 1).hom chainSymbol) (fun _ : Fin 1 => a * b) = (2 : ℤ) := by
  rw [chain_boundary]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply]
  norm_num [Finsupp.single_apply,
    show (fun _ : Fin 1 => b) ≠ (fun _ : Fin 1 => a * b) by decide,
    show (fun _ : Fin 1 => a) ≠ (fun _ : Fin 1 => a * b) by decide]

example : (e.hom.f 2).hom chainSymbol = nerveSymbol := nerve_value

example : (e.inv.f 2).hom nerveSymbol = chainSymbol := inverse_nerve_value

example : nerveSymbol ≠ 0 := by
  intro h
  have hi := inverse_nerve_value
  rw [h, map_zero] at hi
  exact chainSymbol_nonzero hi.symm

example : ((C.d 2 1).hom chainSymbol) (fun _ : Fin 1 => a * b) = (2 : ℤ) :=
  boundary_coefficient

example : (C.d 2 1).hom chainSymbol ≠ 0 := by
  intro h
  have hv := boundary_coefficient
  rw [h, Finsupp.zero_apply] at hv
  norm_num at hv

example : ((e.hom.f 2 ≫ (N.chainComplex Q).d 2 1).hom chainSymbol) =
    (e.hom.f 1).hom ((C.d 2 1).hom chainSymbol) :=
  ConcreteCategory.congr_hom (e.hom.comm 2 1) chainSymbol

end MathlibExtTest.NormalizedBarNerveChain

namespace MathlibExtTest.NormalizedBarNerveChain.InfiniteCyclicBoundary

private abbrev G := Multiplicative ℤ
private abbrev g : G := Multiplicative.ofAdd 1
private def word : Fin 2 → G := ![g, g]

private theorem word_nondegenerate : Rep.NormalizedBar.IsNondegenerate G word := by
  intro i
  fin_cases i <;> decide

private def good : Rep.NormalizedBar.Tuple G 2 := ⟨word, word_nondegenerate⟩
private def fullSymbol : (Rep.NormalizedBar.fullDegree ℤ G 2).V :=
  Finsupp.single word (MonoidAlgebra.single (1 : G) (1 : ℤ))
private def normalizedSymbol : (Rep.NormalizedBar.degree ℤ G 2).V :=
  Finsupp.single good (MonoidAlgebra.single (1 : G) (1 : ℤ))

private theorem projection_value :
    (Rep.NormalizedBar.rawProjection ℤ G 2).hom fullSymbol = normalizedSymbol := by
  have h := Rep.NormalizedBar.rawProjection_single_single ℤ G 2 word 1 (1 : ℤ)
  rw [dite_eq_left word_nondegenerate] at h
  exact h

private abbrev A := Rep.trivial ℤ G ℤ
private abbrev C := groupHomology.inhomogeneousChains A
private def chainSymbol : C.X 2 := Finsupp.single word (1 : ℤ)

private theorem chain_boundary :
    (C.d 2 1).hom chainSymbol =
      Finsupp.single (fun _ : Fin 1 => g) (1 : ℤ) -
        Finsupp.single (fun _ : Fin 1 => g * g) (1 : ℤ) +
        Finsupp.single (fun _ : Fin 1 => g) (1 : ℤ) := by
  change groupHomology.inhomogeneousChains.d A 1 (Finsupp.single word (1 : ℤ)) = _
  rw [groupHomology.inhomogeneousChains.d_single]
  have ht : (fun i : Fin 1 => word i.succ) = fun _ => g := by
    funext i
    fin_cases i
    rfl
  have h0 : Fin.contractNth (0 : Fin 2) (· * ·) word = fun _ : Fin 1 => g * g := by
    funext i
    fin_cases i
    rfl
  have h1 : Fin.contractNth (1 : Fin 2) (· * ·) word = fun _ : Fin 1 => g := by
    funext i
    fin_cases i
    rfl
  rw [ht, Representation.isTrivial_apply, Fin.sum_univ_two, h0, h1]
  change Finsupp.single (fun _ : Fin 1 => g) (1 : ℤ) +
    ((-1 : ℤ) • Finsupp.single (fun _ : Fin 1 => g * g) (1 : ℤ) +
      (1 : ℤ) • Finsupp.single (fun _ : Fin 1 => g) (1 : ℤ)) = _
  simp only [neg_smul, one_smul, sub_eq_add_neg, add_assoc]

private theorem chain_boundary_two :
    (C.d 2 1).hom chainSymbol =
      Finsupp.single (fun _ : Fin 1 => g) (2 : ℤ) -
        Finsupp.single (fun _ : Fin 1 => g * g) (1 : ℤ) := by
  rw [chain_boundary]
  simp only [sub_eq_add_neg]
  rw [add_right_comm, ← Finsupp.single_add]
  norm_num

private theorem boundary_coefficient :
    ((C.d 2 1).hom chainSymbol) (fun _ : Fin 1 => g) = (2 : ℤ) := by
  rw [chain_boundary_two]
  simp only [Finsupp.sub_apply]
  norm_num [Finsupp.single_apply,
    show (fun _ : Fin 1 => g * g) ≠ (fun _ : Fin 1 => g) by decide]

private def boundaryClass : groupHomology A 1 :=
  (groupHomology.π A 1).hom ((C.toCycles 2 1).hom chainSymbol)

private theorem boundary_class_zero : boundaryClass = 0 := by
  have h := ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 2 1) chainSymbol
  exact h

/- Normalization retains (g,g). Its trivial-coefficient boundary is 2[g] − [g²],
   with a nonzero generator coefficient, and its actual group-homology class vanishes. -/
example :
    (Rep.NormalizedBar.rawProjection ℤ G 2).hom fullSymbol = normalizedSymbol ∧
      (C.d 2 1).hom chainSymbol =
        Finsupp.single (fun _ : Fin 1 => g) (2 : ℤ) -
          Finsupp.single (fun _ : Fin 1 => g * g) (1 : ℤ) ∧
      ((C.d 2 1).hom chainSymbol) (fun _ : Fin 1 => g) = (2 : ℤ) ∧
      boundaryClass = 0 := by
  exact ⟨projection_value, chain_boundary_two, boundary_coefficient, boundary_class_zero⟩

end MathlibExtTest.NormalizedBarNerveChain.InfiniteCyclicBoundary
