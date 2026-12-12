/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Maps
import MathlibExt.Algebra.Homology.Hochschild.HomologyZero
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Notation
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Noncommutative coefficient endpoint maps over the integers

The regular bimodule of two-by-two integer matrices is lifted to coefficient
universe one. Conjugation by the basis-swap matrix acts on the algebra and
coefficients. The independently formed word E01 tensor E10 has first and last
faces E00 and E11. After the actual map, these become E11 and E00, so neither
a zero action nor an exchanged endpoint can satisfy the controls.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace NonunitalMatrixCoefficientEndpointTests

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ
private abbrev M := ULift.{1} A
private abbrev e : M ≃ₗ[ℤ] A := ULift.moduleEquiv
private abbrev swap : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
private abbrev conjugate : A ≃ₐ[ℤ] A := Matrix.reindexAlgEquiv ℤ ℤ swap
private abbrev g : A →ₙₐ[ℤ] A := conjugate.toAlgHom.toNonUnitalAlgHom

private def e00 : A := ![![1, 0], ![0, 0]]
private def e01 : A := ![![0, 1], ![0, 0]]
private def e10 : A := ![![0, 0], ![1, 0]]
private def e11 : A := ![![0, 0], ![0, 1]]
private def permutation : A := ![![0, 1], ![1, 0]]

private lemma g_apply (a : A) (i j : Fin 2) : g a i j = a (swap i) (swap j) := rfl

private lemma product_entry (a b : A) (i j : Fin 2) :
    (a * b) i j = a i 0 * b 0 j + a i 1 * b 1 j := by
  change (∑ k : Fin 2, a i k * b k j) = _
  exact Fin.sum_univ_two _

private lemma g_conjugation (a : A) : g a = permutation * a * permutation := by
  ext i j
  rw [g_apply, product_entry, product_entry, product_entry]
  fin_cases i <;> fin_cases j <;> simp [swap, permutation]

private lemma product01_10 : e01 * e10 = e00 := by
  ext i j
  rw [product_entry]
  fin_cases i <;> fin_cases j <;> norm_num [e00, e01, e10]

private lemma product10_01 : e10 * e01 = e11 := by
  ext i j
  rw [product_entry]
  fin_cases i <;> fin_cases j <;> norm_num [e11, e01, e10]

private lemma g_e00 : g e00 = e11 := by
  ext i j
  rw [g_apply]
  fin_cases i <;> fin_cases j <;> norm_num [swap, e00, e11]

private lemma g_e01 : g e01 = e10 := by
  ext i j
  rw [g_apply]
  fin_cases i <;> fin_cases j <;> norm_num [swap, e01, e10]

private lemma g_e10 : g e10 = e01 := by
  ext i j
  rw [g_apply]
  fin_cases i <;> fin_cases j <;> norm_num [swap, e01, e10]

private lemma g_e11 : g e11 = e00 := by
  ext i j
  rw [g_apply]
  fin_cases i <;> fin_cases j <;> norm_num [swap, e00, e11]

private lemma e00_nonzero : e00 ≠ 0 := by
  intro h
  have hv := congrArg (fun a : A => a 0 0) h
  norm_num [e00] at hv

private lemma e11_nonzero : e11 ≠ 0 := by
  intro h
  have hv := congrArg (fun a : A => a 1 1) h
  norm_num [e11] at hv

private lemma e11_ne_e00 : e11 ≠ e00 := by
  intro h
  have hv := congrArg (fun a : A => a 1 1) h
  norm_num [e00, e11] at hv

private abbrev leftRegular : A →ₐ[ℤ] Module.End ℤ A :=
  Algebra.lsmul ℤ ℤ A (A := A)
private abbrev rightRegular : Aᵐᵒᵖ →ₐ[ℤ] Module.End ℤ A :=
  Algebra.lsmul ℤ ℤ A (A := Aᵐᵒᵖ)

private def l : A →ₙₐ[ℤ] Module.End ℤ M :=
  ((e.symm.conjAlgEquiv ℤ).toAlgHom.comp leftRegular).toNonUnitalAlgHom
private def r : Aᵐᵒᵖ →ₙₐ[ℤ] Module.End ℤ M :=
  ((e.symm.conjAlgEquiv ℤ).toAlgHom.comp rightRegular).toNonUnitalAlgHom

private lemma left_up (a m : A) : l a (ULift.up m) = (ULift.up (a * m) : M) := rfl
private lemma right_up (a m : A) :
    r (MulOpposite.op a) (ULift.up m) = (ULift.up (m * a) : M) := rfl

private lemma commute (a : A) (b : Aᵐᵒᵖ) (m : M) : l a (r b m) = r b (l a m) := by
  apply ULift.ext
  change a * (m.down * b.unop) = (a * m.down) * b.unop
  exact (mul_assoc a m.down b.unop).symm

private def f : M →ₗ[ℤ] M :=
  e.symm.toLinearMap.comp ((g : A →ₗ[ℤ] A).comp e.toLinearMap)

private lemma f_up (m : A) : f (ULift.up m) = (ULift.up (g m) : M) := rfl

private lemma leftCompatibility (a : A) (m : M) : f (l a m) = l (g a) (f m) := by
  apply ULift.ext
  change g (a * m.down) = g a * g m.down
  exact map_mul g a m.down

private lemma rightCompatibility (a : A) (m : M) :
    f (r (MulOpposite.op a) m) = r (MulOpposite.op (g a)) (f m) := by
  apply ULift.ext
  change g (m.down * a) = g m.down * g a
  exact map_mul g m.down a

private abbrev level (n : ℕ) : ModuleCat.{1} ℤ :=
  ModuleCat.of ℤ (M ⊗[ℤ] TensorPower ℤ n A)

private abbrev first : level 1 ⟶ level 0 :=
  ModuleCat.Algebra.Hochschild.NonUnital.face l r commute 0 0
private abbrev last : level 1 ⟶ level 0 :=
  ModuleCat.Algebra.Hochschild.NonUnital.face l r commute 0 (Fin.last 1)

private def decode : M ⊗[ℤ] TensorPower ℤ 0 A ≃ₗ[ℤ] A :=
  (ModuleCat.Algebra.Hochschild.zeroEquiv ℤ A M).trans e

private lemma decode_pure (m : A) (a : Fin 0 → A) :
    decode (ULift.up m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) = m := by
  change e (ModuleCat.Algebra.Hochschild.zeroEquiv ℤ A M
    (ULift.up m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a)) = m
  rw [ModuleCat.Algebra.Hochschild.zeroEquiv_tprod]
  rfl

private lemma first_pure_raw (m a : A) :
    first.hom (ULift.up m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a)) =
      (ULift.up (m * a) : M) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
        (ModuleCat.Algebra.Hochschild.hochschildDropFirst (fun _ : Fin 1 => a)) := by
  have h := ModuleCat.Algebra.Hochschild.NonUnital.face_first_tprod
    l r commute 0 (ULift.up m : M) (fun _ : Fin 1 => a)
  change first.hom (ULift.up m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a)) =
    r (MulOpposite.op a) (ULift.up m) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
      (ModuleCat.Algebra.Hochschild.hochschildDropFirst (fun _ : Fin 1 => a)) at h
  exact h.trans (congrArg
    (fun z : M => z ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
      (ModuleCat.Algebra.Hochschild.hochschildDropFirst (fun _ : Fin 1 => a)))
    (right_up a m))

private lemma last_pure_raw (m a : A) :
    last.hom (ULift.up m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a)) =
      (ULift.up (a * m) : M) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
        (ModuleCat.Algebra.Hochschild.hochschildDropLast (fun _ : Fin 1 => a)) := by
  have h := ModuleCat.Algebra.Hochschild.NonUnital.face_last_tprod
    l r commute 0 (ULift.up m : M) (fun _ : Fin 1 => a)
  change last.hom (ULift.up m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a)) =
    l a (ULift.up m) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
      (ModuleCat.Algebra.Hochschild.hochschildDropLast (fun _ : Fin 1 => a)) at h
  exact h.trans (congrArg
    (fun z : M => z ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
      (ModuleCat.Algebra.Hochschild.hochschildDropLast (fun _ : Fin 1 => a)))
    (left_up a m))

private lemma first_pure (m a : A) :
    decode (first.hom (ULift.up m ⊗ₜ[ℤ]
      PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a))) = m * a := by
  rw [first_pure_raw]
  exact decode_pure (m * a) _

private lemma last_pure (m a : A) :
    decode (last.hom (ULift.up m ⊗ₜ[ℤ]
      PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a))) = a * m := by
  rw [last_pure_raw]
  exact decode_pure (a * m) _

private lemma map_zero_pure (m : A) (a : Fin 0 → A) :
    decode (ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 0
      (ULift.up m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a)) = g m := by
  rw [ModuleCat.Algebra.Hochschild.NonUnital.degreeMap_tprod, f_up]
  exact decode_pure (g m) _

-- The source word is fixed before applying either endpoint or the coefficient map.
private def word : M ⊗[ℤ] TensorPower ℤ 1 A :=
  ULift.up e01 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => e10)
private def targetWord : M ⊗[ℤ] TensorPower ℤ 1 A :=
  ULift.up e10 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => e01)

private lemma mapped_word :
    ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 1 word = targetWord := by
  unfold word targetWord
  rw [ModuleCat.Algebra.Hochschild.NonUnital.degreeMap_tprod, f_up, g_e01, g_e10]

private lemma target_first : decode (first.hom targetWord) = e11 :=
  (first_pure e10 e01).trans product10_01
private lemma target_last : decode (last.hom targetWord) = e00 :=
  (last_pure e10 e01).trans product01_10

private def chainMap := ModuleCat.Algebra.Hochschild.NonUnital.complexMap
  l r commute l r commute g f leftCompatibility rightCompatibility

example : g e01 = e10 ∧ f (ULift.up e01) = (ULift.up e10 : M) := by
  exact ⟨g_e01, (f_up e01).trans (congrArg ULift.up g_e01)⟩

example (a : A) : g a = permutation * a * permutation := g_conjugation a

example : permutation * permutation = (1 : A) := by
  ext i j
  rw [product_entry]
  fin_cases i <;> fin_cases j <;> norm_num [permutation]

example : decode (first.hom word) = e00 := (first_pure e01 e10).trans product01_10
example : decode (last.hom word) = e11 := (last_pure e01 e10).trans product10_01

example : ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 1 word = targetWord :=
  mapped_word

example : decode (first.hom
    (ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 1 word)) = e11 := by
  rw [mapped_word]
  exact target_first

example : decode (last.hom
    (ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 1 word)) = e00 := by
  rw [mapped_word]
  exact target_last

example : decode (ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 0
    (first.hom word)) = e11 := by
  unfold word
  rw [first_pure_raw]
  exact (map_zero_pure (e01 * e10) _).trans
    ((congrArg g product01_10).trans g_e00)

example : decode (ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 0
    (last.hom word)) = e00 := by
  unfold word
  rw [last_pure_raw]
  exact (map_zero_pure (e10 * e01) _).trans
    ((congrArg g product10_01).trans g_e11)

example : first ≫ ModuleCat.ofHom
      (ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 0) =
    ModuleCat.ofHom (ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 1) ≫ first :=
  ModuleCat.Algebra.Hochschild.NonUnital.degreeMap_face
    l r commute l r commute g f leftCompatibility rightCompatibility 0 0

example : last ≫ ModuleCat.ofHom
      (ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 0) =
    ModuleCat.ofHom (ModuleCat.Algebra.Hochschild.NonUnital.degreeMap g f 1) ≫ last :=
  ModuleCat.Algebra.Hochschild.NonUnital.degreeMap_face
    l r commute l r commute g f leftCompatibility rightCompatibility 0 (Fin.last 1)

example : first.hom targetWord ≠ 0 ∧ last.hom targetWord ≠ 0 ∧
    first.hom targetWord ≠ last.hom targetWord := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hv : e11 = 0 := target_first.symm.trans
      ((congrArg decode h).trans (map_zero decode))
    exact e11_nonzero hv
  · intro h
    have hv : e00 = 0 := target_last.symm.trans
      ((congrArg decode h).trans (map_zero decode))
    exact e00_nonzero hv
  · intro h
    have hv : e11 = e00 := target_first.symm.trans
      ((congrArg decode h).trans target_last)
    exact e11_ne_e00 hv

example : (chainMap.f 1).hom word = targetWord := by
  unfold chainMap word targetWord
  rw [ModuleCat.Algebra.Hochschild.NonUnital.complexMap_f_tprod, f_up, g_e01, g_e10]

end NonunitalMatrixCoefficientEndpointTests
