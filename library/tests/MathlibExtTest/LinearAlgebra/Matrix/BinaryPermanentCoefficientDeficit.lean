/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BinaryPermanentCoefficientDeficit
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two rows, zero entries and repeated columns

Identical columns do not always attain the symmetric-sum bound. The examples distinguish
constant and nonconstant columns, complex phases, zero entries and an empty column block.
-/

open Equiv Finset
open scoped ComplexConjugate

namespace Matrix.BinaryPermanent.Examples

private lemma per_two {R : Type*} [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 1 0 * A 0 1 := by
  rw [permanent, ← Perm.decomposeFin.symm.sum_comp (fun σ : Perm (Fin 2) ↦ ∏ i, A (σ i) i),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Fin.prod_univ_two, Equiv.swap_apply_def]

private lemma middle {R : Type*} [CommSemiring R] (a b : Fin 2 → R) :
    coefficient 1 1 a b = a 0 * b 1 + a 1 * b 0 := by
  have e := permanent_repeated_columns 1 1 a b; rw [per_two] at e
  have left (i : Fin 2) : Fin.append (fun _ : Fin 1 ↦ a i) (fun _ : Fin 1 ↦ b i) 0 = a i :=
    Fin.append_left _ _ (0 : Fin 1)
  have right (i : Fin 2) : Fin.append (fun _ : Fin 1 ↦ a i) (fun _ : Fin 1 ↦ b i) 1 = b i :=
    Fin.append_right _ _ (0 : Fin 1)
  simpa only [Nat.factorial_one, Nat.cast_one, one_mul, of_apply, left, right] using e.symm

private lemma degree_one (a : Fin 2 → ℂ) : squaredModulusSum 1 a = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 := by
  simp [squaredModulusSum, Finset.powersetCard_one, Fin.sum_univ_two]

example : ‖coefficient 1 1 (![1, 1] : Fin 2 → ℂ) ![1, 1]‖ ^ 2 =
    squaredModulusSum 1 ![1, 1] * squaredModulusSum 1 ![1, 1] := by
  rw [middle, degree_one]; norm_num

example : ‖coefficient 1 1 (![1, 2] : Fin 2 → ℂ) ![1, 2]‖ ^ 2 = 16 ∧
    squaredModulusSum 1 ![1, 2] * squaredModulusSum 1 ![1, 2] = 25 := by
  rw [middle, degree_one]; norm_num

example : ‖coefficient 1 1 (![1, 0] : Fin 2 → ℂ) ![0, 1]‖ ^ 2 = 1 ∧
    squaredModulusSum 1 ![1, 0] * squaredModulusSum 1 ![0, 1] = 1 := by
  rw [middle, degree_one, degree_one]; norm_num

-- The conjugation on the complementary products matters for these phases.
example : let a : Fin 2 → ℂ := ![1, Complex.I]
    let b : Fin 2 → ℂ := ![-Complex.I, 1]
    ∀ I J : {s : Finset (Fin 2) // s.card = 1},
      (∏ i ∈ I.val, a i) * conj (∏ i ∈ J.valᶜ, b i) =
        (∏ i ∈ J.val, a i) * conj (∏ i ∈ I.valᶜ, b i) := by
  dsimp only
  apply (coefficient_bound_and_deficit 1 1 ![1, Complex.I] ![-Complex.I, 1]).2.2.mp
  rw [middle, degree_one, degree_one]; norm_num

-- In characteristic two the repeated-column permanent vanishes, even for a nonzero coefficient.
example : let a : Fin 2 → ZMod 2 := ![0, 0]
    let b : Fin 2 → ZMod 2 := ![1, 1]
    (of fun i ↦ Fin.append (fun _ : Fin 0 ↦ a i) (fun _ : Fin 2 ↦ b i)).permanent = 0 := by
  dsimp only; rw [permanent_repeated_columns 0 2 (![0, 0] : Fin 2 → ZMod 2) ![1, 1]]
  change (0 : ZMod 2) * _ = 0; exact zero_mul _

example : coefficient 0 2 (![0, 0] : Fin 2 → ZMod 2) ![1, 1] = 1 := by
  simp [coefficient, Fin.prod_univ_two, ← pow_two, MvPolynomial.X_pow_eq_monomial]

-- The bound is attained in every bidegree. All subset products are one.
example (k l : ℕ) :
    ‖coefficient k l (fun _ ↦ (1 : ℂ)) (fun _ ↦ 1)‖ ^ 2 =
      squaredModulusSum k (fun _ : Fin (k + l) ↦ 1) *
        squaredModulusSum l (fun _ : Fin (k + l) ↦ 1) := by
  apply (coefficient_bound_and_deficit k l _ _).2.2.mpr; intro I J; simp

end Matrix.BinaryPermanent.Examples
