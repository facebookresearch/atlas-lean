/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# A primitive power table for the field of sixteen elements

## References
* Robert B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
  §6.4.7, p. 12.
-/

noncomputable section
namespace MetaMathlibExt
open Polynomial AdjoinRoot
private abbrev f : (ZMod 2)[X] := X^4+X+1
private lemma dvd_cyc : f ∣ cyclotomic 15 (ZMod 2) := by
  refine ⟨X^4+X^3+1,?_⟩; apply mul_right_cancel₀ (cyclotomic_ne_zero 3 (ZMod 2))
  rw [← show 3*5=15 by decide, ← cyclotomic_expand_eq_cyclotomic_mul (by decide : Nat.Prime 5)
    (by decide : ¬5 ∣ 3),cyclotomic_three]; simp only [map_add,map_pow,map_one,expand_X]
  dsimp [f]; ring_nf; reduce_mod_char
private lemma irred : Irreducible f := by
  apply irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) (f := 1) (by decide) (by decide) dvd_cyc
  have h : f.natDegree = 4 := by unfold f; compute_degree!
  rw [h]; symm; apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
  refine ⟨by decide +kernel,?_⟩; intro i hi hp; interval_cases i <;> decide +kernel
private def vals {E : Type*} [CommRing E] (a : E) : Fin 15 → E :=
  ![1,a,a^2,a^3,1+a,a+a^2,a^2+a^3,1+a+a^3,1+a^2,a+a^3,1+a+a^2,
    a+a^2+a^3,1+a+a^2+a^3,1+a^2+a^3,1+a^3]
private lemma calc_table {E : Type*} [Field E] [CharP E 2] (a : E) (h : a ^ 4 = 1 + a) :
    ∀ i : Fin 15, a^i.val=vals a i := by
  have two : (2:E) = 0 := CharP.cast_eq_zero E 2
  intro i; induction i using Fin.induction with
  | zero => simp [vals]
  | succ i ih =>
    rw [Fin.val_succ,pow_succ,show a^i.val = vals a i.castSucc from ih]
    fin_cases i <;> simp [vals] <;> ring_nf <;> rw [h] <;> ring_nf <;> simp [two]

/-- **The powers of a primitive binary quartic root enumerate the nonzero field elements.**
Over $\mathbb F_2$ the polynomial $X^4+X+1$ is irreducible. In its root field with sixteen
elements the residue class $a$ of $X$ generates the multiplicative group. The array lists
$a^0$ through $a^{14}$ in order, in the power basis $1,a,a^2,a^3$.

Source: Robert B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
§6.4.7, p. 12, gives the irreducible polynomial and the complete table of powers. -/
public theorem binary_quartic_primitive_power_table :
    let g := (X ^ 4 + X + 1 : (ZMod 2)[X]); let a := AdjoinRoot.root g
    Irreducible g ∧ Nat.card (AdjoinRoot g) = 16 ∧ orderOf a = 15 ∧
    (∀ y : AdjoinRoot g, y ≠ 0 → ∃ i : Fin 15, a^i.val=y) ∧
    ∀ i : Fin 15, a ^ i.val = ![1,a,a^2,a^3,1+a,a+a^2,a^2+a^3,1+a+a^3,1+a^2,a+a^3,
      1+a+a^2,a+a^2+a^3,1+a+a^2+a^3,1+a^2+a^3,1+a^3] i := by
  classical
  let : Fact (Irreducible f) := ⟨irred⟩
  let : Module.Finite (ZMod 2) (AdjoinRoot f) := (powerBasis irred.ne_zero).finite
  let : CharP (AdjoinRoot f) 2 := (Algebra.charP_iff (ZMod 2) _ 2).mp inferInstance
  have two : (2 : AdjoinRoot f) = 0 := CharP.cast_eq_zero _ 2
  let a := root f
  have hc : Nat.card (AdjoinRoot f) = 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      (powerBasis irred.ne_zero).finrank, powerBasis_dim]
    have h : f.natDegree=4 := by unfold f; compute_degree!
    rw [h]; decide
  have hroot := (isRoot_root f).dvd (Polynomial.map_dvd (AdjoinRoot.of f) dvd_cyc)
  rw [map_cyclotomic] at hroot
  have hn : NeZero (15 : AdjoinRoot f) := ⟨by exact one_ne_zero⟩
  have prim : IsPrimitiveRoot a 15 := isRoot_cyclotomic_iff.mp hroot
  have he := AdjoinRoot.eval₂_root f
  change eval₂ (AdjoinRoot.of f) a (X^4+X+1) = 0 at he
  simp only [eval₂_add,eval₂_pow,eval₂_X,eval₂_one] at he
  have hr : a^4 = 1+a := by
    linear_combination (norm := ring_nf) he
    simp [two]
  refine ⟨irred,hc,prim.eq_orderOf.symm,?_,calc_table a hr⟩
  intro y hy; let : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite (AdjoinRoot f)
  have H := FiniteField.pow_card_sub_one_eq_one y hy; rw [←Nat.card_eq_fintype_card,hc] at H
  obtain ⟨i,hi,e⟩ := prim.eq_pow_of_pow_eq_one H; exact ⟨⟨i,hi⟩,e⟩

end MetaMathlibExt
