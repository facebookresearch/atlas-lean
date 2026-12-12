/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

open MvPolynomial
open Cslib.Logic.Nullstellensatz Cslib.Logic.LegacyPL

namespace Cslib.Logic.NullstellensatzTest

private noncomputable abbrev x : MvPolynomial (Fin 1) ℚ := X 0

private theorem univ_two : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide

private noncomputable def inputs (j : Fin 2) : MvPolynomial (Fin 1) ℚ :=
  if j = 0 then 1 - x else x

private theorem product_cancel : (1 + x) * (1 - x) = 1 - x ^ 2 := by ring

private noncomputable def certificate : Refutation inputs where
  equationMultiplier j := if j = 0 then 1 + x else 1
  booleanMultiplier _ := 1
  identity := by
    rw [univ_two]
    simp [inputs, booleanAxiom, product_cancel]

private theorem support_const_add (k : ℕ) (hk : k ≠ 0) (a : ℚ) (ha : a ≠ 0) :
    (1 + C a * x ^ k).support = {0, Finsupp.single 0 k} := by
  classical
  have hn : (Finsupp.single (0 : Fin 1) k : Fin 1 →₀ ℕ) ≠ 0 := by
    intro h
    exact hk (by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h)
  ext m
  by_cases h0 : (0 : Fin 1 →₀ ℕ) = m <;> by_cases h1 : Finsupp.single (0 : Fin 1) k = m <;>
    simp_all [mem_support_iff, AddMonoidAlgebra.coeff_add, coeff_one, coeff_C_mul,
      coeff_X_pow, eq_comm]

private theorem support_one_add : (1 + x).support = {0, Finsupp.single 0 1} := by
  simpa using support_const_add 1 one_ne_zero 1 one_ne_zero

private theorem support_one_sub (k : ℕ) (hk : k ≠ 0) :
    (1 - x ^ k).support = {0, Finsupp.single 0 k} := by
  simpa [sub_eq_add_neg] using support_const_add k hk (-1) (neg_ne_zero.mpr one_ne_zero)

private theorem degree_one_sub (k : ℕ) (hk : k ≠ 0) : (1 - x ^ k).totalDegree = k := by
  rw [totalDegree, support_one_sub k hk]
  simp [Finset.sup_insert, Finsupp.sum_single_index]

private theorem two_exponents_card :
    ({0, Finsupp.single (0 : Fin 1) 1} : Finset (Fin 1 →₀ ℕ)).card = 2 := by
  have hn : (0 : Fin 1 →₀ ℕ) ∉ ({Finsupp.single (0 : Fin 1) 1} : Finset (Fin 1 →₀ ℕ)) := by
    rw [Finset.mem_singleton]
    intro h
    have h0 := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
    simp at h0
  rw [Finset.card_insert_of_notMem hn, Finset.card_singleton]

private theorem two_term_cards : (1 + x).support.card = 2 ∧ (1 - x).support.card = 2 := by
  refine ⟨?_, ?_⟩
  · rw [support_one_add]
    exact two_exponents_card
  · rw [← pow_one x, support_one_sub 1 one_ne_zero]
    exact two_exponents_card

-- The first product expands to two monomials, but contributes four pairs to the size.
-- The Boolean term contributes two further pairs before passing to the quotient.
example : certificate.size = 7 := by
  obtain ⟨ha, hs⟩ := two_term_cards
  simp [Refutation.size, certificate, inputs, univ_two, ha, hs, support_one, support_X]

example : certificate.degree = 2 := by
  have hb : (booleanAxiom ℚ (0 : Fin 1)).totalDegree = 2 := by
    apply le_antisymm
    · exact (totalDegree_sub _ _).trans (by simp)
    · have hm : Finsupp.single (0 : Fin 1) 2 ∈ (booleanAxiom ℚ (0 : Fin 1)).support := by
        rw [mem_support_iff]
        norm_num [booleanAxiom, AddMonoidAlgebra.coeff_sub, coeff_single_X_pow]
      simpa [Finsupp.sum_single_index] using le_totalDegree hm
  simp [Refutation.degree, certificate, inputs, univ_two, product_cancel, degree_one_sub, hb]

example : certificate.toMultilinear.size = 5 := by
  obtain ⟨ha, hs⟩ := two_term_cards
  simp [MultilinearRefutation.size, Refutation.toMultilinear, certificate, inputs, univ_two,
    ha, hs, support_one, support_X]

example : certificate.toMultilinear.degree = 1 := by
  have hs : (1 - x).totalDegree = 1 := by
    simpa using degree_one_sub 1 one_ne_zero
  have hm : multilinearize (x ^ 2) = x := multilinearize_X_pow_succ 0 1
  simp [MultilinearRefutation.degree, Refutation.toMultilinear, certificate, inputs, univ_two,
    product_cancel, hm, hs]

example : ¬ Nonempty (Refutation (fun j : Fin 0 => (Fin.elim0 j : MvPolynomial (Fin 1) ℚ))) := by
  rintro ⟨r⟩
  exact r.sound (fun _ => false) (fun j => Fin.elim0 j)

example : Nonempty (Refutation (fun _ : Fin 1 =>
    X (0 : Fin 1) ^ 2 - X 0 - (1 : MvPolynomial (Fin 1) ℚ))) := by
  apply exists_refutation
  rintro ⟨ρ, h⟩
  have e := h 0
  cases b : ρ 0 <;> simp [bit, b] at e

example (ρ : Fin 1 → Bool) :
    eval (fun i => bit ℚ (ρ i))
      (CNFClause.nullstellensatzPolynomial ℚ (fun _ => (0 : Fin 1)) [(3, true), (8, false)])
      = 0 := by
  rw [CNFClause.eval_nullstellensatzPolynomial_eq_zero_iff]
  cases ρ 0 <;> simp

-- Identifying the variables 3 and 8 gives contradictory equations, but the original
-- CNF is satisfiable. This example tests the relabeling caveat, not CNF unsatisfiability.
example : CNFSat [[(3, true)], [(8, false)]] := by
  rw [cnfSat_iff_exists_satisfies]
  exact ⟨fun n => n == 3, by simp⟩

example : Nonempty (Refutation
    (CNF.nullstellensatzEquations ℚ (fun _ => (0 : Fin 1)) [[(3, true)], [(8, false)]])) := by
  rw [CNF.nonempty_nullstellensatzRefutation_iff]
  rintro ⟨ρ, h⟩
  have htrue := h [(3, true)] (by simp)
  have hfalse := h [(8, false)] (by simp)
  simp [Function.comp_def] at htrue hfalse
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

private def contradictory : CNF := [[(3, true)], [(3, false)], [(8, true)]]

-- The label function is not globally injective, but distinguishes 3 and 8.
private def sparseLabel (n : ℕ) : Fin 2 := if n = 8 then 1 else 0

private theorem sparseLabel_injOn : Set.InjOn sparseLabel (↑contradictory.vars : Set ℕ) := by
  have hv : contradictory.vars = {3, 8} := by decide
  intro x hx y hy heq
  change x ∈ contradictory.vars at hx
  change y ∈ contradictory.vars at hy
  simp only [hv, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [sparseLabel]

example : Nonempty (Refutation (contradictory.nullstellensatzEquations ℚ sparseLabel)) := by
  rw [CNF.nonempty_nullstellensatzRefutation_iff_not_cnfSat ℚ _ _ sparseLabel_injOn,
    cnfSat_iff_exists_satisfies]
  rintro ⟨ρ, h⟩
  have htrue := h [(3, true)] (by simp [contradictory])
  have hfalse := h [(3, false)] (by simp [contradictory])
  simp at htrue hfalse
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

end Cslib.Logic.NullstellensatzTest
