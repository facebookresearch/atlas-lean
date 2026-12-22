/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CyclicPerturbationDistance
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

noncomputable section

open Polynomial Module

namespace CycDistExamples

private abbrev Cyclic {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : End K V) :=
  ∃ v : V, ∀ x : V, ∃ p : K[X], aeval S p v = x

private abbrev Conclusion {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : End K V) (r : ℕ) :=
  (∀ S : End K V, Cyclic S → r ≤ finrank K (LinearMap.range (S - T))) ∧
    ∃ S : End K V, Cyclic S ∧ S.charpoly = T.charpoly ∧ finrank K (LinearMap.range (S - T)) = r

private abbrev q : ℚ[X] := X ^ 2 + C 1

private lemma q_monic : q.Monic := monic_X_pow_add_C 1 (by decide)

private lemma q_degree : q.natDegree = 2 := natDegree_X_pow_add_C

example : ¬ q.Splits := by
  intro h
  obtain ⟨a, ha⟩ := h.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [q_degree]; decide))
  simp [q] at ha
  nlinarith [sq_nonneg a]

private abbrev Block := ℚ[X] ⧸ Ideal.span ({q} : Set ℚ[X])

local instance instFiniteDimensionalBlock : FiniteDimensional ℚ Block := q_monic.finite_quotient

/-- Componentwise multiplication by the residue class of `X`. -/
private def mulX (n : ℕ) : End ℚ (Fin n → Block) := Algebra.lsmul ℚ ℚ (Fin n → Block) (X : ℚ[X])

example (n : ℕ) (v : Fin n → Block) (i : Fin n) :
    mulX n v i = Ideal.Quotient.mk _ X * v i := rfl

private def presentation (n : ℕ) :
    Module.AEval' (mulX n) ≃ₗ[ℚ[X]] (Fin n → Block) :=
  LinearEquiv.ofAEval (mulX n) (LinearEquiv.refl ℚ _) (fun _ ↦ rfl)

example : finrank ℚ (Fin 3 → Block) = 6 := by
  rw [Module.finrank_pi_fintype]
  simp [Block, finrank_quotient_span_eq_natDegree (f := q)]

private lemma repeat_q (r : ℕ) : Conclusion (mulX (r + 1)) r :=
  End.cyclic_perturbation_rank_of_invariantFactors (mulX (r + 1)) (fun _ ↦ q) (fun _ ↦ q_monic)
    (fun _ ↦ by rw [q_degree]; decide) (fun _ _ _ ↦ dvd_refl q) (presentation (r + 1))

-- The minimum distance is two, even if the minimizing cyclic operator must preserve charpoly.
example : Conclusion (mulX 3) 2 := repeat_q 2

-- With one block the witness of distance zero is the original map.
example : Cyclic (mulX 1) ∧ finrank ℚ (LinearMap.range (mulX 1 - mulX 1)) = 0 := by
  obtain ⟨S, hcyc, _, hr⟩ := (repeat_q 0).2
  have heq : S = mulX 1 :=
    sub_eq_zero.mp (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr))
  exact ⟨heq ▸ hcyc, by simp⟩

-- Distinct invariant factors over a finite field: X divides X². One link suffices.
private abbrev modTwoFactor (i : Fin 2) : (ZMod 2)[X] := X ^ (i.val + 1)
private abbrev modTwoBlock (i : Fin 2) := (ZMod 2)[X] ⧸ Ideal.span {modTwoFactor i}

local instance instFiniteDimensionalModTwoBlock (i : Fin 2) :
    FiniteDimensional (ZMod 2) (modTwoBlock i) :=
  (monic_X_pow (R := ZMod 2) _).finite_quotient

private def modTwoShift : End (ZMod 2) (∀ i, modTwoBlock i) :=
  Algebra.lsmul (ZMod 2) (ZMod 2) (∀ i, modTwoBlock i) (X : (ZMod 2)[X])

example : Conclusion modTwoShift 1 := by
  apply End.cyclic_perturbation_rank_of_invariantFactors modTwoShift modTwoFactor
  · exact fun i => monic_X_pow _
  · intro i; simp [modTwoFactor]
  · intro i j hij; exact pow_dvd_pow _ (Nat.add_le_add_right hij 1)
  · exact LinearEquiv.ofAEval modTwoShift (LinearEquiv.refl (ZMod 2) _) (fun _ => rfl)

end CycDistExamples
