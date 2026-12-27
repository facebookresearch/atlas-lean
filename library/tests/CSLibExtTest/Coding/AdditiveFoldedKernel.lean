/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.AdditiveFoldedKernel
import Mathlib.Tactic

open Polynomial Module Cslib.CodingTheory.AdditiveFoldedKernel
open Cslib.CodingTheory.AdditiveFoldedMultiplier (forward)

namespace CSLibExtTest.Coding.AdditiveFoldedKernel

private abbrev F := ZMod 2
private noncomputable def A : Fin 2 → F[X] := ![0, 1]

private lemma eqn (f : F[X]) : rootOp A f = X * (taylor 1 f - f) := by
  simp only [rootOp, Fin.sum_univ_two]
  change 0 * ((forward F ^ 0) f) + 1 * ((forward F ^ 1) f) = _
  rw [zero_mul, one_mul, zero_add, pow_one]; rfl

private lemma card_eq (k : ℕ) : Nat.card (solutions A k) = 2 ^ finrank F (solutions A k) := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]

/-- **A binary example at and beyond the characteristic.** Over the binary field, take
$s=2$ with coefficients $A_0=0$ and $A_1=1$, so the root operator is the scaled forward
difference alone. At cutoff $k=2$ its kernel has dimension exactly one. At cutoff $k=3$ its
kernel has dimension at least two.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(f), (17.22), p. 370. The exercise asks for the
homogeneous bound in its prime-field range. Here one binary operator has dimension one at k=2
but at least two at k=3. -/
public theorem binary_cutoffs :
    let a : Fin 2 → (ZMod 2)[X] := ![0, 1]
    finrank (ZMod 2) (solutions a 2) = 1 ∧ 2 ≤ finrank (ZMod 2) (solutions a 3) := by
  change finrank F (solutions A 2) = 1 ∧ 2 ≤ finrank F (solutions A 3)
  have hA : A ≠ 0 := by
    intro h
    exact one_ne_zero (show (1 : F[X]) = 0 from congrFun h 1)
  have hi := (kernel_bound (by decide : 2 ≤ 2) A hA).1
  let I (a : F) : solutions A 2 := ⟨⟨C a, mem_degreeLT.mpr
    ((degree_C_le).trans_lt (by decide))⟩, by change rootOp A (C a) = 0; rw [eqn]; simp⟩
  have hI : Function.Injective I := fun _ _ h ↦ C_injective (congrArg (fun f ↦ f.val.val) h)
  have := Module.finite_of_finite F (M := solutions A 2)
  have hcard := Nat.card_le_card_of_injective I hI
  rw [Nat.card_zmod, card_eq] at hcard
  constructor
  · refine le_antisymm hi ?_
    by_contra! hz
    rw [Nat.lt_one_iff.mp hz, pow_zero] at hcard
    omega
  · -- Witnesses: `1` and `X ^ 2 + X` are independent shift-invariant messages.
    let P := (X ^ 2 + X : F[X])
    have hP : taylor 1 P = P := by
      simp only [P, map_add, taylor_X_pow, taylor_X, C_1, CharTwo.add_sq, one_pow]
      linear_combination CharTwo.add_self_eq_zero (1 : F[X])
    let g (u : F × F) := C u.1 + C u.2 * P
    have hdeg (u : F × F) : (g u).degree < (3 : ℕ) := by
      apply (degree_add_le ..).trans_lt (max_lt (degree_C_le.trans_lt (by decide)) ?_)
      apply (degree_mul_le ..).trans_lt
      calc (C u.2).degree + P.degree ≤ 0 + max (X ^ 2 : F[X]).degree (X : F[X]).degree :=
              add_le_add degree_C_le (degree_add_le ..)
        _ < _ := by rw [degree_X_pow, degree_X]; decide
    let J (u : F × F) : solutions A 3 := ⟨⟨g u, mem_degreeLT.mpr (hdeg u)⟩, by
      change rootOp A (g u) = 0; rw [eqn]; simp [g, hP]⟩
    have hJ : Function.Injective J := by
      intro u v h
      have he : g u = g v := congrArg (fun f ↦ f.val.val) h
      apply Prod.ext
      · simpa [g, P, coeff_C_mul] using congrArg (fun f : F[X] ↦ f.coeff 0) he
      · simpa [g, P, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] using
          congrArg (fun f : F[X] ↦ f.coeff 2) he
    have := Module.finite_of_finite F (M := solutions A 3)
    have hc := Nat.card_le_card_of_injective J hJ
    rw [Nat.card_prod, Nat.card_zmod, card_eq] at hc
    by_contra! hh
    interval_cases finrank F (solutions A 3) <;> norm_num at hc

end CSLibExtTest.Coding.AdditiveFoldedKernel
