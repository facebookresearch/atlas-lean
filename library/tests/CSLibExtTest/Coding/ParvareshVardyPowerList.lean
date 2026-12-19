/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ParvareshVardyPowerList
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic

open Cslib.CodingTheory.ParvareshVardy Polynomial AdjoinRoot Finset

namespace CSLibExtTest.Coding.ParvareshVardyPowerList

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev F := ZMod 3

/-- **Sharp three-message reduced list over the ternary quadratic extension.** Let $h=m=2$
and $E=Y^2+1$ over the three-element field. The second correlated coordinate of $f=Y$ is
$-1$ after reduction. The box coefficients in digit order $(-1,1,-1,1)$ compress to
$(Z-1)(Z^2+1)$. The three messages $1,Y,-Y$ satisfy the reduced relation, attaining $2^2-1$.
This is the reduced-relation list, not three words agreeing everywhere with one received word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, Construction 5.21 and Theorem 5.22, pp. 145–147; the ternary quadratic example attaining
three roots is computed here for the reduced relation, not a received-word list. -/
public theorem ternary_list :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let E := X ^ 2 - C (-1 : ZMod 3)
    let c : Fin 4 → (ZMod 3)[X] := ![-1,1,-1,1]
    let A (b : Fin 2 → Fin 2) := c (finFunctionFinEquiv b)
    let S : Finset (ZMod 3)[X] := {1, X, -X}
    Irreducible E ∧ coord E X 2 1 = -1 ∧
      compressed E A = (X - 1) * (X ^ 2 + 1) ∧ S.card = 3 ∧
      ∀ f ∈ S, f.degree < E.degree ∧ E ∣ substitute E f A := by
  classical
  intro _ E c A S
  have hm : E.Monic := monic_X_pow_sub_C _ (by decide)
  have hi : Irreducible E := irreducible_X_pow_sub_C_of_prime (by decide) (by decide)
  have hd : E.degree = 2 := degree_X_pow_sub_C (by decide : 0 < 2) _
  have hc : coord E X 2 1 = -1 := by
    change X ^ (2^1) %ₘ E = -1
    rw [pow_one]
    have h := modByMonic_eq_of_dvd_sub (p₁ := X^2) (p₂ := -1) hm (by simp [E])
    rw [h, modByMonic_eq_self_iff hm]; simp [hd]
  have hq : compressed E A = (X - 1) * (X ^ 2 + 1) := by
    change (∑ b : Fin 2 → Fin 2, (fun j : Fin 4 ↦ monomial j.val (mk E (c j)))
      (finFunctionFinEquiv b)) = _
    rw [(finFunctionFinEquiv (n := 2) (m := 2)).sum_comp
      (fun j : Fin 4 ↦ monomial j.val (mk E (c j)))]
    change (∑ i : Fin 4, monomial i.val (mk E (c i))) = _
    rw [Fin.sum_univ_four]
    simp [c, ← C_mul_X_pow_eq_monomial]; ring
  have hx : mk E X ^ 2 + 1 = 0 := by
    have h := mk_self (f := E)
    change mk E (X ^ 2 - C (-1)) = 0 at h
    simpa only [map_add, map_sub, map_pow, C_neg, C_1, map_neg, map_one, sub_neg_eq_add] using h
  have hnx : (X : F[X]) ≠ -X := by
    intro he
    have h := congrArg (fun p : F[X] ↦ p.coeff 1) he
    simp only [coeff_X_one, coeff_neg] at h
    exact (by decide : (1 : F) ≠ -1) h
  have hone : (1 : F[X]) ≠ X := by
    intro he; have h := congrArg natDegree he; simp at h
  have hneg : (1 : F[X]) ≠ -X := by
    intro he; have h := congrArg natDegree he; simp at h
  refine ⟨hi, hc, hq, by simp [S, hnx, hone, hneg], ?_⟩
  intro f hf
  simp only [S, mem_insert, mem_singleton] at hf
  constructor
  · rcases hf with rfl | rfl | rfl <;> simp [hd]
  · rw [← mk_eq_zero, ← eval_compressed, hq, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one]
    rw [mk_X] at hx
    rcases hf with rfl | rfl | rfl <;> simp [hx]

-- Without the digit bound: Z₀² and Z₁ are different monomials before substitution, but
-- both have exponent position two under the binary powering substitution.
example : let P : MvPolynomial (Fin 2) F := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
    P ≠ 0 ∧ MvPolynomial.aeval (![X, X ^ 2] : Fin 2 → F[X]) P = 0 := by
  intro P
  constructor
  · intro he
    have h := congrArg (MvPolynomial.eval (![0,1] : Fin 2 → F)) he
    simp [P] at h
  · simp [P]

end CSLibExtTest.Coding.ParvareshVardyPowerList
