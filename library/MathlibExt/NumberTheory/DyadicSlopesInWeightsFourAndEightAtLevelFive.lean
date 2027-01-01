/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib

/-! # Dyadic Hecke polynomials at level five -/

namespace MetaMathlibExt

open Matrix Polynomial Finset

private def B : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 1, 0; 236, -4, 1; 1202, 2, -8]

private def M : Matrix (Fin 3) (Fin 3) ℚ :=
  (1 / 26 : ℚ) • !![-114, 10, 1; 6250, -114, 25; 18000, 720, 384]

private theorem uniq (U : Matrix (Fin 3) (Fin 3) ℚ) (h : B * U = B * M) : U = M := by
  let L : Matrix (Fin 3) (Fin 3) ℚ := B⁻¹
  have e : L * B = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by norm_num [B, Matrix.det_fin_three]))
  have H := congrArg (fun A ↦ L * A) h;
  simpa only [← Matrix.mul_assoc, e, Matrix.one_mul] using H

private theorem polyM : M.charpoly = (X + 14) * (X ^ 2 - 20 * X + 24) := by
  apply Polynomial.funext; intro x
  rw [Matrix.charpoly, Matrix.det_fin_three]
  norm_num [M, Matrix.charmatrix_apply, Matrix.diagonal]; ring

private theorem equalSlopes {K : Type*} [Field K] [CharZero K] (v : K → ℚ)
    (prod : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (sum : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → v x ≠ v y → v (x + y) = min (v x) (v y))
    (x y : K) (P : x * y ≠ 0) (S : x + y ≠ 0) (hp : v (x * y) = 3) (hs : v (x + y) = 2) :
    v x = 3 / 2 ∧ v y = 3 / 2 := by
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp P
  rw [prod hx hy] at hp
  rcases lt_trichotomy (v x) (v y) with l | e | g
  · rw [sum hx hy S l.ne, min_eq_left l.le] at hs; linarith
  · constructor <;> linarith
  · rw [sum hx hy S g.ne', min_eq_right g.le] at hs; linarith

open Classical in
/-- **Dyadic Hecke slopes in weights four and eight at level five**

Write $f=q\prod_{m\ge1}(1-q^m)^4(1-q^{5m})^4$ and $E=1+240\sum_{n\ge1}\sigma_3(n)q^n$.
Use the eta-product and dimension formulas to identify $f$ and $(fE(q),fE(q^5),f^2)$ as
bases of the cusp spaces $S_4(\Gamma_0(5))$ and $S_8(\Gamma_0(5))$, respectively, as input
to the coefficient calculation. In weight four $a_2=-4$, of slope two;
the old polynomial $X^2+4X+8$ has both slopes $3/2$. In weight eight the rule
$a_n(T_2g)=a_{2n}(g)+128a_{n/2}(g)$ gives characteristic polynomial
$(X+14)(X^2-20X+24)$, with slopes $1,3/2,3/2$. The proof computes the operator from
coefficients of the three products; it does not require an eigencurve conjecture.

Source: Kevin Buzzard, [Theorems and Counterexamples concerning slopes](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/slopes_theorems_and_counterexamples.pdf#page=3),
§1, Answer 6, p. 3. The characteristic polynomials and their matrix are derived from the
level-five example. -/
public theorem dyadic_slopes_in_weights_four_and_eight_at_level_five :
    let step (k : ℕ) (f : ℕ → ℤ) (n : ℕ) := f n - if k ≤ n then f (n - k) else 0
    let eta :=
      ([1, 2, 3, 4, 5, 5, 6] : List ℕ).foldl (fun f k ↦ step k (step k (step k (step k f))))
        (fun n ↦ if n = 1 then (1 : ℤ) else 0)
    let E (n : ℕ) : ℤ := if n = 0 then 1 else 240 * (n.divisors.sum fun d ↦ (d : ℤ) ^ 3)
    let coeff (j : Fin 3) (n : ℕ) : ℤ :=
      (range (n + 1)).sum fun k ↦
        eta k *
          (if j = 0 then E (n - k)
          else if j = 1 then (if 5 ∣ n - k then E ((n - k) / 5) else 0) else eta (n - k))
    let A : Matrix (Fin 3) (Fin 3) ℚ := fun i j ↦ (coeff j (i.val + 1) : ℚ)
    let H : Matrix (Fin 3) (Fin 3) ℚ := fun i j ↦
      ((coeff j (2 * (i.val + 1)) +
            (if 2 ∣ i.val + 1 then 128 * coeff j ((i.val + 1) / 2) else 0) :
          ℤ) :
        ℚ)
    eta 2 = -4 ∧
      ∀ U : Matrix (Fin 3) (Fin 3) ℚ,
        A * U = H →
          U = (1 / 26 : ℚ) • !![-114, 10, 1; 6250, -114, 25; 18000, 720, 384] ∧
            U.charpoly = (X + 14) * (X ^ 2 - 20 * X + 24) ∧
              ∀ {K : Type*} [Field K] [CharZero K] (v : K → ℚ),
                (∀ {x y : K}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) →
                  (∀ {x y : K},
                      x ≠ 0 → y ≠ 0 → x + y ≠ 0 → v x ≠ v y → v (x + y) = min (v x) (v y)) →
                    (∀ k : ℤ, k ≠ 0 → v (k : K) = (padicValInt 2 k : ℚ)) →
                      (∀ x y : K, x + y = -4 → x * y = 8 → v x = 3 / 2 ∧ v y = 3 / 2) ∧
                        (∀ x y : K, x + y = 20 → x * y = 24 → v x = 3 / 2 ∧ v y = 3 / 2) ∧
                          v (-14) = 1 := by
  intro step eta E coeff A H
  have a : A = B := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have h : H = B * M := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  intro U eq; rw [a, h] at eq; have u := uniq U eq; rw [u]
  refine ⟨rfl, polyM, ?_⟩
  intro K inst ch v prod sum vn
  have vv (k : ℤ) (m : ℕ) (d : k ≠ 0) (h : padicValInt 2 k = m) : v (k : K) = (m : ℚ) :=
    (vn k d).trans (by rw [h])
  have v4 :=
    vv (-4) 2 (by decide)
      (by rw [padicValInt, Nat.multiplicity_eq_factorization Nat.prime_two]; decide +kernel)
  have v8 :=
    vv 8 3 (by decide)
      (by rw [padicValInt, Nat.multiplicity_eq_factorization Nat.prime_two]; decide +kernel)
  have v20 :=
    vv 20 2 (by decide)
      (by rw [padicValInt, Nat.multiplicity_eq_factorization Nat.prime_two]; decide +kernel)
  have v24 :=
    vv 24 3 (by decide)
      (by rw [padicValInt, Nat.multiplicity_eq_factorization Nat.prime_two]; decide +kernel)
  have v14 :=
    vv (-14) 1 (by decide)
      (by rw [padicValInt, Nat.multiplicity_eq_factorization Nat.prime_two]; decide +kernel)
  norm_num only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] at v4 v8 v20 v24 v14
  refine ⟨?_, ?_, v14⟩
  · intro x y a b; apply equalSlopes v @prod @sum x y <;> simp [a, b, v4, v8]
  · intro x y a b; apply equalSlopes v @prod @sum x y <;> simp [a, b, v20, v24]

end MetaMathlibExt
