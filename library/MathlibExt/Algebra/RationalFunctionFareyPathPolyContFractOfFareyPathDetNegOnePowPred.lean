/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.ContinuedFractions.RationalFunctionFareyPath
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Farey paths of polynomials with alternating determinants starting at 1

We prove `MetaMathlibExt.polyContFract_of_farey_path_det_neg_one_pow_pred`, the convergent
formula for Farey paths with increasing denominator degrees and adjacent determinants
$(-1)^{i-1}$.

Source: Tuangrat Chaichana, Arlisa Janjing and Teeraphong Phongpattanacharoen,
*An Interpretation of Continued Fractions and Farey Graphs in the Field of
Rational Functions*, INTEGERS 26 (2026), Article A3, Corollary 1.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

variable {F : Type*} [Field F]

/-- **Farey paths of polynomials with alternating determinants starting at 1.** Let $F$ be a
field, let $n \in \mathbb{N}$, and let $u_i, v_i \in F[X]$ for $i \ge 0$. Suppose that $v_0 = 1$
and that for $1 \le i \le n$ we have $\deg v_{i-1} < \deg v_i$ and
$u_i v_{i-1} - u_{i-1} v_i = (-1)^{i-1}$. Let $a_0, a_1, \ldots \in F[X]$ satisfy $a_0 = u_0$,
$a_1 = v_1$ if $n \ge 1$, and $a_i = (-1)^i (u_i v_{i-2} - u_{i-2} v_i)$ for $2 \le i \le n$.
Then $a_i$ is nonconstant for $1 \le i \le n$, and for every $i \le n$ the numerator $A_i$ and
denominator $B_i$ of the $i$th convergent of the continued fraction $[a_0; a_1, \ldots, a_n]$
over $F(X)$ are $A_i = u_i$ and $B_i = v_i$.

The paper presents the corollaries for $\mathbb{F}_2$ and $\mathbb{F}_3$; its Corollary 1 is the
special case of this statement for those fields.

Source: Tuangrat Chaichana, Arlisa Janjing and Teeraphong Phongpattanacharoen,
*An Interpretation of Continued Fractions and Farey Graphs in the Field of
Rational Functions*, INTEGERS 26 (2026), Article A3, Corollary 1. -/
public theorem polyContFract_of_farey_path_det_neg_one_pow_pred
    (u v : ℕ → F[X]) (n : ℕ) (hv0 : v 0 = 1)
    (hdeg : ∀ i, 1 ≤ i → i ≤ n → (v (i - 1)).degree < (v i).degree)
    (hdet : ∀ i, 1 ≤ i → i ≤ n → u i * v (i - 1) - u (i - 1) * v i = C ((-1) ^ (i - 1)))
    (a : ℕ → F[X]) (ha0 : a 0 = u 0) (ha1 : 1 ≤ n → a 1 = v 1)
    (ha : ∀ i, 2 ≤ i → i ≤ n → a i = C ((-1) ^ i) * (u i * v (i - 2) - u (i - 2) * v i)) :
    (∀ i, 1 ≤ i → i ≤ n → 0 < (a i).natDegree) ∧
      ∀ i ≤ n, (polyContFract a n).nums i = algebraMap F[X] (RatFunc F) (u i) ∧
        (polyContFract a n).dens i = algebraMap F[X] (RatFunc F) (v i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun i hi hin => by omega, ?_⟩
    simp [polyContFract_h, ha0, hv0]
  specialize ha1 hn
  -- Negating every other pair reverses adjacent determinants but preserves two-step ones.
  let twist (w : ℕ → F[X]) (i : ℕ) := C ((-1 : F) ^ i) * w i
  have hsq (i : ℕ) : C ((-1 : F) ^ i) * C ((-1 : F) ^ i) = 1 := by
    rw [← map_mul, ← mul_pow, neg_mul_neg, one_mul, one_pow, map_one]
  have hfactor (i j : ℕ) : twist u i * twist v j - twist u j * twist v i =
      C ((-1 : F) ^ i) * C ((-1 : F) ^ j) * (u i * v j - u j * v i) := by
    unfold twist
    ring
  refine (polyContFract_of_farey_path_det_neg_one_pow (twist u) (twist v) n
    (by simp [twist, hv0]) ?_ ?_ a (by simp [twist, ha0]) (by simp [twist, ha1]) ?_).imp id ?_
  · intro i hi hin
    have hd (j : ℕ) : (twist v j).degree = (v j).degree :=
      degree_C_mul_of_isUnit (isUnit_neg_one.pow j) _
    simpa only [hd] using hdeg i hi hin
  · intro i hi hin
    rw [hfactor, hdet i hi hin, mul_assoc, hsq, mul_one]
  · intro i hi hin
    have heven : Even (i + (i - 2)) := ⟨i - 1, by omega⟩
    rw [hfactor, ← map_mul, ← pow_add, heven.neg_one_pow, map_one, one_mul, ha i hi hin]
  · intro hconv i hi
    simpa only [twist, ← mul_assoc, hsq, one_mul] using hconv i hi

end

end MetaMathlibExt
