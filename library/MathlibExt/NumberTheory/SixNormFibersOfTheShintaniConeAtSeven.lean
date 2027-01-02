/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Residue fibers of a real quadratic Shintani sector modulo seven
-/
namespace ShintaniNormSeven
open Finset
private abbrev V :=
  Fin 7 × Fin 7

private def norm (v : V) : Fin 7 :=
  v.1 ^ 2 + 4 * v.1 * v.2 + v.2 ^ 2

private def turn (v : V) : V :=
  (-v.2, v.1 + 4 * v.2)

private def orbit (v : V) : Finset V :=
  (univ : Finset (Fin 8)).image fun j => (turn^[j.val]) v

private lemma units (v : V) :
    (norm v = 0 ↔ v = (0, 0)) ∧
      (turn^[8]) v = v ∧
        (v ≠ (0, 0) → (orbit v).card = 8 ∧ ∀ w : V, w ∈ orbit v ↔ norm w = norm v) :=
  (by decide +kernel :
      ∀ v : V,
        (norm v = 0 ↔ v = (0, 0)) ∧
          (turn^[8]) v = v ∧
            (v ≠ (0, 0) → (orbit v).card = 8 ∧ ∀ w : V, w ∈ orbit v ↔ norm w = norm v))
    v

private def tr : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | n + 2 => 4 * tr (n + 1) - tr n

private lemma trPow {K : Type*} [CommRing K] (a b : K) (hs : a + b = 4) (hp : a * b = 1) :
    ∀ n : ℕ, (tr n : K) = a ^ n + b ^ n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tr]
  | one => simp [tr, hs]
  | more n h₀ h₁ =>
    change ((4 * tr (n + 1) - tr n : ℤ) : K) = _; push_cast; rw [h₀, h₁, ← hs]
    have h (x : K) : x * (a * b) = x := by rw [hp, mul_one]
    linear_combination h (a ^ n) + h (b ^ n)

private def bern (j : ℕ) (x : ℚ) : ℚ :=
  match j with
  | 0 => 1
  | 1 => x - 1 / 2
  | 2 => x ^ 2 - x + 1 / 6
  | 3 => x ^ 3 - 3 * x ^ 2 / 2 + x / 2
  | 4 => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30
  | 5 => x ^ 5 - 5 * x ^ 4 / 2 + 5 * x ^ 3 / 3 - x / 6
  | 6 => x ^ 6 - 3 * x ^ 5 + 5 * x ^ 4 / 2 - x ^ 2 / 2 + 1 / 42
  | _ => 0

private def bin (j a : ℕ) : ℤ :=
  if j = 0 then (-1 : ℤ) ^ a else (j - 1).choose a

private def coeff (m j k : ℕ) : ℤ :=
  ∑ a ∈ range (m + 1), bin j a * bin k (m - a) * tr ((k : ℤ) - 1 - 2 * (m - a : ℕ)).natAbs

private def value (m : ℕ) (v : V) : ℚ :=
  let x : ℚ := (if v.1 = 0 then 7 else v.1.val : ℕ) / 7
  let y : ℚ := (v.2.val : ℚ) / 7
  (m.factorial : ℚ) ^ 2 / 2 *
    ∑ j ∈ range (2 * m + 3),
      let k := 2 * m + 2 - j
      (coeff m j k : ℚ) * bern j (1 - x) * bern k (1 - y) / j.factorial / k.factorial

private def nums : Fin 3 → Fin 6 → ℤ :=
  ![![17, -1, -19, 5, -13, 11], ![152, -148, -214, 122, -22, 26],
    ![27394, -15194, -47036, 21472, -14276, 19240]]

private def den : Fin 3 → ℕ :=
  ![21, 1029, 151263]

private def total (m : Fin 3) (n : Fin 6) : ℚ :=
  ∑ v : V, if (norm v).val = n.val + 1 then value m.val v else 0

private lemma census (m : Fin 3) (n : Fin 6) : total m n = (nums m n : ℚ) / den m := by
  fin_cases m <;> fin_cases n <;> decide +kernel

/-- **Six norm fibers of a Shintani cone at seven.**
Let $\epsilon=2+\sqrt3$ and $\bar\epsilon=2-\sqrt3$. Use the half-open sector
spanned by $1,\epsilon$, including the ray through $1$ and excluding the ray
through $\epsilon$. For a residue $a+b\epsilon$ modulo seven, let $x,y$ satisfy
$7x\equiv a$, $7y\equiv b$ modulo seven, with $7x,7y$ integers and
$0<x\le1$, $0\le y<1$. Denote by $Z_{a,b}(s)$ the Shintani function of this shift:
in its domain of convergence it sums $N(x+i+(y+j)\epsilon)^{-s}$ over $i,j\ge0$.

Multiplication by $\epsilon$ has six orbits on the nonzero residues, each of size
eight. They are precisely the fibers of $a^2+4ab+b^2$. For norms one through six,
the sums of $Z_{a,b}(0)$ over each orbit have respective numerators
$17,-1,-19,5,-13,11$ over $21$. The sums at $-1$ have numerators
$152,-148,-214,122,-22,26$ over $1029$. At $-2$ they have numerators
$27394,-15194,-47036,21472,-14276,19240$ over $151263$.

The analytic input is the Shintani coefficient formula, not convergence of the
original sum at nonpositive integers. For $s=-m$ the formula uses Bernoulli
polynomials of complementary degrees $j+k=2m+2$. For either real embedding the
factor in the second variable is a power of the conjugate unit. Adding the two
embeddings replaces that power by $T_r=\epsilon^r+\bar\epsilon^r$, with
$T_0=2$, $T_1=4$, $T_{r+2}=4T_{r+1}-T_r$ and $T_{-r}=T_r$.

Source: Samit Dasgupta and Matthew Greenberg, [The Rank One Abelian Stark Conjecture](https://swc-math.github.io/aws/2011/2011DasguptaGreenbergNotes.pdf#page=33),
§3.4, Proposition 3.7 and eq. (3.22), p. 31; Theorem 3.9 and Corollary 3.13,
pp. 32–33; Example 3.16, p. 36. The sector and coefficient formula are inputs.
The residue orbits and eighteen normalized special-value sums are derived here. -/
public theorem six_norm_fibers_of_the_shintani_cone_at_seven :
    let V := Fin 7 × Fin 7
    let N (v : V) : Fin 7 := v.1 ^ 2 + 4 * v.1 * v.2 + v.2 ^ 2
    let T (v : V) : V := (-v.2, v.1 + 4 * v.2)
    (∀ v : V,
        (N v = 0 ↔ v = (0, 0)) ∧
          (T^[8]) v = v ∧
            (v ≠ (0, 0) →
              let o := (univ : Finset (Fin 8)).image fun j => (T^[j.val]) v
              o.card = 8 ∧ ∀ w : V, w ∈ o ↔ N w = N v)) ∧
      ∃ trace : ℕ → ℤ,
        (∀ a b : ℝ, a + b = 4 → a * b = 1 → ∀ n : ℕ, (trace n : ℝ) = a ^ n + b ^ n) ∧
          trace 0 = 2 ∧
            trace 1 = 4 ∧
              (∀ n, trace (n + 2) = 4 * trace (n + 1) - trace n) ∧
                let B (j : ℕ) (x : ℚ) : ℚ :=
                  match j with
                  | 0 => 1
                  | 1 => x - 1 / 2
                  | 2 => x ^ 2 - x + 1 / 6
                  | 3 => x ^ 3 - 3 * x ^ 2 / 2 + x / 2
                  | 4 => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30
                  | 5 => x ^ 5 - 5 * x ^ 4 / 2 + 5 * x ^ 3 / 3 - x / 6
                  | 6 => x ^ 6 - 3 * x ^ 5 + 5 * x ^ 4 / 2 - x ^ 2 / 2 + 1 / 42
                  | _ => 0
                let c (j a : ℕ) : ℤ := if j = 0 then (-1 : ℤ) ^ a else (j - 1).choose a
                let Z (m : ℕ) (v : V) : ℚ :=
                  let x : ℚ := ((if v.1 = 0 then 7 else v.1.val : ℕ) : ℚ) / 7
                  let y : ℚ := (v.2.val : ℚ) / 7
                  (m.factorial : ℚ) ^ 2 / 2 *
                    ∑ j ∈ range (2 * m + 3),
                      let k := 2 * m + 2 - j
                      let b :=
                        ∑ a ∈ range (m + 1),
                          c j a * c k (m - a) *
                            trace ((k : ℤ) - 1 - 2 * (m - a : ℕ)).natAbs
                      (b : ℚ) * B j (1 - x) * B k (1 - y) / j.factorial / k.factorial
                ∀ m : Fin 3,
                  ∀ n : Fin 6,
                    (∑ v : V, if (N v).val = n.val + 1 then Z m.val v else 0) =
                      ((![![17, -1, -19, 5, -13, 11], ![152, -148, -214, 122, -22, 26],
                                ![27394, -15194, -47036, 21472, -14276, 19240]]
                              m n :
                            ℤ) :
                          ℚ) /
                        ((![21, 1029, 151263] m : ℕ) : ℚ) := by
  intro V N T
  exact ⟨units, tr, fun a b hs hp => trPow a b hs hp, rfl, rfl, fun _ => rfl, census⟩


end ShintaniNormSeven
