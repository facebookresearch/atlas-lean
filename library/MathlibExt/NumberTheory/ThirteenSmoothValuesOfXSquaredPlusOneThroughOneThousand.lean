/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Thirteen-smooth values of x squared plus one through one thousand -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def ns : Fin 9 → ℕ :=
  ![1, 2, 3, 5, 7, 8, 18, 57, 239]

private def eab : Fin 9 → ℕ × ℕ × ℕ :=
  ![(1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 1), (1, 2, 0), (0, 1, 1), (0, 2, 1), (1, 3, 1),
    (1, 0, 4)]

private def sm (n : ℕ) : Bool :=
  (n ^ 2 + 1).primeFactorsList.all (fun p ↦ p ≤ 13)

private def hits : List ℕ :=
  (List.range' 1 1000).filter sm

private theorem testEq (n : ℕ) : n ^ 2 + 1 ∈ Nat.smoothNumbers 14 ↔ sm n = true := by
  rw [Nat.mem_smoothNumbers]; unfold sm; rw [List.all_eq_true]; simp only [decide_eq_true_eq];
  constructor
  · intro h p hp; have z := h.2 p hp; omega
  · intro h; refine ⟨by omega, fun p hp ↦ ?_⟩; have z := h p hp; omega

private theorem small :
    hits = [1, 2, 3, 5, 7, 8, 18, 57, 239] ∧
      hits.length = 9 ∧
        (∀ i : Fin 9,
            let z := eab i;
            z.1 ≤ 1 ∧ (ns i) ^ 2 + 1 = 2 ^ z.1 * 5 ^ z.2.1 * 13 ^ z.2.2) ∧
          239 ^ 2 + 1 = 2 * 13 ^ 4 :=
  by decide +kernel

private theorem result :
    ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → (n ^ 2 + 1 ∈ Nat.smoothNumbers 14 ↔ ∃ i : Fin 9, ns i = n) := by
  intro n l u; rw [testEq];
  have m : n ∈ List.range' 1 1000 := List.mem_range'_1.mpr ⟨l, by omega⟩
  have e : n ∈ hits ↔ sm n = true := by
    unfold hits; rw [List.mem_filter]
    exact and_iff_right m
  rw [← e, small.1];
  have cover : (List.finRange 9).map ns = [1, 2, 3, 5, 7, 8, 18, 57, 239] := by decide
  rw [← cover, List.mem_map]; simp

private theorem exclude (p : ℕ) (hp : 0 < p) (h : ∀ a : Fin p, (a.val ^ 2 + 1) % p ≠ 0)
    (n : ℕ) : ¬p ∣ n ^ 2 + 1 := by
  intro e; have q := h ⟨n % p, Nat.mod_lt _ hp⟩; apply q
  change ((n % p) ^ 2 + 1) % p = 0; rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.add_mod];
  exact Nat.mod_eq_zero_of_dvd e

private theorem excluded :
    ∀ n : ℕ, ¬(3 ∣ n ^ 2 + 1) ∧ ¬(7 ∣ n ^ 2 + 1) ∧ ¬(11 ∣ n ^ 2 + 1) ∧ ¬(4 ∣ n ^ 2 + 1) := by
  intro n;
  exact
    ⟨exclude 3 (by decide) (by decide) n, exclude 7 (by decide) (by decide) n,
      exclude 11 (by decide) (by decide) n, exclude 4 (by decide) (by decide) n⟩

/-- **Thirteen-smooth values of x squared plus one through one thousand**

For $1\le n\le1000$ the prime factors of $n^2+1$ are all at most 13 exactly for
$n=1,2,3,5,7,8,18,57,239$. The primes $3,7,11$ never divide $n^2+1$, nor does four.
In the factorization $2^e5^a13^b$, the exponents $(e,a,b)$ are respectively
$(1,0,0),(0,1,0),(1,1,0),(1,0,1),(1,2,0),(0,1,1),(0,2,1),(1,3,1),(1,0,4)$.
In particular $239^2+1=2\cdot13^4$. The classification does not extend past 1000.

Source: Andrew Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=32),
MSRI Publications 44 (2008), §4.3, p. 298, smooth polynomial values.
The bounded classification is derived here. -/
public theorem thirteen_smooth_values_of_x_squared_plus_one_through_one_thousand :
    let ns : Fin 9 → ℕ := ![1, 2, 3, 5, 7, 8, 18, 57, 239]
    let eab : Fin 9 → ℕ × ℕ × ℕ :=
      ![(1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 1), (1, 2, 0), (0, 1, 1), (0, 2, 1),
        (1, 3, 1), (1, 0, 4)]
    let sm (n : ℕ) : Bool := (n ^ 2 + 1).primeFactorsList.all (fun p ↦ p ≤ 13)
    let hits : List ℕ := (List.range' 1 1000).filter sm
    (hits = [1, 2, 3, 5, 7, 8, 18, 57, 239] ∧
        hits.length = 9 ∧
          (∀ i : Fin 9,
              let z := eab i;
              z.1 ≤ 1 ∧ (ns i) ^ 2 + 1 = 2 ^ z.1 * 5 ^ z.2.1 * 13 ^ z.2.2) ∧
            239 ^ 2 + 1 = 2 * 13 ^ 4) ∧
      (∀ n : ℕ, ¬(3 ∣ n ^ 2 + 1) ∧ ¬(7 ∣ n ^ 2 + 1) ∧ ¬(11 ∣ n ^ 2 + 1) ∧ ¬(4 ∣ n ^ 2 + 1)) ∧
        (∀ n : ℕ,
          1 ≤ n → n ≤ 1000 → (n ^ 2 + 1 ∈ Nat.smoothNumbers 14 ↔ ∃ i : Fin 9, ns i = n)) := by
  intro ns eab sm hits
  exact ⟨small, excluded, result⟩

end MetaMathlibExt
