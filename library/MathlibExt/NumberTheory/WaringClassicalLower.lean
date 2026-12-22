/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp witness for the classical lower bound in Waring's problem

Just below a multiple of $2^k$ and below $3^k$, only the bases zero, one and two are possible.
Taking as many twos as possible minimizes the number of summands. Zeros allow padding.

## References

* R. C. Vaughan and T. D. Wooley, *Waring's Problem: A Survey*, §1, pp. 1–2,
  <https://personal.science.psu.edu/rcv4/personal/Publications/vaughan.pdf>.
* M. Waldschmidt, *Two Indo–French achievements*, CEFIPRA seminar, 17 May 2013, slides 5, 7,
  <https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/CEFIPRA17052013VI.pdf>.
-/

namespace Nat

open Finset

/-- **Classical Waring witness.** For $k\ge2$ put $A=2^k$ and $Q=\lfloor(3/2)^k\rfloor$.
The smallest number of nonnegative $k$th powers summing to $AQ-1$ is $A+Q-2$.

Source: R. C. Vaughan and T. D. Wooley, *Waring's Problem: A Survey*, §1, pp. 1–2,
<https://personal.science.psu.edu/rcv4/personal/Publications/vaughan.pdf>; the witness and its exact minimal count for every $k\ge2$ are derived here by the classical argument shown for $k=4,6$ in Waldschmidt's slides. -/
public theorem isLeast_waring_witness (k : ℕ) (hk : 2 ≤ k) :
    let A := 2 ^ k
    let Q := 3 ^ k / A
    IsLeast {s : ℕ | ∃ x : Fin s → ℕ, ∑ i, (x i) ^ k = A * Q - 1} (A + Q - 2) := by
  let A := 2 ^ k
  let Q := 3 ^ k / A
  have hA : 0 < A := pow_pos (by decide) _
  have hQ : 0 < Q := Nat.div_pos (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _) hA
  have hB : A * Q ≤ 3 ^ k := Nat.mul_div_le _ _
  change IsLeast {s : ℕ | ∃ x : Fin s → ℕ, ∑ i, (x i) ^ k = A * Q - 1} (A + Q - 2)
  let a := A - 1
  let q := Q - 1
  have h1 : a + 1 = A := by dsimp [a]; omega
  have h2 : q + 1 = Q := by dsimp [q]; omega
  have hs : A + Q - 2 = a + q := by omega
  have hw : A * Q - 1 = a + A * q := by rw [← h2, Nat.mul_succ]; omega
  rw [hs]; constructor
  · refine ⟨Fin.append (fun _ : Fin a ↦ 1) (fun _ : Fin q ↦ 2), ?_⟩
    rw [Fin.sum_univ_add]; simp [hw, A, mul_comm]
  · rintro s ⟨x,hx⟩
    let C := (univ.filter (fun i : Fin s ↦ x i = 2)).card
    have hd (i : Fin s) : x i ≤ 2 := by
      have hi := single_le_sum (f := fun j : Fin s ↦ x j ^ k) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      rw [hx] at hi; by_contra! h
      have H := Nat.pow_le_pow_left (show 3 ≤ x i by omega) k
      have := Nat.mul_pos hA hQ; omega
    have hlow : A * C ≤ A * Q - 1 := by
      rw [← hx]; change A * ((univ.filter _).card) ≤ _
      calc _ = ∑ i : Fin s, if x i = 2 then A else 0 := by rw [← sum_filter]; simp [mul_comm]
           _ ≤ _ := sum_le_sum (fun i _ ↦ by split <;> simp_all [A])
    have hC : C ≤ q := by
      by_contra! h; have hh := Nat.mul_le_mul_left A (show Q ≤ C by omega)
      have := Nat.mul_pos hA hQ; omega
    have hu : A * Q - 1 ≤ s + a*C := by
      rw [← hx]
      calc _ ≤ ∑ i : Fin s, (1 + if x i = 2 then a else 0) := by
             apply sum_le_sum; intro i _; have := hd i
             by_cases he : x i = 2
             · rw [he]; change A ≤ 1 + a; omega
             · rcases (show x i = 0 ∨ x i = 1 by omega) with he | he <;>
                 simp [he, Nat.zero_pow (by omega : 0 < k)]
           _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [C,mul_comm]
    have HH := Nat.mul_le_mul_left a hC
    rw [hw] at hu
    nlinarith only [hu, HH, congrArg (· * q) h1]

/-- **A lower bound for any universal Waring bound.** If $s$ nonnegative $k$th powers suffice
for every natural number, then $s\ge2^k+\lfloor(3/2)^k\rfloor-2$ for $k\ge2$.

Source: R. C. Vaughan and T. D. Wooley, *Waring's Problem: A Survey*, §1, pp. 1–2,
<https://personal.science.psu.edu/rcv4/personal/Publications/vaughan.pdf>; lower bound only. -/
public theorem waring_lower_bound {k s : ℕ} (hk : 2 ≤ k)
    (h : ∀ n : ℕ, ∃ x : Fin s → ℕ, ∑ i, (x i) ^ k = n) :
    2 ^ k + 3 ^ k / 2 ^ k - 2 ≤ s := (isLeast_waring_witness k hk).2 (h _)

/-- **Seventy-nine requires nineteen fourth powers.** Nineteen is the minimum number of
nonnegative biquadrates summing to $79$.

Source: M. Waldschmidt, *Two Indo–French achievements*, CEFIPRA seminar, 17 May 2013, slide 5,
<https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/CEFIPRA17052013VI.pdf>. -/
public theorem isLeast_fourth_powers_79 :
    IsLeast {s : ℕ | ∃ x : Fin s → ℕ, ∑ i, (x i) ^ 4 = 79} 19 :=
  isLeast_waring_witness 4 (by decide)

end Nat
