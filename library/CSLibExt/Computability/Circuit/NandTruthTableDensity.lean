/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Counting
import Cslib.Computability.Circuit.Finite
import MathlibExt.Complexity.ShannonCounting

/-!
# A finite density bound for small NAND circuits

**Count functions, not programs.** Sampling a truth table uniformly gives every Boolean function
one outcome. CSLib bounds the number of distinct functions realized within a gate budget,
including the choice of an output from among the inputs and computed wires. The proof below
specializes that bound to one binary operation and keeps track of the exponents explicitly.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
S. Arora and B. Barak, *Computational
Complexity: A Modern Approach*, 8 January 2007 draft, Theorem 6.15 and Remark 6.16, p. 107,
<https://theory.cs.princeton.edu/complexity/book.pdf>, compare a circuit count with the number of
Boolean functions and interpret the ratio for a uniform function. The finite bound for binary
NAND circuits is proved here.
-/

public section

namespace Cslib.Circuits

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => ((fun _ x => !(x 0 && x 1)) : Interpretation Nand Bool)

/-- **Uniform tables rarely admit short NAND programs.** Put $s=\lfloor 2^n/(1000n)\rfloor$.
For $n>1000$, multiplying the number of truth tables realizable within $s$ NAND gates by
$2^{100}$ gives at most the cardinality of the entire table space. Thus the event has probability
at most $2^{-100}$ under uniform sampling. Size counts binary NAND operations; designating an
input or gate wire as output is free.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
S. Arora and B. Barak, *Computational
Complexity: A Modern Approach*, 8 January 2007 draft, Theorem 6.15 and Remark 6.16, p. 107,
<https://theory.cs.princeton.edu/complexity/book.pdf>, give the circuit-counting argument and its
random-function interpretation. The bound $2^{-100}$ for the stated width and NAND gate budget
is proved here by counting functions realizable with two ordered gate inputs and a free output
choice. -/
theorem nand_truth_table_density_le (n : ℕ) (hn : 1000 < n) :
    2 ^ 100 * (computableFunctions evalNand n (2 ^ n / (1000 * n))).ncard ≤
      Fintype.card ((Fin n → Bool) → Bool) := by
  let s := 2 ^ n / (1000 * n)
  have hbudget : 1000 * (n * s) ≤ 2 ^ n := by
    simpa only [s, ← Nat.mul_assoc, Nat.mul_comm (1000 * n)] using
      Nat.div_mul_le_self (2 ^ n) (1000 * n)
  have hs : s ≤ 2 ^ n := Nat.div_le_self _ _
  have hw : n + s + 1 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]
    have := n.lt_two_pow_self
    omega
  -- Two ordered arguments per NAND. The factor for choosing an operation symbol is one.
  let B := 2 ^ (3 * n)
  have hB : s ≤ B := hs.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hlines (g : ℕ) (hg : g ≤ s) : Nat.card (Line Nand n g) ≤ B := calc
    _ ≤ (n + g + 1) ^ 2 := by
      simpa using Line.card_le (σ := Nand) n g 2 (fun _ => le_rfl)
    _ ≤ (2 ^ (n + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ B := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  -- CSLib's count is sharper by a factorial; the coarser bound suffices for these constants.
  have hc := card_computableFunctions_mul_factorial_le evalNand n s B hB hlines
  have hc' := (Nat.le_mul_of_pos_right _ (Nat.factorial_pos s)).trans hc
  -- Reserve enough exponent bits for the gate count, the output wire, and the density factor.
  have hroom (k : ℕ) (hk : 6 ≤ k) : 8 * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  rw [MathlibExt.Complexity.ShannonCounting.card_bool_functions]
  calc
    _ ≤ 2 ^ 100 * ((s + 1) * B ^ s * (n + s)) := Nat.mul_le_mul_left _ hc'
    _ ≤ 2 ^ 100 * (2 ^ (n + 1) * B ^ s * 2 ^ (n + 1)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega))
    _ = 2 ^ (100 + ((n + 1 + 3 * n * s) + (n + 1))) := by simp only [B, pow_add, pow_mul]
    _ ≤ 2 ^ (2 ^ n) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.mul_assoc]
      have := hroom n (by omega)
      omega

end Cslib.Circuits
