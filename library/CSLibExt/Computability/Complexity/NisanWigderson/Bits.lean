/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Log

/-!
# Binary digits for the Nisan–Wigderson modules

Basic facts about the two conversions of `CSLibExt.Computability.Complexity.NisanWigderson.Defs`
between numbers and bit lists, least significant bit first:

* `bitsToNat`: digit $k$ of the number of a bit list is entry $k$ of the list
  (`testBit_bitsToNat`), and the number of a list of length $k$ is below $2^k$ (`bitsToNat_lt`);
* `natBits`: the low bits of a number have the requested length, read back to the number of an
  assignment (`natBits_bitsToNat`), so that a truth table reads back to its function
  (`ofTable_truthTable`), and behave as a binary counter: those of $0$ are all zero,
  those of $2^\ell - 1$ all one, and from $i$ to $i + 1 < 2^\ell$ a block of ones followed by a zero
  becomes a block of zeros followed by a one (`natBits_succ_eq`);
* `blockFromMask`: the block of a mask has as many elements as the mask has true low bits
  (`card_blockFromMask`).

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
  (§1.1.1)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson

open Cslib.NisanWigdersonDesign

set_option autoImplicit false

/-! ### The number of a bit list -/

/-- **Number of a cons.** The number of $b :: l$ is $b + 2 \cdot$ (the number of $l$), reading $b$
as $0$ or $1$. -/
theorem bitsToNat_cons (b : Bool) (l : List Bool) :
    bitsToNat (b :: l) = (if b then 1 else 0) + 2 * bitsToNat l := rfl

/-- **Digits of the number of a bit list.** Digit $k$ of the number with binary digits
$b_0, b_1, \dots$ (least significant first) is $b_k$, and false beyond the end of the list. -/
theorem testBit_bitsToNat (l : List Bool) (k : ℕ) :
    (bitsToNat l).testBit k = l.getD k false := by
  induction l generalizing k with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    cases k with
    | zero =>
      have hmod : ((if b then 1 else 0) + 2 * bitsToNat l) % 2 = if b then 1 else 0 := by
        split_ifs <;> omega
      rw [bitsToNat_cons, Nat.testBit_zero, hmod]
      cases b <;> simp
    | succ k =>
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNat l) / 2 = bitsToNat l := by
        split_ifs <;> omega
      rw [bitsToNat_cons, Nat.testBit_add_one, hdiv, ih k]
      simp

/-- **Size of the number of a bit list.** The number with binary digits $b_0, \dots, b_{k-1}$ is
less than $2^k$. -/
theorem bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    rw [bitsToNat_cons, List.length_cons, pow_succ]
    split_ifs <;> omega

/-- **Size of the number of an assignment.** The number of the bits $x_0, \dots, x_{\ell-1}$ of
an assignment $x$ of $\ell$ inputs is less than $2^\ell$. -/
theorem bitsToNat_ofFn_lt {ℓ : ℕ} (x : Fin ℓ → Bool) : bitsToNat (List.ofFn x) < 2 ^ ℓ := by
  simpa using bitsToNat_lt (List.ofFn x)

/-- **Digits of the number of an assignment.** Digit $i < \ell$ of the number of the bits
$x_0, \dots, x_{\ell-1}$ of an assignment $x$ is $x_i$. -/
theorem testBit_bitsToNat_ofFn {ℓ : ℕ} (x : Fin ℓ → Bool) (i : Fin ℓ) :
    (bitsToNat (List.ofFn x)).testBit i = x i := by
  rw [testBit_bitsToNat, List.getD_eq_getElem _ _ (by simp)]
  simp

/-! ### Low bits of a number -/

/-- **Length of the low bits.** `natBits ℓ i` has length $\ell$. -/
theorem length_natBits (ℓ i : ℕ) : (natBits ℓ i).length = ℓ := by
  simp [natBits]

/-- **Low bits of the number of an assignment.** The $\ell$ low bits of the number of an
assignment $x$ of $\ell$ inputs are the bits of $x$. -/
theorem natBits_bitsToNat {ℓ : ℕ} (x : Fin ℓ → Bool) :
    natBits ℓ (bitsToNat (List.ofFn x)) = List.ofFn x := by
  unfold natBits
  congr 1
  funext j
  exact testBit_bitsToNat_ofFn x j

/-- **Reading a truth table back.** The function read from the truth table of $f$ on $\ell$ bits
takes the value $f(a_0, \dots, a_{\ell-1})$ at every assignment $a$. -/
theorem ofTable_truthTable (f : List Bool → Bool) {ℓ : ℕ} (a : Fin ℓ → Bool) :
    ofTable ℓ (truthTable f ℓ) a = f (List.ofFn a) := by
  unfold ofTable truthTable
  rw [List.getD_eq_getElem _ _ (by simpa using bitsToNat_ofFn_lt a), List.getElem_ofFn,
    natBits_bitsToNat]

/-- **Low bits, one more.** The $\ell + 1$ low bits of $i$ are the lowest bit of $i$ followed by
the $\ell$ low bits of $\lfloor i / 2 \rfloor$. -/
theorem natBits_succ_len (ℓ i : ℕ) : natBits (ℓ + 1) i = i.testBit 0 :: natBits ℓ (i / 2) := by
  simp only [natBits, List.ofFn_succ, Fin.val_zero, Fin.val_succ]
  congr 1
  congr 1
  funext j
  exact Nat.testBit_succ i j

/-- **Low bits of zero.** The low bits of $0$ are all false. -/
theorem natBits_zero (ℓ : ℕ) : natBits ℓ 0 = List.replicate ℓ false := by
  simp [natBits, List.ofFn_const]

/-- **Low bits of $2^\ell - 1$.** The $\ell$ low bits of $2^\ell - 1$ are all true. -/
theorem natBits_two_pow_sub_one (ℓ : ℕ) : natBits ℓ (2 ^ ℓ - 1) = List.replicate ℓ true := by
  simp [natBits, Nat.testBit_two_pow_sub_one, List.ofFn_const]

private theorem testBit_zero_even (m : ℕ) : (2 * m).testBit 0 = false := by
  simp [Nat.testBit_zero]

private theorem testBit_zero_odd (m : ℕ) : (2 * m + 1).testBit 0 = true := by
  simp [Nat.testBit_zero]

/-- **Binary increment of the low bits.** For $i + 1 < 2^\ell$, the low bits of $i$ are a block
of $j$ ones, a zero and a rest, and the low bits of $i + 1$ are a block of $j$ zeros, a one and
the same rest. -/
theorem natBits_succ_eq {ℓ i : ℕ} (h : i + 1 < 2 ^ ℓ) :
    ∃ (j : ℕ) (rest : List Bool), natBits ℓ i = List.replicate j true ++ false :: rest ∧
      natBits ℓ (i + 1) = List.replicate j false ++ true :: rest := by
  induction ℓ generalizing i with
  | zero => simp at h
  | succ ℓ ih =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
    · refine ⟨0, natBits ℓ m, ?_, ?_⟩
      · rw [natBits_succ_len, testBit_zero_even, Nat.mul_div_cancel_left m (by omega)]
        rfl
      · rw [natBits_succ_len, testBit_zero_odd, show (2 * m + 1) / 2 = m by omega]
        rfl
    · have hm : m + 1 < 2 ^ ℓ := by rw [pow_succ] at h; omega
      obtain ⟨j, rest, h1, h2⟩ := ih hm
      refine ⟨j + 1, rest, ?_, ?_⟩
      · rw [natBits_succ_len, testBit_zero_odd, show (2 * m + 1) / 2 = m by omega, h1]
        rfl
      · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, natBits_succ_len, testBit_zero_even,
          Nat.mul_div_cancel_left _ (by omega), h2]
        rfl

/-- **A power of two below a number.** $2^{\lfloor \log_2 n \rfloor} \le n + 1$ for every natural
number $n$ (for $n = 0$ both sides are $1$). -/
theorem two_pow_log_le (n : ℕ) : 2 ^ Nat.log 2 n ≤ n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.pow_log_le_self 2 hn.ne').trans (by omega)

/-! ### Blocks of masks -/

/-- **Counting true values.** The number of $i < d$ with $f(i)$ true is the number of true
entries of the list $f(0), \dots, f(d - 1)$. -/
theorem card_filter_eq_count : ∀ {d : ℕ} (f : Fin d → Bool),
    (Finset.univ.filter fun i => f i = true).card = (List.ofFn f).count true
  | 0, f => by simp
  | d + 1, f => by
    have ih := card_filter_eq_count (fun i : Fin d => f i.succ)
    rw [Fin.card_filter_univ_succ, List.ofFn_succ, List.count_cons, ih]
    cases f 0 <;> simp

/-- **Size of the block of a mask.** The block of the mask $k$ in a universe of $d$ elements has
as many elements as there are true bits among the $d$ low bits of $k$. -/
theorem card_blockFromMask (d k : ℕ) : (blockFromMask d k).card = (natBits d k).count true :=
  card_filter_eq_count _

end Cslib.Complexity.NisanWigderson
