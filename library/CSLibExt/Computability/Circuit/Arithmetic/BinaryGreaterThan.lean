/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Boolean.Basic
public import CSLibExt.Computability.Circuit.UniformArrival
import Mathlib.Data.Fin.VecNotation

/-!
# A strict comparator for unsigned binary words

The low-order pair starts the comparison with two gates. Each more significant pair
updates the result: a left-hand one against a right-hand zero wins outright; a matching
pair passes the old result through. Negating the right bit once and reusing that wire
makes each update cost five gates.
-/

namespace Cslib.Circuits.Boolean

variable {m g : ℕ}

private abbrev newest : Wire m (g + 1) := .gate (Fin.last g)

private def oneBit (a b : Fin m) : Circuit signature m 1 :=
  let p : Program signature m 1 := .gate .empty ⟨.not, fun _ => .input b⟩
  ⟨p.gate ⟨.and, ![.input a, newest]⟩, fun _ => newest⟩

-- If `s` is the suffix result, the new result is (a ∧ ¬b) ∨ ((a ∨ ¬b) ∧ s).
private def prependPair (c : Circuit signature m 1) (a b : Fin m) : Circuit signature m 1 :=
  let q := c.program.gate ⟨.not, fun _ => .input b⟩
  let win := q.gate ⟨.and, ![.input a, newest]⟩
  let allow := win.gate ⟨.or, ![.input a, newest.castSucc]⟩
  let pass := allow.gate ⟨.and, ![newest, (c.outputs 0).castSucc.castSucc.castSucc]⟩
  ⟨pass.gate ⟨.or, ![newest.castSucc.castSucc, newest]⟩, fun _ => newest⟩

private def positiveComparator : (k : ℕ) → (Fin (k + 1) → Fin m) →
    (Fin (k + 1) → Fin m) → Circuit signature m 1
  | 0, a, b => oneBit (a 0) (b 0)
  | k + 1, a, b => prependPair (positiveComparator k (a ∘ Fin.succ) (b ∘ Fin.succ)) (a 0) (b 0)

/-- **A comparator with one output.** Put the left word on the first $n$ input wires and the
right word on the next $n$, with each leading bit first. At positive widths the circuit starts
at the least significant pair and uses only AND, OR and NOT. With no input bits it instead
supplies its output from a single false gate.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The circuit for strict comparison,
including its zero-width case, is defined here. -/
public def binaryGreaterThan : (n : ℕ) → Circuit signature (n + n) 1
  | 0 => ⟨.gate .empty ⟨.const false, Fin.elim0⟩, fun _ => newest⟩
  | k + 1 => positiveComparator k (Fin.castAdd (k + 1)) (Fin.natAdd (k + 1))

private theorem size_positiveComparator (k : ℕ) (a b : Fin (k + 1) → Fin m) :
    (positiveComparator k a b).size = 5 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (positiveComparator k (a ∘ Fin.succ) (b ∘ Fin.succ)).size + 5 = _
    rw [ih]
    omega

/-- **Gate count for strict comparison.** The empty-width circuit has size one. For $n>0$ its
size is $5n-3$: the first pair costs two gates, and each of the remaining pairs costs five.
In particular $c=5$ suffices for a bound of $cn$ at positive widths.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The exact positive-width gate count and
the separate zero-width count are proved here. -/
public theorem size_binaryGreaterThan (n : ℕ) :
    (binaryGreaterThan n).size = if n = 0 then 1 else 5 * n - 3 := by
  cases n with
  | zero => rfl
  | succ k => simp [binaryGreaterThan, size_positiveComparator, Nat.mul_succ]

private theorem positiveComparator_noConstantGates (k : ℕ) (a b : Fin (k + 1) → Fin m) :
    (positiveComparator k a b).program.NoConstantGates := by
  induction k with
  | zero => simp [positiveComparator, oneBit, Program.NoConstantGates, signature]
  | succ k ih =>
    simp [positiveComparator, prependPair, Program.NoConstantGates, signature, ih]

/-- **Five gates per position suffice without constants.** At every positive word width $n$,
all gates in the comparator read at least one wire, and their total number is at most $5n$.
In this Boolean basis that leaves only unary NOT and binary AND and OR.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The bound without truth-value literals
at positive width is proved here. -/
public theorem binaryGreaterThan_positive {n : ℕ} (hn : 0 < n) :
    (binaryGreaterThan n).program.NoConstantGates ∧ (binaryGreaterThan n).size ≤ 5 * n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact ⟨positiveComparator_noConstantGates k _ _, by rw [size_binaryGreaterThan]; simp⟩

private abbrev magnitude {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (BitVec.ofBoolListBE (List.ofFn x)).toNat

private theorem magnitude_uncons {n : ℕ} (x : Fin (n + 1) → Bool) :
    magnitude x = (x 0).toNat * 2 ^ n + magnitude (x ∘ Fin.succ) := by
  unfold magnitude
  rw [List.ofFn_succ (f := x), BitVec.ofBoolListBE, BitVec.toNat_cons', Nat.shiftLeft_eq]
  simp only [List.length_ofFn, Function.comp_def]

private theorem magnitude_lt {n : ℕ} (x : Fin n → Bool) : magnitude x < 2 ^ n := by
  simpa using (BitVec.ofBoolListBE (List.ofFn x)).isLt

private theorem eval_oneBit (a b : Fin m) (x : Fin m → Bool) :
    (oneBit a b).eval interpretation x 0 = (x a && !x b) := rfl

private theorem eval_prependPair (c : Circuit signature m 1) (a b : Fin m) (x : Fin m → Bool) :
    (prependPair c a b).eval interpretation x 0 =
      ((x a && !x b) || ((x a || !x b) && c.eval interpretation x 0)) := by
  cases h : c.outputs 0 <;>
    simp [prependPair, Circuit.eval, newest, Line.eval, interpretation, h, Program.trace]

private theorem eval_positiveComparator (k : ℕ) (a b : Fin (k + 1) → Fin m) (x : Fin m → Bool) :
    (positiveComparator k a b).eval interpretation x 0 =
      decide (magnitude (x ∘ a) > magnitude (x ∘ b)) := by
  induction k with
  | zero =>
    rw [positiveComparator, eval_oneBit, magnitude_uncons, magnitude_uncons]
    have empty (u : Fin 0 → Bool) : magnitude u = 0 := rfl
    simp only [empty, pow_zero, Nat.mul_one, Nat.add_zero, Function.comp_apply]
    cases x (a 0) <;> cases x (b 0) <;> rfl
  | succ k ih =>
    rw [positiveComparator, eval_prependPair, ih, magnitude_uncons (x ∘ a),
      magnitude_uncons (x ∘ b)]
    have ha := magnitude_lt (x ∘ a ∘ Fin.succ)
    have hb := magnitude_lt (x ∘ b ∘ Fin.succ)
    change _ = decide ((x (a 0)).toNat * 2 ^ (k + 1) + magnitude (x ∘ a ∘ Fin.succ) >
      (x (b 0)).toNat * 2 ^ (k + 1) + magnitude (x ∘ b ∘ Fin.succ))
    cases x (a 0) <;> cases x (b 0) <;> simp <;> omega

/-- **The comparator decides strict numerical order.** Split the input into two equal blocks.
Read each block as an unsigned binary numeral with its highest place first. The output is true
precisely when the left value exceeds the right one; equality, including two empty words,
gives false.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Correctness of the comparator for strict
unsigned order is proved here. -/
public theorem binaryGreaterThan_computes (n : ℕ) :
    (binaryGreaterThan n).Computes interpretation (single fun x => decide
      ((BitVec.ofBoolListBE (List.ofFn (x ∘ Fin.castAdd n))).toNat >
       (BitVec.ofBoolListBE (List.ofFn (x ∘ Fin.natAdd n))).toNat)) := by
  intro x
  funext i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  cases n with
  | zero => rfl
  | succ k => exact eval_positiveComparator k _ _ x

end Cslib.Circuits.Boolean
