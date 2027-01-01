/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial calculations for primitive pairs

A list stores coefficients in increasing order. In a commutative ring where positive
`p` casts to zero and `x ^ h.length = value x h`, evaluation at `x` gives the full
power for `e < 2 ^ k` and the full test product for `q < 2 ^ 26`. The modulus need
not be irreducible.
-/

namespace MetaMathlibExt.PrimitivePairs.Residue

/-- Form `c * a + b`, reducing the updated coefficients modulo `p`. -/
@[expose] public def lin (p c : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a :: as, [] => (c * a % p) :: lin p c as []
  | a :: as, b :: bs => ((c * a + b) % p) :: lin p c as bs

/-- Multiply by the variable, replacing its power of degree `h.length` by `h` when the
nonempty input has that length. -/
@[expose] public def shift (p : ℕ) (h a : List ℕ) : List ℕ :=
  if a.length = h.length ∧ 0 < a.length then
    lin p (a.getLastD 0) h (0 :: a.dropLast)
  else 0 :: a

/-- Horner multiplication with reduction by the monic relation determined by `h`. -/
@[expose] public def mul (p : ℕ) (h b : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => lin p x b (shift p h (mul p h b xs))

/-- Power modulo the monic relation using the low `k` binary digits of the exponent. -/
@[expose] public def power (p : ℕ) (h a : List ℕ) (e : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    if e = 0 then [1] else
    let b := power p h a (e / 2) k
    let r := mul p h b b
    if e % 2 = 0 then r else mul p h a r

/-- Coefficients representing `X² + 1`, reduced even when the relation is quadratic. -/
@[expose] public def quad (p : ℕ) (h : List ℕ) := lin p 1 [1] (shift p h [0, 1])

/-- Compute the product testing the two coordinates, using 26-bit exponents. The empty
list tests just the two nonzero requirements. -/
@[expose] public def test (p : ℕ) (h : List ℕ) (q : ℕ) : List ℕ → List ℕ
  | [] => mul p h [0, 1] (quad p h)
  | l :: ls =>
    let u := power p h [0, 1] ((q - 1) / l) 26
    let v := power p h (quad p h) ((q - 1) / l) 26
    mul p h (test p h q ls) (mul p h (lin p (p - 1) [1] u) (lin p (p - 1) u v))

/-- Check that every coefficient is zero modulo `p`. -/
@[expose] public def zero (p : ℕ) (a : List ℕ) := a.all fun x => x % p == 0

variable {R : Type*} [CommRing R]

/-- Evaluate a list of natural coefficients in ascending degree order. -/
@[expose] public def value (x : R) : List ℕ → R
  | [] => 0
  | a :: as => a + x * value x as

/-- In a commutative ring set `Y = x ^ 2 + 1`. Multiply `x * Y` by
`(x ^ e - 1) * (Y ^ e - x ^ e)` for each `e = (q - 1) / l` from the supplied list. -/
@[expose] public def product (x : R) (q : ℕ) : List ℕ → R
  | [] => x * (x ^ 2 + 1)
  | l :: ls =>
    let e := (q - 1) / l
    product x q ls * ((x ^ e - 1) * ((x ^ 2 + 1) ^ e - x ^ e))

variable {p : ℕ} {x : R} {h : List ℕ}

private lemma value_append (x : R) (a b : List ℕ) :
    value x (a ++ b) = value x a + x ^ a.length * value x b := by
  induction a with
  | nil => simp [value]
  | cons c a ih => rw [List.cons_append, value, ih, value, List.length_cons, pow_succ]; ring

private lemma value_lin (hp : (p : R) = 0) (x : R) (c : ℕ) (a b : List ℕ) :
    value x (lin p c a b) = c * value x a + value x b := by
  have hm (n : ℕ) : ((n % p : ℕ) : R) = n := by
    simpa [hp] using congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div n p)
  induction a generalizing b with
  | nil => simp [lin, value]
  | cons u a ih =>
    cases b <;> simp only [lin, value, hm, Nat.cast_add, Nat.cast_mul, ih] <;> ring

private lemma value_shift (hp : (p : R) = 0) (hx : x ^ h.length = value x h) (a : List ℕ) :
    value x (shift p h a) = x * value x a := by
  rw [shift]
  split
  · rename_i ha
    have hn : a ≠ [] := by intro he; simp [he] at ha
    have ht : a.getLastD 0 = a.getLast hn := by
      conv_lhs => rw [← List.dropLast_append_getLast hn, List.getLastD_concat]
    have he := value_append x a.dropLast [a.getLast hn]
    rw [List.dropLast_append_getLast hn] at he
    rw [value_lin hp, value, ht, ← hx, ← ha.1, he]
    simp only [value, Nat.cast_zero, mul_zero, add_zero]
    rw [show x ^ a.length = x ^ a.dropLast.length * x by
      rw [← pow_succ, List.length_dropLast, Nat.sub_add_cancel ha.2]]
    ring
  · simp [value]

private lemma value_mul (hp : (p : R) = 0) (hx : x ^ h.length = value x h) (a b : List ℕ) :
    value x (mul p h a b) = value x a * value x b := by
  induction b with
  | nil => simp [mul, value]
  | cons c b ih => rw [mul, value_lin hp, value_shift hp hx, ih, value]; ring

/-- In a commutative ring where `p` casts to zero and `x ^ h.length = value x h`,
the binary calculation at `x` gives the exact power for `e < 2 ^ k`. -/
public lemma value_power (hp : (p : R) = 0) (hx : x ^ h.length = value x h) (a : List ℕ)
    (e k : ℕ) (he : e < 2 ^ k) : value x (power p h a e k) = value x a ^ e := by
  induction k generalizing e with
  | zero => simp at he; simp [he, power, value]
  | succ k ih =>
    have hl : e / 2 < 2 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by rwa [pow_succ] at he)
    rw [power]
    split
    · rename_i hz; simp [hz, value]
    dsimp only
    have hr := Nat.mod_add_div e 2
    split <;> simp only [value_mul hp hx, ih _ hl, ← pow_two, ← pow_mul]
    · congr 1; omega
    · rw [← pow_succ']; congr 1; omega

/-- In a commutative ring where positive `p` casts to zero, evaluation of
`lin p (p - 1) a b` at any point gives the evaluation of `b` minus that of `a`. -/
public lemma value_sub (hp : (p : R) = 0) (hpos : 0 < p) (x : R) (a b : List ℕ) :
    value x (lin p (p - 1) a b) = value x b - value x a := by
  rw [value_lin hp, Nat.cast_sub hpos, hp, Nat.cast_one]
  ring

/-- In a commutative ring where positive `p` casts to zero and `x ^ h.length = value x h`,
for `q < 2^26` and any index list the reduced test evaluates at `x` to the full product. -/
public theorem value_test (hp : (p : R) = 0) (hpos : 0 < p) (hx : x ^ h.length = value x h)
    {q : ℕ} (hq : q < 2 ^ 26) (ps : List ℕ) :
    value x (test p h q ps) = product x q ps := by
  have hv : value x [0, 1] = x := by simp [value]
  have hy : value x (quad p h) = x ^ 2 + 1 := by
    rw [quad, value_lin hp, value_shift hp hx, hv]
    simp [value, sq, add_comm]
  induction ps with
  | nil => rw [test, value_mul hp hx, hv, hy, product]
  | cons l ls ih =>
    have hl := (Nat.div_le_self (q - 1) l).trans_lt (by omega : q - 1 < 2 ^ 26)
    simp only [test, value_mul hp hx, ih, value_sub hp hpos, value_power hp hx _ _ _ hl, hv,
      hy, product]
    simp [value]

/-- If the coefficient test succeeds and `p` casts to zero in a commutative ring,
evaluation at every element of the ring gives zero. -/
public lemma value_zero (hp : (p : R) = 0) (x : R) {a : List ℕ} (hz : zero p a = true) :
    value x a = 0 := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    simp only [zero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hz
    obtain ⟨n, hn⟩ := Nat.dvd_of_mod_eq_zero hz.1
    rw [value, ih hz.2, hn, Nat.cast_mul, hp, zero_mul, mul_zero, add_zero]

end MetaMathlibExt.PrimitivePairs.Residue
