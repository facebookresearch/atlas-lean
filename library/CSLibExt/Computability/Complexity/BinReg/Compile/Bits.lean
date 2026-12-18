/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Encoding
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Num.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bit lists and the arithmetic transducers of the binary register compiler

A register of a binary register program is kept on a stack as a little-endian list of bits, least
significant bit first; leading zeros (at the end of the list) are allowed. Every primitive
statement and every branch condition is computed by one *transducer*: a machine with four states
that reads the bits of two operands in parallel, least significant first, writes output bits and,
once both operands are exhausted, writes a last few bits and a final Boolean. For a statement the
output is the new value of the target register (kept when the final Boolean is true, replaced by
zero otherwise, for truncated subtraction); for a condition the final Boolean is its value.

## Main definitions

* `bv`: the value of a little-endian bit list.
* `Op`: the nine operations (seven statements, two conditions).
* `zipO`: the operands read in parallel, a missing bit read as `none`.
* `trun`: the transducer of an operation on zipped operands.
* `inRep`: the register contents for the decoded binary input.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg.Compile

/-! ### Values of bit lists -/

/-- **Value of a little-endian bit list.** The list $b_0 b_1 \dots b_{n-1}$ has value
$\sum_i b_i 2^i$; the empty list has value $0$. -/
def bv : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bv l

/-- **Value of the empty bit list.** It is zero. -/
@[simp] theorem bv_nil : bv [] = 0 := rfl

/-- **Value of a bit list with a first bit.** $\mathrm{bv}(b :: l) = b + 2\,\mathrm{bv}(l)$. -/
@[simp] theorem bv_cons (b : Bool) (l : List Bool) : bv (b :: l) = b.toNat + 2 * bv l := rfl

/-- **Bit lists are short.** A bit list of length $n$ has value less than $2^n$. -/
theorem bv_lt : ∀ l : List Bool, bv l < 2 ^ l.length
  | [] => by simp
  | b :: l => by
      have := bv_lt l
      have : b.toNat ≤ 1 := Bool.toNat_le b
      rw [bv_cons, List.length_cons, pow_succ]
      omega

/-- **Value of a concatenation.** $\mathrm{bv}(l \mathbin{+\!\!+} m) =
\mathrm{bv}(l) + 2^{|l|} \mathrm{bv}(m)$. -/
theorem bv_append : ∀ l m : List Bool, bv (l ++ m) = bv l + 2 ^ l.length * bv m
  | [], m => by simp
  | b :: l, m => by
      rw [List.cons_append, bv_cons, bv_cons, bv_append l m, List.length_cons, pow_succ]
      ring

/-- **Zero bit lists.** A bit list has value zero exactly when it contains no `true`. -/
theorem bv_eq_zero_iff : ∀ l : List Bool, bv l = 0 ↔ true ∉ l
  | [] => by simp
  | b :: l => by
      rw [bv_cons, List.mem_cons, not_or]
      have := bv_eq_zero_iff l
      cases b <;> simp_all

/-- **Parity of a bit list.** The value of a bit list is odd exactly when its first bit is
`true`. -/
theorem bv_mod_two (l : List Bool) : (bv l % 2 == 1) = l.head?.getD false := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> simp [Nat.add_mod]

/-! ### Operations and transducers -/

/-- **Operations of the binary register compiler.** The seven primitive statements (clear,
increment, copy, add, truncated subtract, double, halve) and the two branch conditions
(less-than and odd). -/
inductive Op
  | zero | inc | copy | add | sub | dbl | half | lt | odd
  deriving DecidableEq

/-- **Transducer states.** Every transducer uses two bits of state. -/
abbrev Q := Bool × Bool

/-- **Operands read in parallel.** The bits of two operands, least significant first, paired
position by position until both lists end; a position past the end of a list reads `none`. -/
def zipO : List Bool → List Bool → List (Option Bool × Option Bool)
  | [], [] => []
  | x :: a, [] => (some x, none) :: zipO a []
  | [], y :: b => (none, some y) :: zipO [] b
  | x :: a, y :: b => (some x, some y) :: zipO a b

/-- **Length of zipped operands.** The operands read in parallel take as many positions as the
longer operand. -/
theorem length_zipO : ∀ a b : List Bool, (zipO a b).length = max a.length b.length
  | [], [] => by simp [zipO]
  | x :: a, [] => by simp [zipO, length_zipO a []]
  | [], y :: b => by simp [zipO, length_zipO [] b]
  | x :: a, y :: b => by simp [zipO, length_zipO a b, Nat.succ_max_succ]

/-- **One transducer step.** Given the state and the next bit of each operand (`none` past the
end), the output bits of the step and the next state. A missing bit counts as `false`. -/
def step : Op → Q → Option Bool → Option Bool → List Bool × Q
  | .zero, q, _, _ => ([], q)
  | .inc, q, x, _ => ([x.getD false ^^ q.1], (x.getD false && q.1, q.2))
  | .copy, q, x, _ => ([x.getD false], q)
  | .add, q, x, y =>
      ([x.getD false ^^ y.getD false ^^ q.1],
        ((x.getD false && y.getD false) || (q.1 && (x.getD false ^^ y.getD false)), q.2))
  | .sub, q, x, y =>
      ([x.getD false ^^ y.getD false ^^ q.1],
        (if x.getD false then y.getD false && q.1 else y.getD false || q.1, q.2))
  | .dbl, q, x, _ => ([q.1], (x.getD false, q.2))
  | .half, q, x, _ => if q.1 then ([x.getD false], q) else ([], (true, q.2))
  | .lt, q, x, y => ([], (if x.getD false = y.getD false then q.1 else y.getD false, q.2))
  | .odd, q, x, _ => if q.1 then ([], q) else ([], (true, x.getD false))

/-- **End of a transducer run.** Given the state once both operands are exhausted, the last
output bits and the final Boolean. -/
def fin : Op → Q → List Bool × Bool
  | .inc, q => (if q.1 then [true] else [], true)
  | .add, q => (if q.1 then [true] else [], true)
  | .sub, q => ([], !q.1)
  | .dbl, q => ([q.1], true)
  | .lt, q => ([], q.1)
  | .odd, q => ([], q.2)
  | _, _ => ([], true)

/-- **Start state of a transducer.** The increment starts with carry one; every other transducer
starts with both state bits false. -/
def start : Op → Q
  | .inc => (true, false)
  | _ => (false, false)

/-- **Transducer run.** The output bits (in order) and the final Boolean of the transducer of an
operation, from a state, on zipped operands. -/
def trun (op : Op) : Q → List (Option Bool × Option Bool) → List Bool × Bool
  | q, [] => fin op q
  | q, (x, y) :: r =>
      ((step op q x y).1 ++ (trun op (step op q x y).2 r).1, (trun op (step op q x y).2 r).2)

/-- **Transducer at the end of its input.** It returns the last output bits and final Boolean of
`fin`. -/
@[simp] theorem trun_nil (op : Op) (q : Q) : trun op q [] = fin op q := rfl

/-- **Transducer on a further position.** It writes the output of one step, then runs on from the
next state. -/
theorem trun_cons (op : Op) (q : Q) (x y : Option Bool) (r : List (Option Bool × Option Bool)) :
    trun op q ((x, y) :: r) =
      ((step op q x y).1 ++ (trun op (step op q x y).2 r).1, (trun op (step op q x y).2 r).2) :=
  rfl

/-- **One step writes at most one bit.** -/
theorem length_step_le (op : Op) (q : Q) (x y : Option Bool) : (step op q x y).1.length ≤ 1 := by
  cases op <;> simp only [step] <;> (try split) <;> simp

/-- **The end of a run writes at most one bit.** -/
theorem length_fin_le (op : Op) (q : Q) : (fin op q).1.length ≤ 1 := by
  cases op <;> simp only [fin] <;> (try split) <;> simp

/-- **Transducer output length.** A transducer writes at most one bit more than the number of
positions it reads. -/
theorem length_trun_le (op : Op) :
    ∀ (q : Q) (zs : List (Option Bool × Option Bool)), (trun op q zs).1.length ≤ zs.length + 1
  | q, [] => length_fin_le op q
  | q, (x, y) :: r => by
      have h1 := length_step_le op q x y
      have h2 := length_trun_le op (step op q x y).2 r
      rw [trun_cons, List.length_append, List.length_cons]
      omega

/-! ### Correctness of the transducers -/

/-- **Clearing transducer.** It writes nothing and accepts, so the target becomes zero. -/
theorem trun_zero : ∀ (q : Q) (zs : List (Option Bool × Option Bool)), trun .zero q zs = ([], true)
  | q, [] => rfl
  | q, (x, y) :: r => by rw [trun_cons]; simp [step, trun_zero _ r]

/-- **Copying transducer.** It writes the first operand, padded with zeros to the length of the
second, and accepts. -/
theorem trun_copy (q : Q) : ∀ a b : List Bool, trun .copy q (zipO a b) = (a ++
    List.replicate (b.length - a.length) false, true)
  | [], [] => by simp [zipO, fin]
  | x :: a, [] => by
      rw [zipO, trun_cons]; simp [step, trun_copy q a []]
  | [], y :: b => by
      rw [zipO, trun_cons]; simp [step, trun_copy q [] b, List.replicate_succ]
  | x :: a, y :: b => by
      rw [zipO, trun_cons]; simp [step, trun_copy q a b]

/-- **Zero bits have value zero.** -/
theorem bv_replicate_false (n : ℕ) : bv (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- **Value of a copy.** The copying transducer writes a bit list of the value of its first operand
and accepts. -/
theorem bv_trun_copy (q : Q) (a b : List Bool) : bv (trun .copy q (zipO a b)).1 = bv a ∧
    (trun .copy q (zipO a b)).2 = true := by
  rw [trun_copy]; simp [bv_append, bv_replicate_false]

/-- **Increment transducer.** From carry $c$, it writes the value of its first operand plus $c$ and
accepts. -/
theorem trun_inc : ∀ (c d : Bool) (a b : List Bool),
    bv (trun .inc (c, d) (zipO a b)).1 = bv a + c.toNat ∧ (trun .inc (c, d) (zipO a b)).2 = true
  | c, d, [], [] => by cases c <;> simp [zipO, fin]
  | c, d, x :: a, [] => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_inc (x && c) d a []
      simp only [step, Option.getD_some, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; cases x <;> cases c <;> simp <;> omega
  | c, d, [], y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_inc (false && c) d [] b
      simp only [step, Option.getD_none, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; cases c <;> simp
  | c, d, x :: a, y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_inc (x && c) d a b
      simp only [step, Option.getD_some, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; cases x <;> cases c <;> simp <;> omega

/-- The carry of a full adder, in arithmetic form. -/
private theorem add_bits (x y c : Bool) :
    (x ^^ y ^^ c).toNat + 2 * ((x && y) || (c && (x ^^ y))).toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> rfl

/-- **Addition transducer.** From carry $c$, it writes $a + b + c$ and accepts. -/
theorem trun_add : ∀ (c d : Bool) (a b : List Bool),
    bv (trun .add (c, d) (zipO a b)).1 = bv a + bv b + c.toNat ∧
      (trun .add (c, d) (zipO a b)).2 = true
  | c, d, [], [] => by cases c <;> simp [zipO, fin]
  | c, d, x :: a, [] => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_add ((x && false) || (c && (x ^^ false))) d a []
      simp only [step, Option.getD_some, Option.getD_none, List.cons_append, List.nil_append,
        bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; have := add_bits x false c
      simp only [bv_nil] at *; simp only [Bool.toNat_false] at this
      omega
  | c, d, [], y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_add ((false && y) || (c && (false ^^ y))) d [] b
      simp only [step, Option.getD_some, Option.getD_none, List.cons_append, List.nil_append,
        bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; have := add_bits false y c
      simp only [bv_nil] at *; simp only [Bool.toNat_false] at this
      omega
  | c, d, x :: a, y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_add ((x && y) || (c && (x ^^ y))) d a b
      simp only [step, Option.getD_some, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; have := add_bits x y c
      omega

/-- The borrow of a full subtractor, in arithmetic form. -/
private theorem sub_bits (x y c : Bool) :
    (x ^^ y ^^ c).toNat + y.toNat + c.toNat =
      x.toNat + 2 * (if x then y && c else y || c).toNat := by
  cases x <;> cases y <;> cases c <;> rfl

/-- **Length of a difference.** The subtraction transducer writes one bit per position. -/
theorem length_trun_sub : ∀ (q : Q) (a b : List Bool),
    (trun .sub q (zipO a b)).1.length = max a.length b.length
  | q, [], [] => by simp [zipO, fin]
  | q, x :: a, [] => by
      rw [zipO, trun_cons]; simp [step, length_trun_sub _ a []]
  | q, [], y :: b => by
      rw [zipO, trun_cons]; simp [step, length_trun_sub _ [] b]
  | q, x :: a, y :: b => by
      rw [zipO, trun_cons]; simp [step, length_trun_sub _ a b, Nat.succ_max_succ]

/-- **Subtraction transducer invariant.** From borrow $c$, the output $d$ satisfies $d + b + c = a +
2^n$ if the run ends with a borrow (final Boolean false), and $d + b + c = a$ otherwise, where $n$
is the number of positions. -/
theorem trun_sub_inv : ∀ (c d : Bool) (a b : List Bool),
    bv (trun .sub (c, d) (zipO a b)).1 + bv b + c.toNat =
      bv a + (!(trun .sub (c, d) (zipO a b)).2).toNat * 2 ^ max a.length b.length
  | c, d, [], [] => by cases c <;> simp [zipO, fin]
  | c, d, x :: a, [] => by
      rw [zipO, trun_cons]
      have h1 := trun_sub_inv (if x then false && c else false || c) d a []
      simp only [step, Option.getD_some, Option.getD_none, List.cons_append, List.nil_append,
        bv_cons, List.length_cons, List.length_nil] at h1 ⊢
      have := sub_bits x false c
      simp only [bv_nil, Bool.toNat_false] at *
      rw [Nat.max_eq_left (Nat.zero_le _)] at h1
      rw [Nat.max_eq_left (Nat.zero_le _), pow_succ]
      nlinarith
  | c, d, [], y :: b => by
      rw [zipO, trun_cons]
      have h1 := trun_sub_inv (if false then y && c else y || c) d [] b
      simp only [step, Option.getD_some, Option.getD_none, List.cons_append, List.nil_append,
        bv_cons, List.length_cons, List.length_nil] at h1 ⊢
      have := sub_bits false y c
      simp only [bv_nil, Bool.toNat_false] at *
      rw [Nat.max_eq_right (Nat.zero_le _)] at h1
      rw [Nat.max_eq_right (Nat.zero_le _), pow_succ]
      nlinarith
  | c, d, x :: a, y :: b => by
      rw [zipO, trun_cons]
      have h1 := trun_sub_inv (if x then y && c else y || c) d a b
      simp only [step, Option.getD_some, List.cons_append, List.nil_append,
        bv_cons, List.length_cons] at h1 ⊢
      have := sub_bits x y c
      rw [Nat.succ_max_succ, pow_succ]
      nlinarith

/-- **Truncated subtraction transducer.** Started with no borrow, the subtraction transducer
ends with `true` and the output $a - b$ when $a \ge b$, and ends with `false` when $a < b$. -/
theorem trun_sub (d : Bool) (a b : List Bool) :
    bv (if (trun .sub (false, d) (zipO a b)).2 then (trun .sub (false, d) (zipO a b)).1 else []) =
      bv a - bv b := by
  have h := trun_sub_inv false d a b
  have hl := length_trun_sub (false, d) a b
  have hlt := bv_lt (trun .sub (false, d) (zipO a b)).1
  rw [hl] at hlt
  cases hr : (trun .sub (false, d) (zipO a b)).2
  · rw [hr] at h; simp only [Bool.not_false, Bool.toNat_true, one_mul, Bool.toNat_false,
      add_zero] at h
    simp only [Bool.false_eq_true, ↓reduceIte, bv_nil]; omega
  · rw [hr] at h; simp only [Bool.not_true, Bool.toNat_false, zero_mul, add_zero] at h
    simp only [↓reduceIte]; omega

/-- **Doubling transducer.** With pending bit $p$, it writes $p + 2a$ and accepts. -/
theorem trun_dbl : ∀ (p d : Bool) (a b : List Bool),
    bv (trun .dbl (p, d) (zipO a b)).1 = p.toNat + 2 * bv a ∧
      (trun .dbl (p, d) (zipO a b)).2 = true
  | p, d, [], [] => by cases p <;> simp [zipO, fin]
  | p, d, x :: a, [] => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_dbl x d a []
      simp only [step, Option.getD_some, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1], h2⟩
  | p, d, [], y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_dbl false d [] b
      simp only [step, Option.getD_none, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1]; simp, h2⟩
  | p, d, x :: a, y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_dbl x d a b
      simp only [step, Option.getD_some, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1], h2⟩

/-- **Halving transducer after the first bit.** It copies the rest of its first operand and accepts.
-/
theorem trun_half_seen : ∀ (d : Bool) (a b : List Bool),
    bv (trun .half (true, d) (zipO a b)).1 = bv a ∧ (trun .half (true, d) (zipO a b)).2 = true
  | d, [], [] => by simp [zipO, fin]
  | d, x :: a, [] => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d a []
      simp only [step, ↓reduceIte, Option.getD_some, List.cons_append, List.nil_append,
        bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1], h2⟩
  | d, [], y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d [] b
      simp only [step, ↓reduceIte, Option.getD_none, List.cons_append, List.nil_append,
        bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1]; simp, h2⟩
  | d, x :: a, y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d a b
      simp only [step, ↓reduceIte, Option.getD_some, List.cons_append, List.nil_append,
        bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1], h2⟩

/-- **Halving transducer.** It writes $\lfloor a / 2 \rfloor$ and accepts. -/
theorem trun_half (d : Bool) (a b : List Bool) :
    bv (trun .half (false, d) (zipO a b)).1 = bv a / 2 ∧
      (trun .half (false, d) (zipO a b)).2 = true := by
  match a, b with
  | [], [] => simp [zipO, fin]
  | x :: a, [] =>
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d a []
      simp only [step, Bool.false_eq_true, ↓reduceIte, List.nil_append, bv_cons]
      refine ⟨?_, h2⟩
      rw [h1]
      cases x <;> simp
      omega
  | [], y :: b =>
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d [] b
      simp only [step, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ⟨by rw [h1]; simp, h2⟩
  | x :: a, y :: b =>
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d a b
      simp only [step, Bool.false_eq_true, ↓reduceIte, List.nil_append, bv_cons]
      refine ⟨?_, h2⟩
      rw [h1]
      cases x <;> simp
      omega

/-- **Comparison transducer.** From the verdict `q.1` on the lower bits, it writes nothing and ends
with $a < b$, or with `q.1` when $a = b$. -/
theorem trun_lt : ∀ (q : Q) (a b : List Bool),
    trun .lt q (zipO a b) =
      ([], if bv a < bv b then true else if bv a = bv b then q.1 else false)
  | q, [], [] => by simp [zipO, fin]
  | (l, d), x :: a, [] => by
      rw [zipO, trun_cons, trun_lt]
      simp only [step, Option.getD_some, Option.getD_none, List.nil_append, bv_cons, bv_nil,
        Prod.mk.injEq, true_and]
      cases l <;> cases x <;>
        simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte] <;> split_ifs <;> simp_all
  | (l, d), [], y :: b => by
      rw [zipO, trun_cons, trun_lt]
      simp only [step, Option.getD_some, Option.getD_none, List.nil_append, bv_cons, bv_nil,
        Prod.mk.injEq, true_and]
      cases l <;> cases y <;>
        simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte] <;> split_ifs <;> simp_all <;>
        omega
  | (l, d), x :: a, y :: b => by
      rw [zipO, trun_cons, trun_lt]
      simp only [step, Option.getD_some, List.nil_append, bv_cons, Prod.mk.injEq, true_and]
      cases l <;> cases x <;> cases y <;>
        simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte] <;> split_ifs <;> simp_all <;>
        omega

/-- **Parity transducer after the first bit.** It writes nothing and ends with the parity it
recorded. -/
theorem trun_odd_seen : ∀ (p : Bool) (zs : List (Option Bool × Option Bool)),
    trun .odd (true, p) zs = ([], p)
  | p, [] => rfl
  | p, (x, y) :: r => by rw [trun_cons]; simp [step, trun_odd_seen p r]

/-- **Parity transducer.** It writes nothing and ends with whether $a$ is odd. -/
theorem trun_odd (a b : List Bool) :
    trun .odd (false, false) (zipO a b) = ([], bv a % 2 == 1) := by
  rw [bv_mod_two]
  match a, b with
  | [], [] => simp [zipO, fin]
  | x :: a, [] => rw [zipO, trun_cons]; simp [step, trun_odd_seen]
  | [], y :: b => rw [zipO, trun_cons]; simp [step, trun_odd_seen]
  | x :: a, y :: b => rw [zipO, trun_cons]; simp [step, trun_odd_seen]

/-! ### The decoded input -/

/-- **Register contents for a binary input.** Mathlib's `Computability.decodeNat` reads a bit
list little-endian with an implicit leading one unless the list ends in `true`; the register
contents are the list itself, followed by an explicit `true` when it ends in `false`. -/
def inRep (x : List Bool) : List Bool :=
  x ++ if x.getLast? = some false then [true] else []

/-- **Length of the decoded input.** It is at most one bit longer than the input. -/
theorem length_inRep_le (x : List Bool) : (inRep x).length ≤ x.length + 1 := by
  unfold inRep; split <;> simp

private theorem inRep_cons {b : Bool} {l : List Bool} (hl : l ≠ []) :
    inRep (b :: l) = b :: inRep l := by
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [inRep, List.getLast?_cons_cons]

private theorem decodePosNum_eq : ∀ x : List Bool, x ≠ [] →
    ((Computability.decodePosNum x : PosNum) : ℕ) = bv (inRep x)
  | [], h => absurd rfl h
  | [false], _ => by simp [Computability.decodePosNum, inRep]
  | [true], _ => by simp [Computability.decodePosNum, inRep]
  | false :: c :: l, _ => by
      rw [inRep_cons (List.cons_ne_nil c l), Computability.decodePosNum, PosNum.cast_bit0,
        decodePosNum_eq (c :: l) (List.cons_ne_nil c l), bv_cons]
      simp; ring
  | true :: c :: l, _ => by
      rw [inRep_cons (List.cons_ne_nil c l), Computability.decodePosNum]
      simp only [reduceCtorEq, ↓reduceIte]
      rw [PosNum.cast_bit1, decodePosNum_eq (c :: l) (List.cons_ne_nil c l), bv_cons]
      simp; ring

/-- **Decoding a binary input.** The value of the register contents for a bit list is the
natural number Mathlib's binary decoding assigns to it. -/
theorem bv_inRep (x : List Bool) : bv (inRep x) = Computability.decodeNat x := by
  by_cases hx : x = []
  · subst hx; rfl
  · rw [← decodePosNum_eq x hx]
    simp [Computability.decodeNat, Computability.decodeNum, hx]

/-- **Bit length of a decoded input.** The number decoded from a bit list of length $n$ has at
most $n + 1$ bits. -/
theorem size_decodeNat_le (x : List Bool) : Nat.size (Computability.decodeNat x) ≤ x.length + 1 :=
  Nat.size_le.2 <| by
    rw [← bv_inRep]
    exact (bv_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (length_inRep_le x))

end Cslib.Complexity.BinReg.Compile
