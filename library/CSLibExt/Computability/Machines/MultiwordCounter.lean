/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size

/-!
# Binary counters in word-RAM memory

A counter occupies a prefix of the array, with its length in registers. The routine contracts
count instructions with `runExact`, including the work of generating multiply-add operands in
the loop-count example. The bit-length estimates below concern natural numbers; they do not by
themselves give instruction bounds.
-/

@[expose] public section

namespace Cslib.Computability.Machines.WordRAM.MultiwordCounter

variable {w S : ℕ}

/-- `DigitsAt mem i ℓ N` means that `ℓ` consecutive cells starting at address `i` exist and
store the binary digits of `N`, one per word, least significant first. High zero digits are
allowed. The empty list represents only zero. -/
def DigitsAt (mem : Fin S → BitVec w) : ℕ → ℕ → ℕ → Prop
  | _, 0, N => N = 0
  | i, ℓ + 1, N => ∃ h : i < S,
      (mem ⟨i, h⟩).toNat = N % 2 ∧ DigitsAt mem (i + 1) ℓ (N / 2)

/-- In an addressable array of `S` words of width `w`, the first `ℓ ≤ S` words encode `N`
by `DigitsAt`. Registers 0 and 1 hold the low and high words of `ℓ`: even the full length
`2^w` can be distinguished from zero at positive width. -/
def Stores (s : State w S) (ℓ N : ℕ) : Prop :=
  S ≤ 2 ^ w ∧ ℓ ≤ S ∧ (s.reg 0).toNat = ℓ % 2 ^ w ∧ (s.reg 1).toNat = ℓ / 2 ^ w ∧
    DigitsAt s.mem 0 ℓ N

/-- Whenever `ℓ` cells from address `i` in a width-`w`, size-`S` array store the digits of
`N`, the binary length of `N` is at most `ℓ`, allowing high zeros. -/
theorem DigitsAt.size_le {mem : Fin S → BitVec w} {i ℓ N : ℕ} (h : DigitsAt mem i ℓ N) :
    N.size ≤ ℓ := by
  induction ℓ generalizing i N with
  | zero => rw [DigitsAt] at h; simp [h]
  | succ ℓ ih =>
    obtain ⟨_, _, ht⟩ := h
    rw [Nat.size_le, pow_succ, ← Nat.div_lt_iff_lt_mul Nat.two_pos]
    exact Nat.size_le.mp (ih ht)

/-- **Overflow-safe digit and carry.** For any two words `x, c` of the same positive width,
adding their halves and the product of their low bits gives the exact next carry. Masking
the wrapped sum gives the exact output bit. This applies with `x` the multiplier or zero
according to the input digit, even when the unreduced sum does not fit a word. Derived here. -/
theorem digit_and_carry (hw : 0 < w) (x c : BitVec w) :
    let digit := Op.and.eval (Op.add.eval x c) 1
    let halves := Op.add.eval (Op.shr.eval x 1) (Op.shr.eval c 1)
    let low := Op.mul.eval (Op.and.eval x 1) (Op.and.eval c 1)
    digit.toNat = (x.toNat + c.toNat) % 2 ∧
      (Op.add.eval halves low).toNat = (x.toNat + c.toNat) / 2 := by
  have ho : (1 : BitVec w).toNat = 1 := BitVec.toNat_one hw
  have hx := x.isLt
  have hc := c.isLt
  have hdiv : 2 ∣ 2 ^ w := dvd_pow_self _ hw.ne'
  have hlow : x.toNat / 2 + c.toNat / 2 + x.toNat % 2 * (c.toNat % 2) =
      (x.toNat + c.toNat) / 2 := by
    rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> rw [h] <;> omega
  simp only [Op.eval_and, Op.eval_add, Op.eval_mul, Op.eval_shr, BitVec.toNat_and,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, ho, Nat.and_one_is_mod,
    Nat.shiftRight_eq_div_pow, pow_one, Nat.mod_mod_of_dvd _ hdiv]
  rw [Nat.mod_eq_of_lt (show x.toNat / 2 + c.toNat / 2 < 2 ^ w by omega),
    Nat.mod_eq_of_lt (show x.toNat % 2 * (c.toNat % 2) < 2 ^ w by omega), hlow,
    Nat.mod_eq_of_lt (show (x.toNat + c.toNat) / 2 < 2 ^ w by omega)]
  exact ⟨trivial, rfl⟩

/-- If `N` fits in `ℓ` binary digits, the canonical length of `a * N + b` for any natural
`a, b` is at most `ℓ + ⌈log₂(a+b+1)⌉`, even without an extra digit. Derived here. -/
theorem size_mul_add_le {N ℓ : ℕ} (h : N.size ≤ ℓ) (a b : ℕ) :
    (a * N + b).size ≤ ℓ + Nat.clog 2 (a + b + 1) := by
  rw [Nat.size_le, Nat.add_comm ℓ, pow_add]
  calc
    _ ≤ a * 2 ^ ℓ + b * 2 ^ ℓ := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.size_le.mp h).le)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    _ = (a + b) * 2 ^ ℓ := (Nat.add_mul ..).symm
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.le_pow_clog Nat.one_lt_two (a + b + 1))
      (Nat.pow_pos (by decide))

/-- The ceiling of $(3n+1)(4/3)^n$ for any natural `n`, using a single ceiling division.

Source: the loop-count example on the page *Multiword counters on the word RAM*.
[U. Schöning, *A Probabilistic Algorithm for k-SAT and Constraint Satisfaction Problems*
(FOCS 1999, pp. 410–414)][schoening1999probabilistic] (not read; unverified). -/
def loopCount (n : ℕ) : ℕ := ((3 * n + 1) * 4 ^ n) ⌈/⌉ (3 ^ n)

/-- For every natural `n`, the binary length of `loopCount n` is strictly greater than
`⌊n/3⌋` and at most `4n+1`. Derived here. -/
theorem size_loopCount (n : ℕ) :
    n / 3 < (loopCount n).size ∧ (loopCount n).size ≤ 4 * n + 1 := by
  have hp : 0 < 3 ^ n := Nat.pow_pos (by decide)
  constructor
  · rw [Nat.lt_size]
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      3 ^ n * 2 ^ (n / 3) ≤ 4 ^ n := by
        apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
        rw [Nat.mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 3, pow_mul]
        calc
          _ ≤ (3 ^ 3) ^ n * 2 ^ n := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by decide) (by omega))
          _ ≤ _ := by
            rw [← Nat.mul_pow, ← pow_mul, Nat.mul_comm n 3, pow_mul]
            exact Nat.pow_le_pow_left (by decide) _
      _ ≤ (3 * n + 1) * 4 ^ n := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 3 ^ n * loopCount n := (ceilDiv_le_iff_le_mul hp).mp le_rfl
  · have h : 3 * n + 1 ≤ 4 ^ n := by
      cases n with
      | zero => decide
      | succ k => have := Nat.mul_le_pow (by decide : 4 ≠ 1) (k + 1); omega
    rw [← Nat.size_pow]
    apply Nat.size_le_size
    apply (ceilDiv_le_iff_le_mul hp).mpr
    calc
      _ ≤ 4 ^ n * 4 ^ n := Nat.mul_le_mul_right _ h
      _ = 2 ^ (4 * n) := by rw [← Nat.mul_pow, pow_mul]; rfl
      _ ≤ _ := Nat.le_mul_of_pos_left _ hp

/-- For every logarithmically bounded word width `bits`, the loop count eventually does not
fit in one word: it is at least `2 ^ bits n` for all sufficiently large `n`. Derived here. -/
theorem loopCount_exceeds_word {bits : ℕ → ℕ} (h : FineGrainedWidth bits) :
    ∃ n₀, ∀ n ≥ n₀, 2 ^ bits n ≤ loopCount n := by
  obtain ⟨C, M, hC⟩ := (fineGrainedWidth_iff bits).mp h
  refine ⟨max M (2 ^ (2 * (3 * C + 1))), fun n hn => ?_⟩
  obtain ⟨hm, hp⟩ := max_le_iff.mp hn
  have hn' := (Nat.pow_pos (by decide : 0 < 2)).trans_le hp
  have hlog := (Nat.le_log2 hn'.ne').mpr hp
  let k := n.log2 / 2
  have hk : 3 * C + 1 ≤ k := by omega
  have hmul : 3 * C * n.log2 + n.log2 ≤ k * (2 * k + 1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul hk (by omega)
  have hsq := (Nat.two_mul_sq_add_one_le_two_pow_two_mul k).trans
    ((Nat.pow_le_pow_right (by decide) (show 2 * k ≤ n.log2 by omega)).trans
      (Nat.log2_self_le hn'.ne'))
  rw [Nat.mul_add, Nat.mul_left_comm k 2, ← sq, Nat.mul_one, Nat.mul_assoc 3] at hmul
  exact Nat.lt_size.mp (lt_of_le_of_lt (hC n hm) (lt_of_le_of_lt (by omega) (size_loopCount n).1))

/-- For every stored `ℓ`-digit counter `N`, with word operands `a, b` in registers 2 and 3
and enough cells for the result, `p` started at zero must halt with `a*N+b` in the same
layout. The output length is bounded by `ℓ + ⌈log₂(a+b+1)⌉ + 1`, and the instruction budget
is `C` times that bound, including constant overhead on the empty input. -/
def MultiplyAdds (p : List Instruction) (C : ℕ) : Prop :=
  ∀ {w S ℓ N : ℕ} (s : State w S), Stores s ℓ N →
    let a := (s.reg 2).toNat
    let b := (s.reg 3).toNat
    let bound := ℓ + Nat.clog 2 (a + b + 1) + 1
    (a * N + b).size ≤ S → ∃ t ≤ C * bound, ∃ u, runExact p t { s with pc := 0 } = some u ∧
      ∃ m ≤ bound, Stores u m (a * N + b)

/-- `Build mulAdd next target s N calls time` records a trace from a stored counter `N` in
state `s` to `target`, with exactly `calls` multiply-add calls and `time` charged instructions.
Register 4 selects stop (zero) or continue (nonzero), charging one branch per test. Stopping
requires `N = target` stored in exactly `target.size` cells. Each continuation runs `mulAdd`
to replace `N` by `a*N+b` using registers 2 and 3, then runs `next` to prepare the next
decision and operands while retaining the new value. Both programs must halt. Only the
program counter resets between routines. -/
inductive Build (mulAdd next : List Instruction) (target : ℕ) :
    State w S → ℕ → ℕ → ℕ → Prop where
  | stop {s : State w S} (done : s.reg 4 = 0) (out : Stores s target.size target) :
      Build mulAdd next target s target 0 1
  | more {s u v : State w S} {ℓ m N calls t t₁ t₂ : ℕ}
      (go : s.reg 4 ≠ 0) (input : Stores s ℓ N)
      (mul : runExact mulAdd t₁ { s with pc := 0 } = some u)
      (out : Stores u m ((s.reg 2).toNat * N + (s.reg 3).toNat))
      (control : runExact next t₂ { u with pc := 0 } = some v)
      (rest : Build mulAdd next target v ((s.reg 2).toNat * N + (s.reg 3).toNat) calls t) :
      Build mulAdd next target s N (calls + 1) (1 + t₁ + t₂ + t)

/-- For some logarithmically bounded widths `bits` and memory sizes `cells` satisfying
`m ≤ cells m ≤ 2 ^ bits m` at every input length `m`, the setup and control programs
`init, next` and the routine `mulAdd` must build `loopCount n` at its binary length for
every natural `n`. The only input is `n` followed by `n` zero words. Setup leaves an empty
counter. The `Build` trace uses at most `C*(n+1)` multiply-add calls and the whole run costs
at most `C*(n+1)^2` instructions, including setup, control and stop tests. -/
def BuildsLoopCount (init next mulAdd : List Instruction) (C : ℕ) : Prop :=
  ∃ bits cells : ℕ → ℕ, FineGrainedWidth bits ∧ ∀ n : ℕ,
    ∃ (s : State (bits (n + 1)) (cells (n + 1))) (setup calls time : ℕ),
      RunsIn init bits cells (n := n + 1) (fun i => if i.val = 0 then BitVec.ofNat _ n else 0)
        setup s ∧ Stores s 0 0 ∧ Build mulAdd next (loopCount n) s 0 calls time ∧
      calls ≤ C * (n + 1) ∧ setup + time ≤ C * (n + 1) ^ 2

end Cslib.Computability.Machines.WordRAM.MultiwordCounter
