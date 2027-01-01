/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Routines
public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.Encoding

/-!
# The oracles of log-space register programs

A register program (`Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Cmd`) describes a
nondeterministic log-space computation on an input `x` when its registers start empty and it
reaches the input only through two oracles: `guess`, which answers any single bit, and `read`,
which answers a two-bit code of the input symbol at a position given in binary.

Positions follow the read-only input tape of CSLib's multi-tape machines
(`Turing.Cfg.inputSymbol`): position `0` and every position from `|x| + 1` on hold the blank,
and position `p` with `1 ≤ p ≤ |x|` holds `x[p - 1]`. A register holding the bits
`w = [w₀, w₁, …]` (top of the stack first) addresses position `w₀ + 2 w₁ + 4 w₂ + ⋯`, least
significant bit on top; the empty register addresses position `0`. In particular the numeral
`bin w p` of `CSLibExt/Complexity/InteractiveProofs/IPSubsetPSPACE/Routines.lean` addresses
position `p` when $p < 2^w$ (`Cslib.Complexity.RegProgNL.addrVal_bin`).

A `read` call `call read i o` pushes the code `symBits a = [a.isSome, a.getD false]` of the symbol
`a` onto register `o`, its presence bit on top; on an empty register `o` it leaves exactly
`symBits a`.

## Main definitions

- `Cslib.Complexity.RegProgNL.NLOracle`: the two oracles.
- `Cslib.Complexity.RegProgNL.addrVal`: the position addressed by a register.
- `Cslib.Complexity.RegProgNL.symBits`: the two-bit code of an input symbol.
- `Cslib.Complexity.RegProgNL.nlRet`: the answers of the oracles on an input.

The input symbol at a position is `inputTapeAt` of `Cslib.Complexity.FOTC.Internal`.
-/

@[expose] public section

namespace Cslib.Complexity.RegProgNL

/-- **The oracles of log-space register programs.** `guess` answers any one-bit list and `read`
answers the two-bit code of the input symbol at the position addressed by the queried
register. -/
inductive NLOracle where
  | guess
  | read
  deriving DecidableEq

/-- **Binary addresses, least significant bit first.** `addrVal [] = 0` and
`addrVal (b :: w) = b + 2 * addrVal w`, so the list $[w_0, w_1, \dots, w_{m-1}]$ denotes
$\sum_j w_j 2^j$. -/
def addrVal : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + 2 * addrVal w

-- **The input symbol at a position.** `inputTapeAt x p` is the blank `none` for $p = 0$ and for
-- $p > |x|$, and `some x[p - 1]` for $1 \le p \le |x|$.
export Cslib.Complexity.FOTC.Internal (inputTapeAt)

/-- **Two-bit codes of input symbols.** The blank is coded `[false, false]` and the bit $b$ is
coded `[true, b]`. -/
def symBits : Option Bool → List Bool
  | none => [false, false]
  | some b => [true, b]

/-- **Codes of symbols.** The code of a symbol is its presence bit followed by its value bit,
`false` for the blank. -/
theorem symBits_eq (a : Option Bool) : symBits a = [a.isSome, a.getD false] := by
  cases a <;> rfl

/-- **The oracle answers on an input.** On the input $x$, `guess` answers every one-bit list on
every query, and `read` answers the query $w$ with the reversed code
`(symBits (inputTapeAt x (addrVal w))).reverse`. Since a call pushes its answer reversed, a call
`call read i o` turns register `o` into `symBits (inputTapeAt x (addrVal (s i))) ++ s o`, presence
bit on top. -/
def nlRet (x : List Bool) : NLOracle → List Bool → List Bool → Prop
  | .guess, _, out => out.length = 1
  | .read, w, out => out = (symBits (inputTapeAt x (addrVal w))).reverse

open Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE in
/-- **Numerals as addresses.** The numeral `bin w v` (least significant bit first) addresses
position $v mod 2^w$. -/
theorem addrVal_bin : ∀ w v, addrVal (bin w v) = v % 2 ^ w
  | 0, v => by simp [bitsOfNat, addrVal, Nat.mod_one]
  | w + 1, v => by
    rw [bitsOfNat, addrVal, addrVal_bin w (v / 2), pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

section Exec

open Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE Function

variable {R P : Type} [DecidableEq R] {body : P → Cmd R NLOracle P} {x : List Bool} {B n : ℕ}
  {i o : R} {s s' : Regs R}

/-- **`read` calls.** A call `call read i o` at depth $n$ runs within the bound $B$ from `s` to
`s'` exactly when `s'` is `s` with `symBits (inputTapeAt x (addrVal (s i)))` pushed onto register
`o` (presence bit on top) and `s'` fits the bound. -/
theorem exec_read_iff :
    Exec body (nlRet x) B n (.call .read i o) s s' ↔
      s' = update s o (symBits (inputTapeAt x (addrVal (s i))) ++ s o) ∧ Fits B n s' := by
  constructor
  · intro h
    cases h with
    | call hret hF =>
      simp only [nlRet] at hret
      subst hret
      simp only [List.reverse_reverse] at hF ⊢
      exact ⟨by simp, hF⟩
  · rintro ⟨rfl, hF⟩
    have := Exec.call (body := body) (Ret := nlRet x) (B := B) (n := n) (j := NLOracle.read)
      (i := i) (o := o) (s := s) (out := (symBits (inputTapeAt x (addrVal (s i)))).reverse) rfl
      (by rwa [List.reverse_reverse])
    rwa [List.reverse_reverse] at this

/-- **`guess` calls.** A call `call guess i o` at depth $n$ runs within the bound $B$ from `s` to
`s'` exactly when `s'` is `s` with some bit pushed onto register `o` and `s'` fits the bound. -/
theorem exec_guess_iff :
    Exec body (nlRet x) B n (.call .guess i o) s s' ↔
      ∃ b : Bool, s' = update s o (b :: s o) ∧ Fits B n s' := by
  constructor
  · intro h
    cases h with
    | @call _ _ _ _ _ out hret hF =>
      simp only [nlRet] at hret
      match out, hret, hF with
      | [b], _, hF => exact ⟨b, rfl, hF⟩
  · rintro ⟨b, rfl, hF⟩
    exact Exec.call (out := [b]) (by simp [nlRet]) hF

end Exec

end Cslib.Complexity.RegProgNL
