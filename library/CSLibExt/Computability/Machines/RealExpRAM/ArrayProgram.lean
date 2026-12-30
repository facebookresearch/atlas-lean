/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM.Structured
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Array programs for the unit-cost real RAM

A program of `Cslib.Computability.RealExpRAM.run` addresses its memory by hand. This file adds a
language of programs on named arrays, with nested expressions, finite sums and products, and loops
of a computed length, and shows that the real RAM runs its programs with a constant overhead: a
bound on the cost of an array program is a bound, up to a constant factor, on the number of
instructions of one RAM program for all inputs.

## Main definitions

* `Store`: the values of the arrays, some of natural and some of real numbers.
* `NatExpr` and `RealExpr`: expressions of natural and real value, with their values
  `NatExpr.eval`, `RealExpr.eval` and their costs `NatExpr.cost`, `RealExpr.cost`.
* `Cmd`: array programs, with their effect `Cmd.eval` on a store and their cost `Cmd.cost`.
* `Cmd.Spec p ρ s C Q`: from the store `s`, with the variables `ρ`, the program `p` costs at most
  `C` and ends on a store satisfying `Q`.

## Main results

* `exists_run`: for an array program and a final expression there are one RAM program and one
  constant `K` such that, on every input of size `n ≥ 1`, the RAM program halts with the value of
  the expression within `K` times the sum of `n` and of the two costs.
* `Cmd.Spec.seq`, `Cmd.Spec.loop`, `Cmd.Spec.loop_setNat` and `Cmd.Spec.loop_setReal`: rules for
  specifications; `Cmd.Spec.frame`: a program keeps the arrays that it never writes.
* `NatExpr.cost_le` and `RealExpr.cost_le`: an expression with nesting depth `k` of sums and
  products, each of at most `M` terms, costs at most its size times `M ^ k`.

## Conventions

Arrays are infinite and are named by natural numbers; the array `a` of natural numbers and the
array `a` of real numbers are different arrays. Variables are named by natural numbers, hold
natural numbers and are bound by sums, products, loops and `RealExpr.letNat`; the value of the
variables is a function `ρ : ℕ → ℕ`. A run starts with the input in the array `0` of real
numbers, all other entries `0`, the variable `0` equal to the size `n` of the input and the other
variables equal to `0`.
-/

@[expose] public section

open Finset

namespace Cslib.Computability.RealExpRAM.ArrayProgram

open Prog

local infixr:30 " ;; " => Prog.seq

/-- **Store of an array program.** The values of infinitely many infinite arrays of natural
numbers and of infinitely many infinite arrays of real numbers, both named by natural numbers. -/
structure Store where
  /-- `nat a i` is entry `i` of the array `a` of natural numbers. -/
  nat : ℕ → ℕ → ℕ
  /-- `real a i` is entry `i` of the array `a` of real numbers. -/
  real : ℕ → ℕ → ℝ

namespace Store

-- Write to an array of natural numbers. The store `s` with entry `i` of the array `a` of natural
-- numbers replaced by `v`.
def setNat (s : Store) (a i v : ℕ) : Store :=
  { s with nat := Function.update s.nat a (Function.update (s.nat a) i v) }

-- Write to an array of real numbers. The store `s` with entry `i` of the array `a` of real numbers
-- replaced by `v`.
def setReal (s : Store) (a i : ℕ) (v : ℝ) : Store :=
  { s with real := Function.update s.real a (Function.update (s.real a) i v) }

-- After writing `v` to entry `i` of the array `a` of natural numbers, that array is the old one
-- with the value at `i` replaced by `v`.
theorem setNat_nat_self (s : Store) (a i v : ℕ) :
    (s.setNat a i v).nat a = Function.update (s.nat a) i v :=
  Function.update_self ..

-- Writing to the array `a` of natural numbers changes no other array `b` of natural numbers.
theorem setNat_nat_of_ne (s : Store) {a b : ℕ} (h : b ≠ a) (i v : ℕ) :
    (s.setNat a i v).nat b = s.nat b :=
  Function.update_of_ne h _ _

-- After writing `v` to entry `i` of the array `a` of real numbers, that array is the old one with
-- the value at `i` replaced by `v`.
private theorem setReal_real_self (s : Store) (a i : ℕ) (v : ℝ) :
    (s.setReal a i v).real a = Function.update (s.real a) i v :=
  Function.update_self ..

-- Writing to the array `a` of real numbers changes no other array `b` of real numbers.
private theorem setReal_real_of_ne (s : Store) {a b : ℕ} (h : b ≠ a) (i : ℕ) (v : ℝ) :
    (s.setReal a i v).real b = s.real b :=
  Function.update_of_ne h _ _

end Store

-- Sum or product over an initial segment. For natural `N`, this is the sum `f 0 + ⋯ + f (N - 1)` if
-- `b` is `true` and the product `f 0 * ⋯ * f (N - 1)` if `b` is `false`.
def bigOp {M : Type*} [CommSemiring M] (b : Bool) (N : ℕ) (f : ℕ → M) : M :=
  if b then ∑ i ∈ range N, f i else ∏ i ∈ range N, f i

/-- **Expression of natural value.** The constructors are `var x`, a variable; `lit k`, the
number `k`; `get a i`, entry `i` of the array `a` of natural numbers; `add`, `mul` and `sub`, the
sum, product and truncated difference; `le e a i`, which is `1` if `e` is at most entry `i` of the
array `a` of real numbers and `0` otherwise; and `big b x e f`, the sum (for `b = true`) or product
(for `b = false`) of `f` for the variable `x` running from `0` to `e - 1`. `NatExpr.eval` gives the
values. -/
inductive NatExpr where
  | var (x : ℕ)
  | lit (k : ℕ)
  | get (a : ℕ) (i : NatExpr)
  | add (e f : NatExpr)
  | mul (e f : NatExpr)
  | sub (e f : NatExpr)
  | le (e : NatExpr) (a : ℕ) (i : NatExpr)
  | big (b : Bool) (x : ℕ) (e f : NatExpr)

/-- **Expression of real value.** The constructors are `nat e`, an expression of natural value;
`get a i`, entry `i` of the array `a` of real numbers; `add`, `sub`, `mul`, `div` and `exp`, the
field operations and the exponential; `big b x e f`, the sum (for `b = true`) or product (for
`b = false`) of `f` for the variable `x` running from `0` to `e - 1`; and `letNat x e f`, the value
of `f` with the variable `x` set to the value of `e`. `RealExpr.eval` gives the values. -/
inductive RealExpr where
  | nat (e : NatExpr)
  | get (a : ℕ) (i : NatExpr)
  | add (e f : RealExpr)
  | sub (e f : RealExpr)
  | mul (e f : RealExpr)
  | div (e f : RealExpr)
  | exp (e : RealExpr)
  | big (b : Bool) (x : ℕ) (e : NatExpr) (f : RealExpr)
  | letNat (x : ℕ) (e : NatExpr) (f : RealExpr)

/-- **Array program.** The constructors are `setNat a i e` and `setReal a i e`, which write the
value of `e` to entry `i` of the array `a` of natural or of real numbers; `seq p q`, `p` followed by
`q`; and `loop x e p`, which runs `p` for the variable `x` from `0` to `e - 1`, where `e` is
evaluated once, before the first iteration. `Cmd.eval` gives the effect of a program. -/
inductive Cmd where
  | setNat (a : ℕ) (i e : NatExpr)
  | setReal (a : ℕ) (i : NatExpr) (e : RealExpr)
  | seq (p q : Cmd)
  | loop (x : ℕ) (e : NatExpr) (p : Cmd)

/-! ### Semantics -/

open Classical in
/-- **Value of an expression of natural value** on the store `s`, with the values `ρ` of the
variables. Differences are truncated at `0`, and `le e a i` compares real numbers. -/
noncomputable def NatExpr.eval (s : Store) : NatExpr → (ℕ → ℕ) → ℕ
  | var x, ρ => ρ x
  | lit k, _ => k
  | get a i, ρ => s.nat a (i.eval s ρ)
  | add e f, ρ => e.eval s ρ + f.eval s ρ
  | mul e f, ρ => e.eval s ρ * f.eval s ρ
  | sub e f, ρ => e.eval s ρ - f.eval s ρ
  | le e a i, ρ => if (e.eval s ρ : ℝ) ≤ s.real a (i.eval s ρ) then 1 else 0
  | big b x e f, ρ => bigOp b (e.eval s ρ) fun t => f.eval s (Function.update ρ x t)

/-- **Value of an expression of real value** on the store `s`, with the values `ρ` of the
variables. Division by `0` gives `0`. -/
noncomputable def RealExpr.eval (s : Store) : RealExpr → (ℕ → ℕ) → ℝ
  | nat e, ρ => e.eval s ρ
  | get a i, ρ => s.real a (i.eval s ρ)
  | add e f, ρ => e.eval s ρ + f.eval s ρ
  | sub e f, ρ => e.eval s ρ - f.eval s ρ
  | mul e f, ρ => e.eval s ρ * f.eval s ρ
  | div e f, ρ => e.eval s ρ / f.eval s ρ
  | exp e, ρ => Real.exp (e.eval s ρ)
  | big b x e f, ρ => bigOp b (e.eval s ρ) fun t => f.eval s (Function.update ρ x t)
  | letNat x e f, ρ => f.eval s (Function.update ρ x (e.eval s ρ))

-- Iterated steps. The store reached from `s` by the steps `f 0`, `f 1`, …, `f (N - 1)`, in this
-- order, where `N` is the second argument.
def runLoop (f : ℕ → Store → Store) : ℕ → Store → Store
  | 0, s => s
  | k + 1, s => f k (runLoop f k s)

/-- **Effect of an array program.** The final store of the program started on the store `s`, with
the values `ρ` of the variables. -/
noncomputable def Cmd.eval : Cmd → (ℕ → ℕ) → Store → Store
  | setNat a i e, ρ, s => s.setNat a (i.eval s ρ) (e.eval s ρ)
  | setReal a i e, ρ, s => s.setReal a (i.eval s ρ) (e.eval s ρ)
  | seq p q, ρ, s => q.eval ρ (p.eval ρ s)
  | loop x e p, ρ, s => runLoop (fun t => p.eval (Function.update ρ x t)) (e.eval s ρ) s

/-! ### Costs -/

/-- **Cost of an expression of natural value.** A variable and a number cost `1`, a read from an
array costs `6` more than its index, the operations cost `1` (sum and product) or `3` (difference
and comparison) more than their arguments, and a sum or product of `N` terms costs the cost of its
limit, the costs of its terms, and `4 * N + 4`. -/
noncomputable def NatExpr.cost (s : Store) : NatExpr → (ℕ → ℕ) → ℕ
  | var _, _ => 1
  | lit _, _ => 1
  | get _ i, ρ => i.cost s ρ + 6
  | add e f, ρ => e.cost s ρ + f.cost s ρ + 1
  | mul e f, ρ => e.cost s ρ + f.cost s ρ + 1
  | sub e f, ρ => e.cost s ρ + f.cost s ρ + 3
  | le e _ i, ρ => e.cost s ρ + (i.cost s ρ + 6) + 3
  | big _ x e f, ρ =>
    e.cost s ρ + ∑ t ∈ range (e.eval s ρ), (f.cost s (Function.update ρ x t) + 4) + 4

/-- **Cost of an expression of real value.** A read from an array costs `6` more than its index,
each operation and `letNat` cost `1` more than their arguments, and a sum or product of `N` terms
costs the cost of its limit, the costs of its terms, and `4 * N + 4`. An expression of natural
value keeps its cost. -/
noncomputable def RealExpr.cost (s : Store) : RealExpr → (ℕ → ℕ) → ℕ
  | nat e, ρ => e.cost s ρ
  | get _ i, ρ => i.cost s ρ + 6
  | add e f, ρ => e.cost s ρ + f.cost s ρ + 1
  | sub e f, ρ => e.cost s ρ + f.cost s ρ + 1
  | mul e f, ρ => e.cost s ρ + f.cost s ρ + 1
  | div e f, ρ => e.cost s ρ + f.cost s ρ + 1
  | exp e, ρ => e.cost s ρ + 1
  | big _ x e f, ρ =>
    e.cost s ρ + ∑ t ∈ range (e.eval s ρ), (f.cost s (Function.update ρ x t) + 4) + 4
  | letNat x e f, ρ => e.cost s ρ + f.cost s (Function.update ρ x (e.eval s ρ)) + 1

/-- **Cost of an array program** started on the store `s` with the values `ρ` of the variables. A
write costs `6` more than its index and its value, and a loop of `N` iterations costs the cost of
its limit, the costs of its iterations, each on the store that it meets, and `3 * N + 3`. -/
noncomputable def Cmd.cost : Cmd → (ℕ → ℕ) → Store → ℕ
  | setNat _ i e, ρ, s => i.cost s ρ + e.cost s ρ + 6
  | setReal _ i e, ρ, s => i.cost s ρ + e.cost s ρ + 6
  | seq p q, ρ, s => p.cost ρ s + q.cost ρ (p.eval ρ s)
  | loop x e p, ρ, s => e.cost s ρ + ∑ t ∈ range (e.eval s ρ), (p.cost (Function.update ρ x t)
      (runLoop (fun u => p.eval (Function.update ρ x u)) t s) + 3) + 3

/-! ### Compiler -/

-- Offset of entry `i` of the array of tag `a`: the pairs `(a, i)` get distinct offsets.
private def cell (a i : ℕ) : ℕ := (a + i) * (a + i) + i

-- Puts the address of entry `mem t` of the array of tag `a` in word `t + 1`.
private def addr (a t : ℕ) : Prog :=
  iLit (t + 1) a ;; iAdd (t + 1) (t + 1) t ;; iMul (t + 1) (t + 1) (t + 1) ;;
    iAdd (t + 1) (t + 1) t ;; iAdd (t + 1) (t + 1) 0

-- Adds or multiplies word `u` into word `t`.
private def accum (b : Bool) (t u : ℕ) : Prog := if b then iAdd t t u else iMul t t u

-- The sum or product, in word `t`, of the values that `body` leaves in word `t + 3`.
private def bigLoop (b : Bool) (t : ℕ) (limit body : Prog) : Prog :=
  limit ;; iSub (t + 1) (t + 1) 1 ;; iLit t (if b then 0 else 1) ;; iLit (t + 2) 0 ;;
    Prog.loop (t + 2) (t + 1) (body ;; accum b t (t + 3) ;; iAdd (t + 2) (t + 2) 1)

-- Code leaving the value of an expression in word `t`; the variable `x` is in word `σ x`.
private def NatExpr.comp : NatExpr → (ℕ → ℕ) → ℕ → Prog
  | var x, σ, t => iAdd t (σ x) 3
  | lit k, _, t => iLit t k
  | get a i, σ, t => i.comp σ t ;; addr (2 * a) t ;; iRead t (t + 1)
  | add e f, σ, t => e.comp σ t ;; f.comp σ (t + 1) ;; iAdd t t (t + 1)
  | mul e f, σ, t => e.comp σ t ;; f.comp σ (t + 1) ;; iMul t t (t + 1)
  | sub e f, σ, t => e.comp σ t ;; f.comp σ (t + 1) ;;
      Prog.ite t (t + 1) (iLit t 0) (iSub t t (t + 1))
  | le e a i, σ, t => e.comp σ t ;; (i.comp σ (t + 1) ;; addr (2 * a + 1) (t + 1) ;;
      iRead (t + 1) (t + 1 + 1)) ;; Prog.ite t (t + 1) (iLit t 1) (iLit t 0)
  | big b x e f, σ, t =>
      bigLoop b t (e.comp σ (t + 1)) (f.comp (Function.update σ x (t + 2)) (t + 3))

-- Code leaving the value of an expression in word `t`; the variable `x` is in word `σ x`.
private def RealExpr.comp : RealExpr → (ℕ → ℕ) → ℕ → Prog
  | nat e, σ, t => e.comp σ t
  | get a i, σ, t => i.comp σ t ;; addr (2 * a + 1) t ;; iRead t (t + 1)
  | add e f, σ, t => e.comp σ t ;; f.comp σ (t + 1) ;; iAdd t t (t + 1)
  | sub e f, σ, t => e.comp σ t ;; f.comp σ (t + 1) ;; iSub t t (t + 1)
  | mul e f, σ, t => e.comp σ t ;; f.comp σ (t + 1) ;; iMul t t (t + 1)
  | div e f, σ, t => e.comp σ t ;; f.comp σ (t + 1) ;; .op (.div t t (t + 1))
  | exp e, σ, t => e.comp σ t ;; .op (.exp t t)
  | big b x e f, σ, t =>
      bigLoop b t (e.comp σ (t + 1)) (f.comp (Function.update σ x (t + 2)) (t + 3))
  | letNat x e f, σ, t => e.comp σ t ;; f.comp (Function.update σ x t) (t + 1) ;; iAdd t (t + 1) 3

-- Code of an array program that uses the words from `t` as registers.
private def Cmd.comp : Cmd → (ℕ → ℕ) → ℕ → Prog
  | setNat a i e, σ, t => i.comp σ t ;; addr (2 * a) t ;; e.comp σ (t + 2) ;; iWrite (t + 1) (t + 2)
  | setReal a i e, σ, t =>
      i.comp σ t ;; addr (2 * a + 1) t ;; e.comp σ (t + 2) ;; iWrite (t + 1) (t + 2)
  | seq p q, σ, t => p.comp σ t ;; q.comp σ t
  | loop x e p, σ, t => e.comp σ t ;; iSub t t 1 ;; iLit (t + 1) 0 ;;
      Prog.loop (t + 1) t (p.comp (Function.update σ x (t + 1)) (t + 2) ;; iAdd (t + 1) (t + 1) 1)

-- Number of registers that the code of an expression uses.
private def NatExpr.regs : NatExpr → ℕ
  | var _ => 1
  | lit _ => 1
  | get _ i => i.regs + 2
  | add e f => e.regs + f.regs + 1
  | mul e f => e.regs + f.regs + 1
  | sub e f => e.regs + f.regs + 1
  | le e _ i => e.regs + i.regs + 3
  | big _ _ e f => e.regs + f.regs + 3

-- Number of registers that the code of an expression uses.
private def RealExpr.regs : RealExpr → ℕ
  | nat e => e.regs
  | get _ i => i.regs + 2
  | add e f => e.regs + f.regs + 1
  | sub e f => e.regs + f.regs + 1
  | mul e f => e.regs + f.regs + 1
  | div e f => e.regs + f.regs + 1
  | exp e => e.regs + 1
  | big _ _ e f => e.regs + f.regs + 3
  | letNat _ e f => e.regs + f.regs + 1

-- Number of registers that the code of an array program uses.
private def Cmd.regs : Cmd → ℕ
  | setNat _ i e => i.regs + e.regs + 3
  | setReal _ i e => i.regs + e.regs + 3
  | seq p q => p.regs + q.regs
  | loop _ e p => e.regs + p.regs + 2

/-! ### Compiler correctness -/

private theorem bigOp_zero {M : Type*} [CommSemiring M] (b : Bool) (f : ℕ → M) :
    bigOp b 0 f = if b then 0 else 1 := by
  cases b <;> simp [bigOp]

private theorem bigOp_succ {M : Type*} [CommSemiring M] (b : Bool) (N : ℕ) (f : ℕ → M) :
    bigOp b (N + 1) f = if b then bigOp b N f + f N else bigOp b N f * f N := by
  cases b <;> simp [bigOp, sum_range_succ, prod_range_succ]

private theorem bigOp_natCast (b : Bool) (N : ℕ) (f : ℕ → ℕ) :
    ((bigOp b N f : ℕ) : ℝ) = bigOp b N fun i => (f i : ℝ) := by
  cases b <;> simp [bigOp]

private theorem cell_inj {a i b j : ℕ} (h : cell a i = cell b j) : a = b ∧ i = j := by
  unfold cell at h
  have key : a + i = b + j := by
    rcases lt_trichotomy (a + i) (b + j) with hlt | heq | hlt
    · nlinarith
    · exact heq
    · nlinarith
  rw [key] at h
  omega

/-- Evaluates reads of updated memories, deciding the address comparisons with `omega`. -/
local macro "upd" : tactic =>
  `(tactic| simp (disch := omega) only [Function.update_self, Function.update_of_ne])

-- A loop whose iterations have their own cost bounds.
private theorem spec_loop {a b : ℕ} {body : Prog} (I : ℕ → (ℕ → ℝ) → Prop) (N : ℕ) (C : ℕ → ℕ)
    (hstep : ∀ t < N, ∀ mem, I t mem → mem a ≤ mem b ∧ Spec body mem (C t) (I (t + 1)))
    (hstop : ∀ mem, I N mem → ¬ mem a ≤ mem b) {mem : ℕ → ℝ} (h0 : I 0 mem) :
    Spec (Prog.loop a b body) mem (∑ t ∈ range N, (C t + 2) + 1) (I N) := by
  suffices ∀ d t, t + d = N → ∀ mem, I t mem →
      Spec (Prog.loop a b body) mem (∑ u ∈ Ico t N, (C u + 2) + 1) (I N) by
    simpa using this N 0 (by omega) mem h0
  intro d
  induction d with
  | zero =>
    intro t ht mem hI
    obtain rfl : t = N := by omega
    exact ⟨mem, 1, Exec.loopDone (hstop mem hI), by simp, hI⟩
  | succ d ih =>
    intro t ht mem hI
    obtain ⟨hab, m₁, c₁, hb, hc₁, hI₁⟩ := hstep t (by omega) mem hI
    obtain ⟨m₂, c₂, hl, hc₂, hI₂⟩ := ih (t + 1) (by omega) m₁ hI₁
    refine ⟨m₂, c₁ + c₂ + 2, Exec.loopStep hab hb hl, ?_, hI₂⟩
    rw [sum_eq_sum_Ico_succ_bot (by omega : t < N)]
    omega

-- Registers of the running code: `B`, `1` and `0` in words `0`, `1` and `3`, and the variables.
private structure Regs (B : ℕ) (σ : ℕ → ℕ) (t : ℕ) (ρ : ℕ → ℕ) (mem : ℕ → ℝ) : Prop where
  four : 4 ≤ t
  lt : ∀ x, σ x < t
  base : mem 0 = B
  one : mem 1 = 1
  zero : mem 3 = 0
  var : ∀ x, mem (σ x) = ρ x

-- The arrays of a store, laid out from address `B`.
private structure Arr (B : ℕ) (s : Store) (mem : ℕ → ℝ) : Prop where
  nat : ∀ a i, mem (B + cell (2 * a) i) = s.nat a i
  real : ∀ a i, mem (B + cell (2 * a + 1) i) = s.real a i

private theorem Regs.of_eq {B t : ℕ} {σ ρ : ℕ → ℕ} {mem mem' : ℕ → ℝ} (h : Regs B σ t ρ mem)
    {t' : ℕ} (ht : t ≤ t') (he : ∀ r < t, mem' r = mem r) : Regs B σ t' ρ mem' where
  four := h.four.trans ht
  lt x := (h.lt x).trans_le ht
  base := by rw [he 0 (by have := h.four; omega), h.base]
  one := by rw [he 1 (by have := h.four; omega), h.one]
  zero := by rw [he 3 (by have := h.four; omega), h.zero]
  var x := by rw [he _ (h.lt x), h.var]

private theorem Regs.bind {B t : ℕ} {σ ρ : ℕ → ℕ} {mem : ℕ → ℝ} {t' : ℕ} (h : Regs B σ t' ρ mem)
    (x : ℕ) {k : ℕ} (ht : t < t') (hk : mem t = k) :
    Regs B (Function.update σ x t) t' (Function.update ρ x k) mem where
  four := h.four
  lt y := by
    by_cases hy : y = x
    · subst hy; rwa [Function.update_self]
    · rw [Function.update_of_ne hy]; exact h.lt y
  base := h.base
  one := h.one
  zero := h.zero
  var y := by
    by_cases hy : y = x
    · subst hy; simp only [Function.update_self, hk]
    · simp only [Function.update_of_ne hy, h.var]

private theorem Arr.of_eq {B : ℕ} {s : Store} {mem mem' : ℕ → ℝ} (h : Arr B s mem)
    (he : ∀ r, B ≤ r → mem' r = mem r) : Arr B s mem' where
  nat a i := by rw [he _ (by omega), h.nat]
  real a i := by rw [he _ (by omega), h.real]

private theorem spec_addr {B a t i : ℕ} {mem : ℕ → ℝ} (ht : 4 ≤ t) (h0 : mem 0 = B)
    (hi : mem t = i) :
    Spec (addr a t) mem 5 fun m => m (t + 1) = ((B + cell a i : ℕ) : ℝ) ∧
      ∀ r, r ≠ t + 1 → m r = mem r := by
  refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + (1 + 1))) ≤ 5) fun _ h => h
  refine Spec.seq (Spec.lit' _ _ _) fun m1 h1 => ?_
  refine Spec.seq (Spec.add' _ _ _ _) fun m2 h2 => ?_
  refine Spec.seq (Spec.mul' _ _ _ _) fun m3 h3 => ?_
  refine Spec.seq (Spec.add' _ _ _ _) fun m4 h4 => ?_
  refine Spec.add ?_
  subst h1 h2 h3 h4
  refine ⟨?_, fun r hr => ?_⟩
  · upd
    rw [h0, hi]
    simp only [cell]
    push_cast
    ring
  · upd

-- The loop of a big operator, for a body that leaves its value in word `t + 3`.
private theorem spec_bigLoop {b : Bool} {B t N : ℕ} {limit body : Prog} {f : ℕ → ℝ} {C₀ : ℕ}
    {C : ℕ → ℕ} {mem : ℕ → ℝ} (ht : 4 ≤ t) (hB : t + 3 ≤ B) (h1 : mem 1 = 1)
    (hlimit : Spec limit mem C₀ fun m => m (t + 1) = N ∧ ∀ r, r < t + 1 ∨ B ≤ r → m r = mem r)
    (hbody : ∀ k < N, ∀ m : ℕ → ℝ, (∀ r, r < t ∨ B ≤ r → m r = mem r) → m (t + 2) = (k : ℝ) →
      Spec body m (C k) fun m' => m' (t + 3) = f k ∧ ∀ r, r < t + 3 ∨ B ≤ r → m' r = m r) :
    Spec (bigLoop b t limit body) mem (C₀ + ∑ k ∈ range N, (C k + 4) + 4) fun m =>
      m t = bigOp b N f ∧ ∀ r, r < t ∨ B ≤ r → m r = mem r := by
  refine Spec.mono ?_ (show C₀ + (1 + (1 + (1 + (∑ k ∈ range N, (C k + 4) + 1)))) ≤ _ by
    omega) fun _ h => h
  refine Spec.seq hlimit fun m0 ⟨hN, h0⟩ => ?_
  refine Spec.seq (Spec.sub' _ _ _ _) fun m1 e1 => ?_
  refine Spec.seq (Spec.lit' _ _ _) fun m2 e2 => ?_
  refine Spec.seq (Spec.lit' _ _ _) fun m3 e3 => ?_
  subst e1 e2 e3
  refine Spec.mono (spec_loop (fun k m => m t = bigOp b k f ∧ m (t + 1) = (N : ℝ) - 1 ∧
    m (t + 2) = k ∧ ∀ r, r < t ∨ B ≤ r → m r = mem r) N (fun k => C k + (1 + 1)) ?_ ?_ ?_)
    (by simp [add_assoc]) fun m h => ⟨h.1, h.2.2.2⟩
  · rintro k hk m ⟨hacc, hlim, hcnt, hfr⟩
    refine ⟨?_, ?_⟩
    · rw [hcnt, hlim]
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      linarith
    · refine Spec.seq (hbody k hk m hfr hcnt) fun m' ⟨hv, hfr'⟩ => ?_
      have h1' : m' 1 = 1 := by rw [hfr' _ (by omega), hfr _ (by omega), h1]
      refine Spec.seq (Q := fun m'' => m'' = Function.update m' t (bigOp b (k + 1) f)) ?_
        fun m'' e => ?_
      · cases b
        · refine Spec.mul ?_
          rw [hfr' t (by omega), hacc, hv, bigOp_succ]
          simp
        · refine Spec.add ?_
          rw [hfr' t (by omega), hacc, hv, bigOp_succ]
          simp
      · subst e
        refine Spec.add ⟨?_, ?_, ?_, fun r hr => ?_⟩
        · upd
        · upd
          rw [hfr' _ (by omega), hlim]
        · upd
          rw [hfr' _ (by omega), hcnt, h1']
          push_cast
          ring
        · have hr1 : r ≠ t := by omega
          have hr2 : r ≠ t + 2 := by omega
          rw [Function.update_of_ne hr2, Function.update_of_ne hr1, hfr' _ (by omega), hfr _ hr]
  · rintro m ⟨-, hlim, hcnt, -⟩
    rw [hcnt, hlim]
    linarith
  · refine ⟨?_, ?_, ?_, fun r hr => ?_⟩
    · upd
      rw [bigOp_zero]
      cases b <;> simp
    · upd
      rw [hN, h0 1 (by omega), h1]
    · upd
    · have hr1 : r ≠ t := by omega
      have hr2 : r ≠ t + 2 := by omega
      have hr3 : r ≠ t + 1 := by omega
      rw [Function.update_of_ne hr2, Function.update_of_ne hr1, Function.update_of_ne hr3,
        h0 _ (by omega)]

-- Two values in words `t` and `t + 1`, combined by one instruction.
private theorem spec_binary {B t c d : ℕ} {p q : Prog} {i : Instruction} {x y : ℝ}
    {mem : ℕ → ℝ} (op : ℝ → ℝ → ℝ) (hB : t + 1 ≤ B)
    (hp : Spec p mem c fun m => m t = x ∧ ∀ r, r < t ∨ B ≤ r → m r = mem r)
    (hq : ∀ m : ℕ → ℝ, (∀ r, r < t ∨ B ≤ r → m r = mem r) →
      Spec q m d fun m' => m' (t + 1) = y ∧ ∀ r, r < t + 1 ∨ B ≤ r → m' r = m r)
    (hi : ∀ m, i.apply m = some (Function.update m t (op (m t) (m (t + 1))))) :
    Spec (p ;; q ;; .op i) mem (c + d + 1) fun m => m t = op x y ∧
      ∀ r, r < t ∨ B ≤ r → m r = mem r := by
  rw [add_assoc]
  refine Spec.seq hp fun m ⟨hx, hm⟩ => Spec.seq (hq m hm) fun m' ⟨hy, hm'⟩ =>
    ⟨_, 1, Exec.op (hi m'), le_rfl, ?_, fun r h => ?_⟩
  · rw [Function.update_self, hy, hm' t (by omega), hx]
  · rw [Function.update_of_ne (by omega), hm' _ (by omega), hm _ h]

-- An array read, for an index program that leaves the index in word `t`.
private theorem spec_get {B a t c i : ℕ} {p : Prog} {mem : ℕ → ℝ} (ht : 4 ≤ t) (hB : t + 2 ≤ B)
    (h0 : mem 0 = B) (hp : Spec p mem c fun m => m t = i ∧ ∀ r, r < t ∨ B ≤ r → m r = mem r) :
    Spec (p ;; addr a t ;; iRead t (t + 1)) mem (c + 6) fun m => m t = mem (B + cell a i) ∧
      ∀ r, r < t ∨ B ≤ r → m r = mem r := by
  refine Spec.seq hp fun m ⟨hi, hm⟩ => Spec.seq (C₁ := 5) (C₂ := 1) (spec_addr (B := B) ht
    (by rw [hm 0 (by omega), h0]) hi) fun m' ⟨ha, hm'⟩ => Spec.read ha ⟨?_, fun r h => ?_⟩
  · rw [Function.update_self, hm' _ (by omega), hm _ (by omega)]
  · rw [Function.update_of_ne (by omega), hm' _ (by omega), hm _ h]

private theorem NatExpr.spec_comp {B : ℕ} {s : Store} : ∀ (e : NatExpr) {σ ρ : ℕ → ℕ} {t : ℕ}
    {mem : ℕ → ℝ}, Regs B σ t ρ mem → Arr B s mem → t + e.regs ≤ B →
    Spec (e.comp σ t) mem (e.cost s ρ) fun m => m t = e.eval s ρ ∧
      ∀ r, r < t ∨ B ≤ r → m r = mem r
  | .var x, σ, ρ, t, mem, hr, _, hB => by
    simp only [regs] at hB
    refine Spec.add ⟨?_, fun r h => ?_⟩
    · rw [Function.update_self, hr.var, hr.zero, add_zero, eval]
    · rw [Function.update_of_ne (by omega)]
  | .lit k, σ, ρ, t, mem, hr, _, hB => by
    simp only [regs] at hB
    refine Spec.literal ⟨?_, fun r h => ?_⟩
    · rw [Function.update_self, eval]
    · rw [Function.update_of_ne (by omega)]
  | .get a i, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    rw [eval, ← ha.nat]
    exact spec_get hr.four (by omega) hr.base (i.spec_comp hr ha (by omega))
  | .add e f, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    simp only [eval, Nat.cast_add]
    exact spec_binary (· + ·) (by omega) (e.spec_comp hr ha (by omega)) (fun m hm =>
      f.spec_comp (hr.of_eq (Nat.le_succ t) fun r h => hm r (.inl h))
        (ha.of_eq fun r h => hm r (.inr h)) (by omega)) fun _ => rfl
  | .mul e f, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    simp only [eval, Nat.cast_mul]
    exact spec_binary (· * ·) (by omega) (e.spec_comp hr ha (by omega)) (fun m hm =>
      f.spec_comp (hr.of_eq (Nat.le_succ t) fun r h => hm r (.inl h))
        (ha.of_eq fun r h => hm r (.inr h)) (by omega)) fun _ => rfl
  | .sub e f, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    refine Spec.mono (C := e.cost s ρ + (f.cost s ρ + (max 1 1 + 2))) ?_
      (by simp only [cost]; omega) fun _ h => h
    refine Spec.seq (e.spec_comp hr ha (by omega)) fun m ⟨he, hm⟩ => ?_
    refine Spec.seq (f.spec_comp (hr.of_eq (Nat.le_succ t) fun r h => hm r (.inl h))
      (ha.of_eq fun r h => hm r (.inr h)) (by omega)) fun m' ⟨hf, hm'⟩ => ?_
    rw [← hm' t (by omega)] at he
    refine Spec.ite (fun hle => Spec.literal ⟨?_, fun r h => ?_⟩)
      (fun hle => Spec.sub ⟨?_, fun r h => ?_⟩)
    · rw [hf, he] at hle
      rw [Function.update_self, eval, Nat.sub_eq_zero_of_le (by exact_mod_cast hle)]
    · rw [Function.update_of_ne (by omega), hm' _ (by omega), hm _ h]
    · rw [hf, he] at hle
      rw [Function.update_self, hf, he, eval, Nat.cast_sub (by exact_mod_cast (not_le.1 hle).le)]
    · rw [Function.update_of_ne (by omega), hm' _ (by omega), hm _ h]
  | .le e a i, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    refine Spec.mono (C := e.cost s ρ + ((i.cost s ρ + 6) + (max 1 1 + 2))) ?_
      (by simp only [cost]; omega) fun _ h => h
    refine Spec.seq (e.spec_comp hr ha (by omega)) fun m ⟨he, hm⟩ => ?_
    have hr' := hr.of_eq (Nat.le_succ t) fun r h => hm r (.inl h)
    refine Spec.seq (spec_get (a := 2 * a + 1) hr'.four (by omega) hr'.base (i.spec_comp hr'
      (ha.of_eq fun r h => hm r (.inr h)) (by omega))) fun m' ⟨hi, hm'⟩ => ?_
    rw [← hm' t (by omega)] at he
    rw [hm _ (.inr (by omega)), ha.real] at hi
    refine Spec.ite (fun hle => Spec.literal ⟨?_, fun r h => ?_⟩)
      (fun hle => Spec.literal ⟨?_, fun r h => ?_⟩)
    · rw [hi, he] at hle
      rw [Function.update_self, eval, ite_eq_left hle]
    · rw [Function.update_of_ne (by omega), hm' _ (by omega), hm _ h]
    · rw [hi, he] at hle
      rw [Function.update_self, eval, ite_eq_right hle]
    · rw [Function.update_of_ne (by omega), hm' _ (by omega), hm _ h]
  | .big b x e f, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    simp only [eval, cost, bigOp_natCast, comp]
    refine spec_bigLoop hr.four (by omega) hr.one ?_ fun k _ m hm hk => ?_
    · exact e.spec_comp (hr.of_eq (Nat.le_succ t) fun r h => rfl) ha (by omega)
    · exact f.spec_comp ((hr.of_eq (t' := t + 3) (by omega) fun r h => hm r (.inl h)).bind x
        (by omega) hk) (ha.of_eq fun r h => hm r (.inr h)) (by omega)

private theorem RealExpr.spec_comp {B : ℕ} {s : Store} : ∀ (e : RealExpr) {σ ρ : ℕ → ℕ} {t : ℕ}
    {mem : ℕ → ℝ}, Regs B σ t ρ mem → Arr B s mem → t + e.regs ≤ B →
    Spec (e.comp σ t) mem (e.cost s ρ) fun m => m t = e.eval s ρ ∧
      ∀ r, r < t ∨ B ≤ r → m r = mem r
  | .nat e, σ, ρ, t, mem, hr, ha, hB => e.spec_comp hr ha hB
  | .get a i, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    rw [eval, ← ha.real]
    exact spec_get hr.four (by omega) hr.base (i.spec_comp hr ha (by omega))
  | .add e f, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    exact spec_binary (· + ·) (by omega) (e.spec_comp hr ha (by omega)) (fun m hm =>
      f.spec_comp (hr.of_eq (Nat.le_succ t) fun r h => hm r (.inl h))
        (ha.of_eq fun r h => hm r (.inr h)) (by omega)) fun _ => rfl
  | .sub e f, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    exact spec_binary (· - ·) (by omega) (e.spec_comp hr ha (by omega)) (fun m hm =>
      f.spec_comp (hr.of_eq (Nat.le_succ t) fun r h => hm r (.inl h))
        (ha.of_eq fun r h => hm r (.inr h)) (by omega)) fun _ => rfl
  | .mul e f, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    exact spec_binary (· * ·) (by omega) (e.spec_comp hr ha (by omega)) (fun m hm =>
      f.spec_comp (hr.of_eq (Nat.le_succ t) fun r h => hm r (.inl h))
        (ha.of_eq fun r h => hm r (.inr h)) (by omega)) fun _ => rfl
  | .div e f, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    exact spec_binary (· / ·) (by omega) (e.spec_comp hr ha (by omega)) (fun m hm =>
      f.spec_comp (hr.of_eq (Nat.le_succ t) fun r h => hm r (.inl h))
        (ha.of_eq fun r h => hm r (.inr h)) (by omega)) fun _ => rfl
  | .exp e, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    refine Spec.seq (e.spec_comp hr ha (by omega)) fun m ⟨he, hm⟩ =>
        ⟨_, 1, Exec.op rfl, le_rfl, ?_, fun r h => ?_⟩
    · rw [Function.update_self, he, eval]
    · rw [Function.update_of_ne (by omega), hm _ h]
  | .big b x e f, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    refine spec_bigLoop hr.four (by omega) hr.one ?_ fun k _ m hm hk => ?_
    · exact e.spec_comp (hr.of_eq (Nat.le_succ t) fun r h => rfl) ha (by omega)
    · exact f.spec_comp ((hr.of_eq (t' := t + 3) (by omega) fun r h => hm r (.inl h)).bind x
        (by omega) hk) (ha.of_eq fun r h => hm r (.inr h)) (by omega)
  | .letNat x e f, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    have h4 := hr.four
    refine Spec.mono (C := e.cost s ρ + (f.cost s (Function.update ρ x (e.eval s ρ)) + 1)) ?_
      (by simp only [cost]; omega) fun _ h => h
    refine Spec.seq (e.spec_comp hr ha (by omega)) fun m ⟨he, hm⟩ => ?_
    refine Spec.seq (f.spec_comp ((hr.of_eq (Nat.le_succ t) fun r h => hm r (.inl h)).bind x
      (by omega) he) (ha.of_eq fun r h => hm r (.inr h)) (by omega)) fun m' ⟨hf, hm'⟩ => ?_
    refine Spec.add ⟨?_, fun r h => ?_⟩
    · rw [Function.update_self, hf, hm' 3 (by omega), hm 3 (by omega), hr.zero, add_zero, eval]
    · rw [Function.update_of_ne (by omega), hm' _ (by omega), hm _ h]

private theorem Arr.setNat {B : ℕ} {s : Store} {mem : ℕ → ℝ} (h : Arr B s mem) (a i v : ℕ) :
    Arr B (s.setNat a i v) (Function.update mem (B + cell (2 * a) i) v) where
  nat b j := by
    by_cases hb : b = a ∧ j = i
    · obtain ⟨rfl, rfl⟩ := hb
      simp [Store.setNat]
    · rw [Function.update_of_ne fun e => hb (by have := cell_inj (Nat.add_left_cancel e); omega),
        h.nat]
      by_cases hb' : b = a
      · subst hb'
        simp [Store.setNat, Function.update_of_ne (fun e => hb ⟨rfl, e⟩ : j ≠ i)]
      · simp [Store.setNat, Function.update_of_ne hb']
  real b j := by
    rw [Function.update_of_ne fun e => by have := cell_inj (Nat.add_left_cancel e); omega, h.real]
    rfl

private theorem Arr.setReal {B : ℕ} {s : Store} {mem : ℕ → ℝ} (h : Arr B s mem) (a i : ℕ) (v : ℝ) :
    Arr B (s.setReal a i v) (Function.update mem (B + cell (2 * a + 1) i) v) where
  nat b j := by
    rw [Function.update_of_ne fun e => by have := cell_inj (Nat.add_left_cancel e); omega, h.nat]
    rfl
  real b j := by
    by_cases hb : b = a ∧ j = i
    · obtain ⟨rfl, rfl⟩ := hb
      simp [Store.setReal]
    · rw [Function.update_of_ne fun e => hb (by have := cell_inj (Nat.add_left_cancel e); omega),
        h.real]
      by_cases hb' : b = a
      · subst hb'
        simp [Store.setReal, Function.update_of_ne (fun e => hb ⟨rfl, e⟩ : j ≠ i)]
      · simp [Store.setReal, Function.update_of_ne hb']

-- An array write, for programs that leave the index in word `t` and the value in word `t + 2`.
private theorem spec_set {B a t c d i : ℕ} {p q : Prog} {v : ℝ} {mem : ℕ → ℝ} (ht : 4 ≤ t)
    (hB : t + 3 ≤ B) (h0 : mem 0 = B)
    (hp : Spec p mem c fun m => m t = i ∧ ∀ r, r < t ∨ B ≤ r → m r = mem r)
    (hq : ∀ m : ℕ → ℝ, (∀ r, r < t ∨ B ≤ r → m r = mem r) →
      Spec q m d fun m' => m' (t + 2) = v ∧ ∀ r, r < t + 2 ∨ B ≤ r → m' r = m r) :
    Spec (p ;; addr a t ;; q ;; iWrite (t + 1) (t + 2)) mem (c + d + 6) fun m =>
      (∀ r, B ≤ r → m r = Function.update mem (B + cell a i) v r) ∧ ∀ r < t, m r = mem r := by
  refine Spec.mono (C := c + (5 + (d + 1))) ?_ (by omega) fun _ h => h
  refine Spec.seq hp fun m ⟨hi, hm⟩ => ?_
  refine Spec.seq (spec_addr (B := B) ht (by rw [hm 0 (by omega), h0]) hi) fun m' ⟨ha, hm'⟩ => ?_
  have hm2 : ∀ r, r < t ∨ B ≤ r → m' r = mem r := fun r h => by rw [hm' r (by omega), hm r h]
  refine Spec.seq (hq m' hm2) fun m'' ⟨hv, hm''⟩ => ?_
  refine Spec.write (n := B + cell a i) (by rw [hm'' _ (by omega), ha])
    ⟨fun r h => ?_, fun r h => ?_⟩
  · by_cases hr : r = B + cell a i
    · rw [hr, Function.update_self, Function.update_self, hv]
    · rw [Function.update_of_ne hr, Function.update_of_ne hr, hm'' _ (by omega), hm2 _ (.inr h)]
  · rw [Function.update_of_ne (by omega), hm'' _ (by omega), hm2 _ (.inl h)]

private theorem Cmd.spec_comp {B : ℕ} : ∀ (p : Cmd) {s : Store} {σ ρ : ℕ → ℕ} {t : ℕ}
    {mem : ℕ → ℝ}, Regs B σ t ρ mem → Arr B s mem → t + p.regs ≤ B →
    Spec (p.comp σ t) mem (p.cost ρ s) fun m => Arr B (p.eval ρ s) m ∧ ∀ r < t, m r = mem r
  | .setNat a i e, s, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    refine Spec.mono (spec_set hr.four (by omega) hr.base (i.spec_comp hr ha (by omega))
      fun m hm => e.spec_comp (hr.of_eq (t' := t + 2) (by omega) fun r h => hm r (.inl h))
        (ha.of_eq fun r h => hm r (.inr h)) (by omega)) le_rfl fun m h => ⟨?_, h.2⟩
    exact (ha.setNat a _ _).of_eq h.1
  | .setReal a i e, s, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    refine Spec.mono (spec_set hr.four (by omega) hr.base (i.spec_comp hr ha (by omega))
      fun m hm => e.spec_comp (hr.of_eq (t' := t + 2) (by omega) fun r h => hm r (.inl h))
        (ha.of_eq fun r h => hm r (.inr h)) (by omega)) le_rfl fun m h => ⟨?_, h.2⟩
    exact (ha.setReal a _ _).of_eq h.1
  | .seq p q, s, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    refine Spec.seq (p.spec_comp hr ha (by omega)) fun m ⟨ha', hm⟩ => ?_
    refine Spec.mono (q.spec_comp (hr.of_eq le_rfl hm) ha' (by omega)) le_rfl fun m' h => ?_
    exact ⟨h.1, fun r h' => by rw [h.2 r h', hm r h']⟩
  | .loop x e p, s, σ, ρ, t, mem, hr, ha, hB => by
    simp only [regs] at hB
    have h4 := hr.four
    simp only [cost, eval]
    refine Spec.mono (C := e.cost s ρ + (1 + (1 + (∑ k ∈ range (e.eval s ρ),
      (p.cost (Function.update ρ x k) (runLoop (fun u => p.eval (Function.update ρ x u)) k s) + 3) +
        1)))) ?_ (by omega) fun _ h => h
    refine Spec.seq (e.spec_comp hr ha (by omega)) fun m0 ⟨he, h0⟩ => ?_
    refine Spec.seq (Spec.sub' _ _ _ _) fun m1 e1 => ?_
    refine Spec.seq (Spec.lit' _ _ _) fun m2 e2 => ?_
    subst e1 e2
    refine Spec.mono (spec_loop (fun k m => m t = (e.eval s ρ : ℝ) - 1 ∧ m (t + 1) = k ∧
      Arr B (runLoop (fun u => p.eval (Function.update ρ x u)) k s) m ∧ ∀ r < t, m r = mem r)
      _ (fun k => p.cost (Function.update ρ x k)
        (runLoop (fun u => p.eval (Function.update ρ x u)) k s) + 1) ?_ ?_ ?_) (by simp [add_assoc])
      fun m h => h.2.2
    · rintro k hk m ⟨hlim, hcnt, hA, hfr⟩
      refine ⟨?_, ?_⟩
      · rw [hcnt, hlim]
        have : (k : ℝ) + 1 ≤ e.eval s ρ := by exact_mod_cast hk
        linarith
      · refine Spec.seq (p.spec_comp ((hr.of_eq (t' := t + 2) (by omega) hfr).bind x (by omega)
          hcnt) hA (by omega)) fun m' ⟨hA', hfr'⟩ => ?_
        refine Spec.add ⟨?_, ?_, ?_, fun r h => ?_⟩
        · rw [Function.update_of_ne (by omega), hfr' _ (by omega), hlim]
        · rw [Function.update_self, hfr' _ (by omega), hfr' 1 (by omega), hcnt,
            hfr 1 (by omega), hr.one]
          push_cast
          ring
        · exact hA'.of_eq fun r h => by rw [Function.update_of_ne (by omega)]
        · rw [Function.update_of_ne (by omega), hfr' _ (by omega), hfr _ h]
    · rintro m ⟨hlim, hcnt, -⟩
      rw [hcnt, hlim]
      linarith
    · refine ⟨?_, ?_, ?_, fun r h => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self, he, h0 1 (by omega), hr.one]
      · rw [Function.update_self]
      · exact ha.of_eq fun r h => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h0 _ (.inr h)]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h0 _ (.inl h)]

/-! ### Reasoning about programs -/

-- Arrays of natural numbers written by a program, as a list with repetitions.
def Cmd.natTargets : Cmd → List ℕ
  | setNat a _ _ => [a]
  | setReal _ _ _ => []
  | seq p q => p.natTargets ++ q.natTargets
  | loop _ _ p => p.natTargets

-- Arrays of real numbers written by a program, as a list with repetitions.
def Cmd.realTargets : Cmd → List ℕ
  | setNat _ _ _ => []
  | setReal a _ _ => [a]
  | seq p q => p.realTargets ++ q.realTargets
  | loop _ _ p => p.realTargets

-- Invariant rule for iterated steps.
private theorem runLoop_induction {f : ℕ → Store → Store} (I : ℕ → Store → Prop) {N : ℕ} {s : Store}
    (h0 : I 0 s) (hs : ∀ t < N, ∀ s', I t s' → I (t + 1) (f t s')) : I N (runLoop f N s) := by
  suffices ∀ t ≤ N, I t (runLoop f t s) from this N le_rfl
  intro t
  induction t with
  | zero => exact fun _ => h0
  | succ t ih => exact fun ht => hs t ht _ (ih (Nat.le_of_succ_le ht))

-- A program keeps every array of natural numbers that it has no write to.
private theorem Cmd.eval_nat {a : ℕ} : ∀ {p : Cmd}, a ∉ p.natTargets → ∀ (ρ : ℕ → ℕ) (s : Store),
    (p.eval ρ s).nat a = s.nat a
  | .setNat b i e, h, ρ, s => Function.update_of_ne (by simpa [natTargets] using h) _ _
  | .setReal _ _ _, _, _, _ => rfl
  | .seq p q, h, ρ, s => by
    simp only [natTargets, List.mem_append, not_or] at h
    rw [eval, eval_nat h.2, eval_nat h.1]
  | .loop x e p, h, ρ, s => runLoop_induction (fun _ s' => s'.nat a = s.nat a) rfl
      fun t _ s' hs => by rw [eval_nat (p := p) h, hs]

-- A program keeps every array of real numbers that it has no write to.
private theorem Cmd.eval_real {a : ℕ} : ∀ {p : Cmd}, a ∉ p.realTargets → ∀ (ρ : ℕ → ℕ) (s : Store),
    (p.eval ρ s).real a = s.real a
  | .setNat _ _ _, _, _, _ => rfl
  | .setReal b i e, h, ρ, s => Function.update_of_ne (by simpa [realTargets] using h) _ _
  | .seq p q, h, ρ, s => by
    simp only [realTargets, List.mem_append, not_or] at h
    rw [eval, eval_real h.2, eval_real h.1]
  | .loop x e p, h, ρ, s => runLoop_induction (fun _ s' => s'.real a = s.real a) rfl
      fun t _ s' hs => by rw [eval_real (p := p) h, hs]

/-- **Specification of an array program.** Started on the store `s` with the values `ρ` of the
variables, the program `p` costs at most `c` and ends on a store satisfying `Q`. -/
def Cmd.Spec (p : Cmd) (ρ : ℕ → ℕ) (s : Store) (c : ℕ) (Q : Store → Prop) : Prop :=
  p.cost ρ s ≤ c ∧ Q (p.eval ρ s)

-- Weakening. A specification holds with a larger cost bound and a weaker postcondition.
theorem Cmd.Spec.mono {p : Cmd} {ρ : ℕ → ℕ} {s : Store} {c c' : ℕ} {Q Q' : Store → Prop}
    (h : p.Spec ρ s c Q) (hc : c ≤ c') (hQ : ∀ s', Q s' → Q' s') : p.Spec ρ s c' Q' :=
  ⟨h.1.trans hc, hQ _ h.2⟩

-- Frame rule. The final store of a program that meets a specification also agrees with the first
-- store on every array that the program has no write to.
theorem Cmd.Spec.frame {p : Cmd} {ρ : ℕ → ℕ} {s : Store} {c : ℕ} {Q : Store → Prop}
    (h : p.Spec ρ s c Q) : p.Spec ρ s c fun s' => Q s' ∧
      (∀ a, a ∉ p.natTargets → s'.nat a = s.nat a) ∧
        ∀ a, a ∉ p.realTargets → s'.real a = s.real a :=
  ⟨h.1, h.2, fun _ ha => p.eval_nat ha _ _, fun _ ha => p.eval_real ha _ _⟩

-- Sequence rule. If `p` started on `s` costs at most `c` and ends on a store satisfying `Q`, and
-- `q` started on any such store costs at most `d` and ends on a store satisfying `R`, then `p`
-- followed by `q` costs at most `c + d` and ends on a store satisfying `R`.
theorem Cmd.Spec.seq {p q : Cmd} {ρ : ℕ → ℕ} {s : Store} {c d : ℕ} {Q R : Store → Prop}
    (hp : p.Spec ρ s c Q) (hq : ∀ s', Q s' → q.Spec ρ s' d R) : (p.seq q).Spec ρ s (c + d) R :=
  ⟨Nat.add_le_add hp.1 (hq _ hp.2).1, (hq _ hp.2).2⟩

-- Rule for a write of a natural number. The write costs `6` more than its index and its value, and
-- `Q` holds at its end if it holds for the store with the new entry.
theorem Cmd.Spec.setNat {a : ℕ} {i e : NatExpr} {ρ : ℕ → ℕ} {s : Store} {c : ℕ} {Q : Store → Prop}
    (hc : i.cost s ρ + e.cost s ρ + 6 ≤ c) (h : Q (s.setNat a (i.eval s ρ) (e.eval s ρ))) :
    (Cmd.setNat a i e).Spec ρ s c Q :=
  ⟨hc, h⟩

-- Rule for a write of a real number. The write costs `6` more than its index and its value, and `Q`
-- holds at its end if it holds for the store with the new entry.
theorem Cmd.Spec.setReal {a : ℕ} {i : NatExpr} {e : RealExpr} {ρ : ℕ → ℕ} {s : Store} {c : ℕ}
    {Q : Store → Prop} (hc : i.cost s ρ + e.cost s ρ + 6 ≤ c)
    (h : Q (s.setReal a (i.eval s ρ) (e.eval s ρ))) : (Cmd.setReal a i e).Spec ρ s c Q :=
  ⟨hc, h⟩

/-- **Loop rule.** Let the limit `e` of a loop have the value `N`, and let `I t` be predicates on
stores such that `I 0` holds at the start. Suppose that, for `t < N` and any store satisfying
`I t`, the body run with the variable `x` equal to `t` costs at most `c` and ends on a store
satisfying `I (t + 1)`. Then the loop costs at most the cost of `e` plus `N * (c + 3) + 3` and ends
on a store satisfying `I N`. -/
theorem Cmd.Spec.loop {x : ℕ} {e : NatExpr} {p : Cmd} {ρ : ℕ → ℕ} {s : Store} {N c : ℕ}
    (I : ℕ → Store → Prop) (hN : e.eval s ρ = N) (h0 : I 0 s)
    (hs : ∀ t < N, ∀ s', I t s' → p.Spec (Function.update ρ x t) s' c (I (t + 1))) :
    (Cmd.loop x e p).Spec ρ s (e.cost s ρ + N * (c + 3) + 3) (I N) := by
  subst hN
  have key : ∀ t ≤ e.eval s ρ, I t (runLoop (fun u => p.eval (Function.update ρ x u)) t s) := by
    intro t
    induction t with
    | zero => exact fun _ => h0
    | succ t ih => exact fun ht => (hs t ht _ (ih (Nat.le_of_succ_le ht))).2
  refine ⟨?_, key _ le_rfl⟩
  rw [cost]
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
  refine (sum_le_card_nsmul _ _ (c + 3) fun t ht => ?_).trans (by simp)
  have ht := mem_range.1 ht
  exact Nat.add_le_add_right (hs t ht _ (key t ht.le)).1 _

-- Loop of independent writes of natural numbers. Consider the loop that runs the write
-- `setNat a i w` for the variable `x` from `0` to `N - 1`, where `N` is the value of its limit `e`.
-- Suppose that the index `i` takes distinct values `ix 0, …, ix (N - 1)`, that `w` takes the values
-- `val 0, …, val (N - 1)`, and that each write costs at most `c`, on every store that differs from
-- the first one, `s`, only in the entries already written. Then the loop costs at most the cost of
-- `e` plus `N * (c + 3) + 3`, and at its end entry `ix t` of the array `a` is `val t` for all
-- `t < N`, while the other entries of `a`, the other arrays of natural numbers and all arrays of
-- real numbers are as in `s`.
theorem Cmd.Spec.loop_setNat {x a N c : ℕ} {e i w : NatExpr} {ρ : ℕ → ℕ} {s : Store}
    (ix val : ℕ → ℕ) (hN : e.eval s ρ = N) (hinj : ∀ t < N, ∀ u < N, ix t = ix u → t = u)
    (hstep : ∀ t < N, ∀ s' : Store, s'.real = s.real → (∀ b, b ≠ a → s'.nat b = s.nat b) →
      (∀ j, (∀ u < t, ix u ≠ j) → s'.nat a j = s.nat a j) →
        i.eval s' (Function.update ρ x t) = ix t ∧ w.eval s' (Function.update ρ x t) = val t ∧
          i.cost s' (Function.update ρ x t) + w.cost s' (Function.update ρ x t) + 6 ≤ c) :
    (Cmd.loop x e (.setNat a i w)).Spec ρ s (e.cost s ρ + N * (c + 3) + 3) fun s' =>
      s'.real = s.real ∧ (∀ b, b ≠ a → s'.nat b = s.nat b) ∧
        (∀ t < N, s'.nat a (ix t) = val t) ∧
          ∀ j, (∀ t < N, ix t ≠ j) → s'.nat a j = s.nat a j := by
  refine Cmd.Spec.loop (fun T s' => s'.real = s.real ∧ (∀ b, b ≠ a → s'.nat b = s.nat b) ∧
    (∀ t < T, s'.nat a (ix t) = val t) ∧ ∀ j, (∀ t < T, ix t ≠ j) → s'.nat a j = s.nat a j) hN
    ⟨rfl, fun _ _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ => rfl⟩
    fun t ht s' ⟨h1, h2, h3, h4⟩ => ?_
  obtain ⟨hi, hw, hc⟩ := hstep t ht s' h1 h2 h4
  refine Cmd.Spec.setNat hc ?_
  rw [hi, hw]
  refine ⟨h1, fun b hb => ?_, fun u hu => ?_, fun j hj => ?_⟩
  · rw [Store.setNat_nat_of_ne _ hb, h2 b hb]
  · rw [Store.setNat_nat_self]
    by_cases hut : u = t
    · rw [hut, Function.update_self]
    · rw [Function.update_of_ne fun e => hut (hinj u (by omega) t ht e), h3 u (by omega)]
  · rw [Store.setNat_nat_self, Function.update_of_ne (hj t (by omega)).symm,
      h4 j fun u hu => hj u (by omega)]

-- Loop of independent writes of real numbers. Consider the loop that runs the write `setReal a i w`
-- for the variable `x` from `0` to `N - 1`, where `N` is the value of its limit `e`. Suppose that
-- the index `i` takes distinct values `ix 0, …, ix (N - 1)`, that `w` takes the value `val t` for
-- every `t < N` with `P t`, and that each write costs at most `c`, on every store that differs from
-- the first one, `s`, only in the entries already written. Then the loop costs at most the cost of
-- `e` plus `N * (c + 3) + 3`, and at its end entry `ix t` of the array `a` is `val t` for all
-- `t < N` with `P t`, while the entries of `a` at indices other than `ix 0, …, ix (N - 1)`, the
-- other arrays of real numbers and all arrays of natural numbers are as in `s`.
theorem Cmd.Spec.loop_setReal {x a N c : ℕ} {e i : NatExpr} {w : RealExpr} {ρ : ℕ → ℕ} {s : Store}
    (ix : ℕ → ℕ) (P : ℕ → Prop) (val : ℕ → ℝ) (hN : e.eval s ρ = N)
    (hinj : ∀ t < N, ∀ u < N, ix t = ix u → t = u)
    (hstep : ∀ t < N, ∀ s' : Store, s'.nat = s.nat → (∀ b, b ≠ a → s'.real b = s.real b) →
      (∀ j, (∀ u < t, ix u ≠ j) → s'.real a j = s.real a j) →
        i.eval s' (Function.update ρ x t) = ix t ∧
          (P t → w.eval s' (Function.update ρ x t) = val t) ∧
            i.cost s' (Function.update ρ x t) + w.cost s' (Function.update ρ x t) + 6 ≤ c) :
    (Cmd.loop x e (.setReal a i w)).Spec ρ s (e.cost s ρ + N * (c + 3) + 3) fun s' =>
      s'.nat = s.nat ∧ (∀ b, b ≠ a → s'.real b = s.real b) ∧
        (∀ t < N, P t → s'.real a (ix t) = val t) ∧
          ∀ j, (∀ t < N, ix t ≠ j) → s'.real a j = s.real a j := by
  refine Cmd.Spec.loop (fun T s' => s'.nat = s.nat ∧ (∀ b, b ≠ a → s'.real b = s.real b) ∧
    (∀ t < T, P t → s'.real a (ix t) = val t) ∧
      ∀ j, (∀ t < T, ix t ≠ j) → s'.real a j = s.real a j) hN
    ⟨rfl, fun _ _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ => rfl⟩
    fun t ht s' ⟨h1, h2, h3, h4⟩ => ?_
  obtain ⟨hi, hw, hc⟩ := hstep t ht s' h1 h2 h4
  refine Cmd.Spec.setReal hc ?_
  rw [hi]
  refine ⟨h1, fun b hb => ?_, fun u hu hP => ?_, fun j hj => ?_⟩
  · rw [Store.setReal_real_of_ne _ hb, h2 b hb]
  · rw [Store.setReal_real_self]
    by_cases hut : u = t
    · rw [hut, Function.update_self, hw (hut ▸ hP)]
    · rw [Function.update_of_ne fun e => hut (hinj u (by omega) t ht e), h3 u (by omega) hP]
  · rw [Store.setReal_real_self, Function.update_of_ne (hj t (by omega)).symm,
      h4 j fun u hu => hj u (by omega)]

/-! ### Bounds for the cost of expressions -/

-- Size of an expression of natural value. The sum over its symbols of the constants charged by
-- `NatExpr.cost`, with the terms of a sum or product counted once and `8` for the symbol itself.
def NatExpr.size : NatExpr → ℕ
  | var _ => 1
  | lit _ => 1
  | get _ i => i.size + 6
  | add e f => e.size + f.size + 1
  | mul e f => e.size + f.size + 1
  | sub e f => e.size + f.size + 3
  | le e _ i => e.size + i.size + 9
  | big _ _ e f => e.size + f.size + 8

-- Nesting depth of sums and products in an expression of natural value.
def NatExpr.depth : NatExpr → ℕ
  | var _ => 0
  | lit _ => 0
  | get _ i => i.depth
  | add e f => max e.depth f.depth
  | mul e f => max e.depth f.depth
  | sub e f => max e.depth f.depth
  | le e _ i => max e.depth i.depth
  | big _ _ e f => max e.depth (f.depth + 1)

-- Bounded sums and products. Every sum and every product that is met when the expression is
-- evaluated on the store `s`, with the values `ρ` of the variables, has at most `M` terms.
def NatExpr.Bounded (M : ℕ) (s : Store) : NatExpr → (ℕ → ℕ) → Prop
  | var _, _ => True
  | lit _, _ => True
  | get _ i, ρ => i.Bounded M s ρ
  | add e f, ρ => e.Bounded M s ρ ∧ f.Bounded M s ρ
  | mul e f, ρ => e.Bounded M s ρ ∧ f.Bounded M s ρ
  | sub e f, ρ => e.Bounded M s ρ ∧ f.Bounded M s ρ
  | le e _ i, ρ => e.Bounded M s ρ ∧ i.Bounded M s ρ
  | big _ x e f, ρ => e.Bounded M s ρ ∧ e.eval s ρ ≤ M ∧
      ∀ t < e.eval s ρ, f.Bounded M s (Function.update ρ x t)

-- Size of an expression of real value. The sum over its symbols of the constants charged by
-- `RealExpr.cost`, with the terms of a sum or product counted once and `8` for the symbol itself.
def RealExpr.size : RealExpr → ℕ
  | nat e => e.size
  | get _ i => i.size + 6
  | add e f => e.size + f.size + 1
  | sub e f => e.size + f.size + 1
  | mul e f => e.size + f.size + 1
  | div e f => e.size + f.size + 1
  | exp e => e.size + 1
  | big _ _ e f => e.size + f.size + 8
  | letNat _ e f => e.size + f.size + 1

-- Nesting depth of sums and products in an expression of real value.
def RealExpr.depth : RealExpr → ℕ
  | nat e => e.depth
  | get _ i => i.depth
  | add e f => max e.depth f.depth
  | sub e f => max e.depth f.depth
  | mul e f => max e.depth f.depth
  | div e f => max e.depth f.depth
  | exp e => e.depth
  | big _ _ e f => max e.depth (f.depth + 1)
  | letNat _ e f => max e.depth f.depth

-- Bounded sums and products. Every sum and every product that is met when the expression is
-- evaluated on the store `s`, with the values `ρ` of the variables, has at most `M` terms.
def RealExpr.Bounded (M : ℕ) (s : Store) : RealExpr → (ℕ → ℕ) → Prop
  | nat e, ρ => e.Bounded M s ρ
  | get _ i, ρ => i.Bounded M s ρ
  | add e f, ρ => e.Bounded M s ρ ∧ f.Bounded M s ρ
  | sub e f, ρ => e.Bounded M s ρ ∧ f.Bounded M s ρ
  | mul e f, ρ => e.Bounded M s ρ ∧ f.Bounded M s ρ
  | div e f, ρ => e.Bounded M s ρ ∧ f.Bounded M s ρ
  | exp e, ρ => e.Bounded M s ρ
  | big _ x e f, ρ => e.Bounded M s ρ ∧ e.eval s ρ ≤ M ∧
      ∀ t < e.eval s ρ, f.Bounded M s (Function.update ρ x t)
  | letNat x e f, ρ => e.Bounded M s ρ ∧ f.Bounded M s (Function.update ρ x (e.eval s ρ))

private theorem cost_node {M k a b x y c : ℕ} (hM : 1 ≤ M) (h1 : a ≤ x * M ^ k)
    (h2 : b ≤ y * M ^ k) : a + b + c ≤ (x + y + c) * M ^ k := by
  have h3 : c * 1 ≤ c * M ^ k := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hM)
  rw [add_mul, add_mul]
  omega

private theorem cost_big {M k N a y : ℕ} {x : ℕ} {b : ℕ → ℕ} (hN : N ≤ M) (h1 : a ≤ x * M ^ (k + 1))
    (h2 : ∀ t < N, b t ≤ y * M ^ k) (hM : 1 ≤ M) :
    a + ∑ t ∈ range N, (b t + 4) + 4 ≤ (x + y + 8) * M ^ (k + 1) := by
  have h3 : ∑ t ∈ range N, (b t + 4) ≤ M * (y * M ^ k + 4) :=
    (sum_le_card_nsmul _ _ (y * M ^ k + 4) fun t ht =>
      Nat.add_le_add_right (h2 t (mem_range.1 ht)) 4).trans (by
        rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ hN)
  have h4 : M * 1 ≤ M * M ^ k := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hM)
  have h5 : M * (y * M ^ k + 4) = y * M ^ (k + 1) + 4 * M := by ring
  have h6 : M * M ^ k = M ^ (k + 1) := by ring
  have h7 : (x + y + 8) * M ^ (k + 1) = x * M ^ (k + 1) + y * M ^ (k + 1) + 8 * M ^ (k + 1) := by
    ring
  omega

-- Cost of a bounded expression of natural value. Let `M ≥ 1`. If the sums and products of `e` are
-- nested at most `k` deep and have at most `M` terms each, then `e` costs at most its size times
-- `M ^ k`.
theorem NatExpr.cost_le {M : ℕ} {s : Store} (hM : 1 ≤ M) : ∀ {e : NatExpr} {k : ℕ} {ρ : ℕ → ℕ},
    e.depth ≤ k → e.Bounded M s ρ → e.cost s ρ ≤ e.size * M ^ k
  | .var _, k, _, _, _ => by simpa [cost, size] using Nat.one_le_pow k M hM
  | .lit _, k, _, _, _ => by simpa [cost, size] using Nat.one_le_pow k M hM
  | .get a i, k, ρ, hk, h => by
    simpa [cost, size] using
      cost_node (b := 0) (y := 0) (c := 6) hM (cost_le (e := i) hM hk h) (Nat.zero_le _)
  | .add e f, k, ρ, hk, h => cost_node hM (cost_le hM (le_of_max_le_left hk) h.1)
      (cost_le hM (le_of_max_le_right hk) h.2)
  | .mul e f, k, ρ, hk, h => cost_node hM (cost_le hM (le_of_max_le_left hk) h.1)
      (cost_le hM (le_of_max_le_right hk) h.2)
  | .sub e f, k, ρ, hk, h => cost_node hM (cost_le hM (le_of_max_le_left hk) h.1)
      (cost_le hM (le_of_max_le_right hk) h.2)
  | .le e a i, k, ρ, hk, h => by
    have := cost_node (c := 9) hM (cost_le hM (le_of_max_le_left hk) h.1)
      (cost_le hM (le_of_max_le_right hk) h.2)
    simp only [cost, size]
    omega
  | .big b x e f, k, ρ, hk, h => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [depth] at hk; omega⟩
    simp only [depth] at hk
    exact cost_big h.2.1 (cost_le hM (by omega) h.1)
      (fun t ht => cost_le hM (by omega) (h.2.2 t ht)) hM

-- Cost of a bounded expression of real value. Let `M ≥ 1`. If the sums and products of `e` are
-- nested at most `k` deep and have at most `M` terms each, then `e` costs at most its size times
-- `M ^ k`.
theorem RealExpr.cost_le {M : ℕ} {s : Store} (hM : 1 ≤ M) : ∀ {e : RealExpr} {k : ℕ} {ρ : ℕ → ℕ},
    e.depth ≤ k → e.Bounded M s ρ → e.cost s ρ ≤ e.size * M ^ k
  | .nat e, _, _, hk, h => e.cost_le hM hk h
  | .get a i, k, ρ, hk, h => by
    simpa [cost, size] using cost_node (b := 0) (y := 0) (c := 6) hM (i.cost_le hM hk h) (by simp)
  | .add e f, k, ρ, hk, h => cost_node hM (cost_le hM (le_of_max_le_left hk) h.1)
      (cost_le hM (le_of_max_le_right hk) h.2)
  | .sub e f, k, ρ, hk, h => cost_node hM (cost_le hM (le_of_max_le_left hk) h.1)
      (cost_le hM (le_of_max_le_right hk) h.2)
  | .mul e f, k, ρ, hk, h => cost_node hM (cost_le hM (le_of_max_le_left hk) h.1)
      (cost_le hM (le_of_max_le_right hk) h.2)
  | .div e f, k, ρ, hk, h => cost_node hM (cost_le hM (le_of_max_le_left hk) h.1)
      (cost_le hM (le_of_max_le_right hk) h.2)
  | .exp e, k, ρ, hk, h => by
    simpa [cost, size] using
      cost_node (b := 0) (y := 0) (c := 1) hM (cost_le (e := e) hM hk h) (Nat.zero_le _)
  | .big b x e f, k, ρ, hk, h => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [depth] at hk; omega⟩
    simp only [depth] at hk
    exact cost_big h.2.1 (e.cost_le hM (by omega) h.1)
      (fun t ht => cost_le hM (by omega) (h.2.2 t ht)) hM
  | .letNat x e f, k, ρ, hk, h => cost_node hM (e.cost_le hM (le_of_max_le_left hk) h.1)
      (cost_le hM (le_of_max_le_right hk) h.2)

/-! ### Loading the input -/

-- Initial store. Entry `i` of the array `0` of real numbers is word `i` of the input `inp`, and all
-- other entries of all arrays are `0`.
def Store.ofInput (inp : ℕ → ℝ) : Store where
  nat _ _ := 0
  real a i := if a = 0 then inp i else 0

-- Initial variables for an input of size `n`: the variable `0` is `n` and the others are `0`.
def inputEnv (n : ℕ) (x : ℕ) : ℕ := if x = 0 then n else 0

-- Multiplies word `0` by `2 ^ k`.
private def doubles : ℕ → Prog
  | 0 => .skip
  | k + 1 => iAdd 0 0 0 ;; doubles k

-- Copies the listed words to real array `0`, laid out from address `mem 0`.
private def saves : List ℕ → Prog
  | [] => .skip
  | w :: ws => iLit 1 (cell 1 w) ;; iAdd 1 1 0 ;; iWrite 1 w ;; saves ws

-- Copies the words from `D` to `mem 5` to real array `0`, laid out from address `mem 0`.
private def copy : Prog :=
  Prog.loop 4 5 (iRead 6 4 ;; iAdd 7 4 1 ;; iMul 7 7 7 ;; iAdd 7 7 4 ;; iAdd 7 7 0 ;; iWrite 7 6 ;;
    iAdd 4 4 1)

-- Moves the input to real array `0`, laid out from address `2 ^ k * mem 0`.
private def load (D c k : ℕ) : Prog :=
  (doubles k ;; iWrite 0 1 ;; saves ((List.range (D - 2)).map (· + 2))) ;;
    (iRead 2 0 ;; iLit 1 (cell 1 1) ;; iAdd 1 1 0 ;; iWrite 1 2) ;;
    (iLit 3 0 ;; iWrite 0 3 ;; iLit 1 (2 ^ k) ;; .op (.div 2 0 1)) ;;
    (iLit 1 (cell 1 0) ;; iAdd 1 1 0 ;; iWrite 1 2) ;;
    (iLit 1 1 ;; iLit 5 c ;; iMul 5 5 2 ;; iLit 4 D) ;; copy

private theorem spec_doubles (k : ℕ) (mem : ℕ → ℝ) :
    Spec (doubles k) mem k (· = Function.update mem 0 (2 ^ k * mem 0)) := by
  induction k generalizing mem with
  | zero => exact Spec.skip (by simp)
  | succ k ih =>
    refine Spec.seq (C₁ := 1) (C₂ := k) (Spec.add' 0 0 0 mem) (fun m e => ?_) |>.mono (by omega)
      fun _ h => h
    subst e
    refine Spec.mono (ih _) le_rfl fun m h => ?_
    rw [h, Function.update_idem, Function.update_self]
    congr 1
    ring

-- The words from `B` hold the entries of the arrays, `f a i` for entry `i` of the array of tag `a`.
private abbrev Holds (B : ℕ) (f : ℕ → ℕ → ℝ) (mem : ℕ → ℝ) : Prop :=
  ∀ a i, mem (B + cell a i) = f a i

private theorem Holds.write {B a i : ℕ} {f g : ℕ → ℕ → ℝ} {mem mem' : ℕ → ℝ} (h : Holds B f mem)
    (he : ∀ r, B ≤ r → mem' r = mem r) (v : ℝ)
    (hg : ∀ b j, g b j = if b = a ∧ j = i then v else f b j) :
    Holds B g (Function.update mem' (B + cell a i) v) := by
  intro b j
  rw [hg]
  split_ifs with hb
  · rw [hb.1, hb.2, Function.update_self]
  · rw [Function.update_of_ne fun e => hb (cell_inj (Nat.add_left_cancel e)), he _ (by omega), h]

private theorem spec_saves {B : ℕ} : ∀ (ws : List ℕ) {f : ℕ → ℕ → ℝ} {mem : ℕ → ℝ},
    (∀ w ∈ ws, 2 ≤ w ∧ w < B) → mem 0 = B → Holds B f mem →
    Spec (saves ws) mem (3 * ws.length) fun m => (∀ r, r ≠ 1 → r < B → m r = mem r) ∧
      Holds B (fun a i => if a = 1 ∧ i ∈ ws then mem i else f a i) m
  | [], f, mem, _, _, hf => Spec.skip ⟨fun _ _ _ => rfl, by simpa using hf⟩
  | w :: ws, f, mem, hw, h0, hf => by
    have hB : 1 < B := by have := hw w List.mem_cons_self; omega
    have hw' := hw w List.mem_cons_self
    refine Spec.mono (C := 1 + (1 + (1 + 3 * ws.length))) ?_ (by simp; omega) fun _ h => h
    refine Spec.seq (Spec.lit' _ _ _) fun m1 e1 => Spec.seq (Spec.add' _ _ _ _) fun m2 e2 => ?_
    subst e1 e2
    refine Spec.seq (Spec.write' (n := B + cell 1 w) (by upd; rw [h0]; push_cast; ring))
      fun m3 e3 => ?_
    subst e3
    refine Spec.mono (spec_saves ws (fun v hv => hw v (List.mem_cons_of_mem _ hv)) (B := B)
      (f := fun a i => if a = 1 ∧ i = w then mem w else f a i) (by upd; exact h0) ?_) le_rfl
      fun m ⟨hm, ha⟩ => ⟨fun r hr hr' => ?_, fun a i => ?_⟩
    · refine hf.write (fun r _ => by upd) _ fun b j => ?_
      upd
    · rw [hm r hr hr']
      upd
    · rw [ha]
      by_cases hi : a = 1 ∧ i ∈ ws
      · have := hw i (List.mem_cons_of_mem _ hi.2)
        simp only [hi, and_self, List.mem_cons, or_true, ite_true]
        upd
      · by_cases hi' : a = 1 ∧ i = w
        · have hnot : ¬ w ∈ ws := fun h => hi ⟨hi'.1, hi'.2 ▸ h⟩
          simp [hi'.1, hi'.2, hnot]
        · have : ¬ (a = 1 ∧ i ∈ w :: ws) := by
            rintro ⟨rfl, h⟩
            rcases List.mem_cons.1 h with rfl | h
            · exact hi' ⟨rfl, rfl⟩
            · exact hi ⟨rfl, h⟩
          simp only [hi, hi', this, ite_false]

private theorem spec_copy {B D L : ℕ} {inp mem : ℕ → ℝ} (hD : 8 ≤ D) (hB : D ≤ B) (hL : L < B)
    (h0 : mem 0 = B) (h1 : mem 1 = 1) (h4 : mem 4 = D) (h5 : mem 5 = L)
    (hraw : ∀ r, D ≤ r → r < B → mem r = inp r)
    (hf : Holds B (fun a i => if a = 1 ∧ i < D then inp i else 0) mem) :
    Spec copy mem ((L + 1 - D) * 9 + 1) fun m => (∀ r < 4, m r = mem r) ∧
      Holds B (fun a i => if a = 1 ∧ i < D + (L + 1 - D) then inp i else 0) m := by
  refine Spec.mono (spec_loop (fun j m => m 4 = ((D + j : ℕ) : ℝ) ∧ m 5 = L ∧
    (∀ r < 4, m r = mem r) ∧ (∀ r, D ≤ r → r < B → m r = inp r) ∧
      Holds B (fun a i => if a = 1 ∧ i < D + j then inp i else 0) m) (L + 1 - D) (fun _ => 7)
    ?_ ?_ ?_) (by simp) fun m h => ⟨h.2.2.1, h.2.2.2.2⟩
  · rintro j hj m ⟨hm4, hm5, hlow, hraw', hcell⟩
    refine ⟨by rw [hm4, hm5]; exact_mod_cast (show D + j ≤ L by omega), ?_⟩
    have hm0 : m 0 = B := by rw [hlow 0 (by omega), h0]
    have hm1 : m 1 = 1 := by rw [hlow 1 (by omega), h1]
    refine Spec.mono (C := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) ?_ (by omega) fun _ h => h
    refine Spec.seq (Spec.read' hm4) fun m1 e1 => Spec.seq (Spec.add' _ _ _ _) fun m2 e2 =>
      Spec.seq (Spec.mul' _ _ _ _) fun m3 e3 => Spec.seq (Spec.add' _ _ _ _) fun m4 e4 =>
        Spec.seq (Spec.add' _ _ _ _) fun m5 e5 => ?_
    subst e1 e2 e3 e4 e5
    refine Spec.seq (Spec.write' (n := B + cell 1 (D + j)) ?_) fun m6 e6 => ?_
    · upd
      rw [hm0, hm1, hm4]
      simp only [cell]
      push_cast
      ring
    subst e6
    refine Spec.add ⟨?_, ?_, fun r hr => ?_, fun r hr hr' => ?_, ?_⟩
    · upd
      rw [hm1, hm4]
      push_cast
      ring
    · upd
      exact hm5
    · upd
      exact hlow r hr
    · upd
      exact hraw' r hr hr'
    · have hB' : 4 < B := by omega
      intro b i
      rw [Function.update_of_ne (by omega)]
      revert b i
      refine hcell.write (fun r _ => by upd) _ fun b i => ?_
      upd
      rw [hraw' _ (by omega) (by omega)]
      by_cases h : b = 1 ∧ i = D + j
      · simp [h.1, h.2]
      · have : (b = 1 ∧ i < D + (j + 1)) ↔ b = 1 ∧ i < D + j := by omega
        simp only [this, h, ite_false]
  · rintro m ⟨hm4, hm5, -⟩
    rw [hm4, hm5]
    exact_mod_cast (show ¬ D + (L + 1 - D) ≤ L by omega)
  · exact ⟨h4, h5, fun _ _ => rfl, hraw, hf⟩

private theorem spec_load {D c k n : ℕ} {inp : ℕ → ℝ} (hD : 8 ≤ D) (hk : D + c < 2 ^ k)
    (hn : 1 ≤ n) (h0 : inp 0 = n) (hinp : ∀ w, c * n < w → inp w = 0) :
    Spec (load D c k) inp (k + 3 * D + 9 * (c * n) + 40) fun m =>
      Regs (2 ^ k * n) (fun x => if x = 0 then 2 else 3) 4 (inputEnv n) m ∧
        Arr (2 ^ k * n) (.ofInput inp) m := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ k * n := ⟨_, rfl⟩
  have hBD : D + c < B := by
    rw [hB]
    exact hk.trans_le (Nat.le_mul_of_pos_right _ hn)
  have hBc : c * n < B := by
    rw [hB]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hn
  have hB' : (2 : ℝ) ^ k * n = B := by rw [hB]; push_cast; rfl
  rw [← hB]
  have hlen : 3 * ((List.range (D - 2)).map (· + 2)).length = 3 * (D - 2) := by simp
  have hmem : ∀ i, i ∈ (List.range (D - 2)).map (· + 2) ↔ 2 ≤ i ∧ i < D := fun i => by
    simp only [List.mem_map, List.mem_range]
    exact ⟨by rintro ⟨j, hj, rfl⟩; omega, fun h => ⟨i - 2, by omega, by omega⟩⟩
  refine Spec.mono (C := (k + (1 + 3 * (D - 2))) + ((1 + (1 + (1 + 1))) + ((1 + (1 + (1 + 1))) +
    ((1 + (1 + 1)) + ((1 + (1 + (1 + 1))) + ((c * n + 1 - D) * 9 + 1)))))) ?_ (by omega)
    fun _ h => h
  -- The registers are saved.
  refine Spec.seq (Q := fun m => m 0 = B ∧ (∀ r, D ≤ r → r < B → m r = inp r) ∧
    Holds B (fun a i => if a = 1 ∧ 2 ≤ i ∧ i < D then inp i else
      if a = 0 ∧ i = 0 then inp 1 else 0) m) ?_ fun m1 ⟨h1, hr1, ha1⟩ => ?_
  · refine Spec.seq (spec_doubles k inp) fun m e => ?_
    subst e
    refine Spec.seq (Spec.write' (n := B + cell 0 0) (by
      rw [Function.update_self, h0, hB']; simp [cell])) fun m e => ?_
    subst e
    rw [← hlen]
    refine Spec.mono (spec_saves _ (B := B) (f := fun a i => if a = 0 ∧ i = 0 then inp 1 else 0)
      (fun w hw => by have := (hmem w).1 hw; omega) ?_ ?_) le_rfl fun m ⟨hm, ha⟩ =>
        ⟨?_, fun r hr hr' => ?_, fun a i => ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self, h0, hB']
    · refine Holds.write (f := fun _ _ => 0) (mem := inp) (fun a i => hinp _ (by omega))
        (fun r _ => by upd) _ fun b j => ?_
      rw [Function.update_of_ne (by omega)]
    · rw [hm 0 (by omega) (by omega), Function.update_of_ne (by omega), Function.update_self, h0,
        hB']
    · rw [hm r (by omega) hr', Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [ha]
      dsimp only
      by_cases hi : a = 1 ∧ 2 ≤ i ∧ i < D
      · rw [ite_eq_left ⟨hi.1, (hmem i).2 hi.2⟩, ite_eq_left hi, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · rw [ite_eq_right (fun h => hi ⟨h.1, (hmem i).1 h.2⟩), ite_eq_right hi]
  -- Word `1` goes to its place in the array.
  refine Spec.seq (Q := fun m => m 0 = B ∧ (∀ r, D ≤ r → r < B → m r = inp r) ∧
    Holds B (fun a i => if a = 1 ∧ 1 ≤ i ∧ i < D then inp i else
      if a = 0 ∧ i = 0 then inp 1 else 0) m) ?_ fun m2 ⟨h2, hr2, ha2⟩ => ?_
  · refine Spec.seq (Spec.read' (n := B) h1) fun m e => Spec.seq (Spec.lit' _ _ _) fun m' e' =>
      Spec.seq (Spec.add' _ _ _ _) fun m'' e'' => ?_
    subst e e' e''
    refine Spec.write (n := B + cell 1 1) (by upd; rw [h1]; push_cast; ring)
      ⟨?_, fun r hr hr' => ?_, ?_⟩
    · upd
      exact h1
    · upd
      exact hr1 r hr hr'
    · refine ha1.write (fun r _ => by upd) _ fun b j => ?_
      upd
      have := ha1 0 0
      simp only [cell, add_zero, mul_zero, and_self, ite_true] at this
      by_cases hj : b = 1 ∧ j = 1
      · simp [hj.1, hj.2, show 1 < D by omega, this]
      · have : (b = 1 ∧ 1 ≤ j ∧ j < D) ↔ b = 1 ∧ 2 ≤ j ∧ j < D := by omega
        simp only [this, hj, ite_false]
  -- The temporary place of word `1` is cleared.
  refine Spec.seq (Q := fun m => m 0 = B ∧ m 2 = n ∧ m 3 = 0 ∧
    (∀ r, D ≤ r → r < B → m r = inp r) ∧
    Holds B (fun a i => if a = 1 ∧ 1 ≤ i ∧ i < D then inp i else 0) m) ?_
    fun m3 ⟨h3, h32, h33, hr3, ha3⟩ => ?_
  · refine Spec.seq (Spec.lit' _ _ _) fun m e => ?_
    subst e
    refine Spec.seq (Spec.write' (n := B + cell 0 0) (by upd; rw [h2]; simp [cell])) fun m e =>
      Spec.seq (Spec.lit' _ _ _) fun m' e' => ⟨_, 1, Exec.op rfl, le_rfl, ?_, ?_, ?_,
        fun r hr hr' => ?_, fun a i => ?_⟩
    all_goals subst e e'
    · upd
      exact h2
    · upd
      rw [h2, ← hB']
      push_cast
      field_simp
    · upd
      simp
    · upd
      exact hr2 r hr hr'
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      revert a i
      refine ha2.write (fun r _ => by upd) _ fun b j => ?_
      upd
      by_cases hj : b = 0 ∧ j = 0
      · simp [hj.1, hj.2]
      · simp only [hj, ite_false]
  -- Word `0` goes to its place in the array.
  refine Spec.seq (Q := fun m => m 0 = B ∧ m 2 = n ∧ m 3 = 0 ∧
    (∀ r, D ≤ r → r < B → m r = inp r) ∧
    Holds B (fun a i => if a = 1 ∧ i < D then inp i else 0) m) ?_
    fun m4 ⟨h4, h42, h43, hr4, ha4⟩ => ?_
  · refine Spec.seq (Spec.lit' _ _ _) fun m e => Spec.seq (Spec.add' _ _ _ _) fun m' e' => ?_
    subst e e'
    refine Spec.write (n := B + cell 1 0) (by upd; rw [h3]; push_cast; ring)
      ⟨?_, ?_, ?_, fun r hr hr' => ?_, ?_⟩
    · upd
      exact h3
    · upd
      exact h32
    · upd
      exact h33
    · upd
      exact hr3 r hr hr'
    · refine ha3.write (fun r _ => by upd) _ fun b j => ?_
      upd
      by_cases hj : b = 1 ∧ j = 0
      · simp [hj.1, hj.2, h32, h0, show 0 < D by omega]
      · have : (b = 1 ∧ 1 ≤ j ∧ j < D) ↔ b = 1 ∧ j < D := by omega
        simp only [this, hj, ite_false]
  -- The rest of the input is copied.
  refine Spec.seq (Q := fun m => m 0 = B ∧ m 1 = 1 ∧ m 2 = n ∧ m 3 = 0 ∧ m 4 = D ∧
    m 5 = ((c * n : ℕ) : ℝ) ∧ (∀ r, D ≤ r → r < B → m r = inp r) ∧
    Holds B (fun a i => if a = 1 ∧ i < D then inp i else 0) m) ?_
    fun m5 ⟨h5, h51, h52, h53, h54, h55, hr5, ha5⟩ => ?_
  · refine Spec.seq (Spec.lit' _ _ _) fun m e => Spec.seq (Spec.lit' _ _ _) fun m' e' =>
      Spec.seq (Spec.mul' _ _ _ _) fun m'' e'' => ?_
    subst e e' e''
    refine Spec.literal ⟨?_, ?_, ?_, ?_, ?_, ?_, fun r hr hr' => ?_, fun a i => ?_⟩ <;> upd
    · exact h4
    · simp
    · exact h42
    · exact h43
    · rw [h42]
      push_cast
      rfl
    · exact hr4 r hr hr'
    · exact ha4 a i
  refine Spec.mono (spec_copy hD (by omega) hBc h5 h51 h54 h55 hr5 ha5) le_rfl fun m ⟨hlow, ha⟩ =>
    ⟨⟨le_rfl, fun x => ?_, ?_, ?_, ?_, fun x => ?_⟩, fun a i => ?_, fun a i => ?_⟩
  · split_ifs <;> omega
  · rw [hlow 0 (by omega), h5]
  · rw [hlow 1 (by omega), h51]
  · rw [hlow 3 (by omega), h53]
  · by_cases hx : x = 0
    · simp only [hx, ite_true, inputEnv, hlow 2 (by omega), h52]
    · simp only [hx, ite_false, inputEnv, hlow 3 (by omega), h53, Nat.cast_zero]
  · rw [ha]
    simp [Store.ofInput, show ¬ 2 * a = 1 by omega]
  · rw [ha]
    simp only [Store.ofInput]
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hi : i < D + (c * n + 1 - D)
      · simp [hi]
      · simp [hi, hinp i (by omega)]
    · simp [ha0]

private theorem run_mono {code : List Instruction} : ∀ {f g pc : ℕ} {mem m : ℕ → ℝ},
    run code f pc mem = some m → f ≤ g → run code g pc mem = some m
  | 0, _, _, _, _, h, _ => by simp [run] at h
  | f + 1, 0, _, _, _, _, hg => by omega
  | f + 1, g + 1, pc, mem, m, h, hg => by
    have ih : ∀ {pc mem m}, run code f pc mem = some m → run code g pc mem = some m :=
      fun h => run_mono h (by omega)
    revert h
    simp only [run]
    split
    all_goals try split_ifs
    all_goals first | exact ih | simp

/-- **Array programs run on the real RAM with a constant overhead.** Let `p` be an array program,
`e` an expression of real value and `c` a natural number. Then there are a program `code` of the
unit-cost real RAM and a constant `K` with the following property. Let `inp` be an input of size
`n ≥ 1`: its word `0` is `n` and its words beyond `c * n` are `0`. Let `P` be the cost of `p`
started on the store that holds `inp` in the array `0` of real numbers, with the variable `0` equal
to `n`, and let `E` be the cost of `e` on the final store of `p`. Then, started on the memory `inp`
with a budget of `K * (n + P + E)` instructions or more, `code` halts, and word `0` of its memory
holds the value of `e` on the final store of `p`. The program and the constant depend only on `p`,
`e` and `c`.

Source: derived here. -/
theorem exists_run (p : Cmd) (e : RealExpr) (c : ℕ) : ∃ (code : List Instruction) (K : ℕ),
    ∀ (n : ℕ) (inp : ℕ → ℝ), 1 ≤ n → inp 0 = n → (∀ w, c * n < w → inp w = 0) →
      ∀ T, K * (n + p.cost (inputEnv n) (.ofInput inp) +
          e.cost (p.eval (inputEnv n) (.ofInput inp)) (inputEnv n)) ≤ T →
        ∃ mem, run code T 0 inp = some mem ∧
          mem 0 = e.eval (p.eval (inputEnv n) (.ofInput inp)) (inputEnv n) := by
  set D := p.regs + e.regs + 8 with hD
  set k := D + c
  have hk : D + c < 2 ^ k := Nat.lt_two_pow_self
  let σ : ℕ → ℕ := fun x => if x = 0 then 2 else 3
  refine ⟨(load D c k ;; p.comp σ 4 ;; e.comp σ 4 ;; iAdd 0 4 3).toCode, k + 3 * D + 9 * c + 42,
    fun n inp hn h0 hinp T hT => ?_⟩
  have hB : D < 2 ^ k * n := (show D < 2 ^ k by omega).trans_le (Nat.le_mul_of_pos_right _ hn)
  obtain ⟨mem, t, hex, ht, h⟩ : Spec (load D c k ;; p.comp σ 4 ;; e.comp σ 4 ;; iAdd 0 4 3) inp
      ((k + 3 * D + 9 * (c * n) + 40) + (p.cost (inputEnv n) (.ofInput inp) +
        (e.cost (p.eval (inputEnv n) (.ofInput inp)) (inputEnv n) + 1)))
      (fun m => m 0 = e.eval (p.eval (inputEnv n) (.ofInput inp)) (inputEnv n)) := by
    refine Spec.seq (spec_load (by omega) hk hn h0 hinp) fun m1 ⟨hr, ha⟩ => ?_
    refine Spec.seq (p.spec_comp hr ha (by omega)) fun m2 ⟨ha', hm2⟩ => ?_
    refine Spec.seq (e.spec_comp (hr.of_eq le_rfl hm2) ha' (by omega)) fun m3 ⟨he, hm3⟩ => ?_
    refine Spec.add ?_
    rw [Function.update_self, he, hm3 3 (by omega), hm2 3 (by omega), hr.zero, add_zero]
  refine ⟨mem, run_mono hex.run_toCode (le_trans ?_ hT), h⟩
  generalize p.cost (inputEnv n) (.ofInput inp) = P at ht ⊢
  generalize e.cost (p.eval (inputEnv n) (.ofInput inp)) (inputEnv n) = E at ht ⊢
  have h1 : (k + 3 * D + 42) * 1 ≤ (k + 3 * D + 42) * n := Nat.mul_le_mul_left _ hn
  have h2 : 1 * (P + E) ≤ (k + 3 * D + 9 * c + 42) * (P + E) := Nat.mul_le_mul_right _ (by omega)
  calc t + 1 ≤ (k + 3 * D + 42) * 1 + 9 * c * n + 1 * (P + E) := by rw [mul_assoc]; omega
    _ ≤ (k + 3 * D + 42) * n + 9 * c * n + (k + 3 * D + 9 * c + 42) * (P + E) := by omega
    _ = _ := by ring

end Cslib.Computability.RealExpRAM.ArrayProgram
