/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM.ArrayProgram

/-! # Checks for array programs of the real RAM -/

@[expose] public section

namespace CSLibExtTest.Computability.Machines.RealExpRAM.ArrayProgram

open Cslib.Computability.RealExpRAM Cslib.Computability.RealExpRAM.ArrayProgram Finset

/-- Differences of natural numbers are truncated at `0`; those of real numbers are not. -/
example (s : Store) (ρ : ℕ → ℕ) :
    (NatExpr.sub (.lit 2) (.lit 3)).eval s ρ = 0 ∧
      (RealExpr.sub (.nat (.lit 2)) (.nat (.lit 3))).eval s ρ = -1 := by
  constructor
  · simp [NatExpr.eval]
  · norm_num [NatExpr.eval, RealExpr.eval]

/-- An empty sum is `0`, an empty product is `1`, and both cost their limit plus `4`. -/
example (s : Store) (ρ : ℕ → ℕ) (f : NatExpr) :
    (NatExpr.big true 1 (.lit 0) f).eval s ρ = 0 ∧ (NatExpr.big false 1 (.lit 0) f).eval s ρ = 1 ∧
      (NatExpr.big true 1 (.lit 0) f).cost s ρ = 5 := by
  simp [NatExpr.eval, NatExpr.cost, bigOp]

/-- `NatExpr.le` compares with an entry of an array of real numbers, equality included. -/
example (ρ : ℕ → ℕ) :
    (NatExpr.le (.lit 1) 0 (.lit 0)).eval (.ofInput fun _ => 1) ρ = 1 ∧
      (NatExpr.le (.lit 1) 0 (.lit 0)).eval (.ofInput fun _ => 1 / 2) ρ = 0 := by
  norm_num [NatExpr.eval, Store.ofInput]

/-- The inner binding of a variable hides the outer one, and ends with its scope. -/
example (s : Store) (ρ : ℕ → ℕ) :
    (RealExpr.letNat 1 (.lit 2) (.add (.letNat 1 (.lit 5) (.nat (.var 1))) (.nat (.var 1)))).eval
      s ρ = 7 := by
  norm_num [RealExpr.eval, NatExpr.eval]

/-- The factorial of the size of the input, in entry `0` of the array `0` of natural numbers. -/
private def factorial : Cmd :=
  .seq (.setNat 0 (.lit 0) (.lit 1)) (.loop 1 (.var 0)
    (.setNat 0 (.lit 0) (.mul (.get 0 (.lit 0)) (.add (.var 1) (.lit 1)))))

/-- The loop rule gives the value and a linear cost of the factorial program; the frame rule gives
that it writes to no array of real numbers. -/
example (n : ℕ) (s : Store) :
    factorial.Spec (inputEnv n) s (8 + (1 + n * (18 + 3) + 3)) fun s' =>
      s'.nat 0 0 = n.factorial ∧ ∀ a, s'.real a = s.real a := by
  refine Cmd.Spec.mono (Cmd.Spec.frame (Q := fun s' => s'.nat 0 0 = n.factorial) ?_) le_rfl
    fun s' ⟨h1, _, h2⟩ => ⟨h1, fun a => h2 a (by simp [factorial, Cmd.realTargets])⟩
  refine Cmd.Spec.seq (Q := fun s' => s'.nat 0 0 = 1) (.setNat (by simp [NatExpr.cost])
    (by simp [NatExpr.eval, Store.setNat_nat_self])) fun s1 h1 => ?_
  refine Cmd.Spec.loop (fun t s' => s'.nat 0 0 = t.factorial) rfl h1 fun t _ s' h => ?_
  refine .setNat (by simp [NatExpr.cost]) ?_
  simp only [NatExpr.eval, Store.setNat_nat_self, Function.update_self, h]
  rw [Nat.factorial_succ, mul_comm]

/-- A loop of independent writes: copying the first `n` entries of an array, in linear time. -/
example (n : ℕ) (s : Store) :
    (Cmd.loop 1 (.var 0) (.setReal 1 (.var 1) (.get 0 (.var 1)))).Spec (inputEnv n) s
      (1 + n * (14 + 3) + 3) fun s' => (∀ i < n, s'.real 1 i = s.real 0 i) ∧
        (∀ i, n ≤ i → s'.real 1 i = s.real 1 i) ∧ s'.real 0 = s.real 0 := by
  refine Cmd.Spec.mono (Cmd.Spec.loop_setReal (N := n) (c := 14) (fun i => i) (fun _ => True)
    (s.real 0) rfl (fun _ _ _ _ e => e)
    fun t _ s' _ h _ => ⟨by simp [NatExpr.eval], fun _ => ?_, ?_⟩) le_rfl fun s' ⟨_, h2, h3, h4⟩ =>
      ⟨fun i hi => h3 i hi trivial, fun i hi => h4 i fun t ht => by omega, h2 0 (by decide)⟩
  · simp [RealExpr.eval, NatExpr.eval, h 0 (by decide)]
  · simp [RealExpr.cost, NatExpr.cost]

/-- The sum of the words `1, …, n` of the input. -/
private def total : RealExpr := .big true 1 (.var 0) (.get 0 (.add (.var 1) (.lit 1)))

/-- This sum has size `18` and one level of nesting, so that it costs at most `18 n`. -/
example (n : ℕ) (hn : 1 ≤ n) (s : Store) : total.cost s (inputEnv n) ≤ 18 * n := by
  refine (RealExpr.cost_le (M := n) (k := 1) hn (by decide) ?_).trans_eq (by rw [pow_one]; rfl)
  simp [total, RealExpr.Bounded, NatExpr.Bounded, NatExpr.eval, inputEnv]

/-- The word `n`, then the `n` numbers `x 0, …, x (n - 1)`, then zeros. -/
def input (n : ℕ) (x : ℕ → ℝ) (w : ℕ) : ℝ := if w = 0 then n else if w ≤ n then x (w - 1) else 0

/-- **From array programs to the real RAM.** One RAM program adds up `n` real numbers, given after
the word `n`, in a number of instructions that is linear in `n`. -/
theorem exists_run_sum : ∃ (code : List Instruction) (C : ℕ), ∀ (n : ℕ) (x : ℕ → ℝ), 1 ≤ n →
    ∃ mem, run code (C * n) 0 (input n x) = some mem ∧ mem 0 = ∑ i ∈ range n, x i := by
  obtain ⟨code, K, h⟩ := exists_run (.setNat 0 (.lit 0) (.lit 0)) total 1
  refine ⟨code, K * 27, fun n x hn => ?_⟩
  obtain ⟨mem, h1, h2⟩ := h n (input n x) hn (by simp [input])
    (fun w hw => by simp [input, show w ≠ 0 by omega, show ¬ w ≤ n by omega]) (K * 27 * n) (by
      rw [mul_assoc]
      refine Nat.mul_le_mul_left K ?_
      simp only [Cmd.cost, total, RealExpr.cost, NatExpr.cost, NatExpr.eval, inputEnv, ite_true,
        sum_const, card_range, smul_eq_mul]
      omega)
  refine ⟨mem, h1, h2.trans ?_⟩
  simp only [total, RealExpr.eval, NatExpr.eval, bigOp, ite_true, inputEnv, Function.update_self,
    Cmd.eval, Store.setNat, Store.ofInput]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [input, show i + 1 ≤ n by omega]

end CSLibExtTest.Computability.Machines.RealExpRAM.ArrayProgram
