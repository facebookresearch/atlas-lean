/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.HardTruthTables

/-! Boundary tests for the search for hard truth tables: functions of no variables, inputs that are
not of the form $1^{2^n}$, and bounds that no function reaches. -/

open Cslib.HardTruthTables Cslib.Circuits Cslib.CircuitComplexityWanted
open Cslib.Complexity.Classes

/-- A function of no variables has circuit complexity one: it needs one constant gate. -/
private theorem complexity_zero_inputs (f : (Fin 0 → Bool) → Bool) :
    complexity Boolean.interpretation (single f) = 1 := by
  apply le_antisymm
  · let c : Circuit Boolean.signature 0 1 :=
      ⟨.gate .empty ⟨.const (f Fin.elim0), Fin.elim0⟩, fun _ => .gate 0⟩
    refine complexity_le_of_computes (c := c) fun x => funext fun _ => ?_
    rw [Subsingleton.elim x Fin.elim0]
    rfl
  · obtain ⟨c, -, hc⟩ :=
      exists_computes_size_eq_complexity (I := Boolean.interpretation) (f := single f)
    rw [← hc, Nat.one_le_iff_ne_zero]
    intro h
    have hw := c.outputs 0
    rw [h] at hw
    cases hw with
    | input i => exact i.elim0
    | gate i => exact i.elim0

-- On the input `1`, both truth tables of functions of no variables have complexity at least one.
example (b : Bool) : hardTruthTables (fun _ => 1) [true] [b] = true := by
  refine (truthTableSearch_replicate_iff (n := 0) ⟨fun _ => b, ?_⟩ _).2 ⟨fun _ => b, ?_, ?_⟩
  · simp [complexity_zero_inputs]
  · simp [complexity_zero_inputs]
  · simp [truthTable]

-- No function of no variables has complexity two, so the only answer is the string `1`.
example (y : List Bool) : hardTruthTables (fun _ => 2) [true] y = true ↔ y = [true] := by
  simp only [hardTruthTables, truthTableSearch, decide_eq_true_eq]
  have hno : ¬∃ (n : ℕ) (f : (Fin n → Bool) → Bool), [true] = List.replicate (2 ^ n) true ∧
      (2 : ℝ) ≤ complexity Boolean.interpretation (single f) := by
    rintro ⟨n, f, hx, hf⟩
    obtain rfl : n = 0 := by
      have h := congrArg List.length hx
      rw [List.length_replicate, List.length_singleton] at h
      exact (Nat.pow_eq_one.mp h.symm).resolve_left (by decide)
    rw [complexity_zero_inputs] at hf
    norm_num at hf
  constructor
  · rintro (⟨n, f, hx, hf, -⟩ | ⟨-, hy⟩)
    · exact absurd ⟨n, f, hx, hf⟩ hno
    · exact hy
  · exact fun hy => Or.inr ⟨hno, hy⟩

-- The empty input is not a power of two in unary, for either kind of circuits.
example (s : ℕ → ℝ) (O : List Bool → Bool) (y : List Bool) :
    (hardTruthTables s [] y = true ↔ y = [true]) ∧
      (hardTruthTablesWithOracle O s [] y = true ↔ y = [true]) := by
  simp [hardTruthTables, hardTruthTablesWithOracle, truthTableSearch, eq_comm (a := [])]

-- For every oracle, all answers on `1^(2^n)` are truth tables of functions without small oracle
-- circuits once `n` is large enough.
example (O : List Bool → Bool) : ∀ᶠ n : ℕ in Filter.atTop, ∀ y,
    hardTruthTablesWithOracle O (fun n => 2 ^ ((1 / 2 : ℝ) * n)) (List.replicate (2 ^ n) true) y =
      true → ∃ f : (Fin n → Bool) → Bool, y = List.ofFn (truthTable f) ∧
        ∀ C : List (BoolOracleGate n), (∀ x, boolOracleCircuitEval O C x = f x) →
          (2 : ℝ) ^ ((1 / 2 : ℝ) * n) ≤ boolOracleCircuitSize C := by
  filter_upwards [eventually_exists_forall_le_boolOracleCircuitSize O
    (show (1 / 2 : ℝ) < 1 by norm_num)] with n hn y hy
  obtain ⟨f, hf, hy⟩ := (truthTableSearch_replicate_iff hn y).1 hy
  exact ⟨f, hy, hf⟩
