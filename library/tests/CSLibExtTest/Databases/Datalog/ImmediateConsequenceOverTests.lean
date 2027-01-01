/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.ImmediateConsequenceOver
public import CSLibExtTest.Databases.Datalog.FixpointTests

/-!
# Tests for the immediate consequence operator over the active domain

* **Transitive closure.** The program `T(x, y) ← G(x, y)`, `T(x, y) ← G(x, z), T(z, y)` on the
  input `G(1, 2)`, `G(2, 3)`: one step from the empty set gives `T(1, 2)` but not `T(1, 3)`, and
  a step from `T(2, 3)` gives `T(1, 3)`.
* **Valuations into the active domain.** The unsafe rule `H(x) ←` on the input `G(5)` gives
  `H(5)` and not `H(6)`, since valuations map variables into the active domain `{5}`.
* **A rule without variables.** The rule `H() ←` fires on the empty input, whose active domain
  is empty.
* **Values.** Every value of the operator is an IDB instance over the active domain.
-/

@[expose] public section

namespace Cslib.Databases.DatalogTests.ImmediateConsequenceOver

open Cslib.Databases.Datalog Cslib.Databases.ConjunctiveQueries.WithConstants

open Cslib.Databases.DatalogFixpointTests (tcBase)

/-- `T(x, y) ← G(x, z), T(z, y)`, with `z = 2`. -/
def r₂ : Rule := ⟨1, ⟨[.var 0, .var 1], [(0, [.var 0, .var 2]), (1, [.var 2, .var 1])]⟩⟩

/-- The transitive closure program. -/
def tc : Program := [tcBase, r₂]

/-- The input `G(1, 2)`, `G(2, 3)`. -/
def I₀ : Finset Fact := {(0, [1, 2]), (0, [2, 3])}

example : tc.adom I₀ = {1, 2, 3} := by decide

example : ((1 : ℕ), [1, 2]) ∈ tc.immConseqOver I₀ ∅ := by
  refine ⟨tcBase, by simp [tc], fun v => if v = 0 then 1 else 2, ?_, ?_, ?_⟩
  · intro v hv
    simp only [tcBase, List.mem_cons, Term.var.injEq, List.not_mem_nil, or_false,
      exists_eq_left] at hv
    rcases hv with (rfl | rfl) | (rfl | rfl) <;> decide
  · intro a ha
    simp only [tcBase, List.mem_singleton] at ha
    subst ha
    decide
  · rfl

example : ((1 : ℕ), [1, 3]) ∈ tc.immConseqOver I₀ {(1, [2, 3])} := by
  refine ⟨r₂, by simp [tc], fun v => if v = 0 then 1 else if v = 1 then 3 else 2, ?_, ?_, ?_⟩
  · intro v hv
    simp only [r₂, List.mem_cons, Term.var.injEq, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl) | ⟨a, ha, hv⟩
    · decide
    · decide
    · rcases ha with rfl | rfl <;>
        simp only [List.mem_cons, Term.var.injEq, List.not_mem_nil, or_false] at hv <;>
        rcases hv with rfl | rfl <;> decide
  · intro a ha
    simp only [r₂, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr rfl
  · rfl

example : ((1 : ℕ), [1, 3]) ∉ tc.immConseqOver I₀ ∅ := by
  rintro ⟨R, hR, σ, -, hb, hf⟩
  simp only [tc, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl
  · have h := hb _ (List.mem_singleton_self _)
    simp [tcBase, I₀, Term.eval] at h hf
    omega
  · have h := hb _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    simp [I₀] at h

/-- The unsafe rule `H(x) ←`, with `H = 2`. -/
def rH : Rule := ⟨2, ⟨[.var 0], []⟩⟩

example : ((2 : ℕ), [5]) ∈ Program.immConseqOver [rH] {(0, [5])} ∅ :=
  ⟨rH, List.mem_singleton_self _, fun _ => 5, fun _ _ => by simp [Program.adom],
    fun _ ha => by simp [rH] at ha, rfl⟩

example : ((2 : ℕ), [6]) ∉ Program.immConseqOver [rH] {(0, [5])} ∅ := by
  rintro ⟨R, hR, σ, hσ, -, hf⟩
  rw [List.mem_singleton] at hR
  subst hR
  have h := hσ 0 (Or.inl (List.mem_singleton_self _))
  have h5 : σ 0 = 5 := by
    simpa [Program.adom, Program.constants, rH, Query.consts, Term.consts] using h
  simp [rH, Term.eval, h5] at hf

/-- The rule `H() ←`, without variables. -/
def rG : Rule := ⟨2, ⟨[], []⟩⟩

example : ((2 : ℕ), []) ∈ Program.immConseqOver [rG] ∅ ∅ :=
  ⟨rG, List.mem_singleton_self _, fun _ => 0, fun _ hv => by simp [rG] at hv,
    fun _ ha => by simp [rG] at ha, rfl⟩

example (J : Set Fact) : tc.IsIDBInstanceOver (tc.adom I₀) (tc.immConseqOver I₀ J) :=
  tc.isIDBInstanceOver_immConseqOver I₀ J

end Cslib.Databases.DatalogTests.ImmediateConsequenceOver
