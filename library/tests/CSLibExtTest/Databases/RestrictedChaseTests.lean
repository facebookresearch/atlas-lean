/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RestrictedChase
public import CSLibExtTest.Databases.TgdEgdChaseTests

/-!
# Tests for restricted chase sequences and their termination

* The frontier of the growth rule of the brake example is the list of its two body variables.
* The growth rule is an existential rule; the dependency with an empty head is not.
* The empty fact set is a database.
* With no rules, the one-element sequence of a fact set is a terminating restricted chase
  sequence, every knowledge base terminates universally, and the result of that sequence is the
  fact set itself.
* The rule `R₀(x) → R₁(x)` on the database `{R₀(5)}` has a terminating restricted chase sequence
  of two fact sets.
* The brake example universally terminates, and it has an infinite derivation that is not fair.
-/

@[expose] public section

namespace Cslib.Databases.RestrictedChaseTests

open Cslib.Databases.TgdEgdChase Cslib.Databases.RestrictedChase
open Cslib.Databases.ConjunctiveQueries.WithConstants (Term)

-- The frontier of the growth rule `Real(y) ∧ Brake(z) → ∃ v. E(y, v) ∧ E(v, z) ∧ Real(v)` is
-- `[y, z]`, the variables `0` and `1`.
example : frontier brakeGrowRule = [0, 1] := by decide

-- The growth rule has a non-empty head, and the dependency with an empty head is no rule.
example : IsRule brakeGrowRule := by simp [IsRule, brakeGrowRule]

example : ¬ IsRule ⟨[(0, [.var 0])], []⟩ := by simp [IsRule]

-- The empty fact set is a database.
example : IsDatabase Tests.emptyDB := ⟨by simp [FiniteDB, Tests.emptyDB], by simp [Tests.emptyDB]⟩

-- With no rules, the one-element sequence of a fact set is a terminating chase sequence.
example (D : ChaseDB) :
    IsChaseSequence ∅ D (Stream'.Seq.cons D Stream'.Seq.nil) ∧
      (Stream'.Seq.cons D Stream'.Seq.nil).Terminates := by
  refine ⟨⟨⟨rfl, fun i F F' _ hi' => ?_⟩, fun T hT => absurd hT (Set.notMem_empty T)⟩,
    ⟨1, rfl⟩⟩
  cases i <;> simp at hi'

-- With no rules, every knowledge base universally terminates: no step is possible.
example (D : ChaseDB) : UniversallyTerminates ∅ D := fun _ hs =>
  ⟨1, hs.1.get?_succ_eq_none hs.1.1 fun T hT => absurd hT (Set.notMem_empty T)⟩

-- The result of the one-element sequence of a fact set is that fact set.
example (D : ChaseDB) (r : ℕ) :
    result (Stream'.Seq.cons D Stream'.Seq.nil) r = (D r : Set (List Term)) := by
  ext row
  constructor
  · rintro ⟨i, F, hi, hrow⟩
    cases i with
    | zero =>
      cases hi
      exact hrow
    | succ i => simp at hi
  · exact fun hrow => ⟨0, D, rfl, hrow⟩

/-- The database `Tests.fiveDB` with the row `[5]` added to the relation `1`. -/
def fiveCopiedDB : ChaseDB := fun r => if r = 0 ∨ r = 1 then {[.const 5]} else ∅

-- The rule `R₀(x) → R₁(x)` on `{R₀(5)}` has the terminating chase sequence
-- `{R₀(5)}, {R₀(5), R₁(5)}`.
example : ExistentiallyTerminates {Tests.copyTGD} Tests.fiveDB := by
  have hfin : ∀ F : ChaseDB, (∀ r, 2 ≤ r → F r = ∅) → FiniteDB F := fun F hF =>
    (Set.finite_le_nat 1).subset fun r hr => by
      by_contra h
      have h2 : 1 < r := by simpa using h
      exact hr (hF r h2)
  have hstep : (chase {Tests.copyTGD} ∅).1.tgdStep Tests.copyTGD (fun _ => .const 5) Tests.fiveDB
      fiveCopiedDB := by
    have htrig : (chase {Tests.copyTGD} ∅).1.tgdTrigger Tests.copyTGD (fun _ => .const 5)
        Tests.fiveDB := by
      rw [(chase _ ∅).2.1]
      exact ⟨rfl, by simp [Tests.copyTGD, Tests.fiveDB, Term.subst]⟩
    rw [(chase _ ∅).2.2.2.1]
    refine ⟨rfl, hfin _ fun r hr => by simp [Tests.fiveDB]; omega,
      hfin _ fun r hr => by simp [fiveCopiedDB]; omega, htrig, ?_, fun _ => .const 5,
      fun _ _ => rfl, fun y hy => by simp [TGD.exVars, Tests.copyTGD, atomVars,
        Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] at hy,
      fun y hy => by simp [TGD.exVars, Tests.copyTGD, atomVars,
        Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] at hy, ?_⟩
    · rw [(chase _ ∅).2.2.1]
      refine ⟨htrig, ?_⟩
      rintro ⟨τ, -, h⟩
      simpa [Tests.copyTGD, Tests.fiveDB] using h (1, [.var 0]) (by simp [Tests.copyTGD])
    · funext r
      ext row
      by_cases h0 : r = 0
      · subst h0
        simp [addFacts, Tests.fiveDB, fiveCopiedDB, Tests.copyTGD]
      · by_cases h1 : r = 1
        · subst h1
          simp [addFacts, Tests.fiveDB, fiveCopiedDB, Tests.copyTGD, Term.subst]
        · simp [addFacts, Tests.fiveDB, fiveCopiedDB, Tests.copyTGD, h0, h1]
  let s : Stream'.Seq ChaseDB := Stream'.Seq.cons Tests.fiveDB (Stream'.Seq.cons fiveCopiedDB
    Stream'.Seq.nil)
  have hder : IsChaseDerivation {Tests.copyTGD} Tests.fiveDB s := by
    refine ⟨rfl, fun i F F' hi hi' => ?_⟩
    match i, hi, hi' with
    | 0, hi, hi' =>
      cases hi
      cases hi'
      exact ⟨_, _, hstep⟩
    | i + 1, _, hi' => simp [s] at hi'
  refine ⟨s, ⟨hder, (hder.isFair_iff_of_terminatedAt (n := 1) rfl rfl).2 ?_⟩, ⟨2, rfl⟩⟩
  intro T hT σ hload
  rw [Set.mem_singleton_iff] at hT
  subst hT
  refine ⟨σ, fun _ _ => rfl, fun b hb => ?_⟩
  have h0 := hload (0, [.var 0]) (by simp [Tests.copyTGD])
  simp only [Tests.copyTGD, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  simpa [fiveCopiedDB, Term.subst] using h0

-- The brake example universally terminates, yet has an infinite derivation that is not fair.
example : (brakeRules, brakeDB) ∈ ctKBForall ∧
    ∃ s, IsChaseDerivation (brakeRules : Set TGD) brakeDB s ∧ ¬ s.Terminates ∧
      ¬ IsFair (brakeRules : Set TGD) s := by
  obtain ⟨hct, s, hs, hinf, -, hunfair, -⟩ := brake_mem_ctKBForall_and_exists_unfair_derivation
  exact ⟨hct, s, hs, hinf, hunfair⟩

end Cslib.Databases.RestrictedChaseTests
