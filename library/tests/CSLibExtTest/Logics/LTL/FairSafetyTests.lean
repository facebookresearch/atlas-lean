/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LTL.FairSafety

/-!
# Tests for realizable fairness and linear-time safety

The splice at index `0` and at a positive index, with one copy of the junction state; the trace
of a splice; tail invariance of the constraint shapes; and the safety theorem applied to the
constructed semantics.
-/

namespace CSLibExtTest.Logics.LTL.FairSafetyTests

open Cslib Cslib.LTL Cslib.LTL.Fairness Cslib.Semantics
  WantedExt.Logic.FairInitialPathsWanted

variable {State Label Atom : Type} (lts : LTS State Label) (initial : Set State)
  (labelling : State → Set Atom) (h : ∀ s, ¬ lts.IsTerminal s)

-- For `n = 0` the splice is the fair path itself, and its trace is the fair path's trace.
example (π ρ : ℕ → State) : splice π ρ 0 = ρ := splice_zero π ρ

example (π ρ : ℕ → State) :
    trace labelling (splice π ρ 0) = (trace labelling π).take 0 ++ω trace labelling ρ :=
  trace_splice labelling π ρ 0

-- At a positive index the junction state appears once: the prefix ends at `π n`'s predecessor
-- and the next state is `ρ 0`, which equals `π n`.
example (π ρ : ℕ → State) (k : ℕ) (hjoin : ρ 0 = π (k + 1)) :
    splice π ρ (k + 1) k = π k ∧ splice π ρ (k + 1) (k + 1) = π (k + 1) ∧
      splice π ρ (k + 1) (k + 2) = ρ 1 := by
  refine ⟨splice_of_lt (Nat.lt_succ_self k), ?_, ?_⟩
  · rw [splice_of_le le_rfl, Nat.sub_self, hjoin]
  · rw [splice_of_le (by omega), (by omega : k + 2 - (k + 1) = 1)]

-- A concrete splice of two sequences of naturals at index `2`.
example : (List.range 5).map (splice (fun i => i) (fun i => 10 + i) 2) = [0, 1, 10, 11, 12] := by
  decide

-- Each constraint shape is tail invariant, for every formula in the guarded positions.
example (v : State → Atom → Prop) (B C : Formula Atom) (run : ℕ → State) (n : ℕ) :
    Satisfies v (shiftSeq run n)
        (Formula.imp (Formula.eventually (Formula.always B))
          (Formula.always (Formula.eventually C))) ↔
      Satisfies v run
        (Formula.imp (Formula.eventually (Formula.always B))
          (Formula.always (Formula.eventually C))) :=
  (tailInvariant_eventually_always v B).imp (tailInvariant_always_eventually v C) run n

-- The safety theorem for the constructed semantics.
example (A : List (FairnessConstraint Atom))
    (hA : Realizable (fair_initial_path_semantics lts initial labelling h) A)
    (P : ωLanguage (Set Atom)) (hP : P.IsSafety) :
    (∀ run ∈ (fair_initial_path_semantics lts initial labelling h).initialPaths,
        trace labelling run ∈ P) ↔
      ∀ run ∈ (fair_initial_path_semantics lts initial labelling h).initialPaths,
        run ∈ (fair_initial_path_semantics lts initial labelling h).fairPaths A →
          trace labelling run ∈ P :=
  forall_trace_mem_iff_fair _ hA hP

-- Every initial state is reachable, so realizability gives a fair path from each initial state.
example (S : FairPathSemantics lts initial labelling) (A : List (FairnessConstraint Atom))
    (hA : Realizable S A) (s : State) (hs : s ∈ initial) :
    ∃ run ∈ S.fairPaths A, run 0 = s :=
  hA s ⟨s, hs, LTS.CanReach.refl lts s⟩

/-! ### Realizability is needed

States `false` and `true`; `false` has a self-loop and a step to `true`, which has a self-loop.
Each state's label is the set holding the state itself. Under `G F false` the only fair initial
path stays at `false`, so every fair initial trace avoids the atom `true`, but the initial path
`false, true, true, …` does not: the reachable state `true` begins no fair path. -/

/-- The two-state system: a step from `s` to `t` exists when `s = false` or `t = true`. -/
def twoState : LTS Bool Unit where
  Tr s _ t := s = false ∨ t = true

theorem twoState_noTerminal : ∀ s, ¬ twoState.IsTerminal s :=
  fun _ hs => hs () true (Or.inr rfl)

/-- The safety property of label words in which the atom `true` never holds. -/
def neverTrue : ωLanguage (Set Bool) := ωLanguage.ofSet {w | ∀ i, true ∉ w i}

theorem mem_neverTrue {w : ωSequence (Set Bool)} : w ∈ neverTrue ↔ ∀ i, true ∉ w i :=
  ωLanguage.mem_def _ _

theorem neverTrue_isSafety : neverTrue.IsSafety := by
  rw [ωLanguage.isSafety_iff]
  intro xs hxs
  obtain ⟨i, hi⟩ : ∃ i, true ∈ xs i := by
    by_contra hnone
    exact hxs (mem_neverTrue.mpr fun i hi => hnone ⟨i, hi⟩)
  refine ⟨i + 1, fun ys hys => mem_neverTrue.mp hys i ?_⟩
  have hlen : i < (xs.take (i + 1)).length := by
    rw [ωSequence.length_take]
    omega
  rw [ωSequence.get_append_left _ _ _ hlen, ωSequence.take_get]
  exact hi

/-- Once a run of `twoState` is at `true`, it stays there. -/
theorem twoState_stays_true {run : ℕ → Bool} (hrun : twoState.OmegaRun run) {i : ℕ}
    (hi : run i = true) : ∀ j, run (i + j) = true
  | 0 => hi
  | j + 1 => by
      obtain ⟨_, hstep⟩ := hrun (i + j)
      rcases hstep with hfalse | htrue
      · rw [twoState_stays_true hrun hi j] at hfalse
        exact absurd hfalse (by decide)
      · exact htrue

/-- The constructed semantics of `twoState` with initial state `false`. -/
abbrev twoStateSemantics :
    FairPathSemantics twoState {false} (fun s : Bool => ({s} : Set Bool)) :=
  fair_initial_path_semantics twoState {false} (fun s : Bool => ({s} : Set Bool))
    twoState_noTerminal

/-- Without realizability, safety of the fair initial paths does not give safety of all
initial paths. -/
theorem twoState_safety_fails :
    ¬ ((∀ run ∈ twoStateSemantics.initialPaths,
          trace (fun s : Bool => ({s} : Set Bool)) run ∈ neverTrue) ↔
        ∀ run ∈ twoStateSemantics.initialPaths,
          run ∈ twoStateSemantics.fairPaths [.unconditional (.atom false)] →
            trace (fun s : Bool => ({s} : Set Bool)) run ∈ neverTrue) := by
  intro hiff
  let S := twoStateSemantics
  -- Every fair initial path avoids `true`.
  have hfairSafe : ∀ run ∈ S.initialPaths,
      run ∈ S.fairPaths [.unconditional (.atom false)] →
        trace (fun s : Bool => ({s} : Set Bool)) run ∈ neverTrue := by
    intro run hinit hfair
    refine mem_neverTrue.mpr fun i hi => ?_
    have hrun : twoState.OmegaRun run :=
      (S.paths_spec run).mp ((S.initialPaths_spec run).mp hinit).1
    have hA := ((S.fairPaths_spec _ run).mp hfair).2
    rw [S.holds_spec, S.assumptionFormula_spec, List.foldr_cons, List.foldr_nil,
      S.unconditional_spec, Satisfies.and_iff, satisfies_always_eventually_iff] at hA
    obtain ⟨j, hij, hj⟩ := hA.1 i
    have hv : S.valuation (shiftSeq run j 0) false := hj
    have hfalse : false = run (0 + j) := Set.mem_singleton_iff.mp ((S.valuation_spec _ _).mp hv)
    have htrue : true = run i := Set.mem_singleton_iff.mp hi
    have hstay := twoState_stays_true hrun htrue.symm (j - i)
    rw [Nat.add_sub_cancel' hij] at hstay
    rw [Nat.zero_add, hstay] at hfalse
    exact Bool.false_ne_true hfalse
  -- The initial path `false, true, true, …` reaches `true`.
  let bad : ℕ → Bool := fun n => if n = 0 then false else true
  have hbad : bad ∈ S.initialPaths := by
    refine (S.initialPaths_spec bad).mpr ⟨(S.paths_spec bad).mpr fun i => ⟨(), Or.inr ?_⟩, ?_⟩
    · simp [bad]
    · simp [bad]
  have hnot := mem_neverTrue.mp (hiff.mpr hfairSafe bad hbad) 1
  exact hnot (Set.mem_singleton_iff.mpr (by simp [bad]))

-- So the realizability hypothesis of `forall_trace_mem_iff_fair` fails for this system.
example : ¬ Realizable twoStateSemantics [.unconditional (.atom false)] :=
  fun hR => twoState_safety_fails (forall_trace_mem_iff_fair _ hR neverTrue_isSafety)

end CSLibExtTest.Logics.LTL.FairSafetyTests
