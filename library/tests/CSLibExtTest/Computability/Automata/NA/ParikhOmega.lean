/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.NA.ParikhOmega

/-! # Tests for Parikh automata over infinite words -/

namespace Cslib.Automata.ParikhOmega

private def one : Counts 1 := fun _ => 1
private def two : Counts 1 := fun _ => 2
private def word : Nat → Fin 1 := fun _ => 0
private def increments : Nat → Counts 1 := fun _ => one

private def states : Nat → Fin 2
  | 0 => 0
  | _ + 1 => 1

private def machine : Automaton 1 1 0 where
  initial := 0
  accepting := [0]
  weights := [one]
  edges := [(0, (0, one), 1), (1, (0, one), 1)]
  weights_cover := by decide
  pieces := [⟨one, []⟩]

private theorem run : machine.IsRun word increments states where
  start := by rfl
  trans := by
    intro n
    cases n <;> simp [Automaton.toFinAcc, machine, word, increments, states]

example : prefixSum increments 0 = 0 := rfl
example : prefixSum increments 1 = one := rfl
example : prefixSum increments 3 0 = 3 := rfl

-- The state test succeeds at the empty prefix and the vector test at the first edge.
example : machine.Accepts .asyncReach word := by
  refine ⟨increments, states, run, ⟨⟨0, by decide⟩, ⟨1, ?_⟩⟩⟩
  exact ⟨⟨one, []⟩, by simp [machine], [], rfl, rfl⟩

-- Every prefix has the zero increment sum, including the empty prefix.
private def zeroIncrements : Nat → Counts 1 := fun _ => 0

private theorem prefixZero (n : Nat) : prefixSum zeroIncrements n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixSum, ih, zeroIncrements]

private def zeroPiece : LinearPiece 1 := ⟨0, []⟩

private theorem zero_mem : (0 : Counts 1) ∈ constraint [zeroPiece] :=
  ⟨zeroPiece, by simp, [], rfl, rfl⟩

private def zeroLoop : Automaton 0 1 0 where
  initial := 0
  accepting := [0]
  weights := [0]
  edges := [(0, (0, 0), 0)]
  weights_cover := by decide
  pieces := [zeroPiece]

example : zeroLoop.Accepts .safety word := by
  refine ⟨zeroIncrements, fun _ => 0, ⟨rfl, ?_⟩, ?_⟩
  · intro n
    simp [Automaton.toFinAcc, zeroLoop, word, zeroIncrements]
  · intro n
    exact ⟨by simp [zeroLoop], by simpa [prefixZero, zeroLoop] using zero_mem⟩

-- The only accepting state occurs at position zero, before reading the first letter.
private def emptyHit : Automaton 1 1 0 :=
  { machine with pieces := [zeroPiece], semilinear := constraint_isSemilinear _ }

example : emptyHit.Accepts .syncReach word := by
  refine ⟨increments, states, run, 0, by decide, ?_⟩
  exact zero_mem

private def alternating : Automaton 1 1 0 where
  initial := 0
  accepting := [0]
  weights := [0]
  edges := [(0, (0, 0), 1), (1, (0, 0), 0)]
  weights_cover := by decide
  pieces := [zeroPiece]

private def parityStates (n : Nat) : Fin 2 := if n % 2 = 0 then 0 else 1

private theorem alternatingRun : alternating.IsRun word zeroIncrements parityStates where
  start := by rfl
  trans := by
    intro n
    by_cases h : n % 2 = 0
    · have hs : (n + 1) % 2 ≠ 0 := by omega
      simp [Automaton.toFinAcc, alternating, word, zeroIncrements, parityStates, h, hs]
    · have hs : (n + 1) % 2 = 0 := by omega
      simp [Automaton.toFinAcc, alternating, word, zeroIncrements, parityStates, h, hs]

-- Both tests succeed together at every even position, but not at the next odd position.
example : alternating.Accepts .syncBuchi word := by
  refine ⟨zeroIncrements, parityStates, alternatingRun, Filter.frequently_atTop.2 ?_⟩
  intro bound
  have he : (2 * bound) % 2 = 0 := by omega
  refine ⟨2 * bound, by omega, ?_, ?_⟩
  · simp [alternating, parityStates, he]
  · simpa [prefixZero, alternating] using zero_mem

example : ¬ alternating.Accepts .coBuchi word := by
  rintro ⟨vs, ss, hrun, hc⟩
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 hc
  have h₀ := (hb b le_rfl).1
  have h₁ := (hb (b + 1) (Nat.le_succ b)).1
  have ht := hrun.trans b
  simp [alternating] at h₀ h₁
  simp [Automaton.toFinAcc, alternating, h₀, h₁] at ht

example : ¬ Acceptance.safety.Holds (fun n => 0 < n) (fun _ => True) := by
  intro h
  exact Nat.lt_irrefl _ (h 0).1

-- Even and odd positions give arbitrarily late separate witnesses, but never a common one.
example : Acceptance.asyncBuchi.Holds (fun n => n % 2 = 0) (fun n => n % 2 = 1) :=
  ⟨Filter.frequently_atTop.2 fun b => ⟨2 * b, by omega, by omega⟩,
    Filter.frequently_atTop.2 fun b => ⟨2 * b + 1, by omega, by omega⟩⟩

example : ¬ Acceptance.syncBuchi.Holds (fun n => n % 2 = 0) (fun n => n % 2 = 1) := by
  intro h
  obtain ⟨_, _, h₀, h₁⟩ := Filter.frequently_atTop.1 h 0
  omega

example : Acceptance.coBuchi.Holds (fun n => 2 < n) (fun n => 6 < n) :=
  Filter.eventually_atTop.2 ⟨7, fun n hn => ⟨by omega, by omega⟩⟩

example : ¬ Acceptance.coBuchi.Holds (fun n => n % 2 = 0) (fun _ => True) := by
  intro h
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 h
  have hc : (2 * b + 1) % 2 = 0 := (hb _ (by omega)).1
  omega

-- One input letter does not become deterministic by splitting it into weighted labels.
private def twoWeights : Automaton 0 1 0 where
  initial := 0
  accepting := [0]
  weights := [one, two]
  edges := [(0, (0, one), 0), (0, (0, two), 0)]
  weights_cover := by decide
  pieces := []

example : ¬ twoWeights.Deterministic := by
  intro h
  have he := (h 0 0 one two 0 0 (by simp [twoWeights]) (by simp [twoWeights])).1
  have hf : (1 : Nat) = 2 := congrFun he 0
  omega

-- One nonzero even period generates six and excludes one.
private def evenPiece : LinearPiece 1 := ⟨0, [two]⟩
example : (fun _ => 6 : Counts 1) ∈ constraint [evenPiece] := by
  exact ⟨evenPiece, by simp, [3], rfl, rfl⟩

example : (fun _ => 1 : Counts 1) ∉ constraint [evenPiece] := by
  rintro ⟨p, hp, cs, hlen, hsum⟩
  have hp' : p = evenPiece := List.mem_singleton.mp hp
  subst p
  rcases cs with _ | ⟨c, cs⟩
  · simp [evenPiece] at hlen
  have hnil : cs = [] := by simpa [evenPiece] using hlen
  subst cs
  have hv := congrFun hsum 0
  change 1 = 0 + (c • (2 : Nat) + 0) at hv
  rw [zero_add, add_zero, nsmul_eq_mul] at hv
  omega

private def empty : Automaton 0 1 0 where
  initial := 0
  accepting := []
  weights := []
  edges := []
  weights_cover := by decide
  pieces := []

private def b0 : List Bool := [false]
private def b1 : List Bool := [true, true, false]
example : empty.encode = b1 ++ b1 ++ b1 ++ b0 ++ b0 ++ b0 ++ b0 ++ b0 := by decide +kernel

private def b2 : List Bool := [true, false, true, true, false]
private def b3 : List Bool := [true, true, true, true, false]

-- Three states, two letters, and an increment distinct from all the edge's indices.
private def full : Automaton 2 2 0 where
  initial := 1
  accepting := [0]
  weights := [fun _ => 3]
  edges := [(2, (1, fun _ => 3), 0)]
  weights_cover := by decide
  pieces := [⟨one, [two]⟩]

example : full.encode =
    b3 ++ b2 ++ b1 ++ b1 ++ -- state count, alphabet, dimension, initial state
    b1 ++ b0 ++ b1 ++ b3 ++ -- singleton accepting and increment lists
    b1 ++ b2 ++ b1 ++ b3 ++ b0 ++ -- one edge
    b1 ++ b1 ++ b1 ++ b2 := -- one linear piece with one period
  by decide +kernel

example : (Binary.counts (fun _ : Fin 1 => 2 ^ 20)).length = 43 := by decide +kernel

-- Synchronous acceptance pairs the state after `n` letters with the sum of those `n`
-- increments, both read from one run. Every run of `machine` is accepting only at the empty
-- prefix, whose sum is zero, so no position passes both tests.
example : ¬ machine.Accepts .syncReach word := by
  rintro ⟨vs, ss, hrun, n, hp, hc⟩
  cases n with
  | zero =>
    obtain ⟨p, hp', cs, hlen, hsum⟩ := hc
    have he : p = ⟨one, []⟩ := by simpa [machine] using hp'
    subst p
    cases cs with
    | nil =>
      have h := congrFun hsum 0
      change (0 : Nat) = 1 at h
      omega
    | cons x xs => simp at hlen
  | succ k =>
    have ht : (ss k, (word k, vs k), ss (k + 1)) ∈ machine.edges := hrun.trans k
    have hk : ss (k + 1) = 1 := by
      simp only [machine, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at ht
      rcases ht with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    simp [machine, hk] at hp

-- `forked` has a run reaching its accepting state and another run whose prefix sum reaches the
-- constraint, at the same position, but no single run does both.
private def zero : Counts 1 := fun _ => 0

private def forked : Automaton 3 1 0 where
  initial := 0
  accepting := [1]
  weights := [zero, one]
  edges := [(0, (0, zero), 1), (0, (0, one), 2), (1, (0, zero), 3), (2, (0, zero), 3),
    (3, (0, zero), 3)]
  weights_cover := by decide
  pieces := [⟨one, []⟩]

example : ¬ forked.Accepts .syncReach word := by
  rintro ⟨vs, ss, hrun, n, hp, hc⟩
  have hstep : ∀ k, (ss k, (word k, vs k), ss (k + 1)) ∈ forked.edges := hrun.trans
  have hstart : ss 0 = 0 := hrun.start
  have hnot0 : ∀ k, ss (k + 1) ≠ 0 := by
    intro k h
    have ht := hstep k
    rw [h] at ht
    simp [forked] at ht
  cases n with
  | zero => simp [forked, hstart] at hp
  | succ k =>
    have h1 : ss (k + 1) = 1 := by simpa [forked] using hp
    have ht := hstep k
    rw [h1] at ht
    simp only [forked, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at ht
    have hsk : ss k = 0 ∧ vs k = zero := by
      rcases ht with ⟨h, ⟨_, hv⟩, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact ⟨h, hv⟩
      all_goals exact absurd h (by decide)
    have hk0 : k = 0 := by
      rcases k with _ | j
      · rfl
      · exact absurd hsk.1 (hnot0 j)
    subst hk0
    obtain ⟨p, hp', cs, hlen, hsum⟩ := hc
    have he : p = ⟨one, []⟩ := by simpa [forked] using hp'
    subst p
    cases cs with
    | nil =>
      have h := congrFun hsum 0
      have hv : vs 0 0 = 0 := by rw [hsk.2]; rfl
      change 0 + vs 0 0 = 1 at h
      omega
    | cons x xs => simp at hlen

-- Omitting either test can change acceptance.
example : ¬ Acceptance.safety.Holds (fun _ => True) (fun n => 0 < n) :=
  fun h => Nat.lt_irrefl _ (h 0).2
example : ¬ Acceptance.asyncReach.Holds (fun _ => True) (fun _ => False) :=
  fun h => h.2.elim fun _ h => h
example : ¬ Acceptance.asyncReach.Holds (fun _ => False) (fun _ => True) :=
  fun h => h.1.elim fun _ h => h
example : ¬ Acceptance.asyncBuchi.Holds (fun _ => True) (fun _ => False) := by
  rintro ⟨_, h⟩
  obtain ⟨_, _, h⟩ := Filter.frequently_atTop.1 h 0
  exact h
example : ¬ Acceptance.asyncBuchi.Holds (fun _ => False) (fun _ => True) := by
  rintro ⟨h, _⟩
  obtain ⟨_, _, h⟩ := Filter.frequently_atTop.1 h 0
  exact h

-- Determinism also asks for one target per state, letter and increment.
private def twoTargets : Automaton 1 1 0 where
  initial := 0
  accepting := [0]
  weights := [one]
  edges := [(0, (0, one), 0), (0, (0, one), 1)]
  weights_cover := by decide
  pieces := []

example : ¬ twoTargets.Deterministic := by
  intro h
  have ht := (h 0 0 one one 0 1 (by simp [twoTargets]) (by simp [twoTargets])).2
  exact absurd ht (by decide)

end Cslib.Automata.ParikhOmega
