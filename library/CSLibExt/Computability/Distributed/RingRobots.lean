/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.PresburgerQuantifierElimination
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation

/-!
# Stale views in asynchronous ring protocols

A robot alternates between observing the current positions and acting on that observation.
In a uniquely sequentializable protocol, a pending nonzero move always uses a current view.
-/

@[expose] public section

namespace Cslib.Distributed.RingRobots

open Cslib.Logic.PresburgerQEWanted

variable {k n : ℕ} [NeZero n]

/-- Clockwise gaps at robot `i`. Count each other robot at the same site at distance `n`,
and retain repeated distances so that coincident robots give zero gaps. -/
def view (x : Fin k → ZMod n) (i : Fin k) : List ℕ :=
  let offsets := ((List.finRange k).erase i).map fun j =>
    let d := (x j - x i).val
    if d = 0 then n else d
  let ends := offsets.mergeSort ++ [n]
  ends.zipWith (· - ·) (0 :: ends)

/-- Reverse the prefix through the last nonzero gap, leaving trailing zeros in place. -/
def opposite (v : List ℕ) : List ℕ :=
  v.reverse.dropWhile (· == 0) ++ v.reverse.takeWhile (· == 0)

/-- Evaluate a quantifier-free Presburger formula on the `k` gaps in order.
The default zero only affects short lists, which may occur in unused initial storage. -/
def Accepts (φ : PresburgerQF k) (v : List ℕ) : Prop :=
  φ.Holds Empty.elim (fun i => v.getD i.val 0)

/-- A positive number of robots share one test on all ring sizes. Distinct opposite views
cannot both pass the test. -/
structure Protocol (k : ℕ) where
  /-- There is at least one robot. -/
  positive : 1 ≤ k
  /-- Boolean combinations of linear comparisons and congruences with fixed moduli. -/
  test : PresburgerQF k
  /-- On every admissible ring, double acceptance requires identical views. -/
  symmetry : ∀ {n : ℕ} [NeZero n], k ≤ n → ∀ (x : Fin k → ZMod n) i,
    Accepts test (view x i) → Accepts test (opposite (view x i)) →
      view x i = opposite (view x i)

/-- A passing clockwise view allows `+1`, a passing opposite view allows `-1`, and a
passing symmetric view allows both. A robot stays put exactly when both tests fail. -/
def Permits (φ : PresburgerQF k) (v : List ℕ) (d : ℤ) : Prop :=
  (Accepts φ v ∧ d = 1) ∨ (Accepts φ (opposite v) ∧ d = -1) ∨
    (¬ Accepts φ v ∧ ¬ Accepts φ (opposite v) ∧ d = 0)

/-- In every configuration of every admissible size, at most one robot's current view
permits a nonzero displacement. -/
def IsUniquelySequentializable (p : Protocol k) : Prop :=
  ∀ {n : ℕ} [NeZero n], k ≤ n → ∀ (x : Fin k → ZMod n) i j a b,
    Permits p.test (view x i) a → a ≠ 0 → Permits p.test (view x j) b → b ≠ 0 → i = j

/-- Positions, observations, and phases of the `k` robots on a ring of size `n`. -/
structure State (k n : ℕ) where
  /-- Each robot has a site, possibly shared. -/
  pos : Fin k → ZMod n
  /-- The last clockwise view, arbitrary until the first look. -/
  saved : Fin k → List ℕ
  /-- True when the next action is a move and false when it is a look. -/
  readyToMove : Fin k → Bool

/-- One robot acts in its current phase. All other robots retain their local states. -/
inductive Step (p : Protocol k) (s : State k n) : State k n → Prop
  /-- Record the current view and become ready to move. -/
  | look (i : Fin k) (h : s.readyToMove i = false) :
      Step p s ⟨s.pos, Function.update s.saved i (view s.pos i),
        Function.update s.readyToMove i true⟩
  /-- Add a displacement allowed by the saved view modulo `n` and become ready to look. -/
  | move (i : Fin k) (h : s.readyToMove i = true) (d : ℤ) (hd : Permits p.test (s.saved i) d) :
      Step p s ⟨Function.update s.pos i (s.pos i + d), s.saved,
        Function.update s.readyToMove i false⟩

/-- For a uniquely sequentializable protocol on a ring of size at least `k`, start with
all robots ready to look and arbitrary saved data. After any finite execution, a robot
ready to move with a stale view has exactly zero as its permitted displacement.

Source: Arnaud Sangnier, Nathalie Sznajder, Maria Potop-Butucaru and Sébastien Tixeuil,
"Parameterized Verification of Algorithms for Oblivious Robots on a Ring", Formal Methods in
Computer-Aided Design (FMCAD), 2017, doi:10.23919/FMCAD.2017.8102262; arXiv:1706.05193v1,
Sections 2.1–2.2 and Appendix A, property (P) in the proof of Theorem 1, p. 19
(not read; unverified)
-/
theorem stale_view_permits_iff {p : Protocol k} (hu : IsUniquelySequentializable p)
    (hn : k ≤ n) {s t : State k n} (init : ∀ i, s.readyToMove i = false)
    (reach : Relation.ReflTransGen (Step p) s t) (i : Fin k) (hi : t.readyToMove i = true)
    (stale : t.saved i ≠ view t.pos i) (d : ℤ) : Permits p.test (t.saved i) d ↔ d = 0 := by
  suffices fresh : ∀ j, t.readyToMove j = true → ∀ a, Permits p.test (t.saved j) a →
      a ≠ 0 → t.saved j = view t.pos j by
    have zero (a : ℤ) (ha : Permits p.test (t.saved i) a) : a = 0 :=
      by_contra fun h => stale (fresh i hi a ha h)
    refine ⟨zero d, fun hd => Or.inr (Or.inr ⟨?_, ?_, hd⟩)⟩
    · exact fun h => one_ne_zero (zero 1 (.inl ⟨h, rfl⟩))
    · exact fun h => (by decide : (-1 : ℤ) ≠ 0) (zero (-1) (.inr (.inl ⟨h, rfl⟩)))
  clear hi stale
  induction reach with
  | refl => simp [init]
  | @tail u _ _ step ih =>
    cases step with
    | look j _ =>
      intro l hl a ha hne
      by_cases h : l = j
      · subst l
        simp
      · simp only [Function.update_of_ne h] at hl ha ⊢
        exact ih l hl a ha hne
    | move j hj b hb =>
      intro l hl a ha hne
      have h : l ≠ j := by
        rintro rfl
        simp at hl
      simp only [Function.update_of_ne h] at hl
      have old := ih l hl a ha hne
      by_cases hz : b = 0
      · subst b
        simpa using old
      · rw [ih j hj b hb hz] at hb
        change Permits p.test (u.saved l) a at ha
        rw [old] at ha
        exact (h (hu hn u.pos l j a b ha hne hb hz)).elim

end Cslib.Distributed.RingRobots
