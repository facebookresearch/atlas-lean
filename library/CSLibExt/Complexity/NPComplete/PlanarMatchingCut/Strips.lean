/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Data.Fintype.Prod

/-!
# A strip machine for planar matching cuts

Each strip has four lanes, indexed by two bits. The allowed moves are exchanges of
adjacent lanes, choices between two adjacent lanes and tests for conflict at the common
boundary of consecutive strips. The list `braid` implements the equality test for the
second bits. Each variable makes one pass through this test, then allows a change of
the first bit only in strips with the corresponding literal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips

abbrev Lane := Bool × Bool
abbrev State (m : ℕ) := Fin m → Lane
abbrev Lamps := ℕ → ℕ → Bool → Bool

def Lit (m n : ℕ) (l : Lamps) : Prop :=
  ∃ a : ℕ → Bool, ∀ i < m, ∃ j < n, l i j (a j) = true

inductive Exchange where
  | low | middle | high | test
  deriving DecidableEq

open Exchange

def move : Exchange → Lane → Lane
  | low, (x, y) => (x, if x then y else !y)
  | middle, (x, y) => (y, x)
  | high, (x, y) => (x, if x then !y else y)
  | test, z => z

def allowed (e : Exchange) (a b : Lane) : Bool :=
  !(e == test && a == (true, true) && b == (false, false))

inductive Gate where
  | exchange (e : Exchange)
  | mix (side : Bool) (enable : ℕ → Bool)

open Gate

variable {m : ℕ}

def Step : Gate → State m → State m → Prop
  | exchange e, s, t => t = move e ∘ s ∧
      ∀ i j : Fin m, i.val + 1 = j.val → allowed e (s i) (s j) = true
  | mix side en, s, t => ∀ i, (t i).1 = (s i).1 ∧
      ((t i).2 ≠ (s i).2 → (s i).1 = side ∧ en i = true)

def Run : List Gate → State m → State m → Prop
  | [], s, t => t = s
  | g :: gs, s, t => ∃ u, Step g s u ∧ Run gs u t

theorem run_append (gs hs : List Gate) (s t : State m) :
    Run (gs ++ hs) s t ↔ ∃ u, Run gs s u ∧ Run hs u t := by
  induction gs generalizing s with
  | nil => simp [Run]
  | cons a gs ih =>
    simp only [List.cons_append, Run, ih]
    constructor
    · rintro ⟨u, hu, v, hv, ht⟩
      exact ⟨v, ⟨u, hu, hv⟩, ht⟩
    · rintro ⟨v, ⟨u, hu, hv⟩, ht⟩
      exact ⟨u, hu, v, hv, ht⟩

private def perm : List Exchange → Lane → Lane
  | [], a => a
  | e :: es, a => perm es (move e a)

private def compatible : List Exchange → Lane → Lane → Bool
  | [], _, _ => true
  | e :: es, a, b => allowed e a b && compatible es (move e a) (move e b)

private theorem run_exchanges (es : List Exchange) (s t : State m) :
    Run (es.map exchange) s t ↔ t = perm es ∘ s ∧
      ∀ i j : Fin m, i.val + 1 = j.val → compatible es (s i) (s j) = true := by
  induction es generalizing s with
  | nil => simp [Run, compatible, perm, Function.comp_def]
  | cons e es ih =>
    simp only [List.map_cons, Run, Step, ih, compatible, Bool.and_eq_true,
      Function.comp_def, perm]
    constructor
    · rintro ⟨u, ⟨rfl, h⟩, rfl, h'⟩
      exact ⟨rfl, fun i j hij => ⟨h i j hij, h' i j hij⟩⟩
    · rintro ⟨rfl, h⟩
      exact ⟨_, ⟨rfl, fun i j hij => (h i j hij).1⟩, rfl, fun i j hij => (h i j hij).2⟩

def braid : List Exchange :=
  [test, low, high, test, middle, low, test, high, test, low, test, middle,
    low, high, test, middle, high, test, low, test, high, middle]

private theorem perm_braid (a : Lane) : perm braid a = a := by
  revert a; decide

private theorem compatible_braid (a b : Lane) : compatible braid a b = true ↔ a.2 = b.2 := by
  revert a b; decide +kernel

theorem run_braid (s t : State m) :
    Run (braid.map exchange) s t ↔ t = s ∧ ∃ b, ∀ i, (s i).2 = b := by
  rw [run_exchanges]
  simp only [Function.comp_def, perm_braid, compatible_braid]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · by_cases hm : 0 < m
    · refine ⟨(s ⟨0, hm⟩).2, ?_⟩
      rintro ⟨i, hi⟩
      induction i with
      | zero => rfl
      | succ i ih => exact (h ⟨i, by omega⟩ _ rfl).symm.trans (ih (by omega))
    · exact ⟨false, fun i => False.elim (hm (Nat.zero_lt_of_lt i.isLt))⟩
  · rintro ⟨b, hb⟩ i j _
    exact (hb i).trans (hb j).symm

def mixes (en : ℕ → Bool → Bool) : List Gate :=
  [mix false (fun i => en i false), mix true (fun i => en i true)]

theorem run_mixes (en : ℕ → Bool → Bool) (s t : State m) :
    Run (mixes en) s t ↔ ∀ i, (t i).1 = (s i).1 ∧
      ((t i).2 ≠ (s i).2 → en i (s i).1 = true) := by
  simp only [mixes, Run, Step]
  constructor
  · rintro ⟨u, hu, _, ht, rfl⟩ i
    refine ⟨(ht i).1.trans (hu i).1, fun hn => ?_⟩
    by_cases he : (u i).2 = (s i).2
    · obtain ⟨hx, hy⟩ := (ht i).2 (by rwa [he])
      rwa [← (hu i).1, hx]
    · obtain ⟨hx, hy⟩ := (hu i).2 he
      rwa [hx]
  · intro h
    refine ⟨fun i => ((s i).1, if (s i).1 then (s i).2 else (t i).2),
      fun i => ⟨rfl, ?_⟩, t, (fun i => ⟨(h i).1, ?_⟩), rfl⟩ <;>
      cases hx : (s i).1 <;> simp [hx] <;> simpa [hx] using (h i).2

def chooseLanes := mixes (fun _ _ => true)

theorem run_choose (s t : State m) : Run chooseLanes s t ↔ ∀ i, (t i).1 = (s i).1 := by
  simp [chooseLanes, run_mixes]

def update (en : ℕ → Bool → Bool) : List Gate :=
  exchange middle :: (mixes en ++ [exchange middle])

theorem run_update (en : ℕ → Bool → Bool) (s t : State m) :
    Run (update en) s t ↔ ∀ i, (t i).2 = (s i).2 ∧
      ((t i).1 ≠ (s i).1 → en i (s i).2 = true) := by
  rw [update, Run]
  simp only [Step, allowed, show (middle == test) = false from rfl, Bool.false_and,
    Bool.not_false, implies_true, and_true, exists_eq_left, run_append, run_mixes,
    Run]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro h
    exact ⟨move middle ∘ t, h, rfl⟩

def column (l : Lamps) (j : ℕ) : List Gate :=
  chooseLanes ++ (braid.map exchange ++ update (fun i => l i j))

theorem run_column (l : Lamps) (j : ℕ) (s t : State m) :
    Run (column l j) s t ↔ ∃ b, ∀ i, (t i).2 = b ∧
      ((t i).1 ≠ (s i).1 → l i j b = true) := by
  simp only [column, run_append, run_choose, run_braid, run_update]
  constructor
  · rintro ⟨u, hu, v, ⟨rfl, b, hb⟩, h⟩
    exact ⟨b, fun i => by simpa [hu i, hb i] using h i⟩
  · rintro ⟨b, hb⟩
    exact ⟨fun i => ((s i).1, b), fun _ => rfl, _, ⟨rfl, b, fun _ => rfl⟩, hb⟩

def columns (l : Lamps) (n : ℕ) := (List.range n).flatMap (column l)

private theorem run_columns (l : Lamps) (n : ℕ) (s : State m) (f : Fin m → Bool) :
    (∃ t, Run (columns l n) s t ∧ ∀ i, (t i).1 = f i) ↔
      ∃ a : ℕ → Bool, ∀ i, f i ≠ (s i).1 → ∃ j < n, l i j (a j) = true := by
  induction n generalizing f with
  | zero =>
    constructor
    · rintro ⟨t, h, ht⟩
      change t = s at h
      subst t
      exact ⟨fun _ => false, fun i hi => (hi (ht i).symm).elim⟩
    · rintro ⟨a, ha⟩
      refine ⟨s, rfl, fun i => ?_⟩
      by_contra h
      obtain ⟨j, hj, _⟩ := ha i (Ne.symm h)
      omega
  | succ n ih =>
    rw [show columns l (n + 1) = columns l n ++ column l n by
      simp [columns, List.range_succ]]
    constructor
    · rintro ⟨t, hr, ht⟩
      obtain ⟨u, hu, h⟩ := (run_append ..).mp hr
      obtain ⟨a, ha⟩ := (ih (fun i => (u i).1)).mp ⟨u, hu, fun _ => rfl⟩
      obtain ⟨b, hb⟩ := (run_column ..).mp h
      refine ⟨fun j => if j = n then b else a j, fun i hi => ?_⟩
      by_cases he : (u i).1 = (s i).1
      · exact ⟨n, by omega, by simpa using (hb i).2 (by rwa [ht i, he])⟩
      · obtain ⟨j, hj, hl⟩ := ha i he
        exact ⟨j, by omega, by simpa [hj.ne] using hl⟩
    · rintro ⟨a, ha⟩
      let f' := fun i : Fin m => if l i n (a n) then (s i).1 else f i
      have h : ∃ u, Run (columns l n) s u ∧ ∀ i, (u i).1 = f' i := by
        refine (ih f').mpr ⟨a, fun i hi => ?_⟩
        simp only [f'] at hi
        split at hi
        · exact (hi rfl).elim
        · obtain ⟨j, hj, hl⟩ := ha i hi
          have hne : j ≠ n := by rintro rfl; contradiction
          exact ⟨j, by omega, hl⟩
      obtain ⟨u, hu, he⟩ := h
      refine ⟨fun i => (f i, a n), (run_append ..).mpr ⟨u, hu,
        (run_column ..).mpr ⟨a n, fun i => ⟨rfl, ?_⟩⟩⟩, fun _ => rfl⟩
      rw [he i]
      by_cases hb : l i n (a n) = true <;> simp [f', hb]

def program (l : Lamps) (n : ℕ) := columns l n ++ chooseLanes

theorem run_program (l : Lamps) (m n : ℕ) :
    Run (m := m) (program l n) (fun _ => (false, false)) (fun _ => (true, true)) ↔
      Lit m n l := by
  rw [program, run_append]
  simp only [run_choose, eq_comm (a := true)]
  rw [run_columns l n _ (fun _ => true)]
  simp [Lit, Fin.forall_iff]

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips
