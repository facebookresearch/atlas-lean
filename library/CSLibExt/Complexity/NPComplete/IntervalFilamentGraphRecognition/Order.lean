/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition.Separation
public import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import Mathlib.Tactic.FinCases

/-!
# Encoding three colors by two ordered sides

For every edge list, its clause graph admits a split exactly when there exists a
proper three-coloring. Each clause contributes a directed square on four occurrences.
Each auxiliary point forms digons with all square occurrences of the same label.
In any split, those occurrences therefore lie on the same side.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition

open Cslib.Complexity.Karp

/-- A not-all-equal clause on four labels, each a pair of natural numbers. -/
public abbrev Clause := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- Index an occurrence by its clause, position, and whether it is on the square. -/
public abbrev Point (L : List Clause) := Fin L.length × Fin 4 × Bool

/-- The label at a position in a clause. -/
@[expose] public def label (q : Clause) (p : Fin 4) : ℕ × ℕ :=
  if p = 0 then q.1 else if p = 1 then q.2.1 else if p = 2 then q.2.2.1 else q.2.2.2

/-- Square arcs between consecutive occurrences, and digons to the auxiliary copies
of the same label. -/
@[expose] public def Arc (L : List Clause) (x y : Point L) : Prop :=
  (x.2.2 = true ∧ y.2.2 = true ∧ x.1 = y.1 ∧ x.2.1 + 1 = y.2.1) ∨
  (x.2.2 ≠ y.2.2 ∧ label (L.get x.1) x.2.1 = label (L.get y.1) y.2.1)

private def Mixed (s : (ℕ × ℕ) → Bool) (q : Clause) : Prop :=
  ¬(s q.1 = s q.2.2.2 ∧ s q.2.1 = s q.2.2.2 ∧ s q.2.2.1 = s q.2.2.2)

private theorem square (v : Fin 4 → Bool) (h : ¬(v 0 = v 3 ∧ v 1 = v 3 ∧ v 2 = v 3)) :
    ∃ r : Fin 4 → ℝ, ∀ p, v p = v (p + 1) → r p < r (p + 1) := by
  have hcut : ∃ j : Fin 4, v j ≠ v (j + 1) := by
    by_contra! he
    exact h ⟨(he 0).trans ((he 1).trans (he 2)), (he 1).trans (he 2), he 2⟩
  obtain ⟨j, hj⟩ := hcut
  -- Rotate so the cut arc is the only descent.
  refine ⟨fun p => ((p - (j + 1)).val : ℝ), fun p he => ?_⟩
  have hp : p ≠ j := by rintro rfl; exact hj he
  have step : ∀ i k : Fin 4, i ≠ k → (i - (k + 1)).val < (i + 1 - (k + 1)).val := by
    decide
  exact Nat.cast_lt.mpr (step p j hp)

private theorem split_arc_iff (L : List Clause) :
    Split (Arc L) ↔ ∃ s, ∀ q ∈ L, Mixed s q := by
  constructor
  · rintro ⟨s, r, h⟩
    have diff (x y : Point L) (hn : x.2.2 ≠ y.2.2)
        (he : label (L.get x.1) x.2.1 = label (L.get y.1) y.2.1) : s x ≠ s y := by
      intro e
      exact (h x y (Or.inr ⟨hn, he⟩) e).not_ge (h y x (Or.inr ⟨hn.symm, he.symm⟩) e.symm).le
    let val (a : ℕ × ℕ) := decide (∃ (j : Fin L.length) (p : Fin 4),
      label (L.get j) p = a ∧ s (j, p, true) = true)
    have read (j : Fin L.length) (p : Fin 4) : val (label (L.get j) p) = s (j, p, true) := by
      rw [Bool.eq_iff_iff]
      unfold val
      rw [decide_eq_true_eq]
      refine ⟨?_, fun e => ⟨j, p, rfl, e⟩⟩
      rintro ⟨k, q, hq, he⟩
      have h₁ := diff (k, q, true) (j, p, false) (by simp) hq
      have h₂ := diff (j, p, true) (j, p, false) (by simp) rfl
      grind
    refine ⟨val, fun q hq => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
    rintro ⟨h₀, h₁, h₂⟩
    have mono (p : Fin 4) : s (j, p, true) = val (L.get j).2.2.2 := by
      rw [← read]
      fin_cases p
      · exact h₀
      · exact h₁
      · exact h₂
      · rfl
    have step (p : Fin 4) : r (j, p, true) < r (j, p + 1, true) :=
      h _ _ (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((mono p).trans (mono _).symm)
    exact (step 0).not_ge ((step 1).trans ((step 2).trans (step 3))).le
  · rintro ⟨s, h⟩
    let v (j : Fin L.length) (p : Fin 4) := s (label (L.get j) p)
    choose r hr using fun j : Fin L.length => square (v j) (h (L.get j) (L.get_mem j))
    refine ⟨fun x => if x.2.2 then v x.1 x.2.1 else !v x.1 x.2.1,
      fun x => r x.1 x.2.1, ?_⟩
    rintro ⟨j, p, b⟩ ⟨k, q, c⟩ (⟨hb, hc, he, hp⟩ | ⟨hn, he⟩) hs
    · dsimp only at hb hc he hp hs ⊢
      subst k q b c
      exact hr j p hs
    · dsimp only [v] at hn he hs
      cases b <;> cases c <;> simp_all

/-- Clause requiring at least one of three color labels to differ from `(0, 3)`. -/
@[expose] public def chooseColor (x : ℕ) : Clause := ((x, 0), (x, 1), (x, 2), (0, 3))

/-- Clause forbidding both endpoints from having the value of `(0, 4)` at color `c`. -/
@[expose] public def forbid (e : ℕ × ℕ) (c : ℕ) : Clause := ((e.1, c), (e.2, c), (0, 4), (0, 4))

/-- Require opposite reference labels and, per edge, a nonempty choice at both
endpoints with no common color. Vertices off the edge list need no clauses. -/
@[expose] public def clauses (es : List (ℕ × ℕ)) : List Clause :=
  ((0, 3), (0, 4), (0, 4), (0, 4)) :: es.flatMap fun e =>
    [chooseColor e.1, chooseColor e.2, forbid e 0, forbid e 1, forbid e 2]

/-- None of the square arcs or digons is a loop. -/
public theorem arc_irrefl (L : List Clause) (x : Point L) : ¬Arc L x x := by
  rintro (⟨-, -, -, he⟩ | ⟨hn, -⟩)
  · exact (show ∀ p : Fin 4, p + 1 ≠ p by decide) _ he
  · exact hn rfl

/-- For any edge list `es`, even with repetitions or loops, `Arc (clauses es)` admits
a split exactly when there exists a coloring `c : ℕ → Fin 3` assigning distinct colors
to the two endpoints of every edge in `es`. -/
public theorem split_clauses_iff (es : List (ℕ × ℕ)) :
    Split (Arc (clauses es)) ↔ ∃ c, ColProper c es := by
  rw [split_arc_iff]
  constructor
  · rintro ⟨s, hs⟩
    have diff : s (0, 3) ≠ s (0, 4) := fun he =>
      hs _ (List.mem_cons_self ..) ⟨he, rfl, rfl⟩
    let c (v : ℕ) : Fin 3 :=
      if s (v, 0) = s (0, 4) then 0 else if s (v, 1) = s (0, 4) then 1 else 2
    have pick (v : ℕ) (hv : Mixed s (chooseColor v)) : s (v, (c v).val) = s (0, 4) := by
      simp only [Mixed, chooseColor] at hv
      unfold c
      split
      · assumption
      · split
        · assumption
        · change s (v, 2) = _
          cases h₄ : s (0, 4) <;> grind only
    refine ⟨c, fun e he hc => ?_⟩
    have ht (q : Clause) (hq : q ∈ [chooseColor e.1, chooseColor e.2, forbid e 0,
        forbid e 1, forbid e 2]) : Mixed s q :=
      hs q (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, hq⟩))
    have hx := pick e.1 (ht _ (by simp))
    have hy := pick e.2 (ht _ (by simp))
    rw [hc] at hx
    have hn := ht (forbid e (c e.2).val) (by generalize c e.2 = k; fin_cases k <;> simp)
    exact hn ⟨hx, hy, rfl⟩
  · rintro ⟨c, hc⟩
    let s (a : ℕ × ℕ) := decide (a.2 = 4 ∨ (c a.1).val = a.2)
    have h₃ : s (0, 3) = false := by simp [s, show (c 0).val ≠ 3 by omega]
    have h₄ : s (0, 4) = true := by simp [s]
    have pick (v : ℕ) : Mixed s (chooseColor v) := by
      simp only [Mixed, chooseColor, h₃, s, decide_eq_false_iff_not]
      omega
    refine ⟨s, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact fun h => by have := h.1; rw [h₃, h₄] at this; contradiction
    obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp hq
    have avoid (k : ℕ) (hk : k < 3) : Mixed s (forbid e k) := by
      rintro ⟨h₁, h₂, -⟩
      change s (e.1, k) = s (0, 4) at h₁
      change s (e.2, k) = s (0, 4) at h₂
      rw [h₄] at h₁ h₂
      simp only [s, decide_eq_true_eq] at h₁ h₂
      exact hc e he (Fin.ext (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pick _
    · exact pick _
    · exact avoid 0 (by decide)
    · exact avoid 1 (by decide)
    · exact avoid 2 (by decide)

end MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition
