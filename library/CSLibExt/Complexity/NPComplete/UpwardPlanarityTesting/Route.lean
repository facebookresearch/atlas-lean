/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Placed
public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Trace
import Mathlib.Tactic.IntervalCases

/-!
# Following one link of the decorated grid

Number the bare route from zero to `2*w + 1`. Its first and last steps agree with the
link direction. The intervening steps alternate direction. The intermediate vertices
are private to this route.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid

open SimpleGraph.UpwardFaces

/-- Number of intermediate bare vertices on a link. -/
def span (d : Grid) (e : Link) := 2 * sizeAt d e

/-- Translate an index of the bare path to the corresponding slot in the link. -/
def slot (w i : ℕ) := if i = 2 * w + 1 then 9 else i

variable {d : Grid} {e e' : Link} {i j : ℕ}

namespace Placed

variable (P : Placed d)

/-- The vertex of the triangular map at index `i` in the bare path. -/
def atLink (e : Link) (i : ℕ) := P.rank (site e (slot (sizeAt d e) i))

/-- An intermediate vertex of the bare route. -/
def Mid (e : Link) (x : Fin P.k) := ∃ i < span d e, P.atLink e (i + 1) = x

/-- A step along a bare path, taken in order from the tail to the tip. -/
def Step (e : Link) (x y : Fin P.k) :=
  ∃ i ≤ span d e, P.atLink e i = x ∧ P.atLink e (i + 1) = y

/-- The bare route starts at the tail. -/
theorem first (e : Link) : P.atLink e 0 = P.rank (tail e) := by
  simp [atLink, slot, site]

/-- The bare route ends at the tip. -/
theorem last (e : Link) : P.atLink e (span d e + 1) = P.rank (tip e) := by
  simp [atLink, slot, site, span]

/-- A bare position other than the last uses its own index as slot. -/
theorem index (h : i ≤ span d e) : P.atLink e i = P.rank (site e i) := by
  unfold span at h
  simp [atLink, slot, show i ≠ 2 * sizeAt d e + 1 by omega]

/-- The labels of valid positions on one bare route are distinct. -/
theorem positions (h : e ∈ links d.1.length) (hi : i ≤ span d e + 1) (hj : j ≤ span d e + 1)
    (eq : P.atLink e i = P.atLink e j) : i = j := by
  have b := sizeAt_le d e
  have pos (u) (hu : u ≤ span d e + 1) : Bare (sizeAt d e) (slot (sizeAt d e) u) := by
    unfold span at hu
    unfold Bare slot
    split <;> omega
  have same := site_injective e (P.inj (active_bare h (pos i hi)) (active_bare h (pos j hj)) eq)
  unfold span at hi hj
  unfold slot at same
  split_ifs at same <;> omega

/-- An intermediate vertex of a bare path belongs to just one link. -/
theorem mid_owner (h : e ∈ links d.1.length) (h' : e' ∈ links d.1.length) {x : Fin P.k}
    (u : P.Mid e x) (v : P.Mid e' x) : e = e' := by
  obtain ⟨i, hi, rfl⟩ := u
  obtain ⟨j, hj, eq⟩ := v
  rw [P.index (Nat.succ_le_of_lt hj), P.index (Nat.succ_le_of_lt hi)] at eq
  have a := sizeAt_le d e
  have b := sizeAt_le d e'
  unfold span at hi hj
  have ni : Bare (sizeAt d e) (i + 1) := .inr (.inr ⟨by omega, by omega⟩)
  have nj : Bare (sizeAt d e') (j + 1) := .inr (.inr ⟨by omega, by omega⟩)
  have he := P.inj (active_bare h ni) (active_bare h' nj) eq.symm
  exact private_link (by omega) (by omega) (by omega) he

/-- A private bare position on a valid link cannot have the same index as an active
lattice point. -/
theorem mid_ne (h : e ∈ links d.1.length) {x y : ℕ} (a : Active d (x, y, 0)) :
    ¬P.Mid e (P.rank (x, y, 0)) := by
  rintro ⟨i, hi, eq⟩
  rw [P.index (Nat.succ_le_of_lt hi)] at eq
  have b := sizeAt_le d e
  unfold span at hi
  have ni : Bare (sizeAt d e) (i + 1) := .inr (.inr ⟨by omega, by omega⟩)
  have he := P.inj (active_bare h ni) a eq
  simp only [site, ite_eq_right (show i + 1 ≠ 0 by omega), ite_eq_right (show i + 1 ≠ 9 by omega),
    Prod.mk.injEq] at he
  split at he <;> omega

/-- Every path step is an edge. It goes up from even indices and down from odd indices. -/
theorem step_dir (h : e ∈ links d.1.length) (hi : i ≤ span d e) :
    Edge P.F (P.atLink e i) (P.atLink e (i + 1)) ∧
    (if i % 2 = 0 then P.atLink e i < P.atLink e (i + 1)
      else P.atLink e (i + 1) < P.atLink e i) := by
  have spec (w i : ℕ) (b : w ≤ 2) (a : i ≤ 2 * w) :
      (if i % 2 = 0 then (slot w i, slot w (i + 1)) else (slot w (i + 1), slot w i)) ∈
        template w := by
    interval_cases w <;> interval_cases i <;> decide
  have q := spec _ _ (sizeAt_le d e) hi
  split at q
  · rename_i he
    rw [ite_eq_left he]
    exact P.arc (local_arc h q)
  · rename_i he
    rw [ite_eq_right he]
    obtain ⟨edge, lt⟩ := P.arc (local_arc h q)
    exact ⟨P.sph.rev edge, lt⟩

/-- A bare route traces a simple path from the start to the end of its link. -/
theorem trace (h : e ∈ links d.1.length) :
    Trace P.F (P.Step e) (P.rank (tail e)) (P.rank (tip e)) (P.Mid e) := by
  rw [← P.first e, ← P.last e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have := P.positions h (i := 0) (j := span d e + 1) (by omega) le_rfl he
    omega
  · rintro ⟨i, hi, he⟩
    have := P.positions h (i := i+1) (j := 0) (by omega) (by omega) he
    omega
  · rintro ⟨i, hi, he⟩
    have := P.positions h (i := i+1) (j := span d e + 1) (by omega) le_rfl he
    omega
  · rintro _ _ ⟨i, hi, rfl, rfl⟩
    exact (P.step_dir h hi).1
  · rintro _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, a, b⟩
    have e₁ := P.positions h (Nat.le_succ_of_le hj) (Nat.succ_le_succ hi) a
    have e₂ := P.positions h (Nat.succ_le_succ hj) (Nat.le_succ_of_le hi) b
    omega
  · rintro _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, a, rfl⟩
    rw [P.positions h (Nat.le_succ_of_le hj) (Nat.le_succ_of_le hi) a]
  · rintro _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, rfl, a⟩
    rw [Nat.succ.inj (P.positions h (Nat.succ_le_succ hj) (Nat.succ_le_succ hi) a)]
  · intro x
    constructor
    · rintro ⟨_, i, hi, rfl, rfl⟩
      cases i with
      | zero => exact .inl rfl
      | succ i => exact .inr ⟨i, by omega, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨_, 0, Nat.zero_le _, rfl, rfl⟩
      · exact ⟨_, i + 1, hi, rfl, rfl⟩
  · intro x
    constructor
    · rintro ⟨_, i, hi, rfl, rfl⟩
      rcases hi.eq_or_lt with rfl | g
      · exact .inl rfl
      · exact .inr ⟨i, g, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨_, span d e, le_rfl, rfl, rfl⟩
      · exact ⟨_, i, hi.le, rfl, rfl⟩
  · intro Q hQ x hx
    have all (i : ℕ) (hi : i ≤ span d e + 1) : Q (P.atLink e 0) ↔ Q (P.atLink e i) := by
      induction i with
      | zero => rfl
      | succ i ih => exact (ih (by omega)).trans (hQ _ _ ⟨i, by omega, rfl, rfl⟩)
    rcases hx with rfl | ⟨i, hi, rfl⟩
    · exact all _ le_rfl
    · exact all _ (by omega)

/-- The first and last steps rise in the link direction. -/
theorem ends (h : e ∈ links d.1.length) :
    (P.Step e (P.rank (tail e)) (P.atLink e 1) ∧ P.rank (tail e) < P.atLink e 1) ∧
    (P.Step e (P.atLink e (span d e)) (P.rank (tip e)) ∧
      P.atLink e (span d e) < P.rank (tip e)) := by
  rw [← P.first e, ← P.last e]
  have even : span d e % 2 = 0 := by simp [span]
  have lt := (P.step_dir h (le_refl (span d e))).2
  rw [ite_eq_left even] at lt
  exact ⟨⟨⟨0, Nat.zero_le _, rfl, rfl⟩, (P.step_dir h (Nat.zero_le _)).2⟩,
    ⟨⟨span d e, le_rfl, rfl, rfl⟩, lt⟩⟩

end Placed

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
