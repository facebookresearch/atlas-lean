/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Layout
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Subdivision of the PIPE MANIA switch circuit

A block is a wire out of a port (`false`) or a ring gap from an input (`true`). Its visits
include its start but not its destination. Count the jump across the cut wire as a step: the
last tile before the jump will be the end of the route, and the next will be its source.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)}

/-- Length of a gap from input slot `k`. All four unselected gaps have length 28. Selecting a
switch uses three short gaps and the long outer return instead. -/
def gapLength (k : Fin 4) (selected : Bool) : ℕ :=
  if selected then (if k = 0 then 76 else 4) else 28

/-- Number of visits in a block, including the extra visit needed to cut the backbone wire. -/
def span (c : List (List ℕ)) (s : Finset (Fin c.length)) (b : Port c × Bool) : ℕ :=
  if b.2 then gapLength b.1.2 (decide (b.1.1 ∈ s))
  else cost c.length (link c b.1) + if (link c b.1).1 = (0, 0) then 1 else 0

/-- Individual visits in the subdivided circuit. Visits to the same tile on two crossing wires
are indexed separately. -/
abbrev Visit (c : List (List ℕ)) (s : Finset (Fin c.length)) :=
  (b : Port c × Bool) × Fin (span c s b)

/-- The block following a wire starts at the wired input. The block after a ring gap starts at
the output determined by the switch. -/
def follow (c : List (List ℕ)) (s : Finset (Fin c.length)) (b : Port c × Bool) : Port c × Bool :=
  if b.2 then (shift (c := c) s b.1, false) else (wire c b.1, true)

variable {s : Finset (Fin c.length)}

private theorem follow_surjective (c : List (List ℕ)) (s : Finset (Fin c.length)) :
    Function.Surjective (follow c s) := by
  rintro ⟨p, _ | _⟩
  · obtain ⟨x, rfl⟩ := (shift_bijective (c := c) s).2 p
    exact ⟨(x, true), rfl⟩
  · obtain ⟨x, rfl⟩ := (wire_bijective c).2 p
    exact ⟨(x, false), rfl⟩

private theorem follow_single (hs : Single c s) (P : Port c × Bool → Prop)
    (h : ∀ b, P (follow c s b) ↔ P b) (a b : Port c × Bool) : P a ↔ P b := by
  have e (p : Port c) : P (wire c (shift (c := c) s p), true) ↔ P (p, true) :=
    (h (shift (c := c) s p, false)).trans (h (p, true))
  have h' := hs (fun p => P (p, true)) e
  have he (u : Port c × Bool) : P u ↔ P (u.1, true) := by
    obtain ⟨p, _ | _⟩ := u
    · exact (h (p, false)).symm.trans (h' _ _)
    · rfl
  exact (he a).trans ((h' _ _).trans (he b).symm)

/-- No block is empty, even if a wire returns to the input paired with its own output. -/
theorem span_pos (b : Port c × Bool) : 0 < span c s b := by
  have h : 0 < rise c.length (link c b.1).1 := by
    unfold rise height pitch
    split <;> exact Nat.mul_pos (by omega) (by omega)
  unfold span
  split
  · unfold gapLength
    split_ifs <;> decide
  · unfold cost
    dsimp only
    omega

/-- Proceed one step, or enter the next block when leaving the last visit of this one. -/
def advance (v : Visit c s) : Visit c s :=
  if h : v.2.val + 1 < span c s v.1 then ⟨v.1, ⟨v.2.val + 1, h⟩⟩
  else ⟨follow c s v.1, ⟨0, span_pos _⟩⟩

private def initial (c : List (List ℕ)) (s : Finset (Fin c.length)) (b : Port c × Bool) :
    Visit c s := ⟨b, ⟨0, span_pos _⟩⟩

private def last (c : List (List ℕ)) (s : Finset (Fin c.length)) (b : Port c × Bool) :
    Visit c s := ⟨b, ⟨span c s b - 1, by have := span_pos (s := s) b; omega⟩⟩

private theorem advance_last (b : Port c × Bool) :
    advance (last c s b) = initial c s (follow c s b) := by
  have h : ¬span c s b - 1 + 1 < span c s b := by omega
  simp only [advance, last, h, ↓reduceDIte, initial]

private theorem advance_inside (b : Port c × Bool) (j : ℕ) (hj : j + 1 < span c s b) :
    advance (c := c) (s := s) ⟨b, ⟨j, by omega⟩⟩ = ⟨b, ⟨j + 1, hj⟩⟩ := by
  simp only [advance, hj, ↓reduceDIte]

/-- Subdivision preserves the bijection between visits and their successors. -/
theorem advance_bijective : Function.Bijective (advance (c := c) (s := s)) := by
  apply Function.Surjective.bijective_of_finite
  rintro ⟨b, ⟨_ | j, hj⟩⟩
  · obtain ⟨d, rfl⟩ := follow_surjective c s b
    exact ⟨_, advance_last d⟩
  · exact ⟨_, advance_inside b j hj⟩

/-- When the switches form one circuit, any predicate on visits that is unchanged by a step
is constant. -/
theorem advance_single (hs : Single c s) (P : Visit c s → Prop) (h : ∀ v, P (advance v) ↔ P v)
    (a b : Visit c s) : P a ↔ P b := by
  have hblock (v : Visit c s) : P v ↔ P (initial c s v.1) := by
    obtain ⟨d, ⟨j, hj⟩⟩ := v
    induction j with
    | zero => rfl
    | succ j ih =>
      change P ⟨d, ⟨j + 1, hj⟩⟩ ↔ P (initial c s d)
      rw [← advance_inside d j hj, h]
      exact ih (by omega)
  have hnext (d : Port c × Bool) : P (initial c s (follow c s d)) ↔ P (initial c s d) := by
    rw [← advance_last d, h]
    exact hblock (last c s d)
  exact (hblock a).trans ((follow_single hs (fun d => P (initial c s d)) hnext _ _).trans
    (hblock b).symm)

private theorem gap_sum (c : List (List ℕ)) (s : Finset (Fin c.length)) :
    (∑ p : Port c, gapLength p.2 (decide (p.1 ∈ s))) + 24 * s.card = 112 * c.length := by
  have h (i : Fin c.length) : (∑ k, gapLength k (decide (i ∈ s))) +
      (if i ∈ s then 24 else 0) = 112 := by
    rw [Fin.sum_univ_four]
    by_cases h : i ∈ s <;> simp [gapLength, h]
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at ht
  rw [Fintype.sum_prod_type, mul_comm 24, mul_comm 112]
  exact ht

/-- In a nonempty family with `q` selected triples, the visit count is the board's target plus
one for the source. -/
theorem card_visit (hn : 0 < c.length) {q : ℕ} (hq : s.card = q) :
    Fintype.card (Visit c s) = target (board q c) + 1 := by
  let p : Port c := (⟨0, hn⟩, 0)
  have cut (u : Port c) : (link c u).1 = (0, 0) ↔ u = p := by
    change (u.1.val, u.2.val) = (0, 0) ↔ u = p
    exact ⟨fun h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)),
      fun h => by rw [h]; rfl⟩
  have hsum := gap_sum c s
  rw [hq] at hsum
  rw [Fintype.card_sigma, Fintype.sum_prod_type, target_board]
  simp only [Fintype.sum_bool, Fintype.card_fin, span, Bool.false_eq_true, ↓reduceIte, cut,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  omega

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
