/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Plays
import Mathlib.Tactic.Ring

/-!
# Soundness

A play that clears the board of an instance gives an order of its items with the required prefix
sums, under the conditions on the items, the target and `m` that are listed at `sound`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania

/- Groups on a board of one column, seen as the right one of two. -/
theorem inGroup_shift {Y : List ℕ} {p q : ℕ × ℕ} (h : InGroup [Y] p q) :
    InGroup [[], Y] (p.1 + 1, p.2) (q.1 + 1, q.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    refine ih.tail ⟨hbc.1, hbc.2.1, ?_⟩
    have := hbc.2.2
    simp only
    omega

theorem inGroup_unshift {Y : List ℕ} {p q : ℕ × ℕ} (h : InGroup [[], Y] (p.1 + 1, p.2) q) :
    ∃ q', q = (q'.1 + 1, q'.2) ∧ InGroup [Y] p q' := by
  induction h with
  | refl => exact ⟨p, rfl, .refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨b', rfl, hb'⟩ := ih
    obtain ⟨c0, r⟩ := c
    rcases c0 with _ | c0
    · have := hbc.1
      rw [hbc.2.1] at this
      simp [colorAt] at this
    · refine ⟨(c0, r), rfl, hb'.tail ⟨hbc.1, hbc.2.1, ?_⟩⟩
      have := hbc.2.2
      simp only at this ⊢
      omega

/- A move on a board whose empty columns were dropped is a move on the two columns. -/
theorem move_filter {X Y : List ℕ} {B' : Board}
    (h : Move ([X, Y].filter fun col => !col.isEmpty) B') : ∃ p, (colorAt [X, Y] p).isSome ∧
      (∃ q, q ≠ p ∧ InGroup [X, Y] p q) ∧ B' = click [X, Y] p := by
  classical
  obtain ⟨p, h1, ⟨q, hq, hpq⟩, rfl⟩ := h
  by_cases hX : X = []
  · subst hX
    by_cases hY : Y = []
    · subst hY
      simp [colorAt] at h1
    · have e : [[], Y].filter (fun col => !col.isEmpty) = [Y] := by simp [hY]
      rw [e] at h1 hpq ⊢
      refine ⟨(p.1 + 1, p.2), h1, ⟨(q.1 + 1, q.2), fun h => hq ?_, inGroup_shift hpq⟩, ?_⟩
      · simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
        exact Prod.ext h.1 h.2
      · rw [click_one (fun q => decide (InGroup [Y] p q)) fun q => decide_eq_true_iff.symm,
          click_two (fun q => decide (InGroup [[], Y] (p.1 + 1, p.2) q)) fun q =>
            decide_eq_true_iff.symm]
        have : (keep Y fun r => !decide (InGroup [[], Y] (p.1 + 1, p.2) (1, r))) =
            keep Y fun r => !decide (InGroup [Y] p (0, r)) := keep_congr fun r _ => by
          congr 1
          refine decide_eq_decide.2 ⟨fun h => ?_, fun h => inGroup_shift h⟩
          obtain ⟨q', e, h'⟩ := inGroup_unshift h
          simp only [Prod.mk.injEq] at e
          have : q' = (0, r) := Prod.ext (by simp; omega) e.2.symm
          rwa [this] at h'
        rw [this, keep_nil]
        rfl
  · by_cases hY : Y = []
    · subst hY
      have e : [X, []].filter (fun col => !col.isEmpty) = [X] := by simp [hX]
      rw [e] at h1 hpq ⊢
      have hc : colorAt [X] = colorAt [X, []] := by
        funext ⟨c, r⟩
        rcases c with _ | _ | c <;> simp [colorAt]
      have hg : ∀ q q', InGroup [X] q q' ↔ InGroup [X, []] q q' := fun q q' => by
        unfold InGroup
        have : SameColorAdj [X] = SameColorAdj [X, []] := by
          funext a b
          unfold SameColorAdj
          rw [hc]
        rw [this]
      refine ⟨p, hc ▸ h1, ⟨q, hq, (hg _ _).1 hpq⟩, ?_⟩
      rw [click_one (fun q => decide (InGroup [X] p q)) fun q => decide_eq_true_iff.symm,
          click_two (fun q => decide (InGroup [X, []] p q)) fun q => decide_eq_true_iff.symm,
            keep_nil]
      have : (keep X fun r => !decide (InGroup [X] p (0, r))) =
          keep X fun r => !decide (InGroup [X, []] p (0, r)) := keep_congr fun r _ => by
        congr 1
        exact decide_eq_decide.2 (hg _ _)
      rw [this]
      simp [List.filter_cons]
    · have e : [X, Y].filter (fun col => !col.isEmpty) = [X, Y] := by simp [hX, hY]
      rw [e] at h1 hpq ⊢
      exact ⟨p, h1, ⟨q, hq, hpq⟩, rfl⟩

variable {a : List ℕ} {T m : ℕ}

/- The states of a play that clears the board. -/
theorem exists_states (hm : 0 < m) (hT : 0 < T) (hS : a.sum = m * T)
    (hbig : m + 5 ≤ 4 * a.sum) {M : ℕ} (hMT : M ∣ T) (hMa : ∀ x ∈ a, M ∣ x)
    (hM : m * (m + 6) + 1 < 4 * M) {B : Board}
    (hB : Relation.ReflTransGen Move B []) : ∀ {P : Pc → Bool} {hL hR : ℕ}, Val a T m P hL hR →
    B = (bd a T m P).filter (fun col => !col.isEmpty) →
    ∃ N, ∃ Q : ℕ → Pc → Bool, ∃ k : ℕ → ℕ, Q 0 = P ∧ k 0 = hL ∧
      (∀ t < N, Step a T m (Q t) (Q (t + 1)) (k t) (k (t + 1))) ∧
      (∀ t ≤ N, ∃ r, Val a T m (Q t) (k t) r) ∧
      (bd a T m (Q N)).filter (fun col => !col.isEmpty) = [] := by
  induction hB using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro P hL hR h e
    exact ⟨0, fun _ => P, fun _ => hL, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero _),
      fun _ _ => ⟨hR, h⟩, e.symm⟩
  | head hBC _ ih =>
    intro P hL hR h e
    subst e
    obtain ⟨p, -, hp, rfl⟩ := move_filter hBC
    obtain ⟨hL', hR', h', e1, e2, e3⟩ := val_aft h hS hT hm hp
    have st := step_aft h hS hbig hMT hMa hM hp e1 e2 e3
    obtain ⟨N, Q, k, q0, k0, q1, q2, q3⟩ := ih h' (click_bd h hS hp)
    refine ⟨N + 1, fun t => if t = 0 then P else Q (t - 1),
      fun t => if t = 0 then hL else k (t - 1),
      rfl, rfl, fun t ht => ?_, fun t ht => ?_, ?_⟩
    · rcases t with _ | t
      · simpa [q0, k0] using st
      · simpa using q1 t (by omega)
    · rcases t with _ | t
      · exact ⟨hR, by simpa using h⟩
      · simpa using q2 t (by omega)
    · simpa using q3

/- A cleared board has no piece left. -/
theorem lab_none {P : Pc → Bool} (h : (bd a T m P).filter (fun col => !col.isEmpty) = [])
    (q : ℕ × ℕ) :
    lab a T m P q = none := by
  have h1 := List.filter_eq_nil_iff.1 h
  have e : ∀ col ∈ bd a T m P, col = [] := fun col hc => by simpa using h1 col hc
  simp only [bd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.map_eq_nil_iff] at e
  obtain ⟨c, r⟩ := q
  rcases c with _ | _ | c
  · simp [lab, e.1]
  · simp [lab, e.2]
  · rfl

/- **Soundness of the construction.** Suppose that
- `m` and the target `T` are positive;
- every item is at least `1`, and the items have the total `m * T`;
- `m + 5` is at most four times this total;
- some number `M` with `m * (m + 6) + 1 < 4 * M` divides `T` and every item.
If the board can be cleared, then some order of the items has the prefix sums `T, 2T, …, mT`. -/
theorem sound (hm : 0 < m) (hT : 0 < T) (hS : a.sum = m * T) (hbig : m + 5 ≤ 4 * a.sum)
    (hpos : ∀ x ∈ a, 1 ≤ x) {M : ℕ} (hMT : M ∣ T) (hMa : ∀ x ∈ a, M ∣ x)
    (hM : m * (m + 6) + 1 < 4 * M) (h : ClickomaniaFeasible (board a T m)) : SumOrd a T m := by
  have hV : Val a T m (fun _ => true) (2 * m) (2 * m) :=
    ⟨fun r hr => by simp [hr], fun r hr => by simp [hr], le_rfl, le_rfl, by omega, by omega,
      fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
  have hne : ∀ col ∈ bd a T m fun _ => true, col ≠ [] := fun col hc => by
    simp only [bd, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · intro h0
      have := row_bl hV (r := 0) (by omega)
      simp only [List.map_eq_nil_iff] at h0
      simp [lab, h0] at this
    · intro h0
      have := row_br hV (r := 0) (by omega)
      simp only [List.map_eq_nil_iff] at h0
      simp [lab, h0] at this
  have e : board a T m = (bd a T m fun _ => true).filter (fun col => !col.isEmpty) := by
    rw [board_eq_bd, List.filter_eq_self.2 fun col hc => by simpa using hne col hc]
  obtain ⟨N, Q, k, q0, k0, q1, q2, q3⟩ := exists_states hm hT hS hbig hMT hMa hM h hV e
  obtain ⟨r, hN⟩ := q2 N le_rfl
  have hnone := lab_none q3
  have hzN : Q N .z = false := by
    by_contra hz
    simp only [Bool.not_eq_false] at hz
    have := row_in3 hz hN (i := 0) (by omega)
    rw [hnone] at this; exact absurd this (by simp)
  have pl : Play a T m N Q k := by
    refine ⟨fun x => by rw [q0], k0, q1, fun t ht hb => ?_, fun t ht hz => ?_, fun j hj => ?_,
      fun j hj => ?_, fun i hi hp => ?_, hzN, ?_⟩
    · obtain ⟨r, hV⟩ := q2 t ht; exact hV.b hb
    · obtain ⟨r, hV⟩ := q2 t ht; exact (hV.z hz).1
    · by_contra hc
      obtain ⟨q, hq⟩ := lab_c hN hj (by simpa using hc)
      rw [hnone] at hq; exact absurd hq (by simp)
    · by_contra hc
      obtain ⟨q, hq⟩ := lab_s hN hj (by simpa using hc)
      rw [hnone] at hq; exact absurd hq (by simp)
    · by_contra hc
      obtain ⟨q, hq⟩ := lab_st hN hi (by simpa using hc) hp
      rw [hnone] at hq; exact absurd hq (by simp)
    · by_contra hc
      have := row_bl hN (r := 0) (by omega)
      rw [hnone] at this; exact absurd this (by simp)
  exact pl.sumOrd hm hT hS hpos

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
