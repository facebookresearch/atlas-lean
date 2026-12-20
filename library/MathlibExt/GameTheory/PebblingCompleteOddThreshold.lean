/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Bounds.Defs
public import MathlibExt.GameTheory.ImpartialPebblingGame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-!
# All-N threshold of `(2:1)`-pebbling on `K_n` for odd `n`

For odd `n ≥ 3`, we classify the P-positions of `(2:1)`-pebbling on the complete graph `K_n` by
the parity of the total. A position with odd total is a P-position exactly when every pile holds
at most one pebble, or when its total is five and one pile holds all of it. A position with even
total is a P-position exactly when it is neither a position with one pile of two or three, every
other pile of at most one and some empty pile, which are the positions with a move to a position
whose piles all hold at most one pebble, nor, for total six, a position with piles of four and two
and every other pile empty. The proof is by strong induction on the total. For an odd total, a
position outside the classes is given a move into a P-position, chosen by its largest pile and
by how many piles hold at least two pebbles.

For odd `n ≥ 5` this gives the threshold: every position with `n + 2` pebbles is an N-position,
the position with one pile of two and every other pile of one is a P-position with `n + 1`
pebbles, and for each `m ≤ n`, a position with `m` piles of one and the rest empty is a
P-position with `m` pebbles. Fiorini, Lind, Woldar and Wong prove the threshold by induction on
`n` instead.

## Main results

* `MetaMathlibExt.isLeast_pebblingAllNTotals_complete_odd`: for odd `n ≥ 5`, the least total at
  which every `(2:1)`-pebbling position on `K_n` is an N-position is `n + 2`.

## References

* Kayla Barker, Mia DeStefano, Eugene Fiorini, Michael Gohn, Joe Miller, Jacob Roeder, and
  Tony W. H. Wong, *Generalized Impartial Two-player Pebbling Games on `K_3` and `C_4`*,
  Journal of Integer Sequences 27 (2024), Article 24.5.8, Theorem 1(d).
* Eugene Fiorini, Max Lind, Andrew Woldar, and Tony W. H. Wong, *Characterizing Winning
  Positions in the Impartial Two-Player Pebbling Game on Complete Graphs*,
  Journal of Integer Sequences 24 (2021), Article 21.6.4, Theorem 1(d).
-/

namespace MetaMathlibExt

open SpragueGrundy

variable {n : ℕ}

-- Every pile holds at most one pebble, so no move is possible.
private def AllLeOne (a : Fin n → ℕ) : Prop := ∀ i, a i ≤ 1

-- One pile of two or three, every other pile of at most one, and some empty pile: exactly the
-- positions with a move to a position whose piles all hold at most one pebble.
private def Bad (a : Fin n → ℕ) : Prop :=
  ∃ i, (a i = 2 ∨ a i = 3) ∧ (∀ k, k ≠ i → a k ≤ 1) ∧ ∃ j, a j = 0

-- One pile of five and every other pile empty.
private def SingleFive (a : Fin n → ℕ) : Prop := ∃ i, a i = 5 ∧ ∀ k, k ≠ i → a k = 0

-- Piles of four and two and every other pile empty.
private def FourTwo (a : Fin n → ℕ) : Prop :=
  ∃ i j, a i = 4 ∧ a j = 2 ∧ ∀ k, k ≠ i → k ≠ j → a k = 0

private theorem step_mem {a : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) (hi : 2 ≤ a i) :
    pebblingStep 1 a i j ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a :=
  (mem_pebblingMoves _ _ _ _).2 ⟨i, j, hij, hi, rfl⟩

private theorem step_src {a : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) :
    pebblingStep 1 a i j i = a i - 2 := by
  simp [pebblingStep_apply, hij]

private theorem step_tgt (a : Fin n → ℕ) (i j : Fin n) : pebblingStep 1 a i j j = a j + 1 := by
  simp [pebblingStep_apply]

private theorem step_other {a : Fin n → ℕ} {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    pebblingStep 1 a i j k = a k := by
  simp [pebblingStep_apply, hki, hkj]

-- For `i ≠ j`, a property holds for every pile after the step from `i` to `j` once it holds for
-- `a i - 2` (truncated subtraction), for `a j + 1`, and for the pile at every other vertex.
private theorem forall_step {a : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) {P : ℕ → Prop}
    (hi : P (a i - 2)) (hj : P (a j + 1)) (ho : ∀ k, k ≠ i → k ≠ j → P (a k)) (k : Fin n) :
    P (pebblingStep 1 a i j k) := by
  by_cases hki : k = i
  · subst hki
    rwa [step_src hij]
  by_cases hkj : k = j
  · subst hkj
    rwa [step_tgt]
  · rw [step_other hki hkj]
    exact ho k hki hkj

private theorem move_total {a b : Fin n → ℕ}
    (hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a) : (∑ k, b k) + 1 = ∑ k, a k := by
  obtain ⟨i, j, hij, hi, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
  exact sum_pebblingStep_add_one 1 a hij.ne hi

private theorem not_bad_of_two {b : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) (hi : 2 ≤ b i)
    (hj : 2 ≤ b j) : ¬ Bad b := by
  rintro ⟨k, -, hk, -⟩
  by_cases hik : i = k
  · subst hik
    have := hk j (Ne.symm hij)
    omega
  · have := hk i hik
    omega

private theorem not_bad_of_four {b : Fin n → ℕ} {i : Fin n} (hi : 4 ≤ b i) : ¬ Bad b := by
  rintro ⟨k, hk2, hk, -⟩
  by_cases hik : i = k
  · subst hik
    omega
  · have := hk i hik
    omega

private theorem not_bad_of_pos {b : Fin n → ℕ} (hb : ∀ k, b k ≠ 0) : ¬ Bad b := by
  rintro ⟨-, -, -, j, hj⟩
  exact hb j hj

private theorem not_bad_of_allLeOne {b : Fin n → ℕ} (hb : AllLeOne b) : ¬ Bad b := by
  rintro ⟨k, hk2, -, -⟩
  have := hb k
  omega

private theorem not_fourTwo_of_ne_four {b : Fin n → ℕ} (hb : ∀ k, b k ≠ 4) : ¬ FourTwo b := by
  rintro ⟨i, -, hi, -, -⟩
  exact hb i hi

private theorem not_fourTwo_of_ne_two {b : Fin n → ℕ} (hb : ∀ k, b k ≠ 2) : ¬ FourTwo b := by
  rintro ⟨-, j, -, hj, -⟩
  exact hb j hj

private theorem not_fourTwo_of_five {b : Fin n → ℕ} {i : Fin n} (hi : 5 ≤ b i) :
    ¬ FourTwo b := by
  rintro ⟨k, l, hk, hl, h0⟩
  by_cases hik : i = k
  · subst hik
    omega
  by_cases hil : i = l
  · subst hil
    omega
  have := h0 i hik hil
  omega

private theorem not_fourTwo_of_pos (hn : 3 ≤ n) {b : Fin n → ℕ} (hb : ∀ k, b k ≠ 0) :
    ¬ FourTwo b := by
  rintro ⟨i, j, -, -, h0⟩
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
  exact hb k (h0 k hki hkj)

-- A position has a move to a position whose piles all hold at most one pebble exactly when
-- it is `Bad`.
private theorem bad_iff_exists (a : Fin n → ℕ) :
    Bad a ↔ ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, AllLeOne b := by
  constructor
  · rintro ⟨i, hi, hrest, j, hj⟩
    have hij : i ≠ j := by
      rintro rfl
      omega
    exact ⟨_, step_mem hij (by omega),
      forall_step (P := (· ≤ 1)) hij (by omega) (by omega) fun k hki _ => hrest k hki⟩
  · rintro ⟨b, hb, hall⟩
    obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have h1 := hall s
    have h2 := hall t
    rw [step_src hst] at h1
    rw [step_tgt] at h2
    refine ⟨s, by omega, fun k hks => ?_, t, by omega⟩
    by_cases hkt : k = t
    · subst hkt
      omega
    · have := hall k
      rwa [step_other hks hkt] at this

-- A position has a move to a single pile of five exactly when it is `FourTwo`.
private theorem fourTwo_iff_exists (a : Fin n → ℕ) :
    FourTwo a ↔ ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, SingleFive b := by
  constructor
  · rintro ⟨i, j, hi, hj, h0⟩
    have hji : j ≠ i := by
      rintro rfl
      omega
    refine ⟨_, step_mem hji (by omega), i, by rw [step_tgt]; omega, fun k hki => ?_⟩
    by_cases hkj : k = j
    · subst hkj
      rw [step_src hji]
      omega
    · rw [step_other hkj hki]
      exact h0 k hki hkj
  · rintro ⟨b, hb, p, hp, h0⟩
    obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have htp : t = p := by
      by_contra htp
      have := h0 t htp
      rw [step_tgt] at this
      omega
    subst htp
    have hsv := h0 s hst
    rw [step_src hst] at hsv
    rw [step_tgt] at hp
    refine ⟨t, s, by omega, by omega, fun k hkt hks => ?_⟩
    have := h0 k hkt
    rwa [step_other hks hkt] at this

-- On `K_n` with `n ≥ 3`, every move from a single pile of five leaves piles of three and one,
-- a `Bad` position.
private theorem bad_of_singleFive (hn : 3 ≤ n) {a b : Fin n → ℕ} (ha : SingleFive a)
    (hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a) : Bad b := by
  obtain ⟨p, hp, h0⟩ := ha
  obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
  have hsp : s = p := by
    by_contra hsp
    have := h0 s hsp
    omega
  subst hsp
  obtain ⟨k, hks, hkt⟩ := Fin.exists_ne_and_ne_of_two_lt s t hn
  refine ⟨s, by rw [step_src hst]; omega, fun m hms => ?_, k, ?_⟩
  · by_cases hmt : m = t
    · subst hmt
      rw [step_tgt, h0 m hms]
    · rw [step_other hms hmt, h0 m hms]
      omega
  · rw [step_other hks hkt]
    exact h0 k hks

-- At odd total, exclude the terminal and single-five cases, and also the position with one
-- two and otherwise ones (which is possible at odd total only for even `n`). The remaining
-- positions have a move to a position that is neither `Bad` nor `FourTwo`.
private theorem exists_good_move (hn : 3 ≤ n) {a : Fin n → ℕ}
    (htot : Odd (∑ k, a k)) (h1 : ¬ AllLeOne a) (h5 : ¬ ((∑ k, a k) = 5 ∧ SingleFive a))
    (h2 : ¬ ∃ i, a i = 2 ∧ ∀ k, k ≠ i → a k = 1) :
    ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, ¬ Bad b ∧ ¬ FourTwo b := by
  obtain ⟨p, -, hmax⟩ := Finset.exists_max_image Finset.univ a
    (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
  replace hmax : ∀ k, a k ≤ a p := fun k => hmax k (Finset.mem_univ k)
  have hM : 2 ≤ a p := by
    by_contra h
    exact h1 fun k => by have := hmax k; omega
  by_cases hA : ∃ q, q ≠ p ∧ 2 ≤ a q
  · obtain ⟨q, hqp, hq⟩ := hA
    have hpq : p ≠ q := Ne.symm hqp
    by_cases hA1 : ∃ r, r ≠ p ∧ r ≠ q ∧ 2 ≤ a r
    · -- Three piles of at least two: move from the largest to another of them.
      obtain ⟨r, hrp, hrq, hr⟩ := hA1
      refine ⟨_, step_mem hpq hM, not_bad_of_two (i := q) (j := r) (Ne.symm hrq) ?_ ?_, ?_⟩
      · rw [step_tgt]
        omega
      · rw [step_other hrp hrq]
        exact hr
      · rintro ⟨i, j, hi, hj, h0⟩
        have hqi : q = i := by
          by_contra hqi
          by_cases hqj : q = j
          · subst hqj
            rw [step_tgt] at hj
            omega
          · have := h0 q hqi hqj
            rw [step_tgt] at this
            omega
        subst hqi
        have hrj : r = j := by
          by_contra hrj
          have := h0 r hrq hrj
          rw [step_other hrp hrq] at this
          omega
        subst hrj
        have hp0 := h0 p hpq (Ne.symm hrp)
        rw [step_src hpq] at hp0
        rw [step_tgt] at hi
        have := hmax q
        omega
    · push Not at hA1
      by_cases hM3 : 3 ≤ a p
      · -- Exactly two piles of at least two, the larger with at least three: move onto it.
        refine ⟨_, step_mem hqp hq, not_bad_of_four (i := p) (by rw [step_tgt]; omega), ?_⟩
        by_cases hM4 : 4 ≤ a p
        · exact not_fourTwo_of_five (i := p) (by rw [step_tgt]; omega)
        · refine not_fourTwo_of_ne_two (forall_step (P := (· ≠ 2)) hqp ?_ (by omega) ?_)
          · have := hmax q
            omega
          · intro k hkq hkp
            have := hA1 k hkp hkq
            omega
      · -- Two piles of two: the odd total gives a pile of one to move onto.
        have hp2 : a p = 2 := by omega
        have hq2 : a q = 2 := by
          have := hmax q
          omega
        obtain ⟨j, hj⟩ : ∃ j, a j = 1 := by
          by_contra! hno
          have h0 : ∀ k, k ≠ p ∧ k ≠ q → a k = 0 := fun k hk => by
            have := hA1 k hk.1 hk.2
            have := hno k
            omega
          rw [Fintype.sum_eq_add p q hpq h0, hp2, hq2] at htot
          exact absurd htot (by decide)
        have hjp : j ≠ p := by
          rintro rfl
          omega
        have hjq : j ≠ q := by
          rintro rfl
          omega
        refine ⟨_, step_mem (Ne.symm hjp) hM, not_bad_of_two (i := j) (j := q) hjq ?_ ?_, ?_⟩
        · rw [step_tgt]
          omega
        · rw [step_other hqp (Ne.symm hjq)]
          omega
        · refine not_fourTwo_of_ne_four
            (forall_step (P := (· ≠ 4)) (Ne.symm hjp) (by omega) (by omega) fun k _ _ => ?_)
          have := hmax k
          omega
  · push Not at hA
    obtain ⟨j₀, hj₀p, -⟩ := Fin.exists_ne_and_ne_of_two_lt p p hn
    by_cases hM6 : 6 ≤ a p
    · -- One pile of at least six: it keeps at least four pebbles. Send the pebble to an empty
      -- pile if there is one, so that no pile of two appears; otherwise no pile is left empty.
      by_cases hz : ∃ j, a j = 0
      · obtain ⟨j, hj⟩ := hz
        have hjp : j ≠ p := by
          rintro rfl
          omega
        refine ⟨_, step_mem (Ne.symm hjp) hM,
          not_bad_of_four (i := p) (by rw [step_src (Ne.symm hjp)]; omega), ?_⟩
        refine not_fourTwo_of_ne_two
          (forall_step (P := (· ≠ 2)) (Ne.symm hjp) (by omega) (by omega) fun k hkp _ => ?_)
        have := hA k hkp
        omega
      · push Not at hz
        refine ⟨_, step_mem (Ne.symm hj₀p) hM,
          not_bad_of_four (i := p) (by rw [step_src (Ne.symm hj₀p)]; omega),
          not_fourTwo_of_pos hn (forall_step (P := (· ≠ 0)) (Ne.symm hj₀p) (by omega) (by omega)
            fun k _ _ => hz k)⟩
    by_cases hM4 : 4 ≤ a p
    · -- One pile of four or five: the odd total, or the excluded single pile of five, gives a
      -- pile of one to move onto, leaving two piles of at least two.
      obtain ⟨j, hj⟩ : ∃ j, a j = 1 := by
        by_contra! hno
        have h0 : ∀ k, k ≠ p → a k = 0 := fun k hkp => by
          have := hA k hkp
          have := hno k
          omega
        have hsum := Fintype.sum_eq_single p h0
        rcases (show a p = 4 ∨ a p = 5 by omega) with h | h
        · rw [hsum, h] at htot
          exact absurd htot (by decide)
        · exact h5 ⟨by rw [hsum, h], p, h, h0⟩
      have hjp : j ≠ p := by
        rintro rfl
        omega
      refine ⟨_, step_mem (Ne.symm hjp) hM, not_bad_of_two (i := p) (j := j) (Ne.symm hjp) ?_ ?_,
        ?_⟩
      · rw [step_src (Ne.symm hjp)]
        omega
      · rw [step_tgt]
        omega
      · refine not_fourTwo_of_ne_four
          (forall_step (P := (· ≠ 4)) (Ne.symm hjp) (by omega) (by omega) fun k hkp _ => ?_)
        have := hA k hkp
        omega
    -- One pile of two or three.
    by_cases hz : ∃ j, a j = 0
    · -- Moving onto an empty pile leaves every pile with at most one pebble.
      obtain ⟨j, hj⟩ := hz
      have hjp : j ≠ p := by
        rintro rfl
        omega
      have hall : AllLeOne (pebblingStep 1 a p j) :=
        forall_step (P := (· ≤ 1)) (Ne.symm hjp) (by omega) (by omega) fun k hkp _ => by
          have := hA k hkp
          omega
      exact ⟨_, step_mem (Ne.symm hjp) hM, not_bad_of_allLeOne hall,
        not_fourTwo_of_ne_four fun k => by have := hall k; omega⟩
    · -- With no empty pile every other pile holds one pebble, so the large pile has three.
      push Not at hz
      have hones (k) (hk : k ≠ p) : a k = 1 := by
        have := hA k hk
        have := hz k
        omega
      have hp3 : a p = 3 := by
        have hne : a p ≠ 2 := fun h => h2 ⟨p, h, hones⟩
        omega
      have hj₀ := hA j₀ hj₀p
      refine ⟨_, step_mem (Ne.symm hj₀p) hM,
        not_bad_of_pos (forall_step (P := (· ≠ 0)) (Ne.symm hj₀p) (by omega) (by omega)
          fun k _ _ => hz k),
        not_fourTwo_of_ne_four (forall_step (P := (· ≠ 4)) (Ne.symm hj₀p) (by omega) (by omega)
          fun k hkp _ => ?_)⟩
      have := hA k hkp
      omega

-- The odd-order classification also holds for every order up to total `n`.
private theorem isP_iff_of_total (hn : 3 ≤ n) (t : ℕ) (h : Odd n ∨ t ≤ n) :
    ∀ a : Fin n → ℕ, (∑ k, a k) = t →
      (Even t → (IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) a ↔
        ¬ Bad a ∧ ¬ (t = 6 ∧ FourTwo a))) ∧
      (Odd t → (IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) a ↔
        AllLeOne a ∨ (t = 5 ∧ SingleFive a))) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro a ha
    have ih' (s : ℕ) (hs : s < t) := ih s hs (h.imp_right (hs.le.trans ·))
    have total {b : Fin n → ℕ} (hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a) :
        (∑ k, b k) + 1 = t := ha ▸ move_total hb
    constructor
    · intro he
      -- Every option has odd total, so it is a P-position exactly as the odd case says.
      have hopt (b : Fin n → ℕ) (hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a) :
          IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) b ↔
            AllLeOne b ∨ (t = 6 ∧ SingleFive b) := by
        have ht := total hb
        rw [((ih' _ (by omega) b rfl).2 (by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega))]
        exact or_congr_right (and_congr_left' (by omega))
      constructor
      · intro hP
        refine ⟨fun hbad => ?_, fun ⟨h6, hft⟩ => ?_⟩
        · obtain ⟨b, hbm, hall⟩ := (bad_iff_exists a).1 hbad
          exact (isP_iff _ _).1 hP b hbm ((hopt b hbm).2 (Or.inl hall))
        · obtain ⟨b, hbm, hsf⟩ := (fourTwo_iff_exists a).1 hft
          exact (isP_iff _ _).1 hP b hbm ((hopt b hbm).2 (Or.inr ⟨h6, hsf⟩))
      · rintro ⟨hbad, hft⟩
        refine (isP_iff _ _).2 fun b hbm hP => ?_
        rcases (hopt b hbm).1 hP with hall | ⟨h6, hsf⟩
        · exact hbad ((bad_iff_exists a).2 ⟨b, hbm, hall⟩)
        · exact hft ⟨h6, (fourTwo_iff_exists a).2 ⟨b, hbm, hsf⟩⟩
    · intro ho
      -- Every option has even total, so it is a P-position exactly as the even case says.
      have hopt (b : Fin n → ℕ) (hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a) :
          IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) b ↔ ¬ Bad b ∧ ¬ (t = 7 ∧ FourTwo b) := by
        have ht := total hb
        rw [((ih' _ (by omega) b rfl).1 (by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega))]
        exact and_congr_right' (not_congr (and_congr_left' (by omega)))
      constructor
      · intro hP
        by_contra hc
        push Not at hc
        have h2 : ¬ ∃ i, a i = 2 ∧ ∀ k, k ≠ i → a k = 1 := by
          rintro ⟨i, hi, hones⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi,
            Finset.sum_congr rfl (fun k hk => hones k (Finset.ne_of_mem_erase hk))] at ha
          simp [Finset.card_erase_of_mem] at ha
          rw [Nat.odd_iff] at ho
          rcases h with h | h
          · rw [Nat.odd_iff] at h
            omega
          · omega
        obtain ⟨b, hbm, hnb, hnf⟩ := exists_good_move hn (ha ▸ ho) hc.1
          (fun ⟨h5, hsf⟩ => hc.2 (ha ▸ h5) hsf) h2
        exact (isP_iff _ _).1 hP b hbm ((hopt b hbm).2 ⟨hnb, fun h => hnf h.2⟩)
      · rintro (hall | ⟨-, hsf⟩)
        · exact pebblingGame_isP_of_forall_le _ _ _ hall
        · exact (isP_iff _ _).2 fun b hbm hP =>
            ((hopt b hbm).1 hP).1 (bad_of_singleFive hn hsf hbm)

/-- **The first total above the number of vertices for even complete graphs.** For even
$n \ge 6$, in normal-play $(2:1)$-pebbling on $K_n$, a position with $n+1$ pebbles is losing
for the player to move if and only if one vertex holds two pebbles and every other vertex
holds one. -/
public theorem pebbling_complete_isP_iff_of_sum_eq_succ (hn : 6 ≤ n) (heven : Even n)
    (a : Fin n → ℕ) (ha : ∑ i, a i = n + 1) :
    IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) a ↔
      ∃ i, a i = 2 ∧ ∀ k, k ≠ i → a k = 1 := by
  constructor
  · intro hP
    by_contra h2
    have h1 : ¬ AllLeOne a := by
      intro hall
      have hle : (∑ i, a i) ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hall i
      simp [ha] at hle
    obtain ⟨b, hb, hnb, hnf⟩ := exists_good_move (by omega)
      (by rw [ha, Nat.odd_iff]; rw [Nat.even_iff] at heven; omega) h1 (by omega) h2
    have hsum : ∑ i, b i = n := by have := move_total hb; omega
    exact (isP_iff _ _).1 hP b hb
      (((isP_iff_of_total (by omega) n (Or.inr le_rfl) b hsum).1 heven).2
        ⟨hnb, fun h => hnf h.2⟩)
  · rintro ⟨i, hi, hones⟩
    refine (isP_iff _ _).2 fun b hb hP => ?_
    obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have hsi : s = i := by
      by_contra h
      have := hones s h
      omega
    subst s
    have hbad : Bad (pebblingStep 1 a i t) := by
      refine ⟨t, Or.inl (by rw [step_tgt, hones t hst.ne.symm]), ?_, i, by rw [step_src hst, hi]⟩
      intro k hkt
      by_cases hki : k = i
      · subst k
        rw [step_src hst, hi]
        decide
      · rw [step_other hki hkt, hones k hki]
    obtain ⟨c, hc, hall⟩ := (bad_iff_exists _).1 hbad
    exact (isP_iff _ _).1 hP c hc (pebblingGame_isP_of_forall_le _ _ _ hall)

/-- **All-N threshold of $(2:1)$-pebbling on $K_n$ for odd $n$.** For every odd $n \ge 5$, the
least number $m$ such that every $(2:1)$-pebbling game on the complete graph $K_n$ with $m$
pebbles in total is an N-game, written $m^{(2:1)}(K_n)$, exists and equals $n + 2$.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 1(d), quoting Fiorini, Lind, Woldar, and Wong (2021). -/
public theorem isLeast_pebblingAllNTotals_complete_odd (n : ℕ) (hn : 5 ≤ n)
    (hodd : Odd n) : IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin n)) 1) (n + 2) := by
  have hclass (t : ℕ) := isP_iff_of_total (n := n) (by omega) t (Or.inl hodd)
  refine ⟨fun a ha hP => ?_, fun m hm => ?_⟩
  · -- With `n + 2` pebbles some pile holds at least two, and the total is neither five nor even.
    rcases ((hclass _ a ha).2 (hodd.add_even even_two)).1 hP with hall | ⟨h5, -⟩
    · have hle : (∑ k, a k) ≤ ∑ _k : Fin n, 1 := Finset.sum_le_sum fun k _ => hall k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hle
      omega
    · omega
  · by_contra hlt
    push Not at hlt
    by_cases hmn : m ≤ n
    · -- `m` piles of one and the rest empty: no move is possible.
      refine hm (fun k => if (k : ℕ) < m then 1 else 0) ?_
        (pebblingGame_isP_of_forall_le _ _ _ fun k => by split_ifs <;> omega)
      rw [Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt]
      omega
    · -- One pile of two and every other pile of one: even total and no empty pile.
      obtain rfl : m = n + 1 := by omega
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hsum : (∑ k, (Fin.cons 2 fun _ => 1 : Fin (n' + 1) → ℕ) k) = n' + 1 + 1 := by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      refine hm _ hsum (((hclass _ _ hsum).1 ?_).2 ⟨not_bad_of_pos fun k => ?_, fun h => ?_⟩)
      · obtain ⟨c, hc⟩ := hodd
        exact ⟨c + 1, by omega⟩
      · cases k using Fin.cases <;> simp
      · refine not_fourTwo_of_ne_four (fun k => ?_) h.2
        cases k using Fin.cases <;> simp

end MetaMathlibExt
