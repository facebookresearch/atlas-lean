/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IteratedWeakDominanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# IWD-STRATEGY-ELIMINATION belongs to NP

A certificate for an instance `(m, n, T, p, σ)` gives every strategy an elimination time, `0` for
a strategy that is never eliminated. The check `check (i, t, s)` asks that the instance is well
formed; that `t` and `s` give one time to every row strategy and to every column strategy; that the
distinguished strategy has a nonzero time; and that every strategy of nonzero time `t` is weakly
dominated by a strategy of the same player of time `0` or later than `t`, against every strategy of
the other player of time `0` or at least `t`, and strictly against one of time `0` or later than
`t`. The check searches for the dominating strategy and for the strategy against which the
dominance is strict, and it compares two differences of naturals by adding across.

* `check_sound`: eliminating the strategies of time `1`, then those of time `2`, and so on, one at
  a time, is a sequence of weak-dominance eliminations: when a strategy of time `t` is eliminated,
  the remaining strategies of the other player all have time `0` or at least `t`, and its
  dominating strategy and the strategy against which the dominance is strict are still there
  (`reach_of_timed`).
* `check_complete`: a sequence of eliminations that eliminates the distinguished strategy gives the
  numbers `1, 2, …` of the eliminations as times (`timed_of_reach`), and the certificate of these
  times has at most `3 X (4 X + 1) + 1` bits, where `X` is the length of the canonical encoding of
  the instance.
* `polyRaw_check`: the check is polynomial-time on canonical encodings.
* `iteratedWeakDominance_mem_NP`: IWD-STRATEGY-ELIMINATION belongs to NP, by the shared theorem
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` on verifiers of decoded values.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IteratedWeakDominance

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)

/-! ### Elimination times -/

/-- Elimination times `tR` and `tC` of the row and the column strategies, where time `0` means
never eliminated: every row strategy `r` of time `tR r ≠ 0` is weakly dominated by a row strategy
`d` of time `0` or later than `tR r`, against every column strategy of time `0` or at least
`tR r`, and strictly against a column strategy `w` of time `0` or later than `tR r`; and the same
for the column strategies. -/
private def Timed (i : IteratedWeakDominanceInstance) (tR : Fin i.1 → ℕ) (tC : Fin i.2.1 → ℕ) :
    Prop :=
  (∀ r, tR r ≠ 0 → ∃ d w, (tR d = 0 ∨ tR r < tR d) ∧ (tC w = 0 ∨ tR r < tC w) ∧
      rowUtility i r w < rowUtility i d w ∧
      ∀ c, (tC c = 0 ∨ tR r ≤ tC c) → rowUtility i r c ≤ rowUtility i d c) ∧
  (∀ c, tC c ≠ 0 → ∃ d w, (tC d = 0 ∨ tC c < tC d) ∧ (tR w = 0 ∨ tC c < tR w) ∧
      colUtility i w c < colUtility i w d ∧
      ∀ r, (tR r = 0 ∨ tC c ≤ tR r) → colUtility i r c ≤ colUtility i r d)

/-- The strategies whose time is `0` or later than `k`. -/
private def alive (i : IteratedWeakDominanceInstance) (tR : Fin i.1 → ℕ) (tC : Fin i.2.1 → ℕ)
    (k : ℕ) : Finset (Fin i.1) × Finset (Fin i.2.1) :=
  (Finset.univ.filter fun r => tR r = 0 ∨ k < tR r,
    Finset.univ.filter fun c => tC c = 0 ∨ k < tC c)

-- From any state between the strategies alive after time `k` and those alive after time `k + 1`,
-- the strategies of time `k + 1` can be eliminated one at a time.
private theorem layer {i : IteratedWeakDominanceInstance} {tR : Fin i.1 → ℕ} {tC : Fin i.2.1 → ℕ}
    (h : Timed i tR tC) (k N : ℕ) :
    ∀ S : Finset (Fin i.1) × Finset (Fin i.2.1), S.1.card + S.2.card = N →
      (alive i tR tC (k + 1)).1 ⊆ S.1 → (alive i tR tC (k + 1)).2 ⊆ S.2 →
      S.1 ⊆ (alive i tR tC k).1 → S.2 ⊆ (alive i tR tC k).2 →
      Relation.ReflTransGen (EliminationStep i) S (alive i tR tC (k + 1)) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S hN h1 h2 h3 h4
    by_cases hr : ∃ r ∈ S.1, r ∉ (alive i tR tC (k + 1)).1
    · obtain ⟨r, hrS, hrA⟩ := hr
      have hk := h3 hrS
      simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hk hrA
      obtain ⟨d, w, hd, hw, hs, hall⟩ := h.1 r (by omega)
      have hdS : d ∈ S.1 := by
        apply h1
        simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hwS : w ∈ S.2 := by
        apply h2
        simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hstep : EliminationStep i S (S.1.erase r, S.2) := by
        refine Or.inl ⟨r, hrS, ⟨d, hdS, fun c hc => hall c ?_, w, hwS, hs⟩, rfl⟩
        have := h4 hc
        simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and] at this
        omega
      have hcard := Finset.card_erase_add_one hrS
      refine Relation.ReflTransGen.head hstep (ih _ (by dsimp only; omega) _ rfl ?_ h2
        ((Finset.erase_subset _ _).trans h3) h4)
      intro x hx
      exact Finset.mem_erase.2 ⟨fun he => hrA.1 (by
        simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [he] at hx; omega), h1 hx⟩
    · by_cases hc : ∃ c ∈ S.2, c ∉ (alive i tR tC (k + 1)).2
      · obtain ⟨c, hcS, hcA⟩ := hc
        have hk := h4 hcS
        simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hk hcA
        obtain ⟨d, w, hd, hw, hs, hall⟩ := h.2 c (by omega)
        have hdS : d ∈ S.2 := by
          apply h2
          simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hwS : w ∈ S.1 := by
          apply h1
          simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hstep : EliminationStep i S (S.1, S.2.erase c) := by
          refine Or.inr ⟨c, hcS, ⟨d, hdS, fun r hr => hall r ?_, w, hwS, hs⟩, rfl⟩
          have := h3 hr
          simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and] at this
          omega
        have hcard := Finset.card_erase_add_one hcS
        refine Relation.ReflTransGen.head hstep (ih _ (by dsimp only; omega) _ rfl h1 ?_ h3
          ((Finset.erase_subset _ _).trans h4))
        intro x hx
        exact Finset.mem_erase.2 ⟨fun he => hcA.1 (by
          simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [he] at hx; omega), h2 hx⟩
      · push Not at hr hc
        have : S = alive i tR tC (k + 1) :=
          Prod.ext (Finset.Subset.antisymm hr h1) (Finset.Subset.antisymm hc h2)
        rw [this]

-- The strategies alive after any time are reached from the start.
private theorem reach_alive {i : IteratedWeakDominanceInstance} {tR : Fin i.1 → ℕ}
    {tC : Fin i.2.1 → ℕ} (h : Timed i tR tC) (k : ℕ) :
    Relation.ReflTransGen (EliminationStep i) (Finset.univ, Finset.univ) (alive i tR tC k) := by
  induction k with
  | zero =>
    have : alive i tR tC 0 = (Finset.univ, Finset.univ) := by
      refine Prod.ext ?_ ?_ <;> ext x <;>
        simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and, iff_true] <;> omega
    rw [this]
  | succ k ih =>
    refine ih.trans (layer h k _ _ rfl ?_ ?_ subset_rfl subset_rfl) <;> intro x hx <;>
      simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢ <;> omega

-- Elimination times give a sequence of eliminations that removes every strategy of nonzero time.
private theorem reach_of_timed {i : IteratedWeakDominanceInstance} {tR : Fin i.1 → ℕ}
    {tC : Fin i.2.1 → ℕ} (h : Timed i tR tC) :
    ∃ S, Relation.ReflTransGen (EliminationStep i) (Finset.univ, Finset.univ) S ∧
      (∀ r ∈ S.1, tR r = 0) ∧ ∀ c ∈ S.2, tC c = 0 := by
  refine ⟨alive i tR tC (∑ r, tR r + ∑ c, tC c), reach_alive h _, fun r hr => ?_, fun c hc => ?_⟩
  · have := Finset.single_le_sum (f := tR) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    omega
  · have := Finset.single_le_sum (f := tC) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    omega

-- A sequence of eliminations gives elimination times: the eliminated strategies get the times
-- `1, 2, …` of their eliminations, which stay at most the number of strategies.
private theorem timed_of_reach {i : IteratedWeakDominanceInstance}
    {S : Finset (Fin i.1) × Finset (Fin i.2.1)}
    (h : Relation.ReflTransGen (EliminationStep i) (Finset.univ, Finset.univ) S) :
    ∃ tR tC, Timed i tR tC ∧ (∀ r, tR r = 0 ↔ r ∈ S.1) ∧ (∀ c, tC c = 0 ↔ c ∈ S.2) ∧
      (∀ r, tR r + (S.1.card + S.2.card) ≤ i.1 + i.2.1) ∧
      ∀ c, tC c + (S.1.card + S.2.card) ≤ i.1 + i.2.1 := by
  induction h with
  | refl =>
    refine ⟨fun _ => 0, fun _ => 0, ⟨fun r h => absurd rfl h, fun c h => absurd rfl h⟩,
      fun r => by simp, fun c => by simp, fun r => ?_, fun c => ?_⟩ <;>
      simp [Finset.card_univ, Fintype.card_fin]
  | @tail S' S'' _ hstep ih =>
    obtain ⟨tR, tC, ⟨hR, hC⟩, zR, zC, bR, bC⟩ := ih
    have c1 := Finset.card_le_univ S'.1
    have c2 := Finset.card_le_univ S'.2
    simp only [Fintype.card_fin] at c1 c2
    rcases hstep with ⟨x, hx, ⟨d, hd, hall, w, hw, hs⟩, rfl⟩ |
      ⟨x, hx, ⟨d, hd, hall, w, hw, hs⟩, rfl⟩
    · have hcx := Finset.card_erase_add_one hx
      set K := i.1 + i.2.1 - ((S'.1.erase x).card + S'.2.card) with hK
      have hx0 : tR x = 0 := (zR x).2 hx
      have hdx : d ≠ x := by rintro rfl; exact lt_irrefl _ hs
      have oldR : ∀ r, tR r < K := fun r => by have := bR r; omega
      have oldC : ∀ c, tC c < K := fun c => by have := bC c; omega
      refine ⟨Function.update tR x K, tC, ⟨fun r hr => ?_, fun c hc => ?_⟩, fun r => ?_, zC,
        fun r => ?_, fun c => ?_⟩
      · by_cases hrx : r = x
        · subst hrx
          refine ⟨d, w, Or.inl ?_, Or.inl ((zC w).2 hw), hs, fun c hc => hall c ?_⟩
          · rw [Function.update_of_ne hdx]; exact (zR d).2 hd
          · rw [Function.update_self] at hc
            have := oldC c
            exact (zC c).1 (by omega)
        · rw [Function.update_of_ne hrx] at hr ⊢
          obtain ⟨d', w', hd', hw', hs', hall'⟩ := hR r hr
          refine ⟨d', w', ?_, hw', hs', hall'⟩
          by_cases hdx' : d' = x
          · subst hdx'; rw [Function.update_self]; exact Or.inr (oldR r)
          · rw [Function.update_of_ne hdx']; exact hd'
      · obtain ⟨d', w', hd', hw', hs', hall'⟩ := hC c hc
        refine ⟨d', w', hd', ?_, hs', fun r hr => hall' r ?_⟩
        · by_cases hwx : w' = x
          · subst hwx; rw [Function.update_self]; exact Or.inr (oldC c)
          · rw [Function.update_of_ne hwx]; exact hw'
        · by_cases hrx : r = x
          · subst hrx; exact Or.inl hx0
          · rwa [Function.update_of_ne hrx] at hr
      · by_cases hrx : r = x
        · subst hrx; simp only [Function.update_self, Finset.mem_erase, ne_eq, not_true_eq_false,
            false_and, iff_false]; omega
        · rw [Function.update_of_ne hrx, zR r, Finset.mem_erase]; exact ⟨fun h => ⟨hrx, h⟩,
            fun h => h.2⟩
      · by_cases hrx : r = x
        · subst hrx; rw [Function.update_self]; dsimp only; omega
        · rw [Function.update_of_ne hrx]; have := bR r; dsimp only; omega
      · have := bC c; dsimp only; omega
    · have hcx := Finset.card_erase_add_one hx
      set K := i.1 + i.2.1 - (S'.1.card + (S'.2.erase x).card) with hK
      have hx0 : tC x = 0 := (zC x).2 hx
      have hdx : d ≠ x := by rintro rfl; exact lt_irrefl _ hs
      have oldR : ∀ r, tR r < K := fun r => by have := bR r; omega
      have oldC : ∀ c, tC c < K := fun c => by have := bC c; omega
      refine ⟨tR, Function.update tC x K, ⟨fun r hr => ?_, fun c hc => ?_⟩, zR, fun c => ?_,
        fun r => ?_, fun c => ?_⟩
      · obtain ⟨d', w', hd', hw', hs', hall'⟩ := hR r hr
        refine ⟨d', w', hd', ?_, hs', fun c hc => hall' c ?_⟩
        · by_cases hwx : w' = x
          · subst hwx; rw [Function.update_self]; exact Or.inr (oldR r)
          · rw [Function.update_of_ne hwx]; exact hw'
        · by_cases hcx' : c = x
          · subst hcx'; exact Or.inl hx0
          · rwa [Function.update_of_ne hcx'] at hc
      · by_cases hcx' : c = x
        · subst hcx'
          refine ⟨d, w, Or.inl ?_, Or.inl ((zR w).2 hw), hs, fun r hr => hall r ?_⟩
          · rw [Function.update_of_ne hdx]; exact (zC d).2 hd
          · rw [Function.update_self] at hr
            have := oldR r
            exact (zR r).1 (by omega)
        · rw [Function.update_of_ne hcx'] at hc ⊢
          obtain ⟨d', w', hd', hw', hs', hall'⟩ := hC c hc
          refine ⟨d', w', ?_, hw', hs', hall'⟩
          by_cases hdx' : d' = x
          · subst hdx'; rw [Function.update_self]; exact Or.inr (oldC c)
          · rw [Function.update_of_ne hdx']; exact hd'
      · by_cases hcx' : c = x
        · subst hcx'; simp only [Function.update_self, Finset.mem_erase, ne_eq, not_true_eq_false,
            false_and, iff_false]; omega
        · rw [Function.update_of_ne hcx', zC c, Finset.mem_erase]; exact ⟨fun h => ⟨hcx', h⟩,
            fun h => h.2⟩
      · have := bR r; dsimp only; omega
      · by_cases hcx' : c = x
        · subst hcx'; rw [Function.update_self]; dsimp only; omega
        · rw [Function.update_of_ne hcx']; have := bC c; dsimp only; omega

/-! ### The certificate and its check -/

/-- A certificate: the elimination times of the row strategies, in order, and those of the column
strategies, in order. -/
private abbrev Certificate := List ℕ × List ℕ

/-- The time `s` is `0` or later than `t`. -/
private def laterB (t s : ℕ) : Bool := decide (s = 0) || decide (t < s)

/-- The check of the times `t` of one player against the times `s` of the other, where the utility
of the strategy `r` of the first player against the strategy `c` of the other is the difference of
the pair `U r c`: every strategy `r` of nonzero time is weakly dominated by a strategy `d` of time
`0` or later than that of `r`, against every strategy of the other player of time `0` or at least
that of `r`, and strictly against a strategy `w` of time `0` or later than that of `r`. -/
private def sideB (U : ℕ → ℕ → ℕ × ℕ) (t s : List ℕ) : Bool :=
  (List.range t.length).all fun r => decide (t.getD r 0 = 0) ||
    (List.range t.length).any fun d => (List.range s.length).any fun w =>
      laterB (t.getD r 0) (t.getD d 0) && laterB (t.getD r 0) (s.getD w 0) &&
      decide ((U r w).1 + (U d w).2 < (U d w).1 + (U r w).2) &&
      (List.range s.length).all fun c =>
        !(decide (s.getD c 0 = 0) || decide (t.getD r 0 ≤ s.getD c 0)) ||
          decide ((U r c).1 + (U d c).2 ≤ (U d c).1 + (U r c).2)

/-- The entry of the table `T` at row `r`, column `c`, zero outside the table. -/
private def cell (T : List (List ((ℕ × ℕ) × (ℕ × ℕ)))) (r c : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (T.getD r []).getD c ((0, 0), (0, 0))

/-- The check of a certificate against a decoded instance. -/
private def check (z : IteratedWeakDominanceInstance × Certificate) : Bool :=
  decide (0 < z.1.1) && decide (0 < z.1.2.1) && decide (z.1.2.2.1.length = z.1.1) &&
    z.1.2.2.1.all (fun row => decide (row.length = z.1.2.1)) &&
    (if z.1.2.2.2.1 = true then decide (z.1.2.2.2.2 < z.1.2.1) else
      decide (z.1.2.2.2.2 < z.1.1)) &&
    decide (z.2.1.length = z.1.1) && decide (z.2.2.length = z.1.2.1) &&
    !decide ((if z.1.2.2.2.1 = true then z.2.2.getD z.1.2.2.2.2 0 else
      z.2.1.getD z.1.2.2.2.2 0) = 0) &&
    sideB (fun r c => (cell z.1.2.2.1 r c).1) z.2.1 z.2.2 &&
    sideB (fun c r => (cell z.1.2.2.1 r c).2) z.2.2 z.2.1

private theorem sideB_iff {m n : ℕ} {U : ℕ → ℕ → ℕ × ℕ} {u : Fin m → Fin n → ℤ} {t s : List ℕ}
    (hU : ∀ r c, u r c = ((U r c).1 : ℤ) - (U r c).2) (ht : t.length = m) (hs : s.length = n) :
    sideB U t s = true ↔ ∀ r : Fin m, t.getD r 0 ≠ 0 → ∃ (d : Fin m) (w : Fin n),
      (t.getD d 0 = 0 ∨ t.getD r 0 < t.getD d 0) ∧ (s.getD w 0 = 0 ∨ t.getD r 0 < s.getD w 0) ∧
        u r w < u d w ∧ ∀ c : Fin n, (s.getD c 0 = 0 ∨ t.getD r 0 ≤ s.getD c 0) →
          u r c ≤ u d c := by
  have hlt (a b c d : ℕ) : (a : ℤ) - b < c - d ↔ a + d < c + b := by omega
  have hle (a b c d : ℕ) : (a : ℤ) - b ≤ c - d ↔ a + d ≤ c + b := by omega
  simp only [sideB, laterB, ht, hs, hU, hlt, hle, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, Fin.forall_iff, Fin.exists_iff]
  grind

private theorem check_iff (i : IteratedWeakDominanceInstance) (c : Certificate) :
    check (i, c) = true ↔ WellFormed i ∧ c.1.length = i.1 ∧ c.2.length = i.2.1 ∧
      (if i.2.2.2.1 then c.2.getD i.2.2.2.2 0 else c.1.getD i.2.2.2.2 0) ≠ 0 ∧
      Timed i (fun r => c.1.getD r 0) (fun k => c.2.getD k 0) := by
  by_cases ht : c.1.length = i.1
  · by_cases hs : c.2.length = i.2.1
    · have h₁ := sideB_iff (U := fun r k => (cell i.2.2.1 r k).1) (u := rowUtility i)
        (fun _ _ => rfl) ht hs
      have h₂ := sideB_iff (U := fun k r => (cell i.2.2.1 r k).2) (u := fun k r => colUtility i r k)
        (fun _ _ => rfl) hs ht
      simp only [check, h₁, h₂, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, WellFormed, Timed]
      split_ifs <;> simp only [decide_eq_true_eq] <;> tauto
    · simp [check, hs]
  · simp [check, ht]

/-- **Soundness.** A passing certificate gives a well-formed instance in which the distinguished
strategy is eliminated by iterated weak dominance. -/
private theorem check_sound {i : IteratedWeakDominanceInstance} {c : Certificate}
    (h : check (i, c) = true) : WellFormed i ∧ IteratedWeakDominanceFeasible i := by
  obtain ⟨hw, -, -, htg, hT⟩ := (check_iff i c).1 h
  obtain ⟨S, hS, hR, hC⟩ := reach_of_timed hT
  refine ⟨hw, S, hS, ?_⟩
  split_ifs at htg ⊢
  · exact fun k hk he => htg (he ▸ hC k hk)
  · exact fun r hr he => htg (he ▸ hR r hr)

/-- **Completeness.** A well-formed instance in which the distinguished strategy is eliminated by
iterated weak dominance passes a certificate whose length is bounded by a quadratic polynomial in
the length of the canonical encoding of the instance. -/
private theorem check_complete {i : IteratedWeakDominanceInstance} (hw : WellFormed i)
    (hf : IteratedWeakDominanceFeasible i) : ∃ c : Certificate, check (i, c) = true ∧
      (bitEncode c).length ≤
        3 * ((bitEncode i).length * (4 * (bitEncode i).length + 1)) + 1 := by
  obtain ⟨S, hS, htarget⟩ := hf
  obtain ⟨tR, tC, hT, zR, zC, bR, bC⟩ := timed_of_reach hS
  refine ⟨(List.ofFn tR, List.ofFn tC), (check_iff _ _).2 ⟨hw, by simp, by simp, ?_, ?_⟩, ?_⟩
  · have hσ := hw.2.2.2.2
    split_ifs at hσ htarget ⊢
    · simpa [hσ, zC] using fun h => htarget ⟨_, hσ⟩ h rfl
    · simpa [hσ, zR] using fun h => htarget ⟨_, hσ⟩ h rfl
  · simpa using hT
  · obtain ⟨m, n, T, p, σ⟩ := i
    obtain ⟨hm, -, hTm, hTn, -⟩ := hw
    dsimp only at tR tC bR bC hm hTm hTn
    set X := (bitEncode ((m, n, T, p, σ) : IteratedWeakDominanceInstance)).length with hX
    simp only [PolyRaw.length_encode_prod] at hX
    have hmX : m ≤ X := by have := PolyRaw.length_le_encode_list T; omega
    have hnX : n ≤ X := by
      have hr := List.getElem_mem (l := T) (n := 0) (by omega)
      have h₁ := PolyRaw.length_encode_mem_le hr
      have h₂ := PolyRaw.length_le_encode_list T[0]
      rw [hTn _ hr] at h₂
      omega
    have hl (k : ℕ) (f : Fin k → ℕ) (hk : k ≤ X) (hf : ∀ j, f j ≤ m + n) :
        (bitEncode (List.ofFn f)).length ≤ X * (4 * X + 1) := by
      refine (PolyRaw.length_encode_list_le _ (2 * X) fun x hx => ?_).trans ?_
      · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        rw [BinaryNatEncoding.length_bitEncode]
        have := size_le_self (f j)
        have := hf j
        omega
      · rw [List.length_ofFn, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hk
    have h₁ := hl m tR hmX fun r => by have := bR r; omega
    have h₂ := hl n tC hnX fun c => by have := bC c; omega
    rw [PolyRaw.length_encode_prod]
    dsimp only
    omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le

/-- The check is polynomial-time on canonical encodings. -/
private theorem polyRaw_check : PolyRaw check := by
  unfold check sideB laterB cell
  fun_prop

/-- **IWD-STRATEGY-ELIMINATION belongs to NP (two players, dominance by pure strategies).** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem iteratedWeakDominance_mem_NP :
    iteratedWeakDominanceDec ∈ Cslib.Complexity.NP := by
  have cN := polyCanonical_nat
  have dN := polyDecodable_nat
  have cU := polyCanonical_prod cN cN
  have dU := polyDecodable_prod dN dN
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ IteratedWeakDominanceFeasible i)
    (polyCanonical_prod cN (polyCanonical_prod cN (polyCanonical_prod (polyCanonical_list
      (polyCanonical_list (polyCanonical_prod cU cU))) (polyCanonical_prod polyCanonical_bool cN))))
    (polyDecodable_prod dN (polyDecodable_prod dN (polyDecodable_prod (polyDecodable_list
      (polyDecodable_list (polyDecodable_prod dU dU))) (polyDecodable_prod polyDecodable_bool dN))))
    (polyCanonical_prod (polyCanonical_list cN) (polyCanonical_list cN))
    (polyDecodable_prod (polyDecodable_list dN) (polyDecodable_list dN))
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (3 * (Polynomial.X * (4 * Polynomial.X + 1)) + 1) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := IteratedWeakDominanceInstance) x <;>
      simp [iteratedWeakDominanceDec, hx]
  · simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.IteratedWeakDominance
