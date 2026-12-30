/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IteratedWeakDominanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# IWD-STRATEGY-ELIMINATION belongs to NP

A certificate for an instance `(m, n, T, p, σ)` gives every strategy an elimination time, `0` for
a strategy that is never eliminated, a dominating strategy of the same player and a strategy of the
other player against which the dominance is strict. The records of the row strategies also hold the
utilities of their rows of the table as signs and magnitudes, so that utilities are compared without
arithmetic, and the records of the column strategies hold their indices. The check `check i c` asks
that the instance is well formed; that the signs and magnitudes are the utilities of the table,
each as a sum of two naturals; that the column records carry the indices `0, …, n - 1`; that the
distinguished strategy has a nonzero time; and that every strategy of nonzero time `t` is weakly
dominated by its dominating strategy, which has time `0` or a time later than `t`, against every
strategy of the other player of time `0` or at least `t`, and strictly against its named strategy
of the other player, which has time `0` or a time later than `t`.

* `check_sound`: eliminating the strategies of time `1`, then those of time `2`, and so on, one at
  a time, is a sequence of weak-dominance eliminations: when a strategy of time `t` is eliminated,
  the remaining strategies of the other player all have time `0` or at least `t`, and its
  dominating strategy and its named strategy are still there (`reach_of_timed`).
* `check_complete`: a sequence of eliminations that eliminates the distinguished strategy gives the
  numbers `1, 2, …` of the eliminations as times (`timed_of_reach`), and the certificate of these
  times has at most `200 (|x| + 1)²` bits on an encoding `x` (`length_certOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck`, which checks those sums (`polyVerify`); `checkRaw_eq`
  relates it to `check`.
* `iteratedWeakDominance_mem_NP`: IWD-STRATEGY-ELIMINATION belongs to NP.

`decodeNat_eq_of_decode`, `size_decodeNat_le`, `verify` and its three decoding lemmas
`verify_of_decode`, `verify_of_decode_none_left` and `verify_of_decode_none_right` are copied, for
this module's types, from the private declarations of the same names in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and `polyVerify` and the proof of
`iteratedWeakDominance_mem_NP` are adapted from its `polyVerify` and
`conjunctiveBooleanQuery_mem_NP`. `addOk`, `addOk_eq` and `polyAddOk` follow the SUBSET-SUM guard
`guardSS`, `guard`, `guard_iff` and `polyGuard` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IteratedWeakDominance

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory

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

/-- An integer as a sign and a magnitude: `(true, v)` stands for `v` and `(false, v)` for `-v`. -/
private abbrev Util := Bool × ℕ

/-- The integer that a sign and a magnitude stand for. -/
private def zval (u : Util) : ℤ := if u.1 then (u.2 : ℤ) else -(u.2 : ℤ)

/-- The two utilities of a table entry, each as a sign and a magnitude. -/
private abbrev Canon := Util × Util

/-- The record of a row strategy: its elimination time (`0` for never), a dominating row strategy, a
column strategy against which the dominance is strict, and the utilities of its row of the table as
signs and magnitudes. -/
private abbrev RowRec := (ℕ × ℕ × ℕ) × List Canon

/-- The record of a column strategy: its index, its elimination time (`0` for never), a dominating
column strategy and a row strategy against which the dominance is strict. -/
private abbrev ColRec := ℕ × ℕ × ℕ × ℕ

/-- A certificate: the records of the row strategies, in order, and those of the column strategies,
in order. -/
private abbrev Certificate := List RowRec × List ColRec

/-- The record of the row strategy `j`, with time `0` and no entries past the end. -/
private def rowAt (rows : List RowRec) (j : ℕ) : RowRec := rows.getD j ((0, 0, 0), [])

/-- The record of the column strategy `j`, with time `0` past the end. -/
private def colAt (cols : List ColRec) (j : ℕ) : ColRec := cols.getD j (0, 0, 0, 0)

/-- The entry `j` of a row of signs and magnitudes, `0` past the end. -/
private def canonAt (cs : List Canon) (j : ℕ) : Canon := cs.getD j ((false, 0), (false, 0))

/-- The sign and the magnitude `u` stand for `p - q`, where `pq = (p, q)`: `v + q = p` for
`u = (true, v)`, and `v + p = q` for `u = (false, v)`. -/
private def utilOk (pq : ℕ × ℕ) (u : Util) : Bool :=
  if u.1 then decide (u.2 + pq.2 = pq.1) else decide (u.2 + pq.1 = pq.2)

/-- Both utilities of a table entry are those that the signs and magnitudes stand for. -/
private def entryOk (e : (ℕ × ℕ) × (ℕ × ℕ)) (ce : Canon) : Bool :=
  utilOk e.1 ce.1 && utilOk e.2 ce.2

/-- The time `s` is `0` or later than `t`. -/
private def laterB (t s : ℕ) : Bool := decide (s = 0) || decide (t < s)

/-- The time `s` is `0` or not earlier than `t`. -/
private def curB (t s : ℕ) : Bool := decide (s = 0) || !decide (s < t)

/-- The well-formedness of an instance, as a test. -/
private def wfB (i : IteratedWeakDominanceInstance) : Bool :=
  !decide (i.1 = 0) && !decide (i.2.1 = 0) && decide (i.2.2.1.length = i.1) &&
    i.2.2.1.all (fun row => decide (row.length = i.2.1)) &&
    (if i.2.2.2.1 then decide (i.2.2.2.2 < i.2.1) else decide (i.2.2.2.2 < i.1))

/-- There is one row record per row of the table `T`, and its signs and magnitudes are the utilities
of that row. -/
private def canonOk (T : List (List ((ℕ × ℕ) × (ℕ × ℕ)))) (rows : List RowRec) : Bool :=
  decide (T.length = rows.length) && (T.zip rows).all fun p =>
    decide (p.1.length = p.2.2.length) && (p.1.zip p.2.2).all fun q => entryOk q.1 q.2

/-- The column records carry the indices `0, 1, …`, and the next index after the last is `n`. -/
private def chainOk (n : ℕ) (cols : List ColRec) : Bool :=
  -- The length conjunct holds exactly when `cols` is nonempty; it gives the check the form of
  -- `all2_decode`, which the raw check's loop over consecutive records is read with.
  decide ((colAt cols 0).1 = 0) && (decide (cols.length = (cols.tail ++ [(n, 0, 0, 0)]).length) &&
    (cols.zip (cols.tail ++ [(n, 0, 0, 0)])).all fun p => decide (p.1.1 + 1 = p.2.1))

/-- The distinguished strategy has a nonzero elimination time. -/
private def targetOk (i : IteratedWeakDominanceInstance) (c : Certificate) : Bool :=
  if i.2.2.2.1 then !decide ((colAt c.2 i.2.2.2.2).2.1 = 0)
  else !decide ((rowAt c.1 i.2.2.2.2).1.1 = 0)

/-- A row record of nonzero time `t` names a row strategy of time `0` or later than `t` that weakly
dominates its row, against every column strategy of time `0` or at least `t`, and strictly against
a column strategy of time `0` or later than `t`. -/
private def rowOk (rows : List RowRec) (cols : List ColRec) (rr : RowRec) : Bool :=
  decide (rr.1.1 = 0) ||
    (decide (rr.1.2.1 < rows.length) && laterB rr.1.1 (rowAt rows rr.1.2.1).1.1 &&
      decide (rr.1.2.2 < cols.length) && laterB rr.1.1 (colAt cols rr.1.2.2).2.1 &&
      decide (zval (canonAt rr.2 rr.1.2.2).1 <
        zval (canonAt (rowAt rows rr.1.2.1).2 rr.1.2.2).1) &&
      cols.all fun cr => !curB rr.1.1 cr.2.1 ||
        decide (zval (canonAt rr.2 cr.1).1 ≤ zval (canonAt (rowAt rows rr.1.2.1).2 cr.1).1))

/-- A column record of nonzero time `t` names a column strategy of time `0` or later than `t` that
weakly dominates its column, against every row strategy of time `0` or at least `t`, and strictly
against a row strategy of time `0` or later than `t`. -/
private def colOk (rows : List RowRec) (cols : List ColRec) (cr : ColRec) : Bool :=
  decide (cr.2.1 = 0) ||
    (decide (cr.2.2.1 < cols.length) && laterB cr.2.1 (colAt cols cr.2.2.1).2.1 &&
      decide (cr.2.2.2 < rows.length) && laterB cr.2.1 (rowAt rows cr.2.2.2).1.1 &&
      decide (zval (canonAt (rowAt rows cr.2.2.2).2 cr.1).2 <
        zval (canonAt (rowAt rows cr.2.2.2).2 cr.2.2.1).2) &&
      rows.all fun rr => !curB cr.2.1 rr.1.1 ||
        decide (zval (canonAt rr.2 cr.1).2 ≤ zval (canonAt rr.2 cr.2.2.1).2))

/-- The check of a certificate against a decoded instance. -/
private def check (i : IteratedWeakDominanceInstance) (c : Certificate) : Bool :=
  wfB i && canonOk i.2.2.1 c.1 && chainOk i.2.1 c.2 && targetOk i c &&
    c.1.all (rowOk c.1 c.2) && c.2.all (colOk c.1 c.2)

/-! ### Facts about the check -/

private theorem wfB_iff (i : IteratedWeakDominanceInstance) : wfB i = true ↔ WellFormed i := by
  obtain ⟨m, n, T, p, σ⟩ := i
  cases p <;> simp [wfB, WellFormed, Nat.pos_iff_ne_zero, and_assoc]

private theorem zip_all_get {α β : Type} {l₁ : List α} {l₂ : List β} {f : α × β → Bool}
    (h : (l₁.zip l₂).all f = true) {k : ℕ} (h₁ : k < l₁.length) (h₂ : k < l₂.length) :
    f (l₁[k], l₂[k]) = true := by
  rw [List.all_eq_true] at h
  apply h
  have := List.getElem_mem (l := l₁.zip l₂) (n := k) (by simp [h₁, h₂])
  simpa [List.getElem_zip] using this

private theorem zip_all_of_get {α β : Type} {l₁ : List α} {l₂ : List β} {f : α × β → Bool}
    (h : ∀ k (h₁ : k < l₁.length) (h₂ : k < l₂.length), f (l₁[k], l₂[k]) = true) :
    (l₁.zip l₂).all f = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zip, lt_min_iff] at hk
  rw [List.getElem_zip]
  exact h k hk.1 hk.2

private theorem zval_of_utilOk {pq : ℕ × ℕ} {u : Util} (h : utilOk pq u = true) :
    zval u = (pq.1 : ℤ) - pq.2 := by
  obtain ⟨s, v⟩ := u
  cases s <;> simp only [utilOk, zval, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    omega

private theorem entry_eq {i : IteratedWeakDominanceInstance} {r : Fin i.1} {c : Fin i.2.1}
    (h₁ : (r : ℕ) < i.2.2.1.length) (h₂ : (c : ℕ) < (i.2.2.1[(r : ℕ)]).length) :
    entry i r c = i.2.2.1[(r : ℕ)][(c : ℕ)] := by
  rw [entry, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]

-- Under the check of the signs and magnitudes, those of the row records are the utilities.
private theorem utility_eq {i : IteratedWeakDominanceInstance} {rows : List RowRec}
    (hc : canonOk i.2.2.1 rows = true) (hw : WellFormed i) (r : Fin i.1) (c : Fin i.2.1) :
    zval (canonAt (rowAt rows r).2 c).1 = rowUtility i r c ∧
      zval (canonAt (rowAt rows r).2 c).2 = colUtility i r c := by
  obtain ⟨-, -, hTm, hTn, -⟩ := hw
  simp only [canonOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hlen, hall⟩ := hc
  have hr1 : (r : ℕ) < i.2.2.1.length := by rw [hTm]; exact r.isLt
  have hr2 : (r : ℕ) < rows.length := by rw [← hlen]; exact hr1
  have hrow := zip_all_get hall hr1 hr2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hl, hent⟩ := hrow
  have hc1 : (c : ℕ) < (i.2.2.1[(r : ℕ)]).length := by
    rw [hTn _ (List.getElem_mem hr1)]; exact c.isLt
  have hc2 : (c : ℕ) < (rows[(r : ℕ)]).2.length := by rw [← hl]; exact hc1
  have he := zip_all_get hent hc1 hc2
  simp only [entryOk, Bool.and_eq_true] at he
  rw [rowAt, canonAt, List.getD_eq_getElem _ _ hr2, List.getD_eq_getElem _ _ hc2]
  exact ⟨by rw [zval_of_utilOk he.1, rowUtility, entry_eq hr1 hc1],
    by rw [zval_of_utilOk he.2, colUtility, entry_eq hr1 hc1]⟩

private theorem chain_aux (s : ColRec) : ∀ (l : List ColRec) (a : ℕ), l ≠ [] →
    (l.headD (0, 0, 0, 0)).1 = a →
    (l.zip (l.tail ++ [s])).all (fun p => decide (p.1.1 + 1 = p.2.1)) = true →
    (∀ k (hk : k < l.length), (l[k]).1 = a + k) ∧ s.1 = a + l.length
  | [], _, h, _, _ => absurd rfl h
  | [x], a, _, hx, h => by
    simp only [List.headD_cons] at hx
    simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
      List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at h
    refine ⟨fun k hk => ?_, by simp; omega⟩
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hk
    subst hk
    simpa using hx
  | x :: y :: l, a, _, hx, h => by
    simp only [List.headD_cons] at hx
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hxy, hrest⟩ := h
    obtain ⟨ih₁, ih₂⟩ := chain_aux s (y :: l) (a + 1) (by simp) (by simp; omega)
      (by simpa using hrest)
    refine ⟨fun k hk => ?_, by simp only [List.length_cons] at ih₂ ⊢; omega⟩
    cases k with
    | zero => simpa using hx
    | succ k =>
      have := ih₁ k (by simp only [List.length_cons] at hk ⊢; omega)
      simp only [List.getElem_cons_succ] at this ⊢
      omega

-- The chain check: the column records carry the indices `0, …, n - 1`.
private theorem chain_facts {n : ℕ} {cols : List ColRec} (h : chainOk n cols = true) :
    cols.length = n ∧ ∀ k (hk : k < cols.length), (cols[k]).1 = k := by
  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, hlen, hall⟩ := h
  have hne : cols ≠ [] := by
    rintro rfl
    simp at hlen
  have h0' : (cols.headD (0, 0, 0, 0)).1 = 0 := by
    cases cols with
    | nil => exact absurd rfl hne
    | cons x l => simpa [colAt] using h0
  obtain ⟨hk, hs⟩ := chain_aux (n, 0, 0, 0) cols 0 hne h0' hall
  exact ⟨by simp only at hs; omega, fun k hk' => by simpa using hk k hk'⟩

private theorem laterB_iff (t s : ℕ) : laterB t s = true ↔ (s = 0 ∨ t < s) := by
  simp [laterB]

private theorem curB_iff (t s : ℕ) : curB t s = true ↔ (s = 0 ∨ t ≤ s) := by
  simp only [curB, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt]

/-! ### Soundness -/

/-- **Soundness.** A passing certificate gives a well-formed instance in which the distinguished
strategy is eliminated by iterated weak dominance. -/
private theorem check_sound {i : IteratedWeakDominanceInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ IteratedWeakDominanceFeasible i := by
  obtain ⟨rows, cols⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hwf, hcan⟩, hch⟩, htg⟩, hrows⟩, hcols⟩ := h
  have hw : WellFormed i := (wfB_iff i).1 hwf
  have hrl : rows.length = i.1 := by
    have h' := hcan
    simp only [canonOk, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1.symm.trans hw.2.2.1
  obtain ⟨hcl, hidx⟩ := chain_facts hch
  have hU := utility_eq hcan hw
  have hR (r : Fin i.1) : (r : ℕ) < rows.length := by rw [hrl]; exact r.isLt
  have hC (c : Fin i.2.1) : (c : ℕ) < cols.length := by rw [hcl]; exact c.isLt
  have hrowAt (r : Fin i.1) : rowAt rows r = rows[(r : ℕ)]'(hR r) :=
    List.getD_eq_getElem _ _ _
  have hcolAt (c : Fin i.2.1) : colAt cols c = cols[(c : ℕ)]'(hC c) :=
    List.getD_eq_getElem _ _ _
  have hT : Timed i (fun r => (rowAt rows r).1.1) (fun c => (colAt cols c).2.1) := by
    constructor
    · intro r hr
      have hok := hrows _ (List.getElem_mem (hR r))
      rw [← hrowAt] at hok
      simp only [rowOk, laterB_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hok
      rcases hok with h0 | ⟨⟨⟨⟨⟨hd, hdl⟩, hwl⟩, hwt⟩, hs⟩, hall⟩
      · exact absurd h0 hr
      have hd' : _ < i.1 := hrl ▸ hd
      have hwl' : _ < i.2.1 := hcl ▸ hwl
      refine ⟨⟨_, hd'⟩, ⟨_, hwl'⟩, hdl, hwt, ?_, fun c hc => ?_⟩
      · have h₁ := (hU r ⟨_, hwl'⟩).1
        have h₂ := (hU ⟨_, hd'⟩ ⟨_, hwl'⟩).1
        simp only at h₁ h₂
        rw [← h₁, ← h₂]
        exact hs
      · have hc' := hall _ (List.getElem_mem (l := cols) (hC c))
        rw [hidx _ (hC c), ← hcolAt] at hc'
        have hcur : curB (rowAt rows r).1.1 (colAt cols c).2.1 = true := (curB_iff _ _).2 hc
        rw [hcur, Bool.not_true] at hc'
        simp only [Bool.false_eq_true, false_or] at hc'
        have h₁ := (hU r c).1
        have h₂ := (hU ⟨_, hd'⟩ c).1
        simp only at h₁ h₂
        rw [← h₁, ← h₂]
        exact hc'
    · intro c hc
      have hok := hcols _ (List.getElem_mem (l := cols) (hC c))
      have hcc := hidx _ (hC c)
      rw [← hcolAt] at hok hcc
      simp only [colOk, laterB_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hok
      rw [hcc] at hok
      rcases hok with h0 | ⟨⟨⟨⟨⟨hd, hdl⟩, hwl⟩, hwt⟩, hs⟩, hall⟩
      · exact absurd h0 hc
      have hd' : _ < i.2.1 := hcl ▸ hd
      have hwl' : _ < i.1 := hrl ▸ hwl
      refine ⟨⟨_, hd'⟩, ⟨_, hwl'⟩, hdl, hwt, ?_, fun r hr => ?_⟩
      · have h₁ := (hU ⟨_, hwl'⟩ c).2
        have h₂ := (hU ⟨_, hwl'⟩ ⟨_, hd'⟩).2
        simp only at h₁ h₂
        rw [← h₁, ← h₂]
        exact hs
      · have hr' := hall _ (List.getElem_mem (l := rows) (hR r))
        rw [← hrowAt] at hr'
        have hcur : curB (colAt cols c).2.1 (rowAt rows r).1.1 = true := (curB_iff _ _).2 hr
        rw [hcur, Bool.not_true] at hr'
        simp only [Bool.false_eq_true, false_or] at hr'
        have h₁ := (hU r c).2
        have h₂ := (hU r ⟨_, hd'⟩).2
        simp only at h₁ h₂
        rw [← h₁, ← h₂]
        exact hr'
  obtain ⟨S, hS, hSR, hSC⟩ := reach_of_timed hT
  refine ⟨hw, S, hS, ?_⟩
  simp only [targetOk] at htg
  split_ifs at htg ⊢ with hp
  · intro c hc he
    have := hSC c hc
    rw [he] at this
    simp [this] at htg
  · intro r hr he
    have := hSR r hr
    rw [he] at this
    simp [this] at htg

/-! ### Completeness -/

/-- The sign and the magnitude of `p - q` for `pq = (p, q)`. -/
private def utilOf (pq : ℕ × ℕ) : Util :=
  if pq.2 ≤ pq.1 then (true, pq.1 - pq.2) else (false, pq.2 - pq.1)

/-- The signs and magnitudes of both utilities of a table entry. -/
private def canonOf (e : (ℕ × ℕ) × (ℕ × ℕ)) : Canon := (utilOf e.1, utilOf e.2)

private theorem utilOk_utilOf (pq : ℕ × ℕ) : utilOk pq (utilOf pq) = true := by
  obtain ⟨p, q⟩ := pq
  unfold utilOk utilOf
  by_cases h : q ≤ p
  · simp only [h, ↓reduceIte, decide_eq_true_eq]; omega
  · simp only [h, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]; omega

/-- The certificate of elimination times `tR`, `tC`, dominating strategies `dR`, `dC` and strict
witnesses `wR`, `wC`. -/
private def certOf (i : IteratedWeakDominanceInstance) (tR dR wR tC dC wC : ℕ → ℕ) :
    Certificate :=
  ((List.range i.1).map fun r => ((tR r, dR r, wR r), (i.2.2.1.getD r []).map canonOf),
    (List.range i.2.1).map fun c => (c, tC c, dC c, wC c))

private theorem rowAt_certOf (i : IteratedWeakDominanceInstance) (tR dR wR tC dC wC : ℕ → ℕ)
    {r : ℕ} (hr : r < i.1) :
    rowAt (certOf i tR dR wR tC dC wC).1 r =
      ((tR r, dR r, wR r), (i.2.2.1.getD r []).map canonOf) := by
  rw [rowAt, certOf, List.getD_eq_getElem _ _ (by simpa using hr)]
  simp

private theorem colAt_certOf (i : IteratedWeakDominanceInstance) (tR dR wR tC dC wC : ℕ → ℕ)
    {c : ℕ} (hc : c < i.2.1) :
    colAt (certOf i tR dR wR tC dC wC).2 c = (c, tC c, dC c, wC c) := by
  rw [colAt, certOf, List.getD_eq_getElem _ _ (by simpa using hc)]
  simp

private theorem utility_canonOf {i : IteratedWeakDominanceInstance} (hw : WellFormed i)
    (r : Fin i.1) (c : Fin i.2.1) :
    zval (canonAt ((i.2.2.1.getD r []).map canonOf) c).1 = rowUtility i r c ∧
      zval (canonAt ((i.2.2.1.getD r []).map canonOf) c).2 = colUtility i r c := by
  obtain ⟨-, -, hTm, hTn, -⟩ := hw
  have hr1 : (r : ℕ) < i.2.2.1.length := by rw [hTm]; exact r.isLt
  have hc1 : (c : ℕ) < (i.2.2.1[(r : ℕ)]).length := by
    rw [hTn _ (List.getElem_mem hr1)]; exact c.isLt
  rw [List.getD_eq_getElem _ _ hr1, canonAt, List.getD_eq_getElem _ _ (by simpa using hc1),
    List.getElem_map]
  simp only [canonOf]
  exact ⟨by rw [zval_of_utilOk (utilOk_utilOf _), rowUtility, entry_eq hr1 hc1],
    by rw [zval_of_utilOk (utilOk_utilOf _), colUtility, entry_eq hr1 hc1]⟩

/-- **Completeness.** A well-formed instance in which the distinguished strategy is eliminated by
iterated weak dominance passes the certificate of a sequence of eliminations, whose times are at
most the number of strategies. -/
private theorem check_complete {i : IteratedWeakDominanceInstance} (hw : WellFormed i)
    (hf : IteratedWeakDominanceFeasible i) :
    ∃ tR dR wR tC dC wC : ℕ → ℕ, (∀ r, tR r ≤ i.1 + i.2.1) ∧ (∀ r, dR r < i.1) ∧
      (∀ r, wR r < i.2.1) ∧ (∀ c, tC c ≤ i.1 + i.2.1) ∧ (∀ c, dC c < i.2.1) ∧
      (∀ c, wC c < i.1) ∧ check i (certOf i tR dR wR tC dC wC) = true := by
  obtain ⟨S, hS, htarget⟩ := hf
  obtain ⟨tR, tC, ⟨hR, hC⟩, zR, zC, bR, bC⟩ := timed_of_reach hS
  have hm := hw.1
  have hn := hw.2.1
  have : Nonempty (Fin i.1) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin i.2.1) := ⟨⟨0, hn⟩⟩
  choose! dR wR hRw using hR
  choose! dC wC hCw using hC
  let tR' : ℕ → ℕ := fun k => if h : k < i.1 then tR ⟨k, h⟩ else 0
  let dR' : ℕ → ℕ := fun k => if h : k < i.1 then (dR ⟨k, h⟩ : ℕ) else 0
  let wR' : ℕ → ℕ := fun k => if h : k < i.1 then (wR ⟨k, h⟩ : ℕ) else 0
  let tC' : ℕ → ℕ := fun k => if h : k < i.2.1 then tC ⟨k, h⟩ else 0
  let dC' : ℕ → ℕ := fun k => if h : k < i.2.1 then (dC ⟨k, h⟩ : ℕ) else 0
  let wC' : ℕ → ℕ := fun k => if h : k < i.2.1 then (wC ⟨k, h⟩ : ℕ) else 0
  have etR (r : Fin i.1) : tR' r = tR r := by simp [tR']
  have edR (r : Fin i.1) : dR' r = dR r := by simp [dR']
  have ewR (r : Fin i.1) : wR' r = wR r := by simp [wR']
  have etC (c : Fin i.2.1) : tC' c = tC c := by simp [tC']
  have edC (c : Fin i.2.1) : dC' c = dC c := by simp [dC']
  have ewC (c : Fin i.2.1) : wC' c = wC c := by simp [wC']
  refine ⟨tR', dR', wR', tC', dC', wC', fun r => ?_, fun r => ?_, fun r => ?_, fun c => ?_,
    fun c => ?_, fun c => ?_, ?_⟩
  · simp only [tR']; split_ifs with h
    · have := bR ⟨r, h⟩; omega
    · omega
  · simp only [dR']; split_ifs <;> simp [hm]
  · simp only [wR']; split_ifs <;> simp [hn]
  · simp only [tC']; split_ifs with h
    · have := bC ⟨c, h⟩; omega
    · omega
  · simp only [dC']; split_ifs <;> simp [hn]
  · simp only [wC']; split_ifs <;> simp [hm]
  set cert := certOf i tR' dR' wR' tC' dC' wC' with hcert
  have hrl : cert.1.length = i.1 := by simp [cert, certOf]
  have hcl : cert.2.length = i.2.1 := by simp [cert, certOf]
  have hrowAt (r : Fin i.1) : rowAt cert.1 r =
      ((tR r, (dR r : ℕ), (wR r : ℕ)), (i.2.2.1.getD r []).map canonOf) := by
    rw [rowAt_certOf _ _ _ _ _ _ _ r.isLt, etR, edR, ewR]
  have hcolAt (c : Fin i.2.1) : colAt cert.2 c = ((c : ℕ), tC c, (dC c : ℕ), (wC c : ℕ)) := by
    rw [colAt_certOf _ _ _ _ _ _ _ c.isLt, etC, edC, ewC]
  have hmemR : ∀ rr ∈ cert.1, ∃ r : Fin i.1, rr = rowAt cert.1 r := by
    intro rr hrr
    simp only [cert, certOf, List.mem_map, List.mem_range] at hrr
    obtain ⟨k, hk, rfl⟩ := hrr
    exact ⟨⟨k, hk⟩, (rowAt_certOf _ _ _ _ _ _ _ hk).symm⟩
  have hmemC : ∀ cr ∈ cert.2, ∃ c : Fin i.2.1, cr = colAt cert.2 c := by
    intro cr hcr
    simp only [cert, certOf, List.mem_map, List.mem_range] at hcr
    obtain ⟨k, hk, rfl⟩ := hcr
    exact ⟨⟨k, hk⟩, (colAt_certOf _ _ _ _ _ _ _ hk).symm⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨(wfB_iff i).2 hw, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the signs and magnitudes
    simp only [canonOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hrl.symm ▸ hw.2.2.1, zip_all_of_get fun k h₁ h₂ => ?_⟩
    have hrk : cert.1[k] = ((tR' k, dR' k, wR' k), (i.2.2.1.getD k []).map canonOf) := by
      simp [cert, certOf]
    rw [hrk, List.getD_eq_getElem _ _ h₁]
    simp only [List.length_map, decide_true, Bool.true_and]
    exact zip_all_of_get fun j _ _ => by
      simp only [List.getElem_map, entryOk, utilOk_utilOf, canonOf, Bool.and_self]
  · -- the indices of the column records
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [colAt_certOf _ _ _ _ _ _ _ hn], by simp [hcl]; omega,
      zip_all_of_get fun k h₁ h₂ => ?_⟩
    have hk : k < i.2.1 := hcl ▸ h₁
    have e₁ : cert.2[k] = (k, tC' k, dC' k, wC' k) := by simp [cert, certOf]
    rw [e₁, decide_eq_true_eq]
    by_cases hk' : k + 1 < i.2.1
    · rw [List.getElem_append_left (by simp [hcl]; omega), List.getElem_tail]
      simp [cert, certOf]
    · rw [List.getElem_append_right (by simp [hcl]; omega)]
      simp only [List.length_tail, hcl, List.getElem_singleton]
      omega
  · -- the distinguished strategy
    obtain ⟨-, -, -, -, hσ⟩ := hw
    simp only [targetOk]
    split_ifs at hσ htarget ⊢ with hp
    · rw [hcolAt ⟨_, hσ⟩]
      have h0 : tC ⟨_, hσ⟩ ≠ 0 := fun h => htarget _ ((zC _).1 h) rfl
      simpa using h0
    · rw [hrowAt ⟨_, hσ⟩]
      have h0 : tR ⟨_, hσ⟩ ≠ 0 := fun h => htarget _ ((zR _).1 h) rfl
      simpa using h0
  · -- the row records
    intro rr hrr
    obtain ⟨r, rfl⟩ := hmemR rr hrr
    rw [hrowAt]
    simp only [rowOk, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, laterB_iff,
      List.all_eq_true]
    by_cases h0 : tR r = 0
    · exact Or.inl h0
    obtain ⟨hd, hwt, hs, hall⟩ := hRw r h0
    refine Or.inr ⟨⟨⟨⟨⟨by simp [hrl], ?_⟩, by simp [hcl]⟩, ?_⟩, ?_⟩, fun cr hcr => ?_⟩
    · rw [hrowAt (dR r)]; exact hd
    · rw [hcolAt (wR r)]; exact hwt
    · rw [hrowAt (dR r), (utility_canonOf hw r (wR r)).1, (utility_canonOf hw (dR r) (wR r)).1]
      exact hs
    · obtain ⟨c, rfl⟩ := hmemC cr hcr
      rw [hcolAt]
      simp only [Bool.not_eq_true']
      by_cases hcur : curB (tR r) (tC c) = true
      · right
        rw [hrowAt (dR r), (utility_canonOf hw r c).1, (utility_canonOf hw (dR r) c).1]
        exact hall c ((curB_iff _ _).1 hcur)
      · left; simpa using hcur
  · -- the column records
    intro cr hcr
    obtain ⟨c, rfl⟩ := hmemC cr hcr
    rw [hcolAt]
    simp only [colOk, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, laterB_iff,
      List.all_eq_true]
    by_cases h0 : tC c = 0
    · exact Or.inl h0
    obtain ⟨hd, hwt, hs, hall⟩ := hCw c h0
    refine Or.inr ⟨⟨⟨⟨⟨by simp [hcl], ?_⟩, by simp [hrl]⟩, ?_⟩, ?_⟩, fun rr hrr => ?_⟩
    · rw [hcolAt (dC c)]; exact hd
    · rw [hrowAt (wC c)]; exact hwt
    · rw [hrowAt (wC c), (utility_canonOf hw (wC c) c).2, (utility_canonOf hw (wC c) (dC c)).2]
      exact hs
    · obtain ⟨r, rfl⟩ := hmemR rr hrr
      rw [hrowAt]
      simp only [Bool.not_eq_true']
      by_cases hcur : curB (tC c) (tR r) = true
      · right
        rw [(utility_canonOf hw r c).2, (utility_canonOf hw r (dC c)).2]
        exact hall r ((curB_iff _ _).1 hcur)
      · left; simpa using hcur

/-! ### Sums of naturals, decided by the SUBSET-SUM verifier -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair polyAppend polyDelimit)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- `a + b = c` on the binary payloads `a`, `b`, `c`, decided by the SUBSET-SUM verifier on the
instance with the numbers `a`, `b` and the target `c`, both numbers chosen. -/
private def addOk (a b c : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)))
    [true, true]

private theorem addOk_eq (a b c : List Bool) :
    addOk a b c = decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)) =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]
  have hp := Cslib.Complexity.SSVerifierSum.pick_all [decodeNat a, decodeNat b] 2 (by simp)
  rw [Bool.eq_iff_iff, addOk, he, show [true, true] = List.replicate 2 true from rfl,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode, hp, decide_eq_true_eq]
  simp

private theorem polyAddOk {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) : IsPolyTime fun s => addOk (a s) (b s) (c s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hx : IsPolyTime fun s => delimit (normalizeNat (c s)) ++
      (delimit (normalizeNat (a s)) ++ delimit (normalizeNat (b s))) :=
    polyAppend ((hc.comp hn).comp polyDelimit)
      (polyAppend ((ha.comp hn).comp polyDelimit) ((hb.comp hn).comp polyDelimit))
  exact (polyPair hx (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

/-! ### The check on raw bit strings -/

-- The fields of an encoded instance `(m, n, T, p, σ)`: the payloads of `m`, `n`, `T` and `p`, and
-- the bits of `σ`.
private def mB (x : List Bool) : List Bool := firstFrame x

private def nB (x : List Bool) : List Bool := firstFrame (afterFrame x)

private def tB (x : List Bool) : List Bool := firstFrame (afterFrame (afterFrame x))

private def pB (x : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame x)))

private def sB (x : List Bool) : List Bool := afterFrame (afterFrame (afterFrame (afterFrame x)))

-- The fields of a row record and of a column record.
private def rTime (rec : List Bool) : List Bool := firstFrame (firstFrame rec)

private def rDom (rec : List Bool) : List Bool := firstFrame (afterFrame (firstFrame rec))

private def rWit (rec : List Bool) : List Bool := afterFrame (afterFrame (firstFrame rec))

private def rCanon (rec : List Bool) : List Bool := afterFrame rec

private def cIdx (rec : List Bool) : List Bool := firstFrame rec

private def cTime (rec : List Bool) : List Bool := firstFrame (afterFrame rec)

private def cDom (rec : List Bool) : List Bool := firstFrame (afterFrame (afterFrame rec))

private def cWit (rec : List Bool) : List Bool := afterFrame (afterFrame (afterFrame rec))

/-- The sign and the magnitude read from a raw pair, `(false, 0)` when the bits are missing. -/
private def utilVal (u : List Bool) : Util := ((firstFrame u).headD false, decodeNat (afterFrame u))

/-- The comparison of two signed magnitudes, by cases on the signs. -/
private def zleR (u v : List Bool) : Bool :=
  if (firstFrame u).headD false then
    (if (firstFrame v).headD false then
      !decide (decodeNat (afterFrame v) < decodeNat (afterFrame u))
    else (afterFrame u).isEmpty && (afterFrame v).isEmpty)
  else
    (if (firstFrame v).headD false then true
    else !decide (decodeNat (afterFrame u) < decodeNat (afterFrame v)))

-- A time `s` that is empty (`0`) or later than `t`.
private def laterR (t s : List Bool) : Bool := s.isEmpty || decide (decodeNat t < decodeNat s)

-- A time `s` that is empty (`0`) or not earlier than `t`.
private def curR (t s : List Bool) : Bool := s.isEmpty || !decide (decodeNat s < decodeNat t)

-- A signed magnitude `u` against the raw pair `pq`.
private def utilR (pq u : List Bool) : Bool :=
  if (firstFrame u).headD false then addOk (afterFrame u) (afterFrame pq) (firstFrame pq)
  else addOk (afterFrame u) (firstFrame pq) (afterFrame pq)

-- A table entry `e` against the signed magnitudes `ce`.
private def entryR (_c e ce : List Bool) : Bool :=
  utilR (firstFrame e) (firstFrame ce) && utilR (afterFrame e) (afterFrame ce)

-- A row of the table against a row record.
private def canonRowR (_c row rec : List Bool) : Bool := all2 entryR [] row (rCanon rec)

-- Consecutive column records, or the last one and the end marker.
private def succR (_c a b : List Bool) : Bool := addOk (cIdx a) [true] (cIdx b)

-- A row of the table has `n` entries, where `nb` holds `n`.
private def rowLenR (nb row : List Bool) : Bool := frameCountEq nb row

/-- The end marker of the column records: a record with index `n`. -/
private def endB (nb : List Bool) : List Bool :=
  delimit (normalizeNat nb) ++ (delimit [] ++ (delimit [] ++ []))

private def wfR (x : List Bool) : Bool :=
  !(mB x).isEmpty && !(nB x).isEmpty && frameCountEq (mB x) (tB x) && allF rowLenR (nB x) (tB x) &&
    (if (pB x).headD false then decide (decodeNat (sB x) < decodeNat (nB x))
    else decide (decodeNat (sB x) < decodeNat (mB x)))

private def chainR (x w : List Bool) : Bool :=
  (cIdx (frameAt [] (afterFrame w))).isEmpty &&
    all2 succR [] (afterFrame w) (afterFrame (afterFrame w) ++ delimit (endB (nB x)))

private def targetR (x w : List Bool) : Bool :=
  if (pB x).headD false then !(cTime (frameAt (sB x) (afterFrame w))).isEmpty
  else !(rTime (frameAt (sB x) (firstFrame w))).isEmpty

-- A column record against the row record of the context `delimit w ++ rec`.
private def rowInnerR (ctx cr : List Bool) : Bool :=
  !curR (rTime (afterFrame ctx)) (cTime cr) ||
    zleR (firstFrame (frameAt (cIdx cr) (rCanon (afterFrame ctx))))
      (firstFrame (frameAt (cIdx cr) (rCanon (frameAt (rDom (afterFrame ctx))
        (firstFrame (firstFrame ctx))))))

-- A row record, with the certificate `w` as context.
private def rowR (w rec : List Bool) : Bool :=
  (rTime rec).isEmpty ||
    (frameLt (rDom rec) (firstFrame w) &&
      laterR (rTime rec) (rTime (frameAt (rDom rec) (firstFrame w))) &&
      frameLt (rWit rec) (afterFrame w) &&
      laterR (rTime rec) (cTime (frameAt (rWit rec) (afterFrame w))) &&
      !zleR (firstFrame (frameAt (rWit rec) (rCanon (frameAt (rDom rec) (firstFrame w)))))
        (firstFrame (frameAt (rWit rec) (rCanon rec))) &&
      allF rowInnerR (delimit w ++ rec) (afterFrame w))

-- A row record against the column record of the context `delimit w ++ rec`.
private def colInnerR (ctx rr : List Bool) : Bool :=
  !curR (cTime (afterFrame ctx)) (rTime rr) ||
    zleR (afterFrame (frameAt (cIdx (afterFrame ctx)) (rCanon rr)))
      (afterFrame (frameAt (cDom (afterFrame ctx)) (rCanon rr)))

-- A column record, with the certificate `w` as context.
private def colR (w rec : List Bool) : Bool :=
  (cTime rec).isEmpty ||
    (frameLt (cDom rec) (afterFrame w) &&
      laterR (cTime rec) (cTime (frameAt (cDom rec) (afterFrame w))) &&
      frameLt (cWit rec) (firstFrame w) &&
      laterR (cTime rec) (rTime (frameAt (cWit rec) (firstFrame w))) &&
      !zleR (afterFrame (frameAt (cDom rec) (rCanon (frameAt (cWit rec) (firstFrame w)))))
        (afterFrame (frameAt (cIdx rec) (rCanon (frameAt (cWit rec) (firstFrame w))))) &&
      allF colInnerR (delimit w ++ rec) (firstFrame w))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  wfR x && all2 canonRowR [] (tB x) (firstFrame w) && chainR x w && targetR x w &&
    allF rowR w (firstFrame w) && allF colR w (afterFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := IteratedWeakDominanceInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_eq_decide (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]

-- Reading a frame by its index: the decoded element, or the value on the empty bit string when the
-- index is past the end.
private theorem read_frameAt {α β : Type} [BitstringEncoding α] {xs : List Bool} {as : List α}
    (h : bitDecode (α := List α) xs = some as) {R : List Bool → β} {Q : α → β} (a₀ : α)
    (hR : ∀ b a, bitDecode (α := α) b = some a → R b = Q a) (h0 : R [] = Q a₀) (j : List Bool) :
    R (frameAt j xs) = Q (as.getD (decodeNat j) a₀) := by
  by_cases hj : decodeNat j < as.length
  · rw [hR _ _ (frameAt_decode h hj), List.getD_eq_getElem _ _ hj]
  · have h' : (undelimitBlocks xs).bind (List.mapM (bitDecode (α := α))) = some as := h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h'
    have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
    have he : frameAt j xs = [] := by
      simp only [frameAt, hb]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [he, h0, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

-- Decoding the records that follow the first one, with one more record at the end.
private theorem decode_afterFrame_append {α : Type} [BitstringEncoding α] {xs : List Bool}
    {as : List α} (h : bitDecode (α := List α) xs = some as) {p : List Bool} {a : α}
    (hp : bitDecode (α := α) p = some a) :
    bitDecode (α := List α) (afterFrame xs ++ delimit p) = some (as.tail ++ [a]) := by
  have h' : (undelimitBlocks xs).bind (List.mapM (bitDecode (α := α))) = some as := h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h'
  have hx : xs = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hy : afterFrame xs ++ delimit p = ((bs.tail ++ [p]).map delimit).flatten := by
    subst hx
    cases bs with
    | nil => simp
    | cons b bs => simp
  have ht : bs.tail.mapM (bitDecode (α := α)) = some as.tail := by
    cases bs with
    | nil =>
      simp only [List.mapM_nil] at hm
      cases hm
      rfl
    | cons b bs =>
      cases hb' : bitDecode (α := α) b with
      | none => simp [List.mapM_cons, hb'] at hm
      | some a' =>
        cases hr : bs.mapM (bitDecode (α := α)) with
        | none => simp [List.mapM_cons, hb', hr] at hm
        | some l =>
          have : as = a' :: l := by simpa [List.mapM_cons, hb', hr] using hm.symm
          subst this
          simpa using hr
  change (undelimitBlocks _).bind (List.mapM (bitDecode (α := α))) = _
  rw [hy, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, ht]
  simp only [List.mapM_cons, List.mapM_nil, hp]
  rfl

private theorem utilVal_of_decode {u : List Bool} {uu : Util} (h : bitDecode u = some uu) :
    utilVal u = uu := by
  obtain ⟨b, v⟩ := uu
  obtain ⟨hb, hv⟩ := decode_pair_fields h
  rw [utilVal, bool_eq_of_decode hb, decodeNat_eq_of_decode hv]
  rfl

private theorem zleR_eq (u v : List Bool) :
    zleR u v = decide (zval (utilVal u) ≤ zval (utilVal v)) := by
  unfold zleR utilVal zval
  cases (firstFrame u).headD false <;> cases (firstFrame v).headD false <;>
    simp only [↓reduceIte, Bool.false_eq_true, isEmpty_eq_decide] <;>
    rw [Bool.eq_iff_iff] <;>
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq,
      not_lt, true_iff] <;>
    omega

private theorem not_decide_le (a b : ℤ) : (!decide (a ≤ b)) = decide (b < a) := by
  rw [Bool.eq_iff_iff]
  simp

private theorem rowRec_fields {rec : List Bool} {rr : RowRec} (h : bitDecode rec = some rr) :
    decodeNat (rTime rec) = rr.1.1 ∧ decodeNat (rDom rec) = rr.1.2.1 ∧
      decodeNat (rWit rec) = rr.1.2.2 ∧ bitDecode (α := List Canon) (rCanon rec) = some rr.2 := by
  obtain ⟨⟨t, d, w⟩, cs⟩ := rr
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨ht, h₃⟩ := decode_pair_fields h₁
  obtain ⟨hd, hw⟩ := decode_pair_fields h₃
  exact ⟨decodeNat_eq_of_decode ht, decodeNat_eq_of_decode hd, decodeNat_eq_of_decode hw, h₂⟩

private theorem colRec_fields {rec : List Bool} {cr : ColRec} (h : bitDecode rec = some cr) :
    decodeNat (cIdx rec) = cr.1 ∧ decodeNat (cTime rec) = cr.2.1 ∧
      decodeNat (cDom rec) = cr.2.2.1 ∧ decodeNat (cWit rec) = cr.2.2.2 := by
  obtain ⟨k, t, d, w⟩ := cr
  obtain ⟨hk, h₁⟩ := decode_pair_fields h
  obtain ⟨ht, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hd, hw⟩ := decode_pair_fields h₂
  exact ⟨decodeNat_eq_of_decode hk, decodeNat_eq_of_decode ht, decodeNat_eq_of_decode hd,
    decodeNat_eq_of_decode hw⟩

private theorem canon_fields {ce : List Bool} {c : Canon} (h : bitDecode ce = some c) :
    utilVal (firstFrame ce) = c.1 ∧ utilVal (afterFrame ce) = c.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := c.1) (b := c.2) h
  exact ⟨utilVal_of_decode h₁, utilVal_of_decode h₂⟩

-- The lookups that the raw check makes.
private theorem rowTime_at {rb : List Bool} {rows : List RowRec}
    (h : bitDecode (α := List RowRec) rb = some rows) (j : List Bool) :
    decodeNat (rTime (frameAt j rb)) = (rowAt rows (decodeNat j)).1.1 :=
  read_frameAt h (R := fun b => decodeNat (rTime b)) (Q := fun rr => rr.1.1) ((0, 0, 0), [])
    (fun _ _ hb => (rowRec_fields hb).1) rfl j

private theorem rowCanon_at {rb : List Bool} {rows : List RowRec}
    (h : bitDecode (α := List RowRec) rb = some rows) (j : List Bool) :
    bitDecode (α := List Canon) (rCanon (frameAt j rb)) = some (rowAt rows (decodeNat j)).2 :=
  read_frameAt h (R := fun b => bitDecode (α := List Canon) (rCanon b))
    (Q := fun rr => some rr.2) ((0, 0, 0), []) (fun _ _ hb => (rowRec_fields hb).2.2.2) rfl j

private theorem colTime_at {cb : List Bool} {cols : List ColRec}
    (h : bitDecode (α := List ColRec) cb = some cols) (j : List Bool) :
    decodeNat (cTime (frameAt j cb)) = (colAt cols (decodeNat j)).2.1 :=
  read_frameAt h (R := fun b => decodeNat (cTime b)) (Q := fun cr => cr.2.1) (0, 0, 0, 0)
    (fun _ _ hb => (colRec_fields hb).2.1) rfl j

private theorem colIdx_at {cb : List Bool} {cols : List ColRec}
    (h : bitDecode (α := List ColRec) cb = some cols) (j : List Bool) :
    decodeNat (cIdx (frameAt j cb)) = (colAt cols (decodeNat j)).1 :=
  read_frameAt h (R := fun b => decodeNat (cIdx b)) (Q := fun cr => cr.1) (0, 0, 0, 0)
    (fun _ _ hb => (colRec_fields hb).1) rfl j

private theorem canon1_at {cb : List Bool} {cs : List Canon}
    (h : bitDecode (α := List Canon) cb = some cs) (j : List Bool) :
    utilVal (firstFrame (frameAt j cb)) = (canonAt cs (decodeNat j)).1 :=
  read_frameAt h (R := fun b => utilVal (firstFrame b)) (Q := fun c => c.1) ((false, 0), (false, 0))
    (fun _ _ hb => (canon_fields hb).1) rfl j

private theorem canon2_at {cb : List Bool} {cs : List Canon}
    (h : bitDecode (α := List Canon) cb = some cs) (j : List Bool) :
    utilVal (afterFrame (frameAt j cb)) = (canonAt cs (decodeNat j)).2 :=
  read_frameAt h (R := fun b => utilVal (afterFrame b)) (Q := fun c => c.2) ((false, 0), (false, 0))
    (fun _ _ hb => (canon_fields hb).2) rfl j

private theorem laterR_eq (t s : List Bool) : laterR t s = laterB (decodeNat t) (decodeNat s) := by
  rw [laterR, laterB, isEmpty_eq_decide]

private theorem curR_eq (t s : List Bool) : curR t s = curB (decodeNat t) (decodeNat s) := by
  rw [curR, curB, isEmpty_eq_decide]

private theorem inst_fields {x : List Bool} {i : IteratedWeakDominanceInstance}
    (h : bitDecode x = some i) :
    decodeNat (mB x) = i.1 ∧ decodeNat (nB x) = i.2.1 ∧
      bitDecode (α := List (List ((ℕ × ℕ) × (ℕ × ℕ)))) (tB x) = some i.2.2.1 ∧
      (pB x).headD false = i.2.2.2.1 ∧ decodeNat (sB x) = i.2.2.2.2 := by
  obtain ⟨m, n, T, p, σ⟩ := i
  obtain ⟨hm, h₁⟩ := decode_pair_fields h
  obtain ⟨hn, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hT, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hp, hσ⟩ := decode_pair_fields h₃
  refine ⟨decodeNat_eq_of_decode hm, decodeNat_eq_of_decode hn, hT, ?_, decodeNat_eq_of_decode hσ⟩
  rw [pB, bool_eq_of_decode hp]
  rfl

private theorem wfR_eq {x : List Bool} {i : IteratedWeakDominanceInstance}
    (h : bitDecode x = some i) : wfR x = wfB i := by
  obtain ⟨em, en, eT, ep, eσ⟩ := inst_fields h
  have hrows : allF rowLenR (nB x) (tB x) = i.2.2.1.all fun row => decide (row.length = i.2.1) :=
    allF_decode eT fun b row hb => by rw [rowLenR, frameCountEq_decode hb, en]
  simp only [wfR, wfB, isEmpty_eq_decide, em, en, ep, eσ, frameCountEq_decode eT, hrows]

private theorem entryR_eq {e ce : List Bool} {e' : (ℕ × ℕ) × (ℕ × ℕ)} {c : Canon}
    (he : bitDecode e = some e') (hc : bitDecode ce = some c) : entryR [] e ce = entryOk e' c := by
  obtain ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩ := e'
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  obtain ⟨hp₁, hq₁⟩ := decode_pair_fields he₁
  obtain ⟨hp₂, hq₂⟩ := decode_pair_fields he₂
  obtain ⟨hc₁, hc₂⟩ := canon_fields hc
  have key (pq u : List Bool) (p q : ℕ) (uu : Util) (hp : decodeNat (firstFrame pq) = p)
      (hq : decodeNat (afterFrame pq) = q) (hu : utilVal u = uu) :
      utilR pq u = utilOk (p, q) uu := by
    obtain ⟨s, v⟩ := uu
    simp only [utilVal, Prod.mk.injEq] at hu
    obtain ⟨hs, hv⟩ := hu
    unfold utilR utilOk
    rw [hs]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true, addOk_eq, hv, hp, hq]
  rw [entryR, entryOk, key _ _ _ _ _ (decodeNat_eq_of_decode hp₁) (decodeNat_eq_of_decode hq₁) hc₁,
    key _ _ _ _ _ (decodeNat_eq_of_decode hp₂) (decodeNat_eq_of_decode hq₂) hc₂]

private theorem canonR_eq {x w : List Bool} {i : IteratedWeakDominanceInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    all2 canonRowR [] (tB x) (firstFrame w) = canonOk i.2.2.1 c.1 := by
  obtain ⟨-, -, eT, -, -⟩ := inst_fields hx
  obtain ⟨hR, -⟩ := decode_pair_fields (a := c.1) (b := c.2) hw
  rw [all2_decode eT hR (Q := fun row rr => decide (row.length = rr.2.length) &&
    (row.zip rr.2).all fun q => entryOk q.1 q.2) fun b r row rr hb hr => ?_, canonOk]
  rw [canonRowR, all2_decode hb (rowRec_fields hr).2.2.2 fun e ce e' c' he hc => entryR_eq he hc]

private theorem endB_decode (nb : List Bool) :
    bitDecode (α := ColRec) (endB nb) = some (decodeNat nb, 0, 0, 0) := by
  have he : endB nb = bitEncode ((decodeNat nb, 0, 0, 0) : ColRec) := by
    rw [endB, normalizeNat_eq_encode_decode]
    rfl
  rw [he, bitDecode_bitEncode]

private theorem chainR_eq {x w : List Bool} {i : IteratedWeakDominanceInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : chainR x w = chainOk i.2.1 c.2 := by
  obtain ⟨-, en, -, -, -⟩ := inst_fields hx
  obtain ⟨-, hC⟩ := decode_pair_fields (a := c.1) (b := c.2) hw
  have hy := decode_afterFrame_append hC (endB_decode (nB x))
  rw [en] at hy
  rw [chainR, chainOk, isEmpty_eq_decide, colIdx_at hC,
    all2_decode hC hy (Q := fun a b => decide (a.1 + 1 = b.1)) fun a b ca cb ha hb => ?_]
  · rfl
  · rw [succR, addOk_eq, (colRec_fields ha).1, (colRec_fields hb).1]
    rfl

private theorem targetR_eq {x w : List Bool} {i : IteratedWeakDominanceInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : targetR x w = targetOk i c := by
  obtain ⟨-, -, -, ep, eσ⟩ := inst_fields hx
  obtain ⟨hR, hC⟩ := decode_pair_fields (a := c.1) (b := c.2) hw
  rw [targetR, targetOk, ep, isEmpty_eq_decide, isEmpty_eq_decide, colTime_at hC, rowTime_at hR, eσ]

private theorem rowR_eq {w rec : List Bool} {rows : List RowRec} {cols : List ColRec}
    {rr : RowRec} (hw : bitDecode (α := Certificate) w = some (rows, cols))
    (hr : bitDecode rec = some rr) : rowR w rec = rowOk rows cols rr := by
  obtain ⟨hR, hC⟩ := decode_pair_fields hw
  obtain ⟨et, ed, ew, ec⟩ := rowRec_fields hr
  have hdc := rowCanon_at hR (rDom rec)
  rw [ed] at hdc
  have hinner : allF rowInnerR (delimit w ++ rec) (afterFrame w) = cols.all fun cr =>
      !curB rr.1.1 cr.2.1 ||
        decide (zval (canonAt rr.2 cr.1).1 ≤ zval (canonAt (rowAt rows rr.1.2.1).2 cr.1).1) := by
    refine allF_decode hC fun b cr hb => ?_
    obtain ⟨ei, etc, -, -⟩ := colRec_fields hb
    have hdc' := rowCanon_at hR (rDom rec)
    rw [ed] at hdc'
    rw [rowInnerR, afterFrame_delimit, firstFrame_delimit, curR_eq, zleR_eq, canon1_at ec,
      canon1_at hdc', et, etc, ei]
  rw [rowR, rowOk, isEmpty_eq_decide, et, frameLt_decode hR, frameLt_decode hC, ed, ew,
    laterR_eq, laterR_eq, rowTime_at hR, colTime_at hC, ed, ew, et, zleR_eq, canon1_at hdc,
    canon1_at ec, ew, hinner, not_decide_le]

private theorem colR_eq {w rec : List Bool} {rows : List RowRec} {cols : List ColRec}
    {cr : ColRec} (hw : bitDecode (α := Certificate) w = some (rows, cols))
    (hc : bitDecode rec = some cr) : colR w rec = colOk rows cols cr := by
  obtain ⟨hR, hC⟩ := decode_pair_fields hw
  obtain ⟨ei, et, ed, ew⟩ := colRec_fields hc
  have hwc := rowCanon_at hR (cWit rec)
  rw [ew] at hwc
  have hinner : allF colInnerR (delimit w ++ rec) (firstFrame w) = rows.all fun rr =>
      !curB cr.2.1 rr.1.1 ||
        decide (zval (canonAt rr.2 cr.1).2 ≤ zval (canonAt rr.2 cr.2.2.1).2) := by
    refine allF_decode hR fun b rr hb => ?_
    obtain ⟨etr, -, -, ecr⟩ := rowRec_fields hb
    rw [colInnerR, afterFrame_delimit, curR_eq, zleR_eq, canon2_at ecr, canon2_at ecr, et, etr, ei,
      ed]
  rw [colR, colOk, isEmpty_eq_decide, et, frameLt_decode hC, frameLt_decode hR, ed, ew,
    laterR_eq, laterR_eq, colTime_at hC, rowTime_at hR, ed, ew, et, zleR_eq, canon2_at hwc,
    canon2_at hwc, ei, ed, hinner, not_decide_le]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : IteratedWeakDominanceInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨rows, cols⟩ := c
  obtain ⟨hR, hC⟩ := decode_pair_fields hw
  rw [checkRaw, check, wfR_eq hx, canonR_eq hx hw, chainR_eq hx hw, targetR_eq hx hw,
    allF_decode hR fun b rr hb => rowR_eq hw hb, allF_decode hC fun b cr hb => colR_eq hw hb]

private theorem verify_of_decode {x w : List Bool} {i : IteratedWeakDominanceInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := IteratedWeakDominanceInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

-- The public `Cslib.Complexity.isPolyTime_const true` states the same, in
-- `CSLibExt.Logics.Propositional.CookReckhowProperties`, which would bring unrelated modules into
-- this module's imports.
private theorem polyTrue : IsPolyTime fun _ : List Bool => true :=
  (polyConst ([] : List Bool)).comp polyIsEmpty

private theorem polyZleR {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => zleR (u s) (v s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyIteB (polyHead (hu.comp hF))
    (polyIteB (polyHead (hv.comp hF)) (polyNotB (polyNatLt (hv.comp hA) (hu.comp hA)))
      (combine Bool.and ((hu.comp hA).comp polyIsEmpty) ((hv.comp hA).comp polyIsEmpty)))
    (polyIteB (polyHead (hv.comp hF)) polyTrue (polyNotB (polyNatLt (hu.comp hA) (hv.comp hA))))

private theorem polyLaterR {t u : List Bool → List Bool} (ht : IsPolyTime t) (hu : IsPolyTime u) :
    IsPolyTime fun s => laterR (t s) (u s) :=
  combine Bool.or (hu.comp polyIsEmpty) (polyNatLt ht hu)

private theorem polyCurR {t u : List Bool → List Bool} (ht : IsPolyTime t) (hu : IsPolyTime u) :
    IsPolyTime fun s => curR (t s) (u s) :=
  combine Bool.or (hu.comp polyIsEmpty) (polyNotB (polyNatLt hu ht))

private theorem polyUtilR {pq u : List Bool → List Bool} (hpq : IsPolyTime pq)
    (hu : IsPolyTime u) : IsPolyTime fun s => utilR (pq s) (u s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyIteB (polyHead (hu.comp hF)) (polyAddOk (hu.comp hA) (hpq.comp hA) (hpq.comp hF))
    (polyAddOk (hu.comp hA) (hpq.comp hF) (hpq.comp hA))

private theorem polyRowR : IsPolyTime fun s => rowR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- the fields of the row record `rec = afterFrame s` and of the certificate `w = firstFrame s`
  have hT : IsPolyTime fun s => rTime (afterFrame s) := (hA.comp hF).comp hF
  have hD : IsPolyTime fun s => rDom (afterFrame s) := ((hA.comp hF).comp hA).comp hF
  have hW : IsPolyTime fun s => rWit (afterFrame s) := ((hA.comp hF).comp hA).comp hA
  have hC : IsPolyTime fun s => rCanon (afterFrame s) := hA.comp hA
  have hRB : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hCB : IsPolyTime fun s => afterFrame (firstFrame s) := hF.comp hA
  have hDrec : IsPolyTime fun s => frameAt (rDom (afterFrame s)) (firstFrame (firstFrame s)) :=
    polyFrameAt hD hRB
  have hInner : IsPolyTime fun s => rowInnerR (firstFrame s) (afterFrame s) := by
    have hrT : IsPolyTime fun s => rTime (afterFrame (firstFrame s)) :=
      ((hF.comp hA).comp hF).comp hF
    have hrD : IsPolyTime fun s => rDom (afterFrame (firstFrame s)) :=
      (((hF.comp hA).comp hF).comp hA).comp hF
    have hrC : IsPolyTime fun s => rCanon (afterFrame (firstFrame s)) := (hF.comp hA).comp hA
    have hcI : IsPolyTime fun s => cIdx (afterFrame s) := hA.comp hF
    have hcT : IsPolyTime fun s => cTime (afterFrame s) := (hA.comp hA).comp hF
    have hRB' : IsPolyTime fun s => firstFrame (firstFrame (firstFrame s)) := (hF.comp hF).comp hF
    exact combine Bool.or (polyNotB (polyCurR hrT hcT))
      (polyZleR ((polyFrameAt hcI hrC).comp hF)
        ((polyFrameAt hcI ((polyFrameAt hrD hRB').comp hA)).comp hF))
  exact combine Bool.or (hT.comp polyIsEmpty)
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt hD hRB) (polyLaterR hT ((hDrec.comp hF).comp hF)))
      (polyFrameLt hW hCB)) (polyLaterR hT ((polyFrameAt hW hCB).comp (hA.comp hF))))
      (polyNotB (polyZleR ((polyFrameAt hW (hDrec.comp hA)).comp hF)
        ((polyFrameAt hW hC).comp hF))))
      (polyAllF hInner (polyPack hF hA) hCB))

private theorem polyColR : IsPolyTime fun s => colR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hI : IsPolyTime fun s => cIdx (afterFrame s) := hA.comp hF
  have hT : IsPolyTime fun s => cTime (afterFrame s) := (hA.comp hA).comp hF
  have hD : IsPolyTime fun s => cDom (afterFrame s) := ((hA.comp hA).comp hA).comp hF
  have hW : IsPolyTime fun s => cWit (afterFrame s) := ((hA.comp hA).comp hA).comp hA
  have hRB : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hCB : IsPolyTime fun s => afterFrame (firstFrame s) := hF.comp hA
  have hWC : IsPolyTime fun s =>
      rCanon (frameAt (cWit (afterFrame s)) (firstFrame (firstFrame s))) :=
    (polyFrameAt hW hRB).comp hA
  have hInner : IsPolyTime fun s => colInnerR (firstFrame s) (afterFrame s) := by
    have hcT : IsPolyTime fun s => cTime (afterFrame (firstFrame s)) :=
      ((hF.comp hA).comp hA).comp hF
    have hcI : IsPolyTime fun s => cIdx (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
    have hcD : IsPolyTime fun s => cDom (afterFrame (firstFrame s)) :=
      (((hF.comp hA).comp hA).comp hA).comp hF
    have hrT : IsPolyTime fun s => rTime (afterFrame s) := (hA.comp hF).comp hF
    have hrC : IsPolyTime fun s => rCanon (afterFrame s) := hA.comp hA
    exact combine Bool.or (polyNotB (polyCurR hcT hrT))
      (polyZleR ((polyFrameAt hcI hrC).comp hA) ((polyFrameAt hcD hrC).comp hA))
  exact combine Bool.or (hT.comp polyIsEmpty)
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt hD hCB) (polyLaterR hT (((polyFrameAt hD hCB).comp hA).comp hF)))
      (polyFrameLt hW hRB)) (polyLaterR hT ((polyFrameAt hW hRB).comp (hF.comp hF))))
      (polyNotB (polyZleR ((polyFrameAt hD hWC).comp hA) ((polyFrameAt hI hWC).comp hA))))
      (polyAllF hInner (polyPack hF hA) hRB))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hm : IsPolyTime fun s => mB (X s) := hX.comp hF
  have hn : IsPolyTime fun s => nB (X s) := (hX.comp hA).comp hF
  have ht : IsPolyTime fun s => tB (X s) := ((hX.comp hA).comp hA).comp hF
  have hp : IsPolyTime fun s => pB (X s) := (((hX.comp hA).comp hA).comp hA).comp hF
  have hs : IsPolyTime fun s => sB (X s) := (((hX.comp hA).comp hA).comp hA).comp hA
  have hR : IsPolyTime fun s => firstFrame (W s) := hW.comp hF
  have hC : IsPolyTime fun s => afterFrame (W s) := hW.comp hA
  have hwf : IsPolyTime fun s => wfR (X s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB (hm.comp polyIsEmpty)) (polyNotB (hn.comp polyIsEmpty)))
      (polyFrameCountEq hm ht)) (polyAllF (polyFrameCountEq hF hA) hn ht))
      (polyIteB (polyHead hp) (polyNatLt hs hn) (polyNatLt hs hm))
  have hEntry : IsPolyTime fun s => entryR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyUtilR ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
      (polyUtilR ((hA.comp hF).comp hA) ((hA.comp hA).comp hA))
  have hCanonRow : IsPolyTime fun s => canonRowR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hEntry (polyConst []) (hA.comp hF) ((hA.comp hA).comp hA)
  have hcan : IsPolyTime fun s => all2 canonRowR [] (tB (X s)) (firstFrame (W s)) :=
    polyAll2 hCanonRow (polyConst []) ht hR
  have hend : IsPolyTime fun s => endB (nB (X s)) :=
    polyAppend ((hn.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
      polyDelimit) (polyConst _)
  have hSucc : IsPolyTime fun s => succR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAddOk ((hA.comp hF).comp hF) (polyConst [true]) ((hA.comp hA).comp hF)
  have hchain : IsPolyTime fun s => chainR (X s) (W s) :=
    combine Bool.and (((polyFrameAt (polyConst []) hC).comp hF).comp polyIsEmpty)
      (polyAll2 hSucc (polyConst []) hC (polyAppend (hC.comp hA) (hend.comp polyDelimit)))
  have htarget : IsPolyTime fun s => targetR (X s) (W s) :=
    polyIteB (polyHead hp)
      (polyNotB ((((polyFrameAt hs hC).comp hA).comp hF).comp polyIsEmpty))
      (polyNotB ((((polyFrameAt hs hR).comp hF).comp hF).comp polyIsEmpty))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    hwf hcan) hchain) htarget) (polyAllF polyRowR hW hR)) (polyAllF polyColR hW hC)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hNN : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hBN : PolyDecodable (Bool × ℕ) := polyDecodable_prod polyDecodable_bool polyDecodable_nat
  have hinst : PolyDecodable IteratedWeakDominanceInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list (polyDecodable_prod hNN hNN)))
        (polyDecodable_prod polyDecodable_bool polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod
      (polyDecodable_prod polyDecodable_nat hNN) (polyDecodable_list (polyDecodable_prod hBN hBN))))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat hNN)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_bitEncode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem length_bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    (bitEncode l).length = (l.map fun a => 2 * (bitEncode a).length + 1).sum := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.length_flatMap]
  simp only [length_delimit]

/-- The binary lengths of the four numbers of a table entry. -/
private def entrySize (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  e.1.1.size + e.1.2.size + e.2.1.size + e.2.2.size

private theorem entrySize_le {b : List Bool} {e : (ℕ × ℕ) × (ℕ × ℕ)} (h : bitDecode b = some e) :
    entrySize e ≤ b.length := by
  obtain ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩ := e
  obtain ⟨B₁, B₂, rfl, h₁, h₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨P₁, Q₁, rfl, hp₁, hq₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h₁
  obtain ⟨P₂, Q₂, rfl, hp₂, hq₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h₂
  have a₁ := size_decodeNat_le P₁
  have a₂ := size_decodeNat_le Q₁
  have a₃ := size_decodeNat_le P₂
  have a₄ := size_decodeNat_le Q₂
  rw [decodeNat_eq_of_decode hp₁] at a₁
  rw [decodeNat_eq_of_decode hq₁] at a₂
  rw [decodeNat_eq_of_decode hp₂] at a₃
  rw [decodeNat_eq_of_decode hq₂] at a₄
  simp only [entrySize, List.length_append, length_delimit]
  omega

private theorem size_utilOf_le (pq : ℕ × ℕ) : (utilOf pq).2.size ≤ pq.1.size + pq.2.size := by
  unfold utilOf
  split_ifs
  · have := Nat.size_le_size (Nat.sub_le pq.1 pq.2); dsimp only; omega
  · have := Nat.size_le_size (Nat.sub_le pq.2 pq.1); dsimp only; omega

private theorem length_bitEncode_util (u : Util) : (bitEncode u).length = u.2.size + 3 := by
  obtain ⟨b, v⟩ := u
  rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  change 2 * 1 + 1 + v.size = v.size + 3
  omega

private theorem length_canonOf_le (e : (ℕ × ℕ) × (ℕ × ℕ)) :
    (bitEncode (canonOf e)).length ≤ 2 * entrySize e + 10 := by
  have h₁ := size_utilOf_le e.1
  have h₂ := size_utilOf_le e.2
  rw [canonOf, length_bitEncode_prod, length_bitEncode_util, length_bitEncode_util]
  simp only [entrySize]
  omega

private theorem length_canonRow_le (row : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    (bitEncode (row.map canonOf)).length ≤ 4 * (row.map entrySize).sum + 21 * row.length := by
  rw [length_bitEncode_list]
  induction row with
  | nil => simp
  | cons e row ih =>
    have := length_canonOf_le e
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate of
times and strategies at most the number of strategies has at most `200 (|x| + 1)²` bits. -/
private theorem length_certOf_le {x : List Bool} {i : IteratedWeakDominanceInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {tR dR wR tC dC wC : ℕ → ℕ}
    (b₁ : ∀ r, tR r ≤ i.1 + i.2.1) (b₂ : ∀ r, dR r < i.1) (b₃ : ∀ r, wR r < i.2.1)
    (b₄ : ∀ c, tC c ≤ i.1 + i.2.1) (b₅ : ∀ c, dC c < i.2.1) (b₆ : ∀ c, wC c < i.1) :
    (bitEncode (certOf i tR dR wR tC dC wC)).length ≤ 200 * (x.length + 1) ^ 2 := by
  have size_le_self (k : ℕ) : k.size ≤ k :=
    (BinaryNatEncoding.length_encodeNat k).symm.trans_le
      (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le k)
  obtain ⟨m, n, T, p, σ⟩ := i
  obtain ⟨hm, hn, hTm, hTn, -⟩ := hw
  dsimp only at b₁ b₂ b₃ b₄ b₅ b₆ hm hn hTm hTn ⊢
  obtain ⟨Mp, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Np, r₂, rfl, -, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Tp, r₃, rfl, hT, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  generalize hX : (delimit Mp ++ (delimit Np ++ (delimit Tp ++ r₃))).length = X
  have hTX : Tp.length ≤ X := by
    rw [← hX]; simp only [List.length_append, length_delimit]; omega
  -- `m n` is the number of entries, at most `|T|`
  have hsum := sum_le_of_decode (α := List ((ℕ × ℕ) × (ℕ × ℕ))) List.length
    (fun b row hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hT
  have hrep : T.map List.length = List.replicate T.length n :=
    List.eq_replicate_iff.2 ⟨by simp, fun k hk => by
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hk
      exact hTn row hrow⟩
  rw [hrep, List.sum_replicate, smul_eq_mul, hTm] at hsum
  have hmX : m ≤ X := by nlinarith
  have hnX : n ≤ X := by nlinarith
  -- the binary lengths of the entries sum to at most `|T|`
  have hent := sum_le_of_decode (α := List ((ℕ × ℕ) × (ℕ × ℕ)))
    (fun row => (row.map entrySize).sum)
    (fun b row hb => sum_le_of_decode entrySize (fun b' e hb' => entrySize_le hb') hb) hT
  have hrT : (List.range m).map (fun r => T.getD r []) = T := by
    apply List.ext_getElem (by simp [hTm])
    intro k h₁ h₂
    simp only [List.length_map, List.length_range] at h₁
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (hTm ▸ h₁)]
  have hsr : ((List.range m).map fun r => ((T.getD r []).map entrySize).sum).sum =
      (T.map fun row => (row.map entrySize).sum).sum := by
    conv_rhs => rw [← hrT, List.map_map]
    rfl
  -- the row records
  have hrows : (bitEncode (certOf (m, n, T, p, σ) tR dR wR tC dC wC).1).length ≤
      m * (82 * X + 11) + 8 * X := by
    have hcr : ∀ r < m, (bitEncode ((T.getD r []).map canonOf)).length ≤
        4 * ((T.getD r []).map entrySize).sum + 21 * n := by
      intro r hr
      have h := length_canonRow_le (T.getD r [])
      rw [List.getD_eq_getElem _ _ (hTm ▸ hr)] at h ⊢
      rwa [hTn _ (List.getElem_mem _)] at h
    simp only [certOf]
    rw [length_bitEncode_list, List.map_map]
    calc ((List.range m).map _).sum
        ≤ ((List.range m).map fun r => (40 * X + 11 + 42 * n) +
            8 * ((T.getD r []).map entrySize).sum).sum := by
          apply List.sum_le_sum
          intro r hr
          simp only [List.mem_range] at hr
          simp only [Function.comp_apply, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
          have s₁ := (size_le_self (tR r)).trans (b₁ r)
          have s₂ := (size_le_self (dR r)).trans (b₂ r).le
          have s₃ := (size_le_self (wR r)).trans (b₃ r).le
          have := hcr r hr
          omega
      _ ≤ m * (82 * X + 11) + 8 * X := by
          rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
            smul_eq_mul, List.length_range, hsr]
          nlinarith
  -- the column records
  have hcols : (bitEncode (certOf (m, n, T, p, σ) tR dR wR tC dC wC).2).length ≤
      n * (28 * X + 7) := by
    have h := List.sum_le_length_nsmul
      ((certOf (m, n, T, p, σ) tR dR wR tC dC wC).2.map fun a => 2 * (bitEncode a).length + 1)
      (28 * X + 7) fun k hk => by
        simp only [certOf, List.map_map, List.mem_map, List.mem_range] at hk
        obtain ⟨c, hc, rfl⟩ := hk
        simp only [Function.comp_apply, length_bitEncode_prod,
          BinaryNatEncoding.length_bitEncode]
        have s₀ := (size_le_self c).trans hc.le
        have s₁ := (size_le_self (tC c)).trans (b₄ c)
        have s₂ := (size_le_self (dC c)).trans (b₅ c).le
        have s₃ := (size_le_self (wC c)).trans (b₆ c).le
        omega
    rw [length_bitEncode_list]
    simpa [certOf] using h
  rw [length_bitEncode_prod]
  nlinarith

/-- **IWD-STRATEGY-ELIMINATION belongs to NP (two players, dominance by pure strategies).** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem iteratedWeakDominance_mem_NP :
    iteratedWeakDominanceDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := IteratedWeakDominanceInstance) x with
  | none =>
    have h0 : iteratedWeakDominanceDec x = false := by
      unfold iteratedWeakDominanceDec
      rw [hx]
    rw [h0]
    refine ⟨fun h => absurd h Bool.false_ne_true, fun ⟨w, _, hv⟩ => ?_⟩
    rw [verify_of_decode_none_left hx] at hv
    exact absurd hv Bool.false_ne_true
  | some i =>
    simp only [iteratedWeakDominanceDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨tR, dR, wR, tC, dC, wC, b₁, b₂, b₃, b₄, b₅, b₆, hc⟩ := check_complete hw hf
      refine ⟨bitEncode (certOf i tR dR wR tC dC wC), ?_, ?_⟩
      · simpa using length_certOf_le hx hw b₁ b₂ b₃ b₄ b₅ b₆
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.IteratedWeakDominance
