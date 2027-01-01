/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.ProgressMeasure
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.PiLex

/-! # Winning strategies from small parity progress measures -/

namespace Cslib.Games.ProgressMeasure

open Filter ωSequence

private def trunc {n d : ℕ} (q : ℕ) (a : Fin (d + 1) → Fin (n + 1)) :
    Colex (Fin (d + 1) → Fin (n + 1)) :=
  toColex fun i => if q ≤ i.val then a i else 0

private theorem trunc_eq {n d q : ℕ} {a b : Fin (d + 1) → Fin (n + 1)}
    (h : ∀ i, q ≤ i.val → a i = b i) : trunc q a = trunc q b := by
  apply congrArg toColex
  funext i
  change (if q ≤ i.val then a i else 0) = (if q ≤ i.val then b i else 0)
  split_ifs with hi
  · exact h i hi
  · rfl

private theorem trunc_of_lexGt {n d p q : ℕ} {a b : Fin (d + 1) → Fin (n + 1)}
    (h : lexGtTrunc p (fun i => (a i).val) (fun i => (b i).val) = true) :
    trunc q b ≤ trunc q a ∧ (p = q → trunc q b < trunc q a) := by
  simp only [lexGtTrunc, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    true_and, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨j, ⟨hjp, hlt⟩, heq⟩ := h
  by_cases hj : q ≤ j.val
  · have hstrict : trunc q b < trunc q a := by
      refine ⟨j, fun i hi => ?_, ?_⟩
      · simpa only [trunc, Pi.toColex_apply, ite_eq_left (hj.trans hi.le)] using
          (Fin.ext ((heq i).resolve_left (not_not_intro hi))).symm
      · simpa only [trunc, Pi.toColex_apply, ite_eq_left hj] using (Fin.val_fin_lt.mp hlt)
    exact ⟨hstrict.le, fun _ => hstrict⟩
  · refine ⟨le_of_eq (trunc_eq fun i hi => ?_), fun eq => (hj (eq ▸ hjp)).elim⟩
    exact (Fin.ext ((heq i).resolve_left (by omega))).symm

private theorem trunc_of_lexGe {n d p q : ℕ} {a b : Fin (d + 1) → Fin (n + 1)} (hpq : p ≤ q)
    (h : lexGeTrunc p (fun i => (a i).val) (fun i => (b i).val) = true) :
    trunc q b ≤ trunc q a := by
  simp only [lexGeTrunc, Bool.or_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h with h | h
  · exact (trunc_of_lexGt (q := q) h).1
  · exact le_of_eq (trunc_eq fun i hi =>
      (Fin.ext ((h i).resolve_left (not_not_intro (hpq.trans hi)))).symm)

/-- **Progress measures give winning strategies in parity games.** Let $G$ be a parity game
on $n$ positions, with at least one successor at every position and priorities at most $d$.
Even wins when the greatest priority occurring infinitely often is even. A small progress
measure assigns each position either the top value or a tuple indexed by the odd priorities
$i \le d$, with the $i$th coordinate between zero and the number of positions of priority $i$.
The Lean representation pads the tuple with zero at even indices. A move progresses if its
source has top value, or if both values are tuples and the destination value is no larger than
the source value, strictly smaller when the source priority is odd. The comparison keeps only
indices at least the source priority and reads them in descending order. At every Even position
some move must progress, and at every Odd position every move must progress.

There is a positional strategy for Even choosing a progressing move at each Even position
whose value is not top. Every such strategy wins from every position whose value is not top.

Source: [M. Jurdziński, *Small progress measures for solving parity games*
(Corollary 7)][jurdzinski2000small] (not read; unverified). -/
public theorem exists_positionalStrategy_of_verifyProgress {n d : ℕ} (G : EncodedParityGame n)
    (hser : ∀ v, ∃ w, G.move v w = true) (hd : ∀ v, G.priority v ≤ d)
    {μ : Fin n → Option (Fin (d + 1) → ℕ)} (hμ : verifyProgress G μ = true)
    (hsmall : ∀ v a, μ v = some a → ∀ i,
      if i.val % 2 = 0 then a i = 0
      else a i ≤ (Finset.univ.filter fun w => G.priority w = i.val).card) :
    let respects := fun σ : (G.toParityGame hser).PositionalStrategy .even =>
      ∀ v, G.owner v = false → μ v ≠ none → progCheck G μ v (σ.next v) = true
    (∃ σ, respects σ) ∧ ∀ σ, respects σ → ∀ v, μ v ≠ none → ParityGame.WinsFrom σ v := by
  classical
  dsimp only
  have hv v := List.all_eq_true.mp hμ v (List.mem_finRange v)
  have evenMoves (v) (h : G.owner v = false) : ∃ w, G.move v w = true ∧
      progCheck G μ v w = true := by
    have hh := hv v
    rw [h] at hh
    simpa [List.any_eq_true, Bool.and_eq_true] using hh
  have oddMoves (v w) (h : G.owner v = true) (hm : G.move v w = true) :
      progCheck G μ v w = true := by
    have hh := hv v
    rw [h] at hh
    have ha := List.all_eq_true.mp hh w (List.mem_finRange w)
    simpa [hm] using ha
  have owner_even (v) : (G.toParityGame hser).owner v = .even ↔ G.owner v = false := by
    cases h : G.owner v <;> simp [EncodedParityGame.toParityGame, h]
  constructor
  · have next (v) : ∃ w, G.move v w = true ∧
        (G.owner v = false → progCheck G μ v w = true) := by
      cases h : G.owner v with
      | false =>
        obtain ⟨w, hw, hp⟩ := evenMoves v h
        exact ⟨w, hw, fun _ => hp⟩
      | true =>
        obtain ⟨w, hw⟩ := hser v
        exact ⟨w, hw, by simp⟩
    choose w hw hprog using next
    exact ⟨⟨w, fun v _ => hw v⟩, fun v hv _ => hprog v hv⟩
  · intro σ hσ v hv₀ π hplay hstart hconform
    have moveProgress (k) (hk : μ (π k) ≠ none) : progCheck G μ (π k) (π (k + 1)) = true := by
      cases h : G.owner (π k) with
      | false => rw [hconform k ((owner_even _).2 h)]; exact hσ _ h hk
      | true => exact oddMoves _ _ h (hplay k)
    have nonTop (k) : μ (π k) ≠ none := by
      induction k with
      | zero => rwa [hstart]
      | succ k ih =>
        intro h
        have hm := moveProgress k ih
        cases heq : μ (π k) with
        | none => exact ih heq
        | some a => simp [progCheck, heq, h] at hm
    have existsTuple (k) : ∃ a, μ (π k) = some a := by
      cases h : μ (π k) with
      | none => exact (nonTop k h).elim
      | some a => exact ⟨a, rfl⟩
    choose a ha using existsTuple
    let tuple (k : ℕ) (i : Fin (d + 1)) : Fin (n + 1) := ⟨a k i, by
      have hs := hsmall (π k) (a k) (ha k) i
      split_ifs at hs
      · omega
      · exact Nat.lt_succ_of_le <|
          hs.trans <| (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩
    have hb (k) : (π.map G.priority) k ≤ d := hd _
    obtain ⟨p, _, hp⟩ := exists_isMaxInfOcc hb
    refine ⟨p, ?_, hp⟩
    by_contra hnot
    have hodd : p % 2 ≠ 0 := fun h => hnot (Nat.even_iff.mpr h)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.eventually_le hb)
    have step (k) :
        (if G.priority (π k) % 2 = 0 then lexGeTrunc (G.priority (π k)) (a k) (a (k+1))
        else lexGtTrunc (G.priority (π k)) (a k) (a (k+1))) = true := by
      simpa only [progCheck, ha k, ha (k + 1)] using moveProgress k (nonTop k)
    let rank (k : ℕ) := trunc p (tuple (N + k))
    have haRank : Antitone rank := antitone_nat_of_succ_le fun k => by
      have hpq : G.priority (π (N + k)) ≤ p := hN (N + k) (Nat.le_add_right N k)
      have h := step (N + k)
      change trunc p (tuple (N + k + 1)) ≤ trunc p (tuple (N + k))
      split_ifs at h
      · exact trunc_of_lexGe hpq h
      · exact (trunc_of_lexGt (q := p) h).1
    let _ : Finite (Colex (Fin (d + 1) → Fin (n + 1))) := Finite.of_equiv _ toColex
    obtain ⟨K, hK⟩ := WellFoundedLT.antitone_chain_condition haRank
    obtain ⟨j, hj, heq⟩ := frequently_atTop.mp hp.1 (N + K)
    have hstrict : trunc p (tuple (j + 1)) < trunc p (tuple j) := by
      have h := step j
      change G.priority (π j) = p at heq
      rw [heq, ite_eq_right hodd] at h
      exact (trunc_of_lexGt (q := p) h).2 rfl
    have hj' : N + (j - N) = j := by omega
    have hsame : rank (j - N) = rank (j - N + 1) := by
      rw [← hK (j - N) (by omega), ← hK (j - N + 1) (by omega)]
    change trunc p (tuple (N + (j - N))) = trunc p (tuple (N + (j - N + 1))) at hsame
    rw [← Nat.add_assoc, hj'] at hsame
    exact hstrict.ne hsame.symm

end Cslib.Games.ProgressMeasure
