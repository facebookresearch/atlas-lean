/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PebblingCompleteOddThreshold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-!
# All-N threshold of `(2:1)`-pebbling on an even complete graph

Let `n ≥ 6` be even. Only the receiver of a move changes parity. In a P-position with
odd total above `n`, exactly one pile is even: this holds at `n + 1`, and a move onto an
odd pile forces the reply to reduce the number of even piles by one. At `n + 3` the even
pile must be empty, and at `n + 5` it must hold six pebbles. A hypothetical P-position at
`n + 7` would therefore have `n - 1` odd piles, at least one of them a singleton. Playing
onto this singleton creates a two, from which no reply can give a six and otherwise ones.
-/

namespace MetaMathlibExt

open SpragueGrundy

variable {n : ℕ} {a : Fin n → ℕ}

private abbrev Losing (a : Fin n → ℕ) := IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) a

private lemma losing_iff : Losing a ↔
    ∀ i j, i ≠ j → 2 ≤ a i → ¬ Losing (pebblingStep 1 a i j) := by
  refine (isP_iff (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) a).trans ?_
  constructor
  · exact fun h i j hij hi => h _ ((mem_pebblingMoves _ _ _ _).2 ⟨i, j, hij, hi, rfl⟩)
  · intro h b hb
    obtain ⟨i, j, hij, hi, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    exact h i j hij.ne hi

-- Every move from a P-position admits a reply to another P-position.
private lemma reply (h : Losing a) {i j : Fin n} (hij : i ≠ j) (hi : 2 ≤ a i) :
    ∃ s t, s ≠ t ∧ 2 ≤ pebblingStep 1 a i j s ∧
      Losing (pebblingStep 1 (pebblingStep 1 a i j) s t) := by
  have hN := losing_iff.mp h i j hij hi
  rw [losing_iff] at hN
  push Not at hN
  exact hN

private lemma exists_source (ha : n < ∑ i, a i) : ∃ i, 2 ≤ a i := by
  by_contra! h
  have hle : (∑ i, a i) ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by have := h i; omega
  simp at hle
  omega

private lemma parity_step {i j : Fin n} (hi : 2 ≤ a i) (v : Fin n) :
    pebblingStep 1 a i j v % 2 = if v = j then 1 - a v % 2 else a v % 2 := by
  rw [pebblingStep_apply]
  split_ifs <;> grind

-- Once the result holds two pebbles lower, any move and reply leave at most three possible
-- even piles in the original position: the two receivers and the final even pile. We can
-- therefore choose an odd receiver distinct from the source.
private lemma unique_even (hn : 6 ≤ n) (heven : Even n) (h : Losing a)
    (ha : n < ∑ i, a i) (ho : Odd (∑ i, a i)) :
    ∃ p, ∀ v, a v % 2 = 0 ↔ v = p := by
  induction hsum : ∑ i, a i using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    by_cases hm : m = n + 1
    · obtain ⟨p, hp, hrest⟩ :=
        (pebbling_complete_isP_iff_of_sum_eq_succ hn heven a (hsum.trans hm)).1 h
      refine ⟨p, fun v => ?_⟩
      by_cases hv : v = p
      · simp [hv, hp]
      · simp [hrest v hv, hv]
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff] at heven
    obtain ⟨i, hi⟩ := exists_source ha
    have pair (j) (hij : i ≠ j) : ∃ t p : Fin n, ∀ v,
        (if v = t then 1 - (pebblingStep 1 a i j v % 2) else pebblingStep 1 a i j v % 2) = 0 ↔
          v = p := by
      obtain ⟨s, t, hst, hs, hc⟩ := reply h hij hi
      have hb := sum_pebblingStep_add_one 1 a hij hi
      have ht := sum_pebblingStep_add_one 1 _ hst hs
      obtain ⟨p, hp⟩ := ih _ (by omega) hc (by omega) (by rw [Nat.odd_iff]; omega) rfl
      exact ⟨t, p, fun v => by rw [← parity_step hs v]; exact hp v⟩
    obtain ⟨j, hji, -⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by omega)
    obtain ⟨t, p, hp⟩ := pair j hji.symm
    have hcard : ({i, j, t, p} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_four.trans_lt (by simp; omega)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hodd := hp k
    simp [parity_step hi, hk.2.1, hk.2.2.1, hk.2.2.2] at hodd
    obtain ⟨u, q, hq⟩ := pair k (Ne.symm hk.1)
    by_cases huk : u = k
    · refine ⟨q, fun v => ?_⟩
      have hv := hq v
      rw [huk, parity_step hi] at hv
      split_ifs at hv <;> omega
    · have hqk := hq k
      rw [ite_eq_right (Ne.symm huk), parity_step hi, ite_eq_left rfl] at hqk
      have hkq : k = q := hqk.mp (by omega)
      refine ⟨u, fun v => ?_⟩
      have hv := hq v
      rw [← hkq, parity_step hi] at hv
      split_ifs at hv <;> grind

-- Up to total `n + 7`, at least one odd pile is a singleton: otherwise the other
-- `n - 1` piles alone would contribute at least `3 * (n - 1)` pebbles.
private lemma singleton (hn : 6 ≤ n) (ha : (∑ i, a i) ≤ n + 7) {p : Fin n}
    (hp : ∀ v, a v % 2 = 0 ↔ v = p) : ∃ j, a j = 1 := by
  by_contra! h
  have hle : (∑ _i ∈ Finset.univ.erase p, 3) ≤ ∑ i ∈ Finset.univ.erase p, a i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have := (hp i).not.mpr (Finset.ne_of_mem_erase hi)
    have := h i
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at ha
  simp [Finset.card_erase_of_mem] at hle
  omega

-- After playing onto a singleton the new two cannot be the source of a reply to a
-- positive position, or its receiver if the result has no three. Left untouched it
-- excludes the shape with one six, and also the shape with one two if the receiver
-- already held a pebble before the reply.
private lemma no_reply_from_two {b : Fin n → ℕ} {j s t p : Fin n} (hj : b j = 2)
    (hp : (pebblingStep 1 b s t p = 2 ∧ 0 < b t) ∨ pebblingStep 1 b s t p = 6)
    (hrest : ∀ v, v ≠ p → pebblingStep 1 b s t v = 1) : False := by
  have hj' := hrest j
  have ht := hrest t
  simp only [pebblingStep_apply, hj] at hj' ht hp
  grind

private lemma empty_of_three (hn : 6 ≤ n) (heven : Even n) (h : Losing a)
    (ha : ∑ i, a i = n + 3) : ∃ k, a k = 0 := by
  by_contra! hpos
  obtain ⟨p, hp⟩ := unique_even hn heven h (by omega) (by rw [ha]; exact heven.add_odd (by decide))
  obtain ⟨i, hi⟩ : ∃ i, 3 ≤ a i := by
    by_contra! hle
    have hones : ∀ v ∈ Finset.univ.erase p, a v = 1 := by
      intro v hv
      have := (hp v).not.mpr (Finset.ne_of_mem_erase hv)
      have := hle v
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Finset.sum_congr rfl hones] at ha
    simp [Finset.card_erase_of_mem] at ha
    have := hle p
    omega
  obtain ⟨j, hj⟩ := singleton hn (by omega) hp
  have hij : i ≠ j := by grind
  obtain ⟨s, t, hst, hs, hc⟩ := reply h hij (by omega)
  have hb := sum_pebblingStep_add_one 1 a hij (by omega)
  have ht := sum_pebblingStep_add_one 1 _ hst hs
  obtain ⟨q, hq, hrest⟩ := (pebbling_complete_isP_iff_of_sum_eq_succ hn heven _
    (show ∑ v, pebblingStep 1 (pebblingStep 1 a i j) s t v = n + 1 by omega)).1 hc
  refine no_reply_from_two (j := j) ?_ (Or.inl ⟨hq, ?_⟩) hrest
  · simp [pebblingStep_apply, hj]
  · rw [pebblingStep_apply]
    have := hpos t
    split_ifs <;> grind

private lemma six_of_five (hn : 6 ≤ n) (heven : Even n) (h : Losing a)
    (ha : ∑ i, a i = n + 5) : ∃ p, a p = 6 ∧ ∀ v, v ≠ p → a v = 1 := by
  obtain ⟨p, hp⟩ := unique_even hn heven h (by omega) (by rw [ha]; exact heven.add_odd (by decide))
  -- If any odd pile can play onto the even pile, all piles become odd. No reply can
  -- then leave the empty pile required two pebbles lower.
  have hones (i : Fin n) (hip : i ≠ p) : a i = 1 := by
    by_contra hne
    have hi : 2 ≤ a i := by have := (hp i).not.mpr hip; omega
    have hodd (v : Fin n) : pebblingStep 1 a i p v % 2 ≠ 0 := by
      rw [parity_step hi]
      have := hp v
      split_ifs <;> grind
    obtain ⟨s, t, hst, hs, hc⟩ := reply h hip hi
    have hb := sum_pebblingStep_add_one 1 a hip hi
    have ht := sum_pebblingStep_add_one 1 _ hst hs
    obtain ⟨k, hk⟩ := empty_of_three hn heven hc (by omega)
    rw [pebblingStep_apply] at hk
    have := hodd k
    split_ifs at hk <;> grind
  refine ⟨p, ?_, hones⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    Finset.sum_congr rfl (fun i hi => hones i (Finset.ne_of_mem_erase hi))] at ha
  simp [Finset.card_erase_of_mem] at ha
  omega

private lemma not_losing_seven (hn : 6 ≤ n) (heven : Even n) (ha : ∑ i, a i = n + 7) :
    ¬ Losing a := by
  intro h
  obtain ⟨p, hp⟩ := unique_even hn heven h (by omega) (by rw [ha]; exact heven.add_odd (by decide))
  obtain ⟨j, hj⟩ := singleton hn ha.le hp
  obtain ⟨i, hi⟩ := exists_source (a := a) (by omega)
  have hij : i ≠ j := by grind
  obtain ⟨s, t, hst, hs, hc⟩ := reply h hij hi
  have hb := sum_pebblingStep_add_one 1 a hij hi
  have ht := sum_pebblingStep_add_one 1 _ hst hs
  obtain ⟨q, hq, hrest⟩ := six_of_five hn heven hc (by omega)
  have htwo : pebblingStep 1 a i j j = 2 := by simp [pebblingStep_apply, hj]
  exact no_reply_from_two htwo (Or.inr hq) hrest

-- A five, a zero, and otherwise ones: after the first move, play from the same pile
-- to the original zero. The first receiver ends with two, and all others with one.
private lemma losing_five_zero (hn : 6 ≤ n) (heven : Even n) {p z : Fin n}
    (hp : a p = 5) (hz : a z = 0) (hones : ∀ v, v ≠ p → v ≠ z → a v = 1) : Losing a := by
  have hpz : p ≠ z := by grind
  refine losing_iff.mpr fun i j hij hi hb => ?_
  have hip : i = p := by grind
  subst i
  apply losing_iff.mp hb p z hpz (by simp [pebblingStep_apply, hij, hp])
  let c := pebblingStep 1 (pebblingStep 1 a p j) p z
  have hj : c j = 2 := by
    simp only [c, pebblingStep_apply]
    grind
  have hrest (v : Fin n) (hv : v ≠ j) : c v = 1 := by
    simp only [c, pebblingStep_apply]
    grind
  have hsum : ∑ v, c v = n + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj,
      Finset.sum_congr rfl (fun v hv => hrest v (Finset.ne_of_mem_erase hv))]
    simp [Finset.card_erase_of_mem]
    omega
  exact (pebbling_complete_isP_iff_of_sum_eq_succ hn heven c hsum).2 ⟨j, hj, hrest⟩

-- A six and otherwise ones: reverse the first move to get a five and a zero.
private lemma losing_six (hn : 6 ≤ n) (heven : Even n) {p : Fin n}
    (hp : a p = 6) (hones : ∀ v, v ≠ p → a v = 1) : Losing a := by
  refine losing_iff.mpr fun i j hij hi hb => ?_
  have hip : i = p := by grind
  subst i
  apply losing_iff.mp hb j p hij.symm (by simp [pebblingStep_apply, hones j hij.symm])
  apply losing_five_zero hn heven (p := p) (z := j)
  · simp [pebblingStep_apply, hij, hp]
  · simp [pebblingStep_apply, hij.symm, hones j hij.symm]
  · intro v hvp hvj
    simp [pebblingStep_apply, hvp, hvj, hones v hvp]

-- For even totals above `n`, putting all pebbles on one vertex gives a P-position.
-- Any move would leave more than one even pile at odd total above `n`.
private lemma losing_concentrated (hn : 6 ≤ n) (heven : Even n) {m : ℕ} (hm : n < m)
    (hm' : Even m) (p : Fin n) : Losing (fun v => if v = p then m else 0) := by
  let b (v : Fin n) := if v = p then m else 0
  have hsum : ∑ v, b v = m := by simp [b]
  refine losing_iff.mpr fun i j hij hi h => ?_
  have ht := sum_pebblingStep_add_one 1 b hij hi
  have hlarge : n < ∑ v, pebblingStep 1 b i j v := by
    rw [Nat.even_iff] at hm' heven
    omega
  have ho : Odd (∑ v, pebblingStep 1 b i j v) := by
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at hm'
    omega
  obtain ⟨q, hq⟩ := unique_even hn heven h hlarge ho
  obtain ⟨v, hvj, hvq⟩ := Fin.exists_ne_and_ne_of_two_lt j q (by omega)
  have hv := (hq v).not.mpr hvq
  rw [parity_step (a := b) hi, ite_eq_right hvj] at hv
  by_cases hvp : v = p <;> simp [b, hvp, Nat.even_iff.mp hm'] at hv

@[expose] public section

/-- **All-N threshold of $(2:1)$-pebbling on $K_n$ for even $n$.** For every even $n \ge 6$, the
least number $m$ such that every $(2:1)$-pebbling game on the complete graph $K_n$ with $m$
pebbles in total is an N-game, written $m^{(2:1)}(K_n)$, exists and equals $n + 7$.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 1(e), quoting Fiorini, Lind, Woldar, and Wong (2021). -/
public theorem isLeast_pebblingAllNTotals_complete_even (n : ℕ) (hn : 6 ≤ n)
    (heven : Even n) : IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin n)) 1) (n + 7) := by
  refine ⟨fun _ ha => not_losing_seven hn heven ha, fun m hm => ?_⟩
  by_contra! hlt
  by_cases hmn : m ≤ n
  · refine hm (fun v => if (v : ℕ) < m then 1 else 0) ?_
      (pebblingGame_isP_of_forall_le _ _ _ fun v => by split <;> omega)
    rw [Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt]
    omega
  let p : Fin n := ⟨0, by omega⟩
  by_cases hme : Even m
  · exact hm _ (by simp) (losing_concentrated hn heven (by omega) hme p)
  have hm' : m = n + 1 ∨ m = n + 3 ∨ m = n + 5 := by
    rw [Nat.even_iff] at hme heven
    omega
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  rcases hm' with rfl | rfl | rfl
  · let a : Fin (r + 2) → ℕ := Fin.cons 2 (fun _ => 1)
    have ha : ∑ i, a i = r + 2 + 1 := by simp [a, Fin.sum_univ_succ]; omega
    refine hm a ha ((pebbling_complete_isP_iff_of_sum_eq_succ hn heven a ha).2
      ⟨0, by simp [a], ?_⟩)
    intro v hv
    cases v using Fin.cases <;> simp_all [a]
  · let a : Fin (r + 2) → ℕ := Fin.cons 5 (Fin.cons 0 fun _ => 1)
    refine hm a (by simp [a, Fin.sum_univ_succ]; omega)
      (losing_five_zero hn heven (p := 0) (z := Fin.succ 0) (by simp [a]) (by simp [a]) ?_)
    intro v hv hz
    cases v using Fin.cases with
    | zero => contradiction
    | succ v => cases v using Fin.cases <;> simp_all [a]
  · let a : Fin (r + 2) → ℕ := Fin.cons 6 (fun _ => 1)
    refine hm a (by simp [a, Fin.sum_univ_succ]; omega)
      (losing_six hn heven (p := 0) (by simp [a]) ?_)
    intro v hv
    cases v using Fin.cases <;> simp_all [a]

end

end MetaMathlibExt
