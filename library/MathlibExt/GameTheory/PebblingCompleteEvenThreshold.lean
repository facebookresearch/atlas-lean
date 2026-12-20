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
# All-N threshold of `(2:1)`-pebbling on an even complete graph

For even `n ≥ 6`, the least all-N total for `(2:1)`-pebbling on `K_n` is `n + 7`.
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

-- With a vacant vertex, playing there tests what a forced reply can leave behind.
private lemma small_losing_with_zero (h : Losing a) (ha : (∑ i, a i) ≤ n + 1)
    (ho : Odd (∑ i, a i)) {z i : Fin n} (hz : a z = 0) (hi : 2 ≤ a i) :
    a i = 5 ∧ ∀ v, v ≠ i → a v = 0 := by
  induction hsum : ∑ i, a i using Nat.strong_induction_on generalizing a z i with
  | ind m ih =>
    have respond (p q : Fin n) (hpq : p ≠ q) (hp : 2 ≤ a p) :
        ∃ s t, s ≠ t ∧ 2 ≤ pebblingStep 1 a p q s ∧
          let c := pebblingStep 1 (pebblingStep 1 a p q) s t
          (∀ v, c v ≤ 1) ∨ (∀ v, c v = 0 ∨ c v = 5) := by
      obtain ⟨s, t, hst, hs, hc⟩ := reply h hpq hp
      refine ⟨s, t, hst, hs, ?_⟩
      let c := pebblingStep 1 (pebblingStep 1 a p q) s t
      have htotal := sum_pebblingStep_add_one 1 a hpq hp
      have hsum' : (∑ v, c v) + 1 = ∑ v, pebblingStep 1 a p q v :=
        sum_pebblingStep_add_one 1 _ hst hs
      by_cases hsmall : ∀ v, c v ≤ 1
      · exact .inl hsmall
      push Not at hsmall
      obtain ⟨u, hu⟩ := hsmall
      obtain ⟨w, hw⟩ : ∃ w, c w = 0 := by
        by_contra! hpos
        have hle : (∑ _v : Fin n, 1) ≤ ∑ v, c v :=
          Finset.sum_le_sum fun v _ => Nat.pos_of_ne_zero (hpos v)
        simp at hle
        omega
      rw [Nat.odd_iff] at ho
      obtain ⟨hu', hrest⟩ := ih (∑ v, c v) (by omega) (a := c) hc (by omega)
        (by rw [Nat.odd_iff]; omega) hw hu rfl
      right
      intro v
      by_cases hv : v = u
      · exact Or.inr (hv.symm ▸ hu')
      · exact Or.inl (hrest v hv)
    let b := pebblingStep 1 a i z
    obtain ⟨s, t, hst, hs, hc⟩ := respond i z (by grind) hi
    change 2 ≤ b s at hs
    have hbz : b z = 1 := by simp [b, pebblingStep_apply, hz]
    have hsz : s ≠ z := by grind
    have hc' : ∀ v, pebblingStep 1 b s t v ≤ 1 := by
      refine hc.resolve_right fun he => ?_
      have hez : pebblingStep 1 b s t z = 0 ∨ pebblingStep 1 b s t z = 5 := he z
      rw [pebblingStep_apply, hbz, ite_eq_right hsz.symm] at hez
      split at hez <;> omega
    have hbs : b s ≤ 3 := by
      have := hc' s
      simp [pebblingStep_apply, hst] at this
      omega
    have hother (v) (hv : v ≠ s) : b v ≤ 1 := by
      have := hc' v
      rw [pebblingStep_apply, ite_eq_right hv] at this
      split at this <;> omega
    -- A singleton would allow the same move to leave two sources, both too small
    -- for a reply to produce a five.
    have hne (j) : a j ≠ 1 := by
      intro hj
      have hij : i ≠ j := by grind
      let d := pebblingStep 1 a i j
      have hsj : s ≠ j := by
        intro heq
        subst s
        simp [b, pebblingStep_apply, hsz, hij.symm, hj] at hs
      have hds : d s = b s := by simp [d, b, pebblingStep_apply, hsj, hsz]
      have hdj : d j = 2 := by simp [d, pebblingStep_apply, hj]
      obtain ⟨u, v, -, -, he⟩ := respond i j hij hi
      obtain ⟨w, hw, hw₂, hw₃⟩ : ∃ w, w ≠ u ∧ 2 ≤ d w ∧ d w ≤ 3 := by
        by_cases hsu : s = u
        · exact ⟨j, by grind, hdj.ge, by omega⟩
        · exact ⟨s, hsu, by omega, by omega⟩
      have hw' : pebblingStep 1 d u v w ≤ 1 ∨
          pebblingStep 1 d u v w = 0 ∨ pebblingStep 1 d u v w = 5 :=
        he.imp (fun h => h w) (fun h => h w)
      rw [pebblingStep_apply, ite_eq_right hw] at hw'
      split at hw' <;> omega
    have hrest (v) (hvi : v ≠ i) (hvs : v ≠ s) : a v = 0 := by
      have := hother v hvs
      simp only [b, pebblingStep_apply, hvi] at this
      grind
    rw [Nat.odd_iff] at ho
    by_cases hsi : s = i
    · subst s
      rw [Fintype.sum_eq_single i fun v hv => hrest v hv hv] at ho
      simp only [b, pebblingStep_apply] at hs hbs
      exact ⟨by grind, fun v hv => hrest v hv hv⟩
    -- The two possible sources would have to hold two and three. Moving onto
    -- the three leaves only a four, so the reply leaves a two.
    have his := hother i (Ne.symm hsi)
    simp only [b, pebblingStep_apply] at hs hbs his
    rw [Fintype.sum_eq_add i s (Ne.symm hsi) (fun v hv => hrest v hv.1 hv.2)] at ho
    obtain ⟨p, q, hp, hq, hzero⟩ : ∃ p q, a p = 2 ∧ a q = 3 ∧
        ∀ v, v ≠ p → v ≠ q → a v = 0 := by
      by_cases hep : a i = 2
      · exact ⟨i, s, hep, by grind, hrest⟩
      · exact ⟨s, i, by grind, by grind, fun v hvs hvi => hrest v hvi hvs⟩
    obtain ⟨u, v, huv, hu, he⟩ := respond p q (by grind) hp.ge
    have huq : u = q := by
      simp only [pebblingStep_apply] at hu
      grind
    subst u
    have htwo : pebblingStep 1 (pebblingStep 1 a p q) q v q = 2 := by
      simp [pebblingStep_apply, huv, hq]
    rcases he with he | he <;> have := he q <;> omega

/-- **The first total above the number of vertices for even complete graphs.** For even
$n \ge 6$, in normal-play $(2:1)$-pebbling on $K_n$, a position with $n+1$ pebbles is losing
for the player to move if and only if one vertex holds two pebbles and every other vertex
holds one. -/
public theorem pebbling_complete_isP_iff_of_sum_eq_succ (hn : 6 ≤ n) (heven : Even n)
    (a : Fin n → ℕ) (ha : ∑ i, a i = n + 1) :
    IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) a ↔
      ∃ i, a i = 2 ∧ ∀ k, k ≠ i → a k = 1 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_source (a := a) (by omega)
    have hpos (v) : 1 ≤ a v := by
      by_contra! hv
      obtain ⟨hp, hrest⟩ := small_losing_with_zero h ha.le
        (by rw [ha]; exact heven.add_odd (by decide)) (show a v = 0 by omega) hi
      rw [Fintype.sum_eq_single i hrest, hp] at ha
      omega
    let b (v : Fin n) := 1 + if v = i then 1 else 0
    have hle (v) (_ : v ∈ Finset.univ) : b v ≤ a v := by unfold b; split <;> grind
    have hsum : (∑ v, b v) = ∑ v, a v := by simp [b, Finset.sum_add_distrib, ha]
    have heq (v) := (Finset.sum_eq_sum_iff_of_le hle).mp hsum v (Finset.mem_univ _)
    exact ⟨i, by simp [← heq i, b], fun v hv => by simp [← heq v, b, hv]⟩
  · rintro ⟨i, hi, hones⟩
    refine losing_iff.mpr fun s t hst hs hb => ?_
    have hsi : s = i := by grind
    subst s
    apply losing_iff.mp hb t i hst.symm (by simp [pebblingStep_apply, hones t hst.symm])
    apply pebblingGame_isP_of_forall_le
    intro v
    simp only [pebblingStep_apply]
    grind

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

end MetaMathlibExt
