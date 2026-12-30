/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals
public import Mathlib.Order.Minimal
public import MathlibExt.Combinatorics.Enumerative.PegReversals
import Mathlib.Data.Fintype.Perm
import MathlibExt.Combinatorics.Enumerative.PegInflation

/-!
# Generators of interval-reversal balls

For positive `k`, the maximal clean compact generators of the interval-reversal ball are exactly
those clean signed pegs of size `2 * k + 1` that lie in the oriented radius-`k` ball. Each has
oriented distance exactly `k`, and their grids cover precisely the ordinary permutations sortable
in at most `k` interval reversals.

## References

* [G. Cerbai and L. Ferrari, *Permutation patterns in genome rearrangement problems: the
  reversal model* (Discrete Applied Mathematics 279, pp. 34–48)][cerbaiFerrari2020reversal].
* [G. Cerbai and L. Ferrari, *Permutation patterns in genome rearrangement problems: the
  reversal model* (arXiv v1, Theorem 2.7 and Corollary 2.9)][cerbaiFerrari2019reversal].
-/

namespace ReversalPattern

open PegInflation
open Cslib.Bioinformatics.Rearrangement.SortingByReversals (USortableIn revBlock)

private structure Cut (n : ℕ) where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  bounded : hi ≤ n

private def Cut.mid {n : ℕ} (c : Cut n) (i : Fin n) := c.lo ≤ i.val ∧ i.val < c.hi

private instance Cut.instDecidableMid {n : ℕ} (c : Cut n) (i : Fin n) : Decidable (c.mid i) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def Cut.rev {n : ℕ} (c : Cut n) (i : Fin n) : Fin n :=
  ⟨if c.mid i then c.lo + c.hi - 1 - i.val else i.val, by
    have := c.bounded
    split_ifs with h
    · obtain ⟨_, _⟩ := h
      omega
    · exact i.isLt⟩

private theorem Cut.rev_val {n : ℕ} (c : Cut n) (i : Fin n) :
    (c.rev i).val = if c.mid i then c.lo + c.hi - 1 - i.val else i.val := rfl

private theorem Cut.mid_rev {n : ℕ} (c : Cut n) (i : Fin n) : c.mid (c.rev i) ↔ c.mid i := by
  grind [Cut.mid, Cut.rev_val]

private theorem Cut.rev_rev {n : ℕ} (c : Cut n) (i : Fin n) : c.rev (c.rev i) = i := by
  apply Fin.ext
  simp only [Cut.rev_val, Cut.mid_rev]
  split_ifs with h
  · obtain ⟨_, _⟩ := h
    omega
  · rfl

private theorem Cut.rev_lt {n : ℕ} (c : Cut n) (i j : Fin n) :
    c.rev i < c.rev j ↔ if c.mid i ∧ c.mid j then j < i else i < j := by
  grind [Fin.lt_def, Cut.rev_val, Cut.mid]

private def Cut.perm {n : ℕ} (c : Cut n) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm c.rev c.rev_rev

private def flip (p : Peg) (c : Cut p.size) : Peg where
  size := p.size
  perm := c.perm.trans p.perm
  mark i := if c.mid i then -p.mark (c.rev i) else p.mark (c.rev i)

private theorem flip_flip (p : Peg) (c : Cut p.size) : flip (flip p c) c = p := by
  cases p with
  | mk n σ s =>
    simp only [flip, Peg.mk.injEq, heq_eq_eq, true_and]
    constructor
    · exact Equiv.ext fun i => congrArg σ (c.rev_rev i)
    · funext i
      simp only [Cut.mid_rev, Cut.rev_rev]
      split_ifs <;> simp

private def Cut.zone {n : ℕ} (c : Cut n) (i : Fin n) : Fin 3 :=
  if i.val < c.lo then 0 else if i.val < c.hi then 1 else 2

private theorem Cut.zone_mono {n : ℕ} (c : Cut n) : Monotone c.zone := by
  intro i j hij
  simp only [Cut.zone, Fin.le_def] at *
  split_ifs <;> simp_all <;> omega

private theorem Cut.zone_one {n : ℕ} (c : Cut n) (i : Fin n) : c.zone i = 1 ↔ c.mid i := by
  simp only [Cut.zone, Cut.mid]
  split_ifs <;> simp_all

private theorem zone_of_mono {n : ℕ} (z : Fin n → Fin 3) (hz : Monotone z) :
    ∃ c : Cut n, ∀ i, z i = 1 ↔ c.mid i := by
  obtain ⟨l, hl, hL⟩ := exists_cut (fun i => z i < 1) fun i j hij hj =>
    lt_of_le_of_lt (hz hij.le) hj
  obtain ⟨r, hr, hR⟩ := exists_cut (fun i => z i < 2) fun i j hij hj =>
    lt_of_le_of_lt (hz hij.le) hj
  have hlr : l ≤ r := by
    by_contra! h
    let i : Fin n := ⟨r, by omega⟩
    have h₁ := (hL i).2 h
    have h₂ := (hR i).1 (lt_trans h₁ (by decide))
    exact (lt_irrefl r) h₂
  refine ⟨⟨l, r, hlr, hr⟩, fun i => ?_⟩
  have h₁ := hL i
  have h₂ := hR i
  simp only [Fin.lt_def] at h₁ h₂
  change (z i = 1) ↔ l ≤ i.val ∧ i.val < r
  rw [Fin.ext_iff]
  change ((z i).val = 1) ↔ _
  omega

private theorem ball_succ (q : Peg) (k : ℕ) :
    q.InBall .interval (k + 1) ↔ ∃ c : Cut q.size, (flip q c).InBall .interval k := by
  unfold Peg.InBall
  simp only [sorts, decide_eq_true_eq]
  have key (c : Cut q.size) (z : Fin q.size → Fin 3) (hz : ∀ i, z i = 1 ↔ c.mid i) :
      sorts .interval (fun i j => decide (q.perm i < q.perm j)) k
          (fun i j => if z i = 1 ∧ z j = 1 then decide (j < i) else decide (i < j))
          (fun i => if z i = 1 then -q.mark i else q.mark i) = true ↔
        (flip q c).InBall .interval k := by
    rw [← sorts_relabel_iff .interval c.perm]
    have hord (i j : Fin q.size) :
        (if z (c.rev i) = 1 ∧ z (c.rev j) = 1 then decide (c.rev j < c.rev i)
          else decide (c.rev i < c.rev j)) = decide (i < j) := by
      simp only [hz, Cut.mid_rev, Cut.rev_lt]
      split_ifs <;> grind
    have happ (i : Fin q.size) : c.perm i = c.rev i := rfl
    simp only [happ, hord]
    simp only [hz, Cut.mid_rev]
    rfl
  constructor
  · rintro ⟨z, hm, _, hs⟩
    obtain ⟨c, hc⟩ := zone_of_mono z (monotone_iff_forall_lt.mpr fun i j hij =>
      hm i j (by simpa using hij))
    exact ⟨c, (key c z hc).mp hs⟩
  · rintro ⟨c, hc⟩
    exact ⟨c.zone, fun _ _ hij => c.zone_mono hij.le,
      by simp, (key c c.zone c.zone_one).mpr hc⟩

private theorem grid_flip {p q : Peg} {b : Fin q.size → Fin p.size} (h : PegGrid p q b)
    (d : Cut p.size) (c : Cut q.size) (ha : ∀ i, d.mid (b i) ↔ c.mid i) :
    PegGrid (flip p d) (flip q c) (fun i => d.rev (b (c.rev i))) := by
  have hm : Monotone b := monotone_iff_forall_lt.mpr h.1
  have he (i : Fin q.size) : d.mid (d.rev (b (c.rev i))) ↔ c.mid i :=
    (d.mid_rev _).trans ((ha _).trans (c.mid_rev i))
  refine ⟨fun (i j : Fin q.size) hij => ?_, fun (i j : Fin q.size) hne => ?_,
    fun (i j : Fin q.size) hij heq => ?_, fun (i : Fin q.size) => ?_⟩
  · change d.rev (b (c.rev i)) ≤ d.rev (b (c.rev j))
    apply le_of_not_gt
    change i < j at hij
    rw [d.rev_lt]
    simp only [ha, Cut.mid_rev]
    by_cases both : c.mid j ∧ c.mid i
    · have hji : c.rev j ≤ c.rev i := ((c.rev_lt j i).2 (by simp [both.1, both.2, hij])).le
      simpa [both.1, both.2] using not_lt_of_ge (hm hji)
    · have hij' : c.rev i ≤ c.rev j := ((c.rev_lt i j).2 (by grind)).le
      simpa only [both, ite_false] using not_lt_of_ge (hm hij')
  · change q.perm (c.rev i) < q.perm (c.rev j) ↔
      p.perm (d.rev (d.rev (b (c.rev i)))) < p.perm (d.rev (d.rev (b (c.rev j))))
    simp only [Cut.rev_rev]
    exact h.2.1 _ _ fun e => hne (congrArg d.rev e)
  · change i < j at hij
    have hb : b (c.rev i) = b (c.rev j) := d.perm.injective heq
    change ((if d.mid (d.rev (b (c.rev i))) then -p.mark _ else p.mark _) = 1 ∧
        q.perm (c.rev i) < q.perm (c.rev j)) ∨ _
    change _ ∨ ((if d.mid (d.rev (b (c.rev i))) then -p.mark _ else p.mark _) = -1 ∧
        q.perm (c.rev j) < q.perm (c.rev i))
    simp only [he, Cut.rev_rev]
    have hmij : c.mid i ↔ c.mid j := by
      rw [← c.mid_rev i, ← c.mid_rev j, ← ha, ← ha, hb]
    by_cases hi : c.mid i
    · have hj := hmij.mp hi
      have hji : c.rev j < c.rev i := (c.rev_lt j i).2 (by simpa only [hi, hj, and_self,
        ite_true] using hij)
      rcases h.2.2.1 _ _ hji hb.symm with ⟨hs, hv⟩ | ⟨hs, hv⟩
      · exact Or.inr ⟨by simp [hi, hb, hs], hv⟩
      · exact Or.inl ⟨by simp [hi, hb, hs], hv⟩
    · have hij' : c.rev i < c.rev j := (c.rev_lt i j).2 (by simpa [hi] using hij)
      simpa only [hi, ite_false] using h.2.2.1 _ _ hij' hb
  · change (if c.mid i then -q.mark (c.rev i) else q.mark (c.rev i)) = 0 ∨ _
    change _ ∨ (if c.mid i then -q.mark (c.rev i) else q.mark (c.rev i)) =
      (if d.mid (d.rev (b (c.rev i))) then -p.mark _ else p.mark _)
    simp only [he, Cut.rev_rev]
    rcases h.2.2.2 (c.rev i) with hs | hs <;> by_cases hi : c.mid i <;> simp [hs, hi]

private theorem ball_of_grid {p q : Peg} {b : Fin q.size → Fin p.size} (h : PegGrid p q b)
    {k : ℕ} (hp : p.InBall .interval k) : q.InBall .interval k := by
  induction k generalizing p q with
  | zero => exact ball_zero_of_grid h hp
  | succ k ih =>
    obtain ⟨d, hd⟩ := (ball_succ p k).mp hp
    have hm : Monotone b := monotone_iff_forall_lt.mpr h.1
    obtain ⟨c, hc⟩ := zone_of_mono _ (d.zone_mono.comp hm)
    exact (ball_succ q k).mpr ⟨c, ih (grid_flip h d c fun i =>
      (d.zone_one (b i)).symm.trans (hc i)) hd⟩

-- Oriented endpoints use the gaps between consecutive values as coordinates.
-- A positive entry v runs from v to v+1; a negative entry runs the other way.
private def tip (p : Peg) (i : Fin p.size) (right : Bool) : ℕ :=
  (p.perm i).val + if (p.mark i = -1) = (right = false) then 1 else 0

private theorem clean_iff_tips {p : Peg} (hs : ∀ i, p.mark i ≠ 0) : p.Clean ↔
    ∀ i j : Fin p.size, i.val + 1 = j.val → tip p i true ≠ tip p j false := by
  have hn : (1 : SignType) ≠ -1 := by decide
  constructor <;> intro h i j hij
  · have hc := h i j hij
    have hv : (p.perm i).val ≠ (p.perm j).val := fun he => by
      have := congrArg Fin.val (p.perm.injective (Fin.ext he))
      omega
    rcases signType_cases _ (hs i) with hi | hi <;>
      rcases signType_cases _ (hs j) with hj | hj <;> simp [tip, hi, hj] <;> grind
  · have hc := h i j hij
    rcases signType_cases _ (hs i) with hi | hi <;>
      rcases signType_cases _ (hs j) with hj | hj <;> simp_all [tip]
    omega

private def bump (a x : ℕ) := if x ≤ a then x else x + 1

private theorem bump_inj (a : ℕ) : Function.Injective (bump a) := by
  intro x y h
  unfold bump at h
  split_ifs at h <;> omega

private theorem bump_ne (a x : ℕ) : bump a x ≠ a + 1 := by
  unfold bump
  split_ifs <;> omega

-- The two copies share a new endpoint; all other endpoints follow the same injection.
private theorem tip_split (p : Peg) (j : Fin p.size) (i : Fin (p.size + 1)) (r : Bool) :
    tip (splitPeg p j) i r =
      if i.val = j.val + (if r then 0 else 1) then (p.perm j).val + 1
      else bump (p.perm j).val (tip p (j.predAbove i) r) := by
  have hv (x : Fin (p.size + 1)) (hx : j.predAbove x ≠ j) :
      (p.perm (j.predAbove x)).val ≠ (p.perm j).val :=
    fun h => hx (p.perm.injective (Fin.ext h))
  simp only [tip, splitPeg_perm_val, splitPeg_mark, bump]
  by_cases h : j.predAbove i = j
  · simp only [h]
    rcases (predAbove_eq_self_iff j i).mp h with h₁ | h₂
    · have e : i = j.castSucc := Fin.ext h₁
      rw [e, splitVal_first]
      cases r <;> by_cases hn : p.mark j = -1 <;> simp [hn]
    · have e : i = j.succ := Fin.ext h₂
      rw [e, splitVal_second]
      cases r <;> by_cases hn : p.mark j = -1 <;> simp [hn]
  · rw [splitVal_of_ne h]
    have he := mt (predAbove_eq_self_iff j i).mpr h
    have hne := hv i h
    cases r <;> by_cases hn : p.mark (j.predAbove i) = -1 <;>
      simp [hn, not_or.mp he] <;> split_ifs <;> omega

private theorem tip_flip (p : Peg) (c : Cut p.size) (hs : ∀ i, p.mark i ≠ 0)
    (i : Fin p.size) (r : Bool) :
    tip (flip p c) i r = tip p (c.rev i) (if c.mid i then !r else r) := by
  change (p.perm (c.rev i)).val + _ = _
  rcases signType_cases _ (hs (c.rev i)) with h | h <;>
    cases r <;> by_cases hm : c.mid i <;> simp [tip, flip, hm, h]

private theorem signed_split {p : Peg} (hs : ∀ i, p.mark i ≠ 0) (j : Fin p.size) :
    ∀ i, (splitPeg p j).mark i ≠ 0 := fun i => hs (j.predAbove i)

private theorem signed_flip {p : Peg} (hs : ∀ i, p.mark i ≠ 0) (c : Cut p.size) :
    ∀ i, (flip p c).mark i ≠ 0 := by
  intro (i : Fin p.size)
  rcases signType_cases _ (hs (c.rev i)) with h | h <;> by_cases hm : c.mid i <;> simp [flip, hm, h]

-- Record the value of a common endpoint, or that the two endpoints differ.
private def Seams (p : Peg) (g : ℕ → Option ℕ) : Prop := ∀ i j : Fin p.size,
  i.val + 1 = j.val → match g j.val with
    | none => tip p i true ≠ tip p j false
    | some a => tip p i true = a ∧ tip p j false = a

private theorem split_seams {p : Peg} {g : ℕ → Option ℕ} (h : Seams p g) (t : Fin p.size) :
    Seams (splitPeg p t) fun y => if y = t.val + 1 then some ((p.perm t).val + 1)
      else (g (if y ≤ t.val then y else y - 1)).map (bump (p.perm t).val) := by
  refine fun (i j : Fin (p.size + 1)) hij => ?_
  change i.val + 1 = j.val at hij
  by_cases e : j.val = t.val + 1
  · have e' : i.val = t.val := by omega
    simp [e, tip_split, e']
  · have e' : i.val ≠ t.val := by omega
    have hh := h _ _ (predAbove_adjacent t hij e')
    have hj : (if j.val ≤ t.val then j.val else j.val - 1) = (t.predAbove j).val := by
      by_cases hle : j.val ≤ t.val
      · rw [ite_eq_left hle, Fin.predAbove_of_le_castSucc _ _ hle]
        rfl
      · rw [ite_eq_right hle, Fin.predAbove_of_castSucc_lt _ _ (show t.val < j.val by omega)]
        rfl
    simp only [e, ite_false, hj]
    cases hg : g (t.predAbove j).val with
    | none =>
      simp only [hg] at hh
      simpa [tip_split, e, e'] using (bump_inj (p.perm t).val).ne hh
    | some v =>
      simp only [hg] at hh
      simp [tip_split, e, e', hh.1, hh.2]

private theorem clean_between_seams {p : Peg} (hs : ∀ i, p.mark i ≠ 0) (c : Cut p.size)
    {a b : ℕ} (hab : a ≠ b) (hl : 0 < c.lo) (hr : c.hi < p.size) (hlr : c.lo < c.hi)
    (h : Seams p fun y => if y = c.lo then some a else if y = c.hi then some b else none) :
    (flip p c).Clean := by
  apply (clean_iff_tips (signed_flip hs c)).mpr
  refine fun (i j : Fin p.size) hij => ?_
  change i.val + 1 = j.val at hij
  simp only [tip_flip p c hs]
  have hl₁ : (⟨c.lo - 1, by omega⟩ : Fin p.size).val + 1 = c.lo := by simp only; omega
  have hL := h ⟨c.lo - 1, by omega⟩ ⟨c.lo, by omega⟩ hl₁
  have hr₁ : (⟨c.hi - 1, by omega⟩ : Fin p.size).val + 1 = c.hi := by simp only; omega
  have hR := h ⟨c.hi - 1, by omega⟩ ⟨c.hi, hr⟩ hr₁
  simp only [ite_true] at hL
  simp only [show c.hi ≠ c.lo by omega, ite_false, ite_true] at hR
  by_cases hi : c.mid i <;> by_cases hj : c.mid j
  · have ei := c.rev_val i
    have ej := c.rev_val j
    simp only [hi, hj, ite_true] at ei ej ⊢
    obtain ⟨_, _⟩ := hi
    obtain ⟨_, _⟩ := hj
    have hs' := h (c.rev j) (c.rev i) (by omega)
    simp only [show (c.rev i).val ≠ c.lo by omega, show (c.rev i).val ≠ c.hi by omega,
      ite_false] at hs'
    exact Ne.symm hs'
  · have ei : c.rev i = ⟨c.lo, by omega⟩ := by
      apply Fin.ext
      simp only [Cut.rev_val, hi, ite_true]
      unfold Cut.mid at hi hj
      omega
    have ej : c.rev j = ⟨c.hi, hr⟩ := by
      apply Fin.ext
      simp only [Cut.rev_val, hj, ite_false]
      unfold Cut.mid at hi hj
      omega
    simpa only [hi, hj, ite_true, ite_false, Bool.not_true, ei, ej, hL.2, hR.2] using hab
  · have ei : c.rev i = ⟨c.lo - 1, by omega⟩ := by
      apply Fin.ext
      simp only [Cut.rev_val, hi, ite_false]
      unfold Cut.mid at hi hj
      omega
    have ej : c.rev j = ⟨c.hi - 1, by omega⟩ := by
      apply Fin.ext
      simp only [Cut.rev_val, hj, ite_true]
      unfold Cut.mid at hi hj
      omega
    simpa only [hi, hj, ite_true, ite_false, Bool.not_false, ei, ej, hL.1, hR.1] using hab
  · have ei : c.rev i = i := Fin.ext (by simp [Cut.rev_val, hi])
    have ej : c.rev j = j := Fin.ext (by simp [Cut.rev_val, hj])
    simp only [hi, hj, ite_false, ei, ej]
    have hs' := h i j hij
    unfold Cut.mid at hi hj
    simpa only [show j.val ≠ c.lo by omega, show j.val ≠ c.hi by omega, ite_false] using hs'

private def inner {p : Peg} (u : Fin p.size) (v : Fin (p.size + 1)) (hvu : v.val ≤ u.val) :
    Cut ((splitPeg p u).size + 1) :=
  ⟨v.val + 1, u.val + 2, by omega, Nat.add_le_add_right u.isLt.le 2⟩

private theorem clean_step {p : Peg} (hc : p.Clean) (hs : ∀ i, p.mark i ≠ 0)
    (u : Fin p.size) (v : Fin (p.size + 1)) (hvu : v.val ≤ u.val) :
    (flip (splitPeg (splitPeg p u) v) (inner u v hvu)).Clean := by
  have h₀ : Seams p (fun _ => none) := (clean_iff_tips hs).mp hc
  have h₁ := split_seams (split_seams h₀ u) v
  apply clean_between_seams (signed_split (signed_split hs u) v) _
    (Ne.symm (bump_ne ((splitPeg p u).perm v).val ((p.perm u).val + 1)))
  · exact Nat.succ_pos _
  · change u.val + 2 < p.size + 2
    have := u.isLt
    omega
  · change v.val + 1 < u.val + 2
    omega
  · convert h₁ using 1
    funext y
    have he : (if y ≤ v.val then y else y - 1) = u.val + 1 ↔ y = u.val + 2 := by
      split_ifs <;> omega
    simp only [inner, he, Option.map_none]
    let a := ((splitPeg p u).perm v).val + 1
    let b := (p.perm u).val + 1
    let f := bump ((splitPeg p u).perm v).val
    change (if y = v.val + 1 then some a else if y = u.val + 2 then some (f b) else none) =
      if y = v.val + 1 then some a else (if y = u.val + 2 then some b else none).map f
    split_ifs <;> rfl

private structure Generator (k : ℕ) (p : Peg) : Prop where
  size_eq : p.size = 2 * k + 1
  signed : ∀ i, p.mark i ≠ 0
  clean : p.Clean
  ball : p.InBall .interval k

private def Covered (k : ℕ) (q : Peg) : Prop :=
  ∃ p : Peg, Generator k p ∧ ∃ b, PegGrid p q b

private theorem covered_flip {k : ℕ} {q : Peg} (h : Covered k q) (c : Cut q.size) :
    Covered (k + 1) (flip q c) := by
  obtain ⟨p, hp, b, hg⟩ := h
  have hpos : 0 < p.size := by rw [hp.size_eq]; omega
  let u := cutBlock b hpos c.hi c.bounded
  let f (i : Fin q.size) := (if c.hi ≤ i.val then u.castSucc else u.succ).succAbove (b i)
  obtain ⟨hf, hright⟩ := split_grid hg hp.signed hpos c.hi c.bounded
  change PegGrid (splitPeg p u) q f at hf
  change ∀ i, (f i).val < u.val + 1 ↔ i.val < c.hi at hright
  have hp₁ := signed_split hp.signed u
  have hpos₁ : 0 < (splitPeg p u).size := Nat.succ_pos _
  have hl := c.ordered.trans c.bounded
  let v := cutBlock f hpos₁ c.lo hl
  let g (i : Fin q.size) := (if c.lo ≤ i.val then v.castSucc else v.succ).succAbove (f i)
  obtain ⟨hg, hleft⟩ := split_grid hf hp₁ hpos₁ c.lo hl
  change PegGrid (splitPeg (splitPeg p u) v) q g at hg
  change ∀ i, (g i).val < v.val + 1 ↔ i.val < c.lo at hleft
  have hvu : v.val ≤ u.val := by
    by_cases hz : c.lo = 0
    · simp [v, cutBlock, hz]
    · have e : v = f ⟨c.lo - 1, by omega⟩ := by simp [v, cutBlock, hz]
      rw [e]
      have := (hright ⟨c.lo - 1, by omega⟩).2 (by have := c.ordered; simp only; omega)
      omega
  let d := inner u v hvu
  have aligned (i : Fin q.size) : d.mid (g i) ↔ c.mid i := by
    have he : (g i).val < u.val + 2 ↔ (f i).val < u.val + 1 := by
      simp only [g, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
      split_ifs <;> omega
    have := hleft i
    have := hright i
    change v.val + 1 ≤ (g i).val ∧ (g i).val < u.val + 2 ↔ c.lo ≤ i.val ∧ i.val < c.hi
    omega
  let p' := splitPeg (splitPeg p u) v
  have hb₁ := ball_of_grid (pegGrid_splitPeg p u (hp.signed u)) hp.ball
  have hb₂ := ball_of_grid (pegGrid_splitPeg (splitPeg p u) v (hp₁ v)) hb₁
  refine ⟨flip p' d, ⟨?_, signed_flip (signed_split hp₁ v) d, clean_step hp.clean hp.signed u v hvu,
    (ball_succ _ _).mpr ⟨d, ?_⟩⟩, _, grid_flip hg d c aligned⟩
  · change p.size + 1 + 1 = _
    rw [hp.size_eq]
    omega
  · exact (flip_flip p' d).symm ▸ (show p'.InBall .interval k from hb₂)

private theorem covered_of_ball {k : ℕ} {q : Peg} (hq : q.InBall .interval k) : Covered k q := by
  induction k generalizing q with
  | zero =>
    exact ⟨unitPeg, ⟨rfl, unitPeg_signed, unitPeg_clean, unitPeg_ball .interval⟩,
      grid_unit_of_ball hq⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := (ball_succ q k).mp hq
    simpa only [flip_flip] using covered_flip (ih hc) c

private theorem size_le_of_ball {k : ℕ} {q : Peg} (hc : q.Clean) (hq : q.InBall .interval k) :
    q.size ≤ 2 * k + 1 := by
  obtain ⟨p, hp, b, hb⟩ := covered_of_ball hq
  obtain ⟨e, he, _, _⟩ := le_of_clean_pegGrid hc hb
  have hm : StrictMono e := fun _ _ => he _ _
  simpa only [Fintype.card_fin, hp.size_eq] using Fintype.card_le_of_injective e hm.injective

private theorem generator_iff_maximal {k : ℕ} {p : Peg} : Generator k p ↔
    Maximal (fun q : Peg => q.Clean ∧ q.InBall .interval k) p := by
  constructor
  · intro h
    refine ⟨⟨h.clean, h.ball⟩, fun q hq hpq => ?_⟩
    obtain ⟨e, he, hv, hs⟩ := hpq
    have hm : StrictMono e := fun _ _ => he _ _
    have hle := size_le_of_ball hq.1 hq.2
    have heq : Fintype.card (Fin p.size) = Fintype.card (Fin q.size) := by
      have := Fintype.card_le_of_injective e hm.injective
      simp only [Fintype.card_fin, h.size_eq] at this ⊢
      omega
    let f := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
      ⟨hm.injective, heq⟩)
    have hf (x : Fin q.size) : e (f.symm x) = x := f.apply_symm_apply x
    refine ⟨f.symm, fun i j hij => hm.lt_iff_lt.mp (by simpa only [hf] using hij),
      fun i j => ?_, fun i => ?_⟩
    · simpa only [hf] using (hv (f.symm i) (f.symm j)).symm
    · have hi := (hs (f.symm i)).resolve_left (h.signed _)
      exact Or.inr (by simpa only [hf] using hi.symm)
  · intro h
    obtain ⟨q, hq, b, hb⟩ := covered_of_ball h.1.2
    have hpq := le_of_clean_pegGrid h.1.1 hb
    have hqp := h.2 ⟨hq.clean, hq.ball⟩ hpq
    exact (eq_of_le_of_le hpq hqp hq.signed) ▸ hq

private abbrev line {n : ℕ} (σ : Equiv.Perm (Fin n)) :=
  List.ofFn (fun i => Int.ofNat ((σ i).val + 1))

private theorem line_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    USortableIn 0 n (line σ) ↔ (dots σ).InBall .interval 0 := by
  have hz (L : List Int) : USortableIn 0 n L ↔ L = (List.Icc 1 n).map Int.ofNat :=
    ⟨fun h => by cases h; rfl, fun h => h ▸ USortableIn.done n⟩
  have hl : line σ = (oneLine σ).map Int.ofNat := List.map_ofFn.symm
  rw [hz, hl, (List.map_injective_iff.mpr Int.ofNat_injective).eq_iff, List.Icc,
    Nat.add_one_sub_one, oneLine_eq_range'_iff, inBall_zero_iff]
  simp [dots]
  rfl

private theorem flip_dots {n : ℕ} (c : Cut n) (σ : Equiv.Perm (Fin n)) :
    flip (dots σ) c = dots (c.perm.trans σ) := by
  simp only [flip, dots, neg_zero, ite_self]

private theorem line_flip {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Cut n) (hc : c.lo < c.hi) :
    revBlock (line σ) c.lo (c.hi - 1) = line (c.perm.trans σ) := by
  have h₁ := c.ordered
  have h₂ := c.bounded
  apply List.ext_getElem
  · simp only [revBlock, List.length_append, List.length_take, List.length_drop,
      List.length_reverse, List.length_ofFn]
    omega
  · intro i hi hi'
    simp only [List.length_ofFn] at hi'
    simp only [revBlock, List.getElem_append, List.length_append, List.length_take,
      List.length_reverse, List.length_drop, List.length_ofFn, List.getElem_reverse,
      List.getElem_take, List.getElem_drop, List.getElem_ofFn, Equiv.trans_apply]
    have he (x : Fin n) : c.perm x = c.rev x := rfl
    rw [he]
    split_ifs <;> apply congrArg (fun t : Fin n => Int.ofNat ((σ t).val + 1)) <;>
      apply Fin.ext <;> rw [Cut.rev_val] <;>
      by_cases hm : c.lo ≤ i ∧ i < c.hi <;> simp [Cut.mid, hm] <;> omega

private def Within (k n : ℕ) (L : List Int) := ∃ j ≤ k, USortableIn j n L

private theorem within_succ (k n : ℕ) (L : List Int) : Within (k + 1) n L ↔
    Within k n L ∨ ∃ i j, i ≤ j ∧ j < L.length ∧ Within k n (revBlock L i j) := by
  constructor
  · rintro ⟨s, hs, h⟩
    cases s with
    | zero => exact Or.inl ⟨0, Nat.zero_le _, h⟩
    | succ s =>
      cases h with
      | step _ _ _ i j hij hj h => exact Or.inr ⟨i, j, hij, hj, s, by omega, h⟩
  · rintro (⟨s, hs, h⟩ | ⟨i, j, hij, hj, s, hs, h⟩)
    · exact ⟨s, by omega, h⟩
    · exact ⟨s + 1, by omega, USortableIn.step s n L i j hij hj h⟩

private theorem within_iff_ball {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    Within k n (line σ) ↔ (dots σ).InBall .interval k := by
  induction k generalizing σ with
  | zero => simpa [Within] using line_zero σ
  | succ k ih =>
    rw [within_succ, ball_succ]
    have empty (c : Cut n) (he : c.lo = c.hi) : c.perm.trans σ = σ := by
      apply Equiv.ext
      intro i
      apply congrArg σ
      apply Fin.ext
      change (c.rev i).val = i.val
      simp [Cut.rev_val, Cut.mid, he]
    constructor
    · rintro (h | ⟨l, r, hlr, hr, h⟩)
      · let c : Cut n := ⟨0, 0, le_rfl, Nat.zero_le _⟩
        exact ⟨c, by rw [flip_dots, empty c rfl]; exact (ih σ).mp h⟩
      · have hr' : r < n := by simpa only [line, List.length_ofFn] using hr
        let c : Cut n := ⟨l, r + 1, by omega, hr'⟩
        refine ⟨c, ?_⟩
        rw [flip_dots, ← ih, ← line_flip σ c (by change l < r + 1; omega)]
        exact h
    · rintro ⟨c, h⟩
      change Cut n at c
      rw [flip_dots, ← ih] at h
      rcases c.ordered.eq_or_lt with he | he
      · exact Or.inl (empty c he ▸ h)
      · refine Or.inr ⟨c.lo, c.hi - 1, by omega, ?_, (line_flip σ c he).symm ▸ h⟩
        simp only [line, List.length_ofFn]
        have := c.bounded
        omega

private theorem finite_generators (k : ℕ) : ∃ G : Finset Peg, ∀ p, p ∈ G ↔ Generator k p := by
  classical
  let n := 2 * k + 1
  let all := Finset.univ.image fun a : Equiv.Perm (Fin n) × (Fin n → SignType) =>
    Peg.mk n a.1 a.2
  refine ⟨all.filter (Generator k), fun p => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
  obtain ⟨m, σ, μ⟩ := p
  have he : m = n := hp.size_eq
  subst m
  exact Finset.mem_image.mpr ⟨(σ, μ), Finset.mem_univ _, rfl⟩

/-- **Interval-reversal generators.** For positive `k` the clean compact maximal elements of the
oriented ball form a finite generating family for ordinary permutations sortable in at most `k`
interval reversals. Each has `2 * k + 1` entries, no dots and oriented distance exactly `k`. -/
public theorem interval_generators (k : ℕ) (hk : 0 < k) :
    ∃ G : Finset Peg,
      (∀ p, p ∈ G ↔ Maximal (fun q : Peg => q.Clean ∧ q.InBall .interval k) p) ∧
      (∀ p ∈ G, p.size = 2 * k + 1 ∧ (∀ i, p.mark i ≠ 0) ∧ ¬ p.InBall .interval (k - 1)) ∧
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
        (∃ j ≤ k, USortableIn j n (List.ofFn fun i => Int.ofNat ((σ i).val + 1))) ↔
          ∃ p ∈ G, p.InGrid σ := by
  obtain ⟨G, hG⟩ := finite_generators k
  refine ⟨G, fun p => (hG p).trans generator_iff_maximal, fun p hp => ?_, fun n σ => ?_⟩
  · have h := (hG p).mp hp
    refine ⟨h.size_eq, h.signed, fun hb => ?_⟩
    have := size_le_of_ball h.clean hb
    rw [h.size_eq] at this
    omega
  · change Within k n (line σ) ↔ _
    rw [within_iff_ball]
    constructor
    · intro h
      obtain ⟨p, hp, b, hb⟩ := covered_of_ball h
      exact ⟨p, (hG p).mpr hp, b, hb.1, hb.2.1, hb.2.2.1⟩
    · rintro ⟨p, hp, b, h₁, h₂, h₃⟩
      exact ball_of_grid (q := dots σ) (b := b) ⟨h₁, h₂, h₃, fun _ => Or.inl rfl⟩
        ((hG p).mp hp).ball

end ReversalPattern
