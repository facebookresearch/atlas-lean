/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Packing bins of at most two items by pairing the heaviest with the lightest

Items with weights $w_0 \le \dots \le w_{n-1}$ go into bins of capacity $C$ that hold at most two
items each, for instance people into boats with two seats. Pairing the heaviest item left with the
lightest when the two fit, and putting the heaviest alone otherwise, uses the fewest bins. If the
lightest does not fit with the heaviest, the heaviest fits with nobody; otherwise an exchange of
partners turns every packing into one that pairs the two, with no more bins.

* `IsPacking`, `numBins`: packings with at most two items per bin, and their number of bins.
* `greedyFrom`, `greedy`: pairing the heaviest with the lightest.
* `isPacking_greedy`, `two_mul_card_le`, `numBins_greedy_le`: greedy is a packing, and it uses the
  fewest bins.

**Reading.** With the weights $1, 2, 3, 5, 8$ and the capacity $8$, greedy puts $8$ alone, then
pairs $5$ with $1$ and $3$ with $2$: three bins, while a bin for each item takes five (tests).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.TwoItemBins

/-- **A packing with at most two items per bin.** For items $0, \dots, n - 1$ with real weights
$w_0, \dots, w_{n-1}$ and bins of capacity $C$ that hold at most two items each, a packing is given
by its bins with two items, a set $P$ of pairs $(i, j)$ with $i < j < n$ and $w_i + w_j \le C$, no
item in two pairs; every other item has a bin of its own, so every weight is at most $C$.

Source: folklore, derived here. -/
def IsPacking (w : ℕ → ℝ) (C : ℝ) (n : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ i < n, w i ≤ C) ∧ (∀ e ∈ P, e.1 < e.2 ∧ e.2 < n ∧ w e.1 + w e.2 ≤ C) ∧
    (P : Set (ℕ × ℕ)).Pairwise fun e f => Disjoint ({e.1, e.2} : Finset ℕ) {f.1, f.2}

/-- **The number of bins of a packing.** For $n$ items and the set $P$ of the bins with two items,
$n - |P|$: the $2|P|$ items in pairs fill $|P|$ bins and every other item fills one. For a packing
the pairs are disjoint, so there are at most $n/2$ of them and the subtraction
of natural numbers is exact.

Source: folklore, derived here. -/
def numBins (n : ℕ) (P : Finset (ℕ × ℕ)) : ℕ := n - P.card

/-- **Greedy on the items $lo, \dots, hi$.** For real weights $w$, a capacity $C$ and indices $lo$
and $hi$: if $lo < hi$ and $w_{lo} + w_{hi} \le C$, put the heaviest item $hi$ with the lightest
item $lo$ and go on with $lo + 1, \dots, hi - 1$; if $lo < hi$ and they do not fit, put $hi$ alone
and go on with $lo, \dots, hi - 1$. On sorted weights $lo$ is the lightest and $hi$ the heaviest
item left. When $lo \ge hi$, at most one item is left and the result is the empty list of pairs.

Source: folklore, derived here. -/
noncomputable def greedyFrom (w : ℕ → ℝ) (C : ℝ) (lo hi : ℕ) : List (ℕ × ℕ) :=
  if lo < hi then
    if w lo + w hi ≤ C then (lo, hi) :: greedyFrom w C (lo + 1) (hi - 1)
    else greedyFrom w C lo (hi - 1)
  else []
termination_by hi - lo

/-- **The greedy packing.** For $n$ items with real weights $w$ and a capacity $C$, the bins with
two items of greedy on all items $0, \dots, n - 1$: pair the heaviest item left with the lightest if
the two fit, otherwise put the heaviest alone.

Source: folklore, derived here. -/
noncomputable def greedy (w : ℕ → ℝ) (C : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (greedyFrom w C 0 (n - 1)).toFinset

variable {w : ℕ → ℝ} {C : ℝ} {n : ℕ}

-- Two bins of two items are disjoint exactly when their ends differ pairwise.
private theorem disjoint_pair_iff (a b c d : ℕ) :
    Disjoint ({a, b} : Finset ℕ) {c, d} ↔ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  simp [Finset.disjoint_insert_right]
  tauto

-- Disjoint bins of two items, each fitting, among the items `lo, …, hi`.
private def Within (w : ℕ → ℝ) (C : ℝ) (lo hi : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ P, lo ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ hi ∧ w e.1 + w e.2 ≤ C) ∧
    (P : Set (ℕ × ℕ)).Pairwise fun e f => Disjoint ({e.1, e.2} : Finset ℕ) {f.1, f.2}

-- The greedy pairs among `lo, …, hi` lie there, fit, and are pairwise disjoint.
private theorem greedyFrom_spec (w : ℕ → ℝ) (C : ℝ) (lo hi : ℕ) :
    (∀ e ∈ greedyFrom w C lo hi, lo ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ hi ∧ w e.1 + w e.2 ≤ C) ∧
      (greedyFrom w C lo hi).Pairwise fun e f => Disjoint ({e.1, e.2} : Finset ℕ) {f.1, f.2} := by
  rw [greedyFrom]
  split_ifs with h1 h2
  · obtain ⟨ih1, ih2⟩ := greedyFrom_spec w C (lo + 1) (hi - 1)
    refine ⟨fun e he => ?_, List.pairwise_cons.2 ⟨fun f hf => ?_, ih2⟩⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨le_rfl, h1, le_rfl, h2⟩
      · have := ih1 e he; exact ⟨by omega, this.2.1, by omega, this.2.2.2⟩
    · have := ih1 f hf
      rw [disjoint_pair_iff]
      omega
  · obtain ⟨ih1, ih2⟩ := greedyFrom_spec w C lo (hi - 1)
    exact ⟨fun e he => by have := ih1 e he; exact ⟨this.1, this.2.1, by omega, this.2.2.2⟩, ih2⟩
  · simp
termination_by hi - lo

-- The greedy pairs are distinct, so the greedy packing has as many pairs as the list.
private theorem card_greedy (w : ℕ → ℝ) (C : ℝ) (lo hi : ℕ) :
    (greedyFrom w C lo hi).toFinset.card = (greedyFrom w C lo hi).length := by
  refine List.toFinset_card_of_nodup ((greedyFrom_spec w C lo hi).2.imp fun {e f} h => ?_)
  rintro rfl
  rw [disjoint_pair_iff] at h
  exact h.1 rfl

/-- **Greedy is a packing.** For items $0, \dots, n - 1$ with real weights $w_0, \dots, w_{n-1}$ and
bins of capacity $C$ that hold at most two items each, if every weight is at most $C$, the greedy
bins with two items are disjoint pairs that fit, so greedy is a packing.

Source: folklore, derived here. -/
theorem isPacking_greedy (hC : ∀ i < n, w i ≤ C) : IsPacking w C n (greedy w C n) := by
  obtain ⟨h1, h2⟩ := greedyFrom_spec w C 0 (n - 1)
  refine ⟨hC, fun e he => ?_, fun e he f hf hef => ?_⟩
  · have := h1 e (List.mem_toFinset.1 he)
    refine ⟨this.2.1, ?_, this.2.2.2⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · omega
    · omega
  · have : Std.Symm fun e f : ℕ × ℕ => Disjoint ({e.1, e.2} : Finset ℕ) {f.1, f.2} :=
      ⟨fun _ _ h => h.symm⟩
    exact h2.forall (List.mem_toFinset.1 he) (List.mem_toFinset.1 hf) hef

-- Greedy stays ahead: on sorted weights, every set of disjoint fitting bins of two items among
-- `lo, …, hi` has at most as many bins as greedy there.
private theorem card_le_length (lo hi : ℕ) (hw : MonotoneOn w (Set.Icc lo hi))
    (P : Finset (ℕ × ℕ)) (hP : Within w C lo hi P) :
    P.card ≤ (greedyFrom w C lo hi).length := by
  obtain ⟨hin, hdis⟩ := hP
  have hd : ∀ {e f}, e ∈ P → f ∈ P → e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 :=
    fun he hf h => (disjoint_pair_iff _ _ _ _).1 (hdis he hf h)
  rw [greedyFrom]
  split_ifs with h1 h2
  · -- the lightest and the heaviest fit together: compare with the items `lo + 1, …, hi - 1`
    rw [List.length_cons]
    have hw' : MonotoneOn w (Set.Icc (lo + 1) (hi - 1)) :=
      hw.mono fun x hx => ⟨by have := hx.1; omega, by have := hx.2; omega⟩
    -- the bins that hold `lo` or `hi`, and the others
    set T := P.filter fun e => e.1 = lo ∨ e.2 = hi with hT
    set Q := P.filter fun e => ¬ (e.1 = lo ∨ e.2 = hi) with hQ
    have hsplit : T.card + Q.card = P.card := Finset.card_filter_add_card_filter_not _
    have hQin : Within w C (lo + 1) (hi - 1) Q := by
      refine ⟨fun e he => ?_, hdis.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))⟩
      simp only [hQ, Finset.mem_filter, not_or] at he
      have := hin e he.1
      exact ⟨by omega, this.2.1, by omega, this.2.2.2⟩
    have hQle := card_le_length (lo + 1) (hi - 1) hw' Q hQin
    by_cases hT1 : T.card ≤ 1
    · omega
    · -- two bins hold `lo` and `hi`: exchange their partners
      obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
      simp only [hT, Finset.mem_filter] at he hf
      have hD := hd he.1 hf.1 hef
      have hie := hin e he.1
      have hif := hin f hf.1
      -- one of them holds `lo` and the other `hi`
      obtain ⟨g, hg, k, hk, hg1, hk2, hgk⟩ : ∃ g ∈ P, ∃ k ∈ P, g.1 = lo ∧ k.2 = hi ∧
          Disjoint ({g.1, g.2} : Finset ℕ) {k.1, k.2} := by
        rcases he.2 with he2 | he2 <;> rcases hf.2 with hf2 | hf2
        · omega
        · exact ⟨e, he.1, f, hf.1, he2, hf2, hdis he.1 hf.1 hef⟩
        · exact ⟨f, hf.1, e, he.1, hf2, he2, hdis hf.1 he.1 (Ne.symm hef)⟩
        · omega
      have hgk' := hgk
      rw [disjoint_pair_iff] at hgk'
      have hig := hin g hg
      have hik := hin k hk
      have hgk_ne : g ≠ k := by rintro rfl; omega
      -- `T` holds exactly `g` and `k`
      have hTeq : T = {g, k} := by
        ext x
        simp only [hT, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hx2⟩
          by_contra hne
          push Not at hne
          have hxg := hd hx hg hne.1
          have hxk := hd hx hk hne.2
          have := hin x hx
          omega
        · rintro (rfl | rfl)
          · exact ⟨hg, Or.inl hg1⟩
          · exact ⟨hk, Or.inr hk2⟩
      have hTcard : T.card = 2 := by rw [hTeq, Finset.card_pair hgk_ne]
      have hwle : w g.2 ≤ w hi :=
        hw ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
      -- the new bin of the two partners
      set b : ℕ × ℕ := (min k.1 g.2, max k.1 g.2) with hb
      have hbQ : b ∉ Q := by
        intro hbq
        simp only [hQ, Finset.mem_filter, not_or] at hbq
        have hD1 := hd hbq.1 hg (fun h => hbq.2.1 (by rw [h]; exact hg1))
        have hD2 := hd hbq.1 hk (fun h => hbq.2.2 (by rw [h]; exact hk2))
        simp only [hb] at hD1 hD2
        omega
      have hQ' : Within w C (lo + 1) (hi - 1) (insert b Q) := by
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · refine ⟨by simp only [hb]; omega, by simp only [hb]; omega, by simp only [hb]; omega,
              ?_⟩
            have : w (min k.1 g.2) + w (max k.1 g.2) = w k.1 + w g.2 := by
              rcases le_total k.1 g.2 with h | h
              · rw [min_eq_left h, max_eq_right h]
              · rw [min_eq_right h, max_eq_left h, add_comm]
            simp only [hb]
            have hkC := hik.2.2.2
            rw [hk2] at hkC
            rw [this]
            linarith
          · exact hQin.1 x hx
        · rw [Finset.coe_insert]
          refine Set.Pairwise.insert hQin.2 fun x hx _ => ?_
          have hx' : x ∈ P ∧ ¬ (x.1 = lo ∨ x.2 = hi) := by simpa [hQ] using hx
          have hxg := hd hx'.1 hg (by rintro rfl; exact hx'.2 (Or.inl hg1))
          have hxk := hd hx'.1 hk (by rintro rfl; exact hx'.2 (Or.inr hk2))
          constructor <;> rw [disjoint_pair_iff] <;> simp only [hb] <;> omega
      have := card_le_length (lo + 1) (hi - 1) hw' _ hQ'
      rw [Finset.card_insert_of_notMem hbQ] at this
      omega
  · -- the heaviest fits with nobody
    have hw' : MonotoneOn w (Set.Icc lo (hi - 1)) :=
      hw.mono fun x hx => ⟨hx.1, by have := hx.2; omega⟩
    refine card_le_length lo (hi - 1) hw' P ⟨fun e he => ?_, hdis⟩
    have := hin e he
    refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
    by_contra hlt
    have he2 : e.2 = hi := by omega
    have hmono : w lo ≤ w e.1 := hw ⟨le_rfl, by omega⟩ ⟨this.1, by omega⟩ this.1
    have hsum := this.2.2.2
    rw [he2] at hsum
    linarith
  · -- at most one item: no bin of two items
    rw [List.length_nil, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    have := hin e he
    omega
termination_by hi - lo

/-- **A packing has at most $n/2$ bins with two items.** For items $0, \dots, n - 1$ with real
weights $w_0, \dots, w_{n-1}$ and bins of capacity $C$ that hold at most two items each, every
packing $P$ has $2|P| \le n$.

Source: folklore, derived here. -/
theorem two_mul_card_le {P : Finset (ℕ × ℕ)} (hP : IsPacking w C n P) : 2 * P.card ≤ n := by
  classical
  obtain ⟨-, hin, hdis⟩ := hP
  have hcard : (P.biUnion fun e => ({e.1, e.2} : Finset ℕ)).card = 2 * P.card := by
    rw [Finset.card_biUnion (fun e he f hf hef => hdis he hf hef), Finset.sum_congr rfl
      (fun e he => Finset.card_pair (hin e he).1.ne), Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hcard]
  calc (P.biUnion fun e => ({e.1, e.2} : Finset ℕ)).card ≤ (Finset.range n).card :=
        Finset.card_le_card fun x hx => by
          obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.1 hx
          have := hin e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]
          omega
    _ = n := Finset.card_range n

/-- **Greedy uses the fewest bins among packings with at most two items per bin.** For items
$0, \dots, n - 1$ with real weights $w_0, \dots, w_{n-1}$ and bins of capacity $C$ that hold at most
two items each, if $w_0 \le w_1 \le \dots \le w_{n-1}$, then every packing uses at least as many
bins as the greedy packing.

Source: folklore, derived here. -/
theorem numBins_greedy_le (hw : MonotoneOn w (Set.Iio n)) {P : Finset (ℕ × ℕ)}
    (hP : IsPacking w C n P) : numBins n (greedy w C n) ≤ numBins n P := by
  obtain ⟨-, hin, hdis⟩ := hP
  refine Nat.sub_le_sub_left ?_ n
  rw [greedy, card_greedy]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no item: no bin of two items
    rw [Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun e he => by
      have := hin e he; omega)]
    exact Nat.zero_le _
  refine card_le_length 0 (n - 1) (hw.mono fun x hx => ?_) P ⟨fun e he => ?_, hdis⟩
  · have := hx.2
    simp only [Set.mem_Iio]
    omega
  · have := hin e he
    exact ⟨Nat.zero_le _, this.1, by omega, this.2.2⟩

end Cslib.Algorithms.Lean.TwoItemBins
