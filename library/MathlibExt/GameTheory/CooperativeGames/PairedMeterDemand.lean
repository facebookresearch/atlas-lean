/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Cost-saving meter partnerships across two demand peaks -/

@[expose] public section
namespace MathlibExt.GameTheory.PairedMeterDemand
open Finset

/-- **Saving when two meters share one two-date demand charge.** Separately each pays
for its own largest load. Jointly they pay for the largest *sum* measured at one date.
The saved integer units are the nonnegative difference of those bills. In particular
no independence assumption about the loads or random date selection is involved.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.1, p. 204, models the value of forming
a coalition. The meter-pair cost saving is defined here. -/
def relief (a b c d : ℕ) := max a b + max c d - max (a + c) (b + d)

/-- **Pair the largest opposite demand imbalances at equal ranks.** Group the meters by
which of two dates has the higher load and sort each group's integer load differences in
decreasing order, padding the shorter group with zero differences. Let $k≤n$ be the
allowed number of disjoint pairs. A pair with opposite differences $a,b$ saves
$\min(a,b)$; same-direction pairing saves nothing. The first $k$ rank-for-rank pairs
maximize total savings. A competing pairing ties exactly when, at every positive load
threshold, the number of opposite-direction pairs with *both* differences reaching it
equals the least of $k$ and the two available counts. This allows ties and unused
zero-saving pairs. The sum of these least counts is the exact reduction in billed demand.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.1, p. 204, describes joint value. The
peak tariff, disjoint partner choice and threshold certificate are derived here. -/
theorem bestPartners (A B : ℕ → ℕ) (left : Antitone A) (right : Antitone B)
    (n k : ℕ) (slots : k ≤ n) :
    let D := max (A 0) (B 0)
    let count := fun (v : ℕ → ℕ) m h => ((range m).filter fun i => h<v i).card
    let target := fun h => min k (min (count A n h) (count B n h))
    let value := fun (f g : ℕ → ℕ) i => min (A (f i)) (B (g i))
    let ok := fun (f : ℕ → ℕ) => Set.InjOn f (range k) ∧ ∀ i < k, f i < n
    (∀ u v a b : ℕ, relief (u + a) u v (v + b)=min a b ∧ relief (u + a) u (v + b) v=0) ∧
      (∑ i ∈ range k, value id id i)=(∑ h ∈ range D, target h) ∧
      ∀ f g, ok f → ok g → (∑ i ∈ range k, value f g i) ≤ ∑ i ∈ range k, value id id i ∧
        ((∑ i ∈ range k, value f g i)=(∑ i ∈ range k, value id id i) ↔
          ∀ h < D, count (value f g) k h=target h) := by
  classical
  intro D count target value ok
  have initial v (order : Antitone v) h :
      (range n).filter (fun i => h<v i)=range (count v n h) := by
    ext i; simp only [mem_filter, mem_range]; constructor
    · rintro ⟨valid, hit⟩; have sub : range (i + 1) ⊆ (range n).filter fun j => h<v j := by
        intro j jm; have le : j ≤ i := Nat.le_of_lt_succ (mem_range.mp jm)
        exact mem_filter.mpr ⟨mem_range.mpr (le.trans_lt valid), hit.trans_le (order le)⟩
      exact Nat.succ_le_iff.mp (by simpa [count] using card_le_card sub)
    · intro lt; have sub := card_le_card (filter_subset (fun j => h<v j) (range n))
      change count v n h ≤ _ at sub; rw [card_range] at sub; refine ⟨lt.trans_le sub, ?_⟩
      by_contra! fail; have cut : (range n).filter (fun j => h<v j) ⊆ range i := by
        intro j jm; rw [mem_range]; have hit := (mem_filter.mp jm).2
        by_contra! ij; exact (not_lt_of_ge (le_trans (order ij) fail)) hit
      have a := card_le_card cut; change count v n h ≤ _ at a; rw [card_range] at a; omega
  have diag h : count (value id id) k h=target h := by
    have set : (range k).filter (fun i => h<value id id i)=range (target h) := by
      ext i; have la := Finset.ext_iff.mp (initial A left h) i
      have rb := Finset.ext_iff.mp (initial B right h) i
      simp only [mem_filter, mem_range] at la rb ⊢
      dsimp [value, target]; rw [lt_min_iff, lt_min_iff]; omega
    dsimp [count]; rw [set, card_range]
  have upper f g (ofn : ok f) (ogn : ok g) h : count (value f g) k h ≤ target h := by
    let T := (range k).filter (fun i => h<value f g i)
    have inj (v w : ℕ → ℕ) (ow : ok w) (hit : ∀ i ∈ T, h<v (w i)) : T.card ≤ count v n h := by
      have image : T.image w ⊆ (range n).filter (fun j => h<v j) := by
        rintro _ mem; obtain ⟨i, hi, rfl⟩ := mem_image.mp mem
        exact mem_filter.mpr ⟨mem_range.mpr (ow.2 i (mem_range.mp (mem_filter.mp hi).1)), hit i hi⟩
      have same : (T.image w).card=T.card := card_image_of_injOn (ow.1.mono (filter_subset ..))
      exact same ▸ card_le_card image
    have tk : T.card ≤ k := by
      simpa using card_le_card (filter_subset (fun i => h<value f g i) (range k))
    apply le_min tk
    exact le_min (inj A f ofn (fun i hi => (mem_filter.mp hi).2.trans_le (min_le_left ..)))
      (inj B g ogn (fun i hi => (mem_filter.mp hi).2.trans_le (min_le_right ..)))
  have layer v (bound : ∀ i, v i ≤ D) : ∑ i ∈ range k, v i=∑ h ∈ range D, count v k h := by
    have unit i : v i=∑ h ∈ range D, if h<v i then 1 else 0 := by
      have f : (range D).filter (fun h => h<v i)=range (v i) := by
        ext h; simp only [mem_filter, mem_range]; have a := bound i; omega
      rw [← sum_filter]; simp [f]
    calc
      _ = ∑ i ∈ range k,∑ h ∈ range D, if h<v i then 1 else 0 := sum_congr rfl (fun i _ => unit i)
      _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro h _; rw [← sum_filter]; simp [count]
  have bounds f g i : value f g i ≤ D :=
    (min_le_left ..).trans ((left (Nat.zero_le _)).trans (le_max_left ..))
  have top : (∑ i ∈ range k, value id id i)=∑ h ∈ range D, target h := by
    rw [layer _ (bounds _ _)]; exact sum_congr rfl (fun h _ => diag h)
  refine ⟨fun u v a b => by dsimp [relief]; omega, top, ?_⟩
  intro f g ofn ogn; rw [top, layer _ (bounds _ _)]
  refine ⟨sum_le_sum (fun h _ => upper f g ofn ogn h), ?_⟩
  rw [sum_eq_sum_iff_of_le (fun h (_ : h ∈ range D) => upper f g ofn ogn h)]; simp

end MathlibExt.GameTheory.PairedMeterDemand
