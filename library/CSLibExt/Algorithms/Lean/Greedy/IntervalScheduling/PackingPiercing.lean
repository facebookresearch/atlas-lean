/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Packing and piercing a finite family of closed intervals

Choose an interval of earliest right endpoint, put a piercing point at that endpoint,
and repeat with the intervals strictly to its right. The selected intervals and their
right endpoints certify each other's optimality. A shared endpoint counts as intersection.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.IntervalPiercing

variable {ι α : Type*} [LinearOrder α]

/-- **Piercing a finite family of closed intervals.** For every label in the input there
is a point of the finite piercing set between its endpoints, including either endpoint.
Different labels may specify the same interval.

Source: Czabarka, Székely and Vision, [§1, Theorem 1.1, p. 2](https://arxiv.org/pdf/1209.5699v1#page=2),
for piercing by points contained in the closed intervals. -/
def Pierces (lo hi : ι → α) (L : List ι) (X : Finset α) : Prop :=
  ∀ i ∈ L, ∃ x ∈ X, x ∈ Set.Icc (lo i) (hi i)

/-- **A packing of closed intervals from a finite input.** The selected labels belong to
the input and distinct selected labels have disjoint closed intervals. Two intervals
that touch at an endpoint cannot both be selected.

Source: Czabarka, Székely and Vision, [§1, Theorem 1.1, p. 2](https://arxiv.org/pdf/1209.5699v1#page=2),
for packings by pairwise disjoint intervals. -/
def IsPacking (lo hi : ι → α) (L : List ι) (P : Finset ι) : Prop :=
  (∀ i ∈ P, i ∈ L) ∧ (P : Set ι).PairwiseDisjoint (fun i => Set.Icc (lo i) (hi i))

/-- **Every packing gives a lower bound for every piercing set.** Assigning a witnessing
point to each selected interval gives an injection: disjoint intervals cannot use the
same point. The input order does not matter for this inequality.

Source: Czabarka, Székely and Vision, [proof of Theorem 1.1, p. 2](https://arxiv.org/pdf/1209.5699v1#page=2),
for the distinct-points lower bound. -/
theorem IsPacking.card_le_of_pierces {lo hi : ι → α} {L : List ι} {P : Finset ι} {X : Finset α}
    (hP : IsPacking lo hi L P) (hX : Pierces lo hi L X) : P.card ≤ X.card := by
  classical
  have hits (i : P) : ∃ x : X, x.val ∈ Set.Icc (lo i.val) (hi i.val) := by
    obtain ⟨x, hx, mem⟩ := hX _ (hP.1 _ i.property)
    exact ⟨⟨x, hx⟩, mem⟩
  choose f hf using hits
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have dis := hP.2 i.property j.property (fun h => ne (Subtype.ext h))
    exact Set.disjoint_left.mp dis (hf i) (eq ▸ hf j)
  simpa using Fintype.card_le_of_injective f inj

variable [DecidableEq ι]

/-- **Greedy selection from an endpoint-ordered list.** Take the first label, then recurse
on the remaining labels whose left endpoints are strictly greater than the chosen right
endpoint. When input is ordered by right endpoints and intervals are nonempty, this selects
pairwise disjoint closed intervals.

Source: Czabarka, Székely and Vision, [proof of Theorem 1.1, p. 2](https://arxiv.org/pdf/1209.5699v1#page=2),
for repeated earliest-right-endpoint selection. -/
def greedyPackingSorted (lo hi : ι → α) : List ι → Finset ι
  | [] => ∅
  | i :: tail => insert i (greedyPackingSorted lo hi (tail.filter (fun j => decide (hi i < lo j))))
termination_by L => L.length
decreasing_by
  simp only [List.length_unattach, List.length_cons]
  exact Nat.lt_succ_of_le ((List.length_filter_le ..).trans_eq List.length_attach)

private theorem sorted_spec (lo hi : ι → α) (L : List ι)
    (ordered : L.Pairwise (fun a b => hi a ≤ hi b)) (valid : ∀ i ∈ L, lo i ≤ hi i) :
    IsPacking lo hi L (greedyPackingSorted lo hi L) ∧
      Pierces lo hi L ((greedyPackingSorted lo hi L).image hi) := by
  cases hL : L with
  | nil => simp [greedyPackingSorted, IsPacking, Pierces]
  | cons i tail =>
    rw [hL] at ordered valid
    let rem := tail.filter (fun j => decide (hi i < lo j))
    let P := greedyPackingSorted lo hi rem
    have ord := List.pairwise_cons.mp ordered
    have inTail {j : ι} (hj : j ∈ rem) : j ∈ tail := (List.mem_filter.mp hj).1
    have later {j : ι} (hj : j ∈ rem) : hi i < lo j := of_decide_eq_true (List.mem_filter.mp hj).2
    have recSpec := sorted_spec lo hi rem (ord.2.filter _)
      (fun j hj => valid j (.tail _ (inTail hj)))
    have hP : IsPacking lo hi rem P := recSpec.1
    have hX : Pierces lo hi rem (P.image hi) := recSpec.2
    rw [greedyPackingSorted]
    change IsPacking lo hi (i :: tail) (insert i P) ∧
      Pierces lo hi (i :: tail) ((insert i P).image hi)
    have dis (j : ι) (hj : j ∈ P) : Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo j) (hi j)) := by
      intro W hWi hWj x hx
      exact (not_lt_of_ge ((hWj hx).1.trans (hWi hx).2)) (later (hP.1 j hj))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j hj; rcases Finset.mem_insert.mp hj with rfl | mem
      · exact .head _
      · exact .tail _ (inTail (hP.1 _ mem))
    · intro a ha b hb ne
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact dis b ((Finset.mem_insert.mp hb).resolve_left ne.symm)
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (dis a ha).symm
      · exact hP.2 ha hb ne
    · intro j hj
      have chosen : hi i ∈ (insert i P).image hi :=
        Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨hi j, chosen, valid j (.head _), le_rfl⟩
      by_cases right : hi i < lo j
      · obtain ⟨x, hx, inside⟩ := hX j (List.mem_filter.mpr ⟨hj, decide_eq_true right⟩)
        exact ⟨x, Finset.image_subset_image (Finset.subset_insert _ _) hx, inside⟩
      · exact ⟨hi i, chosen, le_of_not_gt right, ord.1 j hj⟩
termination_by L.length
decreasing_by
  rw [hL]
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- **Greedy packing by earliest right endpoint.** Sort the labels by nondecreasing right
endpoint. Select the first remaining interval and discard the remaining intervals whose
left endpoints are at or before its right endpoint. Iterate, returning the selected labels.
For nonempty closed intervals the selected right endpoints pierce the entire family.

Source: Czabarka, Székely and Vision, [proof of Theorem 1.1, p. 2](https://arxiv.org/pdf/1209.5699v1#page=2),
for the earliest-right-endpoint construction. Sorting gives it an arbitrary input order here. -/
def greedyPacking (lo hi : ι → α) (L : List ι) : Finset ι :=
  greedyPackingSorted lo hi (L.mergeSort (fun a b => decide (hi a ≤ hi b)))

/-- **The selected intervals and their endpoints certify each other.** Under the
nonempty-interval hypothesis the greedy labels form a packing, their right endpoints
pierce every input interval, and the two finite sets have equal cardinality.

Source: Czabarka, Székely and Vision, [proof of Theorem 1.1, p. 2](https://arxiv.org/pdf/1209.5699v1#page=2),
for the packing and piercing certificates. -/
theorem greedyPacking_certificate (lo hi : ι → α) (L : List ι) (valid : ∀ i ∈ L, lo i ≤ hi i) :
    let P := greedyPacking lo hi L
    IsPacking lo hi L P ∧ Pierces lo hi L (P.image hi) ∧ (P.image hi).card = P.card := by
  let cmp := fun a b => decide (hi a ≤ hi b)
  let sorted := L.mergeSort cmp
  have perm : sorted.Perm L := List.mergeSort_perm L cmp
  have ord : sorted.Pairwise (fun a b => hi a ≤ hi b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (fun a b c hab hbc => by
        simpa only [cmp, decide_eq_true_eq] using
          le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      (fun a b => by
        simpa only [cmp, Bool.or_eq_true, decide_eq_true_eq] using le_total (hi a) (hi b)) L
    simpa only [cmp, decide_eq_true_eq, sorted] using h
  obtain ⟨pack, pierce⟩ := sorted_spec lo hi sorted ord (fun i h => valid i (perm.mem_iff.mp h))
  let P := greedyPacking lo hi L
  have hp : IsPacking lo hi L P := ⟨fun i h => perm.mem_iff.mp (pack.1 i h), pack.2⟩
  have hx : Pierces lo hi L (P.image hi) := fun i h => pierce i (perm.mem_iff.mpr h)
  exact ⟨hp, hx, le_antisymm Finset.card_image_le (hp.card_le_of_pierces hx)⟩

/-- **Packing and piercing attain the same optimum.** The number of greedily selected
intervals is the greatest packing size and the least piercing size for a finite family of
nonempty closed intervals in a linear order. The ambient order need not be finite and the
endpoints need not be distinct.

Source: Czabarka, Székely and Vision, [§1, Theorem 1.1, p. 2](https://arxiv.org/pdf/1209.5699v1#page=2),
for Gallai’s min–max theorem for finite closed-interval families on the line. This proof
uses only the linear order on endpoints. -/
theorem greedyPacking_extrema (lo hi : ι → α) (L : List ι) (valid : ∀ i ∈ L, lo i ≤ hi i) :
    let k := (greedyPacking lo hi L).card
    IsGreatest {n : ℕ | ∃ P, IsPacking lo hi L P ∧ P.card = n} k ∧
      IsLeast {n : ℕ | ∃ X, Pierces lo hi L X ∧ X.card = n} k := by
  obtain ⟨hp, hx, size⟩ := greedyPacking_certificate lo hi L valid
  refine ⟨⟨⟨_, hp, rfl⟩, ?_⟩, ⟨⟨_, hx, size⟩, ?_⟩⟩
  · rintro _ ⟨Q, hq, rfl⟩; exact (hq.card_le_of_pierces hx).trans_eq size
  · rintro _ ⟨X, hX, rfl⟩; exact hp.card_le_of_pierces hX

/-- **Reordering and repeating input labels do not change the optimum count.** If two
input lists contain the same labels and each listed left endpoint is at most its right
endpoint, the greedy packings have the same size. Ties may change which labels are selected.

Source: Czabarka, Székely and Vision, [§1, Theorem 1.1, p. 2](https://arxiv.org/pdf/1209.5699v1#page=2),
for the family-level optimum. The list invariance follows here from the two certificates. -/
theorem card_greedyPacking_eq_of_mem_iff (lo hi : ι → α) {L L' : List ι}
    (valid : ∀ i ∈ L, lo i ≤ hi i) (same : ∀ i, i ∈ L ↔ i ∈ L') :
    (greedyPacking lo hi L).card = (greedyPacking lo hi L').card := by
  obtain ⟨p, x, size⟩ := greedyPacking_certificate lo hi L valid
  obtain ⟨p', x', size'⟩ := greedyPacking_certificate lo hi L'
    (fun i h => valid i ((same i).mpr h))
  apply le_antisymm
  · exact (p.card_le_of_pierces (fun i h => x' i ((same i).mp h))).trans_eq size'
  · exact (p'.card_le_of_pierces (fun i h => x i ((same i).mpr h))).trans_eq size

omit [DecidableEq ι] in
/-- **Gallai’s identity for closed intervals.** For a finite family of nonempty closed
intervals, the maximum number of pairwise disjoint intervals equals the minimum number
of piercing points. For the empty family both optima are zero.

Source: Czabarka, Székely and Vision, [§1, Theorem 1.1, p. 2](https://arxiv.org/pdf/1209.5699v1#page=2),
for the closed-interval equality. -/
theorem packing_eq_piercing (lo hi : ι → α) (L : List ι) (valid : ∀ i ∈ L, lo i ≤ hi i) :
    sSup {n : ℕ | ∃ P, IsPacking lo hi L P ∧ P.card = n} =
      sInf {n : ℕ | ∃ X, Pierces lo hi L X ∧ X.card = n} := by
  classical
  obtain ⟨greatest, least⟩ := greedyPacking_extrema lo hi L valid
  exact greatest.csSup_eq.trans least.csInf_eq.symm

end Cslib.Algorithms.Lean.IntervalPiercing
