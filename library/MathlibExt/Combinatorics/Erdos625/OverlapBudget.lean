/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ProfileMoment
import Mathlib.Tactic

namespace Finset

variable {V : Type*} [DecidableEq V]

private theorem pair_merge (a b : ℕ) :
    (a + 1).choose 2 + (b + 1).choose 2 ≤ (a + b + 1).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega,
      Nat.choose_succ_succ (a + b + 1) 1, Nat.choose_succ_succ (b + 1) 1]
    simp only [Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    omega

private theorem collision_budget {ι : Type*} (I : Finset ι) (x : ι → ℕ) :
    ∑ i ∈ I, (x i).choose 2 ≤ ((∑ i ∈ I, (x i - 1)) + 1).choose 2 := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have he : (x i).choose 2 = (x i - 1 + 1).choose 2 := by cases x i <;> simp
    rw [he]
    exact (Nat.add_le_add_left ih _).trans (pair_merge _ _)

private abbrev meetings (S : Finset V) (Q : Finset (Finset V)) :=
  (Q.filter (fun T => 0 < (S ∩ T).card)).card

private theorem row_budget (S : Finset V) (Q : Finset (Finset V))
    (hd : (Q : Set (Finset V)).PairwiseDisjoint id) :
    ∑ T ∈ Q, (S ∩ T).card.choose 2 ≤ (S.card - meetings S Q + 1).choose 2 := by
  let x (T : Finset V) := (S ∩ T).card
  have hZ : (∑ T ∈ Q, (x T - 1)) + meetings S Q = ∑ T ∈ Q, x T := by
    rw [meetings, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    change x T - 1 + (if 0 < x T then 1 else 0) = x T
    split <;> omega
  have hd' : (Q : Set (Finset V)).PairwiseDisjoint (fun T => S ∩ T) :=
    fun A hA B hB hne => (hd hA hB hne).mono inter_subset_right inter_subset_right
  have hcard : ∑ T ∈ Q, x T ≤ S.card := by
    dsimp only [x]
    rw [← card_biUnion hd']
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)
  exact (collision_budget Q x).trans (Nat.choose_le_choose 2 (by omega))

/-- **Collision budget for a single test set.** If $W$ is a finite set and the members of $P$
are pairwise disjoint, write $z$ for the number of members meeting $W$. Then
$\sum_{A\in P}\binom{|A\cap W|}{2}\le\binom{|W|-z+1}{2}$. No covering assumption is needed.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, Definition 6.1)][heckelPanagiotou2024],
for restrictions on overlaps of ordinary partitions.
The bound on repeated internal edges is derived here for the indicated families. -/
public theorem single_set_collision_budget (W : Finset V) (P : Finset (Finset V))
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) :
    (∑ A ∈ P, (A ∩ W).card.choose 2) ≤
      (W.card - (P.filter (fun A => (A ∩ W).Nonempty)).card + 1).choose 2 := by
  simpa only [meetings, inter_comm W, card_pos] using row_budget W P hd

/-- **Common-edge budget for dispersed and exceptional blocks.** Let $P,Q$ be finite families of
finite sets, with the members of $Q$ pairwise disjoint. Take natural numbers $a,b,d$ with $b>0$.
Suppose every member of $P$ has between $b$ and $a$ elements. Let $E$ be a finite family of
exceptions and assume that, for every $S\in P\setminus E$, the number of members of $Q$ meeting
$S$ is at least $|S|-d$. Put $m=\sum_{S\in P}|S|$. Then
$\sum_{S\in P,T\in Q}\binom{|S\cap T|}{2}\le\lfloor m/b\rfloor\binom{d+1}{2}+|E|\binom{a+1}{2}$.
The families need not cover all vertices. If $P$ is empty, $b\le a$ is not required.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, Definition 6.1)][heckelPanagiotou2024],
for restrictions on overlaps of ordinary partitions.
The bound on repeated internal edges is derived here for the indicated families.
The bound concentrates all repeated vertices of a block in one intersection. -/
public theorem overlap_pairs_le_budget (P Q E : Finset (Finset V)) {a b d : ℕ} (hb : 0 < b)
    (hd : (Q : Set (Finset V)).PairwiseDisjoint id) (hsize : ∀ S ∈ P, b ≤ S.card ∧ S.card ≤ a)
    (hm : ∀ S ∈ P, S ∉ E → S.card - d ≤ (Q.filter (fun T => 0 < (S ∩ T).card)).card) :
    (∑ S ∈ P, ∑ T ∈ Q, (S ∩ T).card.choose 2) ≤
      ((∑ S ∈ P, S.card) / b) * (d + 1).choose 2 + E.card * (a + 1).choose 2 := by
  have hc : P.card ≤ (∑ S ∈ P, S.card) / b := Nat.le_div_iff_mul_le hb |>.mpr (by
    simpa using (sum_le_sum (s := P) (f := fun _ => b) (fun S hS => (hsize S hS).1)))
  let f (S : Finset V) := ∑ T ∈ Q, (S ∩ T).card.choose 2
  have hs : ∑ S ∈ P \ E, f S ≤ (P \ E).card * (d + 1).choose 2 := by
    calc
      _ ≤ ∑ _ ∈ P \ E, (d + 1).choose 2 := sum_le_sum fun S hS => by
        have hz := hm S (mem_sdiff.mp hS).1 (mem_sdiff.mp hS).2
        change S.card - d ≤ meetings S Q at hz
        exact (row_budget S Q hd).trans (Nat.choose_le_choose 2 (by omega))
      _ = _ := by simp
  have he : ∑ S ∈ P ∩ E, f S ≤ (P ∩ E).card * (a + 1).choose 2 := by
    calc
      _ ≤ ∑ _ ∈ P ∩ E, (a + 1).choose 2 := sum_le_sum fun S hS => by
        have hz := (hsize S (mem_inter.mp hS).1).2
        exact (row_budget S Q hd).trans (Nat.choose_le_choose 2 (by omega))
      _ = _ := by simp
  change ∑ S ∈ P, f S ≤ _
  rw [← sum_sdiff (inter_subset_left (s₂ := E)), sdiff_inter_self_left]
  exact (add_le_add hs he).trans (add_le_add
    (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hc))
    (Nat.mul_le_mul_right _ (card_le_card inter_subset_right)))

end Finset
