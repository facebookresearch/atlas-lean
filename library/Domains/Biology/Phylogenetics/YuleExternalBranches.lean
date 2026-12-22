/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.YuleSplitHistoryDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Tree.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The longest external branch of an ordered Yule history

The split history records the index of the leaf chosen at each split. Its external lengths
are the distinct parent ranks, in decreasing order. The law is for uniform split histories.
-/

namespace WantedExt.Biology.YuleExternalBranchesWanted

open WantedExt.Biology.SpeciationCountsWanted

public section

/-- **External branch lengths of a Yule history.** For a binary tree `t` whose internal nodes are
labelled by natural numbers, `externalLengths n t` lists, in decreasing order, the numbers `ℓ < n`
for which some leaf `i < n` of `t` has its parent labelled `n - ℓ`, the label of the parent of the
`i`-th leaf being the last entry of `lineage t i`. For the ordered history `yuleTree n h`, whose
internal node labelled `a` has rank `n - a` (the root is labelled `1` and has rank `n - 1`, and
ranks decrease along every path from the root to a leaf), the length of an external branch, one
that ends in a leaf, is the rank of its parent; so `externalLengths n (yuleTree n h)` lists the
distinct external branch lengths `ℓ₁ > ℓ₂ > ⋯` of the history. The two leaves of a cherry give one
length.

Source: F. Disanto and M. Fuchs, "Distribution of External Branch Lengths in Yule Histories",
The Electronic Journal of Combinatorics 30(3) (2023), #P3.23; arXiv:2208.04804v1, Section 2. -/
def externalLengths (n : ℕ) (t : BinaryTree ℕ) : List ℕ :=
  (List.range n).reverse.filter fun ℓ => ∃ i < n, (lineage t i).getLast? = some (n - ℓ)

/-- **Yule probability of a property of split histories.** `yuleProb n E` is the number of split
histories `h : SplitHistory n` with the property `E`, divided by `(n - 1)!`. A split history
encodes an ordered history, the plane-embedded history `yuleTree n h`, and there are `(n - 1)!`
split histories, a count that `longest_external_branch_law` states. Under the Yule model a
history of size `n` is the shape of a uniformly random ordered history, so for a property of the
history that does not depend on the left-right order of the subtrees, `yuleProb n E` is its
probability `p_n(E)` under the Yule model.

Source: F. Disanto and M. Fuchs, "Distribution of External Branch Lengths in Yule Histories",
The Electronic Journal of Combinatorics 30(3) (2023), #P3.23; arXiv:2208.04804v1, Sections 2
and 3. -/
noncomputable def yuleProb (n : ℕ) (E : SplitHistory n → Prop) [DecidablePred E] : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / (n - 1).factorial

end

namespace YuleTally

open Finset

private abbrev Tips := Multiset ℕ

-- Sum over the possible choices of a tip, retaining multiplicities.
private def yuleStep (F : Tips → ℕ) (S : Tips) : ℕ :=
  (S.map fun a => F (S.erase a)).sum

private theorem step_cons (F : Tips → ℕ) (a : ℕ) (S : Tips) :
    yuleStep F (a ::ₘ S) = F S + yuleStep (fun T => F (a ::ₘ T)) S := by
  simp only [yuleStep, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
  congr 2
  apply Multiset.map_congr rfl
  intro b hb
  rw [Multiset.erase_cons_tail_of_mem hb]

private theorem step_add (F : Tips → ℕ) (S T : Tips) :
    yuleStep F (S + T) = yuleStep (fun U => F (U + T)) S + yuleStep (fun U => F (S + U)) T := by
  induction S using Multiset.induction_on generalizing F with
  | empty => simp [yuleStep]
  | cons a S ih => simp only [Multiset.cons_add, step_cons, ih, add_assoc]

private def grow : ℕ → (Tips → ℕ) → Tips → ℕ
  | 0, F, S => F S
  | u + 1, F, S => yuleStep (fun T => grow u F ((u + 1) ::ₘ (u + 1) ::ₘ T)) S

private theorem grow_mark (u a : ℕ) (F : Tips → ℕ) (hF : ∀ T, F (0 ::ₘ T) = 0) (S : Tips) :
    grow u F (a ::ₘ S) = grow u F (0 ::ₘ S) + grow u (fun T => F (a ::ₘ T)) S := by
  induction u generalizing S with
  | zero => simp [grow, hF]
  | succ u ih =>
    rw [grow, grow, grow, step_cons, step_cons, add_assoc]
    congr 1
    unfold yuleStep
    rw [← Multiset.sum_map_add]
    congr 1
    apply Multiset.map_congr rfl
    intro b _
    dsimp only
    rw [Multiset.cons_swap (u + 1) a, Multiset.cons_swap (u + 1) a,
      Multiset.cons_swap (u + 1) 0, Multiset.cons_swap (u + 1) 0, ih]

private theorem step_same (m : ℕ) (F : Tips → ℕ) :
    yuleStep F (Multiset.replicate (m + 1) 0) = (m + 1) * F (Multiset.replicate m 0) := by
  induction m generalizing F with
  | zero => simp [yuleStep]
  | succ m ih =>
    rw [Multiset.replicate_succ, step_cons, ih, Multiset.replicate_succ]
    ring

private def basis (u m : ℕ) (F : Tips → ℕ) := grow u F (Multiset.replicate m 0)

-- At the first split, zero, one or both of its daughters may be terminal leaves.
private theorem basis_succ (u m : ℕ) (F : Tips → ℕ) (hF : ∀ T, F (0 ::ₘ T) = 0) :
    basis (u + 1) (m + 1) F = (m + 1) *
      (basis u (m + 2) F + 2 * basis u (m + 1) (fun T => F ((u + 1) ::ₘ T)) +
        basis u m (fun T => F ((u + 1) ::ₘ (u + 1) ::ₘ T))) := by
  unfold basis
  rw [grow, step_same, grow_mark u (u + 1) F hF,
    Multiset.cons_swap 0 (u + 1), grow_mark u (u + 1) F hF,
    grow_mark u (u + 1) (fun T => F ((u + 1) ::ₘ T)) (by
      intro T
      rw [Multiset.cons_swap, hF])]
  simp only [Multiset.replicate_succ]
  ring

private theorem basis_congr {u : ℕ} (m : ℕ) {F G : Tips → ℕ}
    (h : ∀ S : Tips, (∀ a ∈ S, a ≤ u) → F S = G S) : basis u m F = basis u m G := by
  suffices ∀ k ≤ u, ∀ S : Tips, (∀ a ∈ S, a ≤ u) → grow k F S = grow k G S from
    this u le_rfl _ (by simp [Multiset.mem_replicate])
  intro k
  induction k with
  | zero => exact fun _ => h
  | succ k ih =>
    intro hk S hS
    simp only [grow, yuleStep]
    congr 1
    apply Multiset.map_congr rfl
    intro b _
    apply ih (by omega)
    intro a ha
    simp only [Multiset.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact hk
    · exact hk
    · exact hS _ (Multiset.mem_of_mem_erase ha)

private theorem basis_vanish {u : ℕ} (m : ℕ) {F : Tips → ℕ}
    (h : ∀ S : Tips, (∀ a ∈ S, a ≤ u) → F S = 0) : basis u m F = 0 := by
  rw [basis_congr m (G := fun _ => 0) h]
  suffices ∀ S, grow u (fun _ => 0) S = 0 from this _
  clear h
  induction u with
  | zero => exact fun _ => rfl
  | succ u ih => simp [grow, yuleStep, ih]

private noncomputable def score (P : List ℕ → Prop) (S : Tips) : ℕ := by
  classical
  exact if 0 ∉ S ∧ P (S.toFinset.sort (· ≥ ·)) then 1 else 0

private noncomputable def ways (u m : ℕ) (P : List ℕ → Prop) := basis u m (score P)

private theorem ways_succ (u m : ℕ) (P : List ℕ → Prop) :
    ways (u + 1) (m + 1) P = (m + 1) *
      (ways u (m + 2) P + 2 * ways u (m + 1) (fun L => P ((u + 1) :: L)) +
        ways u m (fun L => P ((u + 1) :: L))) := by
  classical
  have hs (S : Tips) (hS : ∀ a ∈ S, a ≤ u) :
      (insert (u + 1) S.toFinset).sort (· ≥ ·) = (u + 1) :: S.toFinset.sort (· ≥ ·) := by
    apply sort_insert
    · intro a ha
      exact (hS a (Multiset.mem_toFinset.mp ha)).trans (by omega)
    · exact fun ha => Nat.not_succ_le_self u (hS _ (Multiset.mem_toFinset.mp ha))
  unfold ways
  rw [basis_succ u m _ (by simp [score])]
  congr 2
  · congr 2
    apply basis_congr
    intro S hS
    unfold score
    apply if_congr _ rfl rfl
    simp only [Multiset.mem_cons, Multiset.toFinset_cons, hs S hS]
    simp
  · apply basis_congr
    intro S hS
    unfold score
    apply if_congr _ rfl rfl
    simp only [Multiset.mem_cons, Multiset.toFinset_cons, Finset.insert_idem, hs S hS]
    simp

private theorem ways_empty (u : ℕ) (P : List ℕ → Prop) : ways (u + 1) 0 P = 0 := by
  simp [ways, basis, grow, yuleStep]

private theorem ways_all (u m : ℕ) :
    ways (u + 1) (m + 1) (fun _ => True) = (u + 1).factorial * u.choose m := by
  induction u generalizing m with
  | zero =>
    cases m with
    | zero => simp [ways, basis, grow, yuleStep, score]
    | succ m => rw [ways_succ]; simp [ways, basis, grow, score]
  | succ u ih =>
    rw [ways_succ, Nat.factorial_succ (u + 1)]
    cases m with
    | zero => simp [ih, ways_empty, Nat.choose_one_right]; ring
    | succ m =>
      rw [ih, ih, ih]
      rw [mul_right_comm (u + 1 + 1), Nat.add_one_mul_choose_eq,
        Nat.choose_succ_succ (u + 1), Nat.choose_succ_succ u, Nat.choose_succ_succ u]
      ring

-- Each tip contributes its parent rank. The parameter p supplies the parent of a bare leaf.
private def rankedTips (n p : ℕ) : BinaryTree ℕ → Tips
  | .nil => {n - p}
  | .node a l r => rankedTips n a l + rankedTips n a r

private theorem split_tips (n k : ℕ) (t : BinaryTree ℕ) (p : ℕ) (F : Tips → ℕ) :
    ∑ i ∈ range t.numLeaves, F (rankedTips n p (splitLeaf k i t)) =
      yuleStep (fun S => F ((n - k) ::ₘ (n - k) ::ₘ S)) (rankedTips n p t) := by
  induction t generalizing p F with
  | nil => simp [BinaryTree.numLeaves, splitLeaf_nil, rankedTips, yuleStep]
  | node a l r il ir =>
    rw [BinaryTree.numLeaves, sum_range_add, rankedTips, step_add]
    congr 1
    · refine Eq.trans (b := ∑ i ∈ range l.numLeaves,
        F (rankedTips n a (splitLeaf k i l) + rankedTips n a r)) ?_ ?_
      · apply sum_congr rfl
        intro i hi
        simp [splitLeaf_node, mem_range.mp hi, rankedTips]
      · simpa only [Multiset.cons_add] using il a (fun U => F (U + rankedTips n a r))
    · refine Eq.trans (b := ∑ i ∈ range r.numLeaves,
        F (rankedTips n a l + rankedTips n a (splitLeaf k i r))) ?_ ?_
      · apply sum_congr rfl
        intro i _
        simp [splitLeaf_node, rankedTips]
      · simpa only [Multiset.add_cons] using ir a (fun U => F (rankedTips n a l + U))

private theorem leaves_split (k i : ℕ) (t : BinaryTree ℕ) :
    (splitLeaf k i t).numLeaves = t.numLeaves + 1 := by
  induction t generalizing i with
  | nil => rw [splitLeaf_nil]; rfl
  | node a l r hl hr =>
    rw [splitLeaf_node]
    split <;> simp only [BinaryTree.numLeaves, hl, hr] <;> omega

private def lastSplit (k : ℕ) : Fin (k + 1) × SplitHistory (k + 1) ≃ SplitHistory (k + 2) :=
  Fin.snocEquiv (fun i : Fin (k + 1) => Fin (i.val + 1))

private theorem tree_last (k : ℕ) (i : Fin (k + 1)) (h : SplitHistory (k + 1)) :
    yuleTree (k + 2) (lastSplit k (i, h)) = splitLeaf (k + 1) i (yuleTree (k + 1) h) := by
  simp [yuleTree_eq, lastSplit, List.finRange_succ_last, List.foldl_map]

private theorem tree_leaves (k : ℕ) (h : SplitHistory (k + 1)) :
    (yuleTree (k + 1) h).numLeaves = k + 1 := by
  induction k with
  | zero => rw [yuleTree_eq]; rfl
  | succ k ih =>
    obtain ⟨⟨i, h⟩, rfl⟩ := (lastSplit k).surjective h
    rw [tree_last, leaves_split, ih]

-- Peel the last split from the history and move it to the continuation.
private theorem grow_sum (k u : ℕ) (F : Tips → ℕ) :
    ∑ h : SplitHistory (k + 1), grow u F (rankedTips (k + 1 + u) (k + 1 + u)
      (yuleTree (k + 1) h)) = grow (k + u) F {0} := by
  induction k generalizing u with
  | zero =>
    have hcard : Fintype.card (SplitHistory 1) = 1 := by decide
    simp [yuleTree_eq, rankedTips, hcard]
  | succ k ih =>
    rw [← Equiv.sum_comp (lastSplit k), Fintype.sum_prod_type_right]
    rw [show k + 1 + u = k + (u + 1) by omega, ← ih]
    apply sum_congr rfl
    intro h _
    simp only [tree_last, grow, show k + 1 + 1 + u = k + 1 + (u + 1) by omega]
    simpa only [tree_leaves, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range] using
      split_tips (k + 1 + (u + 1)) (k + 1) (yuleTree (k + 1) h) (k + 1 + (u + 1)) (grow u F)

private theorem mem_tips (n p s : ℕ) (t : BinaryTree ℕ) :
    s ∈ rankedTips n p t ↔ ∃ i < t.numLeaves, s = n - (lineage t i).getLast?.getD p := by
  induction t generalizing p with
  | nil => simp [rankedTips, BinaryTree.numLeaves, lineage_nil]
  | node a l r il ir =>
    simp only [rankedTips, Multiset.mem_add, il, ir, BinaryTree.numLeaves, lineage_node,
      List.getLast?_cons, Option.getD_some]
    constructor
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · exact ⟨i, by omega, by simpa [hi] using he⟩
      · exact ⟨l.numLeaves + i, by omega, by simpa using he⟩
    · rintro ⟨i, hi, he⟩
      split at he
      · exact Or.inl ⟨i, by omega, he⟩
      · exact Or.inr ⟨i - l.numLeaves, by omega, he⟩

private def belowRoot (k : ℕ) : BinaryTree ℕ → Prop
  | .nil => True
  | .node a l r => 1 < a ∧ a < k ∧ belowRoot k l ∧ belowRoot k r

private theorem below_mono {k : ℕ} {t : BinaryTree ℕ} (ht : belowRoot k t) :
    belowRoot (k + 1) t := by
  induction t with
  | nil => trivial
  | node a l r hl hr =>
    obtain ⟨ha, hk, ht, hu⟩ := ht
    exact ⟨ha, by omega, hl ht, hr hu⟩

private theorem below_split {k : ℕ} (hk : 1 < k) {t : BinaryTree ℕ} (ht : belowRoot k t) (i : ℕ) :
    belowRoot (k + 1) (splitLeaf k i t) := by
  induction t generalizing i with
  | nil => rw [splitLeaf_nil]; exact ⟨hk, by omega, trivial, trivial⟩
  | node a l r hl hr =>
    obtain ⟨ha, hb, ht, hu⟩ := ht
    rw [splitLeaf_node]
    split
    · exact ⟨ha, by omega, hl ht _, below_mono hu⟩
    · exact ⟨ha, by omega, below_mono ht, hr hu _⟩

private theorem tree_root (k : ℕ) (h : SplitHistory (k + 2)) :
    ∃ l r, yuleTree (k + 2) h = .node 1 l r ∧ belowRoot (k + 2) l ∧ belowRoot (k + 2) r := by
  induction k with
  | zero =>
    refine ⟨.nil, .nil, ?_, trivial, trivial⟩
    rw [yuleTree_eq]
    exact splitLeaf_nil 1 _
  | succ k ih =>
    obtain ⟨⟨i, h⟩, rfl⟩ := (lastSplit (k + 1)).surjective h
    obtain ⟨l, r, he, hl, hr⟩ := ih h
    rw [tree_last, he, splitLeaf_node]
    split
    · exact ⟨_, _, rfl, below_split (by omega) hl _, below_mono hr⟩
    · exact ⟨_, _, rfl, below_mono hl, below_split (by omega) hr _⟩

private theorem tips_bounds {n p : ℕ} {t : BinaryTree ℕ} (ht : belowRoot n t)
    (hp : 1 ≤ p) (hpn : p < n) {s : ℕ} (hs : s ∈ rankedTips n p t) :
    0 < s ∧ s < n ∧ (s = n - 1 → p = 1 ∧ t = .nil) := by
  induction t generalizing p with
  | nil => simp [rankedTips] at hs; subst s; simp; omega
  | node a l r hl hr =>
    obtain ⟨ha, hb, ht, hu⟩ := ht
    rw [rankedTips, Multiset.mem_add] at hs
    rcases hs with hs | hs
    · obtain ⟨h₁, h₂, h₃⟩ := hl ht (by omega) hb hs
      exact ⟨h₁, h₂, fun h => False.elim (by have := (h₃ h).1; omega)⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hr hu (by omega) hb hs
      exact ⟨h₁, h₂, fun h => False.elim (by have := (h₃ h).1; omega)⟩

private abbrev lengths (n : ℕ) (h : SplitHistory n) := externalLengths n (yuleTree n h)

private theorem descending (n : ℕ) (h : SplitHistory n) : (lengths n h).Pairwise (· > ·) := by
  exact (List.pairwise_reverse.mpr List.pairwise_lt_range).filter _

private theorem tree_spec {n : ℕ} (hn : 2 ≤ n) (h : SplitHistory n) :
    let S := rankedTips n n (yuleTree n h)
    lengths n h = S.toFinset.sort (· ≥ ·) ∧ 0 ∉ S ∧
      ((n - 1) ∈ lengths n h ↔ ∃ (a : ℕ) (t : BinaryTree ℕ),
        yuleTree n h = .node a .nil t ∨ yuleTree n h = .node a t .nil) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let n := k + 2
  obtain ⟨l, r, he, hl, hr⟩ := tree_root k h
  have hb : ∀ s ∈ rankedTips n n (yuleTree n h), 0 < s ∧ s < n ∧
      (s = n - 1 → l = .nil ∨ r = .nil) := by
    intro s hs
    rw [he, rankedTips, Multiset.mem_add] at hs
    rcases hs with hs | hs
    · obtain ⟨h₁, h₂, h₃⟩ := tips_bounds hl le_rfl (by omega) hs
      exact ⟨h₁, h₂, fun h => Or.inl (h₃ h).2⟩
    · obtain ⟨h₁, h₂, h₃⟩ := tips_bounds hr le_rfl (by omega) hs
      exact ⟨h₁, h₂, fun h => Or.inr (h₃ h).2⟩
  have hm (s : ℕ) : s ∈ lengths n h ↔ s ∈ rankedTips n n (yuleTree n h) := by
    simp only [lengths, externalLengths, List.mem_filter, List.mem_reverse, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hs, i, hi, hv⟩
      exact (mem_tips _ _ _ _).mpr ⟨i, by rw [tree_leaves]; exact hi, by rw [hv]; simp; omega⟩
    · intro hs
      obtain ⟨hp, hl', _⟩ := hb s hs
      obtain ⟨i, hi, hv⟩ := (mem_tips _ _ _ _).mp hs
      refine ⟨hl', i, by rw [tree_leaves] at hi; exact hi, ?_⟩
      cases ha : (lineage (yuleTree n h) i).getLast? with
      | none => rw [ha] at hv; simp at hv; omega
      | some a => rw [ha] at hv; simp at hv; congr 1; omega
  refine ⟨(descending n h).eq_of_mem_iff (sortedGT_sort _).pairwise fun s => ?_,
    fun hs => (lt_irrefl 0) (hb 0 hs).1, ?_⟩
  · rw [mem_sort, Multiset.mem_toFinset]; exact hm _
  · rw [hm]
    constructor
    · intro hs
      rcases (hb _ hs).2.2 rfl with rfl | rfl
      · exact ⟨1, r, Or.inl he⟩
      · exact ⟨1, l, Or.inr he⟩
    · rintro ⟨a, t, ha | ha⟩ <;> rw [he] at ha <;> cases ha <;> simp [n, he, rankedTips]

private def tally (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :=
  #{h : SplitHistory n | P (lengths n h)}

private theorem tally_eq {n : ℕ} (hn : 1 ≤ n) (P : List ℕ → Prop) [DecidablePred P]
    (hP : n = 1 → ¬P []) : tally n P = ways (n - 1) 1 P := by
  by_cases h : n = 1
  · subst n
    have hem : ∀ h : SplitHistory 1, lengths 1 h = [] := by
      intro h
      simp [lengths, externalLengths, yuleTree_eq, lineage_nil]
    simp [tally, hem, hP, ways, basis, grow, score]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn' : 2 ≤ k + 1 := by omega
  unfold tally ways basis
  rw [card_filter]
  have hg := grow_sum k 0 (score P)
  simp only [Nat.add_zero, grow] at hg
  refine Eq.trans ?_ hg
  apply sum_congr rfl
  intro f _
  obtain ⟨he, hz, _⟩ := tree_spec hn' f
  simp [score, hz, he]

private theorem ways_no (m u : ℕ) {P : List ℕ → Prop} (hP : ∀ L, ¬P L) : ways u m P = 0 := by
  apply basis_vanish
  intro S _
  simp [score, hP]

-- When the next rank is too large, neither daughter may survive. The initial splits
-- contribute a factorial, with all their tips marked as still needing to split.
private theorem ways_cut (u d m : ℕ) {P : List ℕ → Prop}
    (hP : ∀ b > u, ∀ L, ¬P (b :: L)) :
    m.factorial * ways (u + d) (m + 1) P = (m + d).factorial * ways u (m + d + 1) P := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, ways_succ, ways_no _ _ (hP _ (by omega)), ways_no _ _ (hP _ (by omega)),
      mul_zero, add_zero, add_zero, ← mul_assoc, mul_comm m.factorial, ← Nat.factorial_succ, ih,
      show m + 1 + d = m + (d + 1) by omega]

private theorem tally_cut {n u : ℕ} (hu : u < n) (P : List ℕ → Prop) [DecidablePred P]
    (hP : ∀ b > u, ∀ L, ¬P (b :: L)) (h₁ : n = 1 → ¬P []) :
    tally n P = (n - u - 1).factorial * ways u (n - u) P := by
  rw [tally_eq (by omega) _ h₁]
  simpa only [Nat.factorial_zero, one_mul, zero_add, show u + (n - u - 1) = n - 1 by omega,
    show n - u - 1 + 1 = n - u by omega] using ways_cut u (n - u - 1) 0 hP

private theorem cdf_count {n u : ℕ} (hu : u < n) (hp : 1 ≤ u) :
    tally n (fun L => ∀ x ∈ L, x ≤ u) =
      (n - u - 1).factorial * (u.factorial * (u - 1).choose (n - u - 1)) := by
  rw [tally_cut hu _ (fun b hb L h => (not_le.mpr hb) (h b (by simp))) (by omega)]
  congr 1
  refine Eq.trans (b := ways u (n - u) (fun _ => True)) ?_ ?_
  · apply basis_congr
    intro S hS
    simp [score]
    split_ifs <;> grind
  · simpa only [Nat.sub_add_cancel hp, show n - u - 1 + 1 = n - u by omega] using
      ways_all (u - 1) (n - u - 1)

private theorem prefix_count {n s b : ℕ} (hn : 3 ≤ n) (hs : s < n) (hb : b < s) (L : List ℕ) :
    tally n (fun A => (s :: b :: L) <+: A) =
      2 * (n - s) * tally (n - 1) (fun A => (b :: L) <+: A) +
      (n - s) * (n - s - 1) * tally (n - 2) (fun A => (b :: L) <+: A) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s by omega)
  let m := n - (u + 1) - 1
  let P := fun A => (b :: L) <+: A
  have hP : ∀ x > u, ∀ A, ¬P (x :: A) := by
    intro x hx A
    simp [P, show b ≠ x by omega]
  have hsmall : ways u (m + 2) (fun A => ((u + 1) :: b :: L) <+: A) = 0 := by
    apply basis_vanish
    intro S hS
    have hnot : ¬((u + 1) :: b :: L) <+: S.toFinset.sort (· ≥ ·) := by
      intro h
      have hm := h.subset (List.mem_cons_self ..)
      rw [mem_sort, Multiset.mem_toFinset] at hm
      exact Nat.not_succ_le_self u (hS _ hm)
    simp [score, hnot]
  have ht : tally (n - 1) P = m.factorial * ways u (m + 1) P := by
    rw [tally_cut (by omega : u < n - 1) _ hP (by simp [P]),
      show n - 1 - u = m + 1 by omega, Nat.add_sub_cancel]
  have ht' : m * tally (n - 2) P = m.factorial * ways u m P := by
    by_cases hm : m = 0
    · rw [hm, zero_mul]
      cases u with
      | zero => simp [ways, basis, grow, score, P]
      | succ u => simp [ways_empty]
    · rw [tally_cut (by omega : u < n - 2) _ hP (by simp [P]),
        show n - 2 - u = m by omega, ← mul_assoc, Nat.mul_factorial_pred (by omega)]
  rw [tally_cut hs _ (by intro x hx A; simp [show u + 1 ≠ x by omega]) (by simp)]
  change m.factorial * ways (u + 1) (n - (u + 1)) _ =
    2 * (n - (u + 1)) * tally (n - 1) P + (n - (u + 1)) * m * tally (n - 2) P
  rw [show n - (u + 1) = m + 1 by omega, ways_succ, hsmall, ht, mul_assoc _ m, ht']
  simp only [List.cons_prefix_cons, true_and, P, zero_add]
  ring

private theorem split_history_card (k : ℕ) : Fintype.card (SplitHistory (k + 1)) = k.factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Fintype.card_congr (lastSplit k).symm, Fintype.card_prod, Fintype.card_fin, ih,
      Nat.factorial_succ]

private def mass (n u : ℕ) := tally n (fun L => ∀ x ∈ L, x ≤ u)

private theorem mass_fact {n u : ℕ} (hu : u < n) (h : n ≤ 2 * u) :
    mass n u * (2 * u - n).factorial = u.factorial * (u - 1).factorial := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show n - u - 1 ≤ u - 1 by omega)
  rw [show u - 1 - (n - u - 1) = 2 * u - n by omega] at hc
  rw [mass, cdf_count hu (by omega)]
  calc
    _ = u.factorial * ((u - 1).choose (n - u - 1) * (n - u - 1).factorial *
        (2 * u - n).factorial) := by ring
    _ = _ := by rw [hc]

private theorem mass_vanish {n u : ℕ} (hu : 1 ≤ u) (h : 2 * u < n) : mass n u = 0 := by
  rw [mass, cdf_count (by omega) hu, Nat.choose_eq_zero_of_lt (by omega), mul_zero, mul_zero]

private theorem point_count_add {n s : ℕ} (hs : 0 < s) :
    tally n (fun A => [s] <+: A) + mass n (s - 1) = mass n s := by
  simp only [mass, tally, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  have hd := descending n h
  cases he : lengths n h with
  | nil => simp
  | cons a L =>
    rw [he, List.pairwise_cons] at hd
    have hm (u : ℕ) : (∀ x ∈ a :: L, x ≤ u) ↔ a ≤ u :=
      ⟨fun H => H a (by simp), fun H x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact H
        · exact le_trans (hd.1 x hx).le H⟩
    simp only [hm, List.cons_prefix_cons, List.nil_prefix, and_true]
    split_ifs <;> omega

private theorem mass_prev {n s : ℕ} (hp : 2 ≤ s) (hs : s < n) (h : n ≤ 2 * s) :
    (mass n (s - 1) : ℝ) * (2 * s - n).factorial =
      ((s - 1).factorial : ℝ) * (s - 2).factorial *
        (2 * (s : ℝ) - n) * (2 * (s : ℝ) - n - 1) := by
  by_cases hh : n ≤ 2 * (s - 1)
  · have hc := mass_fact (show s - 1 < n by omega) hh
    rw [show s - 1 - 1 = s - 2 by omega, show 2 * (s - 1) - n = 2 * s - n - 2 by omega] at hc
    have hfac : (2 * s - n).factorial = (2 * s - n) * (2 * s - n - 1) *
        (2 * s - n - 2).factorial := by
      rw [show 2 * s - n - 2 = 2 * s - n - 1 - 1 by omega, mul_assoc,
        Nat.mul_factorial_pred (by omega), Nat.mul_factorial_pred (by omega)]
    have hx : mass n (s - 1) * (2 * s - n).factorial =
        (s - 1).factorial * (s - 2).factorial * (2 * s - n) * (2 * s - n - 1) := by
      rw [hfac, ← hc]; ring
    have hx' := congrArg Nat.cast (α := ℕ) (β := ℝ) hx
    push_cast [Nat.cast_sub h, Nat.cast_sub (show 1 ≤ 2 * s - n by omega)] at hx'
    exact hx'
  · rw [mass_vanish (by omega) (by omega), Nat.cast_zero, zero_mul]
    rcases show 2 * s = n ∨ 2 * s = n + 1 by omega with he | he
    · have he' : 2 * (s : ℝ) = n := by exact_mod_cast he
      rw [he']; ring
    · have he' : 2 * (s : ℝ) = n + 1 := by exact_mod_cast he
      rw [he']; ring

private theorem point_mass {n s : ℕ} (hn : 3 ≤ n) (hs : s < n) (h : n ≤ 2 * s) :
    (tally n (fun A => [s] <+: A) : ℝ) * (2 * s - n).factorial =
      ((s - 1).factorial : ℝ) * (s - 2).factorial *
        (4 * (n : ℝ) * s + s - (n : ℝ) ^ 2 - n - 3 * (s : ℝ) ^ 2) := by
  have hp : 2 ≤ s := by omega
  have hadd : (tally n (fun A => [s] <+: A) : ℝ) + mass n (s - 1) = mass n s := by
    exact_mod_cast point_count_add (n := n) (by omega : 0 < s)
  have hmass : (mass n s : ℝ) * (2 * s - n).factorial =
      (s.factorial : ℝ) * (s - 1).factorial := by exact_mod_cast mass_fact hs h
  have hf : (s.factorial : ℝ) = s * ((s : ℝ) - 1) * (s - 2).factorial := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ s)]
    exact_mod_cast (show s.factorial = s * (s - 1) * (s - 2).factorial by
      rw [show s - 2 = s - 1 - 1 by omega, mul_assoc, Nat.mul_factorial_pred (by omega),
        Nat.mul_factorial_pred (by omega)])
  rw [eq_sub_of_add_eq hadd, sub_mul, hmass, mass_prev hp hs h, hf]
  ring

private theorem joint_mass {n s b : ℕ} (hn : 3 ≤ n) (hs : s < n) (hb : b < s) (L : List ℕ) :
    yuleProb n (fun h => (s :: b :: L) <+: lengths n h) =
      2 * ((n : ℝ) - s) / ((n : ℝ) - 1) *
        yuleProb (n - 1) (fun h => (b :: L) <+: lengths (n - 1) h) +
      ((n : ℝ) - s) * ((n : ℝ) - s - 1) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) *
        yuleProb (n - 2) (fun h => (b :: L) <+: lengths (n - 2) h) := by
  let P := fun A => (b :: L) <+: A
  change (tally n (fun A => (s :: b :: L) <+: A) : ℝ) / _ =
    _ * ((tally (n - 1) P : ℝ) / _) + _ * ((tally (n - 2) P : ℝ) / _)
  rw [prefix_count hn hs hb, show n - 1 - 1 = n - 2 by omega,
    ← Nat.mul_factorial_pred (show n - 1 ≠ 0 by omega), show n - 1 - 1 = n - 2 by omega,
    ← Nat.mul_factorial_pred (show n - 2 ≠ 0 by omega)]
  push_cast [Nat.cast_sub (show s ≤ n by omega), Nat.cast_sub (show 1 ≤ n - s by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (n : ℝ) - 2 ≠ 0 := by linarith
  have h₃ : ((n - 2 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  field_simp
  ring

private theorem length_upper {n : ℕ} {h : SplitHistory n} {a : ℕ} (ha : a ∈ lengths n h) : a < n :=
  List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp ha).1)

-- With the last entry fixed, the preceding distinct ranks determine a unique prefix.
private theorem marginal_tip (n j s : ℕ) (h : SplitHistory n) :
    (if (lengths n h)[j]? = some s then 1 else 0) =
      ∑ T ∈ (Ioo s n).powersetCard j,
        if (T.sort (· ≥ ·) ++ [s]) <+: lengths n h then 1 else 0 := by
  let A := lengths n h
  let B := A.take j
  have unique (T : Finset ℕ) (hT : T ∈ (Ioo s n).powersetCard j)
      (he : (T.sort (· ≥ ·) ++ [s]) <+: A) : A[j]? = some s ∧ T = B.toFinset := by
    have ht := (mem_powersetCard.mp hT).2
    obtain ⟨C, hC⟩ := he
    rw [List.append_assoc] at hC
    have hj : (T.sort (· ≥ ·)).length = j := by simp [ht]
    constructor
    · rw [← hC, List.getElem?_append_right hj.le, hj, Nat.sub_self]; rfl
    · unfold B
      rw [← hC, ← hj, List.take_left, sort_toFinset]
  by_cases hs : A[j]? = some s
  · obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hs
    have hp : B ++ [s] <+: A := by
      rw [← he, ← List.take_succ_eq_append_getElem hj]
      exact List.take_prefix _ _
    have hd := List.pairwise_append.mp ((descending n h).sublist hp.sublist)
    have hB : B.toFinset ∈ (Ioo s n).powersetCard j := by
      rw [mem_powersetCard, List.toFinset_card_of_nodup hd.1.nodup]
      refine ⟨?_, by simp [B, Nat.min_eq_left hj.le]⟩
      intro a ha
      have ha' := List.mem_toFinset.mp ha
      exact mem_Ioo.mpr ⟨hd.2.2 _ ha' s (by simp), length_upper ((List.take_subset _ _) ha')⟩
    rw [sum_eq_single_of_mem B.toFinset hB (fun T hT hne => ite_eq_right fun he =>
      hne (unique T hT he).2)]
    rw [(List.toFinset_sort _ hd.1.nodup).mpr (hd.1.imp fun h => le_of_lt h), ite_eq_left hp,
      ite_eq_left hs]
  · rw [ite_eq_right hs, sum_eq_zero]
    exact fun T hT => ite_eq_right fun he => hs (unique T hT he).1

private theorem marginal_count (n j s : ℕ) :
    tally n (fun L => L[j]? = some s) = ∑ T ∈ (Ioo s n).powersetCard j,
      tally n (fun L => (T.sort (· ≥ ·) ++ [s]) <+: L) := by
  simp only [tally, card_filter]
  rw [sum_comm (s := (Ioo s n).powersetCard j)]
  exact sum_congr rfl fun h _ => marginal_tip n j s h

private theorem longest_range {n : ℕ} (hn : 3 ≤ n) (h : SplitHistory n) :
    ∃ a : ℕ, (lengths n h).head? = some a ∧
      (n + 1) / 2 ≤ a ∧ a ≤ n - 1 ∧ (a = n - 1 ↔
        ∃ (b : ℕ) (t : BinaryTree ℕ), yuleTree n h = .node b .nil t ∨
          yuleTree n h = .node b t .nil) := by
  let u := (n + 1) / 2 - 1
  have hlo : ¬∀ x ∈ lengths n h, x ≤ u := by
    intro hx
    have hp : 0 < mass n u := card_pos.mpr ⟨h, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    rw [mass_vanish (by omega) (by omega)] at hp
    omega
  have hd := descending n h
  have hr := (tree_spec (by omega : 2 ≤ n) h).2.2
  cases he : lengths n h with
  | nil => simp [he] at hlo
  | cons a L =>
    have hu := length_upper (h := h) (a := a) (by rw [he]; simp)
    rw [he, List.pairwise_cons] at hd
    rw [he] at hr hlo
    refine ⟨a, rfl, ?_, by omega, ?_⟩
    · by_contra! hlt
      apply hlo
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hd.1 x hx; omega
    · rw [← hr, List.mem_cons]
      exact ⟨fun h => Or.inl h.symm, fun h => h.elim Eq.symm fun hx => by
        have := hd.1 _ hx
        omega⟩

private theorem leftmost (k : ℕ) : ∃ t, yuleTree (k + 2) (fun _ => 0) = .node 1 t .nil := by
  induction k with
  | zero =>
    refine ⟨.nil, ?_⟩
    rw [yuleTree_eq]
    exact splitLeaf_nil 1 0
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    have h0 : lastSplit (k + 1) (0, fun _ => 0) = fun _ => 0 := by
      funext i
      cases i using Fin.lastCases <;> simp [lastSplit]
    have hp (t : BinaryTree ℕ) : 0 < t.numLeaves := by
      induction t <;> simp only [BinaryTree.numLeaves] <;> omega
    rw [← h0, tree_last, ht, splitLeaf_node, Fin.val_zero, ite_eq_left (hp t)]
    exact ⟨_, rfl⟩

private theorem divide_counts {a b c d : ℝ} (hc : c ≠ 0) (he : a * c = b) :
    a / d = b / (c * d) := by
  rw [← he, ← div_div_eq_mul_div, mul_div_cancel_left₀ _ hc]

end YuleTally

open YuleTally

/-- **Laws of the external branch lengths of a Yule history.** For `n ≥ 3`, let `ℓ₁ > ℓ₂ > ⋯` be
the distinct external branch lengths `externalLengths n (yuleTree n h)` of the ordered history
encoded by a split history `h`, and write `p_n` for the Yule probability `yuleProb n`, under which
`h` is uniform. There are `(n - 1)!` split histories, and:

1. for `⌈n/2⌉ ≤ u ≤ n - 1`, `p_n(ℓ₁ ≤ u) = u! (u - 1)! / ((2u - n)! (n - 1)!)`, the event
   `ℓ₁ ≤ u` being that every external branch length is at most `u`;
2. for `⌈n/2⌉ ≤ s ≤ n - 1`,
   `p_n(ℓ₁ = s) = (s - 1)! (s - 2)! (4ns + s - n² - n - 3s²) / ((2s - n)! (n - 1)!)`;
3. for `k ≥ 2` and `n > s₁ > s₂ > ⋯ > s_k`, the event `ℓ₁ = s₁, …, ℓ_k = s_k` being that
   `s₁, …, s_k` are the first `k` lengths,
   `p_n(ℓ₁ = s₁, …, ℓ_k = s_k) = 2 (n - s₁) / (n - 1) · p_{n-1}(ℓ₁ = s₂, …, ℓ_{k-1} = s_k)
   + (n - s₁) (n - s₁ - 1) / ((n - 1) (n - 2)) · p_{n-2}(ℓ₁ = s₂, …, ℓ_{k-1} = s_k)`;
4. for `k ≥ 1`, `p_n(ℓ_k = s)` is the sum of `p_n(ℓ₁ = s₁, …, ℓ_{k-1} = s_{k-1}, ℓ_k = s)` over
   `n > s₁ > ⋯ > s_{k-1} > s`;
5. every history has an external branch and `⌈n/2⌉ ≤ ℓ₁ ≤ n - 1`, with `ℓ₁ = n - 1` exactly when a
   child of the root is a leaf, and both bounds are attained.

Here `⌈n/2⌉` is `(n + 1) / 2`.

Source: F. Disanto and M. Fuchs, "Distribution of External Branch Lengths in Yule Histories",
The Electronic Journal of Combinatorics 30(3) (2023), #P3.23, https://doi.org/10.37236/11438;
read in the preprint arXiv:2208.04804v1: Section 2 (histories, ordered histories and their
number, and the length of an external branch), Section 3 (Equations (3)–(9), Proposition 1, and
the bounds on `ℓ₁` stated after Equation (5)) and Equation (12) of Section 4. The
characterization of `ℓ₁ = n - 1` and the attainment of both bounds are derived here. -/
public theorem longest_external_branch_law (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (SplitHistory n) = (n - 1).factorial ∧
    (∀ u : ℕ, (n + 1) / 2 ≤ u → u ≤ n - 1 →
      yuleProb n (fun h => ∀ s ∈ externalLengths n (yuleTree n h), s ≤ u) =
        (u.factorial : ℝ) * (u - 1).factorial /
          (((2 * u - n).factorial : ℝ) * (n - 1).factorial)) ∧
    (∀ s : ℕ, (n + 1) / 2 ≤ s → s ≤ n - 1 →
      yuleProb n (fun h => [s] <+: externalLengths n (yuleTree n h)) =
        ((s - 1).factorial : ℝ) * (s - 2).factorial *
            (4 * (n : ℝ) * s + s - (n : ℝ) ^ 2 - n - 3 * (s : ℝ) ^ 2) /
          (((2 * s - n).factorial : ℝ) * (n - 1).factorial)) ∧
    (∀ (s₁ s₂ : ℕ) (rest : List ℕ), (s₁ :: s₂ :: rest).Pairwise (· > ·) → s₁ < n →
      yuleProb n (fun h => (s₁ :: s₂ :: rest) <+: externalLengths n (yuleTree n h)) =
        2 * ((n : ℝ) - s₁) / ((n : ℝ) - 1) *
            yuleProb (n - 1)
              (fun h => (s₂ :: rest) <+: externalLengths (n - 1) (yuleTree (n - 1) h)) +
          ((n : ℝ) - s₁) * ((n : ℝ) - s₁ - 1) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) *
            yuleProb (n - 2)
              (fun h => (s₂ :: rest) <+: externalLengths (n - 2) (yuleTree (n - 2) h))) ∧
    (∀ k s : ℕ, 1 ≤ k →
      yuleProb n (fun h => (externalLengths n (yuleTree n h))[k - 1]? = some s) =
        ∑ T ∈ (Finset.Ioo s n).powersetCard (k - 1),
          yuleProb n (fun h => (T.sort (· ≥ ·) ++ [s]) <+: externalLengths n (yuleTree n h))) ∧
    (∀ h : SplitHistory n, ∃ ℓ₁ : ℕ, (externalLengths n (yuleTree n h)).head? = some ℓ₁ ∧
      (n + 1) / 2 ≤ ℓ₁ ∧ ℓ₁ ≤ n - 1 ∧
      (ℓ₁ = n - 1 ↔
        ∃ (a : ℕ) (t : BinaryTree ℕ),
          yuleTree n h = .node a .nil t ∨ yuleTree n h = .node a t .nil)) ∧
    (∃ h : SplitHistory n, (externalLengths n (yuleTree n h)).head? = some ((n + 1) / 2)) ∧
    (∃ h : SplitHistory n, (externalLengths n (yuleTree n h)).head? = some (n - 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, longest_range hn, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact split_history_card k
  · intro u hlo hhi
    unfold yuleProb
    apply divide_counts (by exact_mod_cast Nat.factorial_ne_zero _)
    exact_mod_cast mass_fact (by omega : u < n) (by omega)
  · intro s hlo hhi
    unfold yuleProb
    exact divide_counts (by exact_mod_cast Nat.factorial_ne_zero _)
      (point_mass hn (by omega : s < n) (by omega))
  · intro s b L hd hs
    exact joint_mass hn hs ((List.pairwise_cons.mp hd).1 b (by simp)) L
  · intro k s _
    unfold yuleProb
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact congrArg (fun x : ℕ => (x : ℝ) / (n - 1).factorial) (marginal_count n (k - 1) s)
  · let u := (n + 1) / 2
    have hm : 0 < mass n u := by
      have h := mass_fact (by omega : u < n) (by omega)
      exact Nat.pos_of_ne_zero fun he => by
        rw [he, zero_mul] at h
        exact (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne h
    obtain ⟨h, hh⟩ := Finset.card_pos.mp hm
    obtain ⟨a, ha, hl, _⟩ := longest_range hn h
    have hu := (Finset.mem_filter.mp hh).2 a (List.mem_of_mem_head? ha)
    exact ⟨h, ha.trans (congrArg some (le_antisymm hu hl))⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    obtain ⟨a, ha, _, _, hr⟩ := longest_range hn (fun _ => 0)
    obtain ⟨t, ht⟩ := leftmost k
    exact ⟨_, ha.trans (congrArg some (hr.mpr ⟨1, t, Or.inr ht⟩))⟩

end WantedExt.Biology.YuleExternalBranchesWanted
