/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordAlphaModel
import Domains.Biology.Phylogenetics.Stairs2Index
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Classifying insertions in Ford's alpha model

Each vertex accounts for its incoming edge, including the stem of the whole tree. At a leaf
this edge is pendant. At an internal node there are three contributions: inserting on the
stem, inserting on the left, and inserting on the right. The sum retains all occurrences,
even if distinct edges produce the same counts.

## References

* Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries and pitchforks for
  the Ford model", Theoretical Population Biology 149 (2023), 27–38,
  <https://doi.org/10.1016/j.tpb.2022.12.002>; numbering as in arXiv:2110.02850:
  Theorem 4.1, Proposition 4.2 (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Phylogenetics.FordMoments

open MathlibExt.Biology.Phylogenetics.TreeCount
open FordAlphaModel

/-- Weighted sum over all positions for inserting leaf `i`, with pendant weight `1 - α`
and internal weight `α`, before division by the total weight. Each recursive call treats
the incoming edge of the subtree as its stem. -/
def insertSum (α : ℝ) (i : ℕ) : PlaneTree ℕ → (PlaneTree ℕ → ℝ) →ₗ[ℝ] ℝ
  | .leaf x => edgeWeight true α • LinearMap.proj (.node (.leaf x) (.leaf i))
  | .node l r =>
      edgeWeight false α • LinearMap.proj (.node (.node l r) (.leaf i)) +
      (insertSum α i l).comp (LinearMap.pi fun s ↦ LinearMap.proj (.node s r)) +
      (insertSum α i r).comp (LinearMap.pi fun s ↦ LinearMap.proj (.node l s))

/-- The unnormalized action on a test of the pitchfork and cherry counts at a tree of
size `m` with `a` pitchforks and `c` cherries. Real coordinates allow negative predecessor
indices in the probability recursion without truncated subtraction. -/
def fourTerms (α m a c : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (2 * a + α * (m - a - c - 1)) * f a c +
  (1 - α) * a * f (a - 1) (c + 1) +
  (2 - α) * (c - a) * f (a + 1) c +
  (1 - α) * (m - a - 2 * c) * f a (c + 1)

variable (α : ℝ) (i : ℕ)

private theorem at_node (l r : PlaneTree ℕ) (g : PlaneTree ℕ → ℝ) :
    insertSum α i (.node l r) g = α * g (.node (.node l r) (.leaf i)) +
      insertSum α i l (fun s ↦ g (.node s r)) + insertSum α i r (fun s ↦ g (.node l s)) := by
  rw [insertSum]
  rfl

private def atPath (t : PlaneTree ℕ) (g : PlaneTree ℕ → ℝ) (p : List Bool) : ℝ :=
  edgeWeight (isPendant t (.down p)) α *
    g (match p with | [] => .node t (.leaf i) | _ :: _ => attachDown t p i)

private theorem subtree_sum (t : PlaneTree ℕ) (p : List Bool) (g : PlaneTree ℕ → ℝ)
    (k : EdgePos → ℝ) (hk : ∀ q, k (.down (p ++ q)) = atPath α i t g q) :
    ((EdgePos.down p :: allEdgesAux p t).map k).sum = insertSum α i t g := by
  induction t generalizing p g with
  | leaf x =>
    have he := hk []
    rw [List.append_nil] at he
    simp only [allEdgesAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, he]
    rfl
  | node l r il ir =>
    have hl : ∀ q, k (.down ((p ++ [false]) ++ q)) =
        atPath α i l (fun s ↦ g (.node s r)) q := by
      intro q
      rw [List.append_assoc, hk]
      cases q <;> rfl
    have hr : ∀ q, k (.down ((p ++ [true]) ++ q)) =
        atPath α i r (fun s ↦ g (.node l s)) q := by
      intro q
      rw [List.append_assoc, hk]
      cases q <;> rfl
    have he := hk []
    rw [List.append_nil] at he
    rw [List.map_cons, List.sum_cons, allEdgesAux, List.map_append, List.sum_append,
      il _ _ hl, ir _ _ hr, he, at_node, add_assoc]
    rfl

/-- On a non-leaf tree the recursive insertion sum agrees with enumeration by the Ford
model's `allEdges`, including its root edge, using `attach` at every position. -/
theorem insertSum_eq_allEdges (l r : PlaneTree ℕ) (g : PlaneTree ℕ → ℝ) :
    let t := PlaneTree.node l r
    insertSum α i t g = ((allEdges t).map fun e ↦
      edgeWeight (isPendant t e) α * g (attach t e i)).sum := by
  let t := PlaneTree.node l r
  let k := fun e ↦ edgeWeight (isPendant t e) α * g (attach t e i)
  have hl : ∀ q, k (.down ([false] ++ q)) = atPath α i l (fun s ↦ g (.node s r)) q := by
    intro q
    cases q <;> rfl
  have hr : ∀ q, k (.down ([true] ++ q)) = atPath α i r (fun s ↦ g (.node l s)) q := by
    intro q
    cases q <;> rfl
  change insertSum α i (.node l r) g = ((EdgePos.root :: allEdgesAux [] (.node l r)).map k).sum
  rw [List.map_cons, List.sum_cons, allEdgesAux, List.nil_append, List.nil_append,
    List.map_append, List.sum_append, subtree_sum α i l [false] _ k hl,
    subtree_sum α i r [true] _ k hr, at_node, add_assoc]
  rfl

private theorem tallies (l r : PlaneTree ℕ) (h : 4 ≤ l.leaves.card + r.leaves.card) :
    pitchforkCount (.node l r) = pitchforkCount l + pitchforkCount r ∧
    cherryCount (.node l r) = cherryCount l + cherryCount r := by
  constructor
  · simp [pitchforkCount, PlaneTree.leaves, show l.leaves.card + r.leaves.card ≠ 3 by omega]
  · cases l <;> cases r <;> first | rfl | simp [PlaneTree.leaves] at h

private theorem small (t : PlaneTree ℕ) (h : t.leaves.card < 4) :
    (∃ x, t = .leaf x) ∨ (∃ x y, t = .node (.leaf x) (.leaf y)) ∨
    (∃ x y z, t = .node (.node (.leaf x) (.leaf y)) (.leaf z)) ∨
      ∃ x y z, t = .node (.leaf x) (.node (.leaf y) (.leaf z)) := by
  have pos (s : PlaneTree ℕ) : 0 < s.leaves.card := Multiset.card_pos.mpr s.leaves_ne_zero
  have one (s : PlaneTree ℕ) (hs : s.leaves.card = 1) : ∃ x, s = .leaf x := by
    cases s with
    | leaf x => exact ⟨x, rfl⟩
    | node l r =>
      simp only [PlaneTree.leaves, Multiset.card_add] at hs
      have := pos l
      have := pos r
      omega
  by_cases ht : t.leaves.card = 3
  · obtain ⟨x, y, z, e | e⟩ := Stairs2Index.eq_of_card_leaves_eq_three ht
    · exact .inr (.inr (.inr ⟨x, y, z, e⟩))
    · exact .inr (.inr (.inl ⟨x, y, z, e⟩))
  rcases t with x | ⟨l, r⟩
  · exact .inl ⟨x, rfl⟩
  simp only [PlaneTree.leaves, Multiset.card_add] at h ht
  have hl := pos l
  have hr := pos r
  obtain ⟨x, rfl⟩ := one l (by omega)
  obtain ⟨y, rfl⟩ := one r (by omega)
  exact .inr (.inl ⟨x, y, rfl⟩)

/-- The insertion sum only tests trees with exactly one more leaf. -/
theorem insertSum_congr_size (t : PlaneTree ℕ) {g h : PlaneTree ℕ → ℝ}
    (e : ∀ s : PlaneTree ℕ, s.leaves.card = t.leaves.card + 1 → g s = h s) :
    insertSum α i t g = insertSum α i t h := by
  induction t generalizing g h with
  | leaf a =>
    change (1 - α) * g (.node (.leaf a) (.leaf i)) = (1 - α) * h (.node (.leaf a) (.leaf i))
    rw [e _ (by simp [PlaneTree.leaves])]
  | node l r il ir =>
    rw [at_node, at_node, e _ (by simp [PlaneTree.leaves])]
    congr 1
    · congr 1
      apply il
      intro s hs
      apply e
      simp only [PlaneTree.leaves, Multiset.card_add, hs]
      omega
    · apply ir
      intro s hs
      apply e
      simp only [PlaneTree.leaves, Multiset.card_add, hs]
      omega

private theorem combine (m n a b c d : ℝ) (f : ℝ → ℝ → ℝ) :
    α * f (a + b) (c + d) + fourTerms α m a c (fun u v ↦ f (u + b) (v + d)) +
      fourTerms α n b d (fun u v ↦ f (a + u) (c + v)) =
      fourTerms α (m + n) (a + b) (c + d) f := by
  simp only [fourTerms]
  rw [show a - 1 + b = a + b - 1 by ring, show c + 1 + d = c + d + 1 by ring,
    show a + 1 + b = a + b + 1 by ring, ← add_sub_assoc a b 1, ← add_assoc c d 1,
    ← add_assoc a b 1]
  ring

/-- The four changes to the counts account for every insertion edge with its weight.
The identity also holds for the one-leaf subtree whose incoming edge is pendant. -/
theorem insertSum_counts (t : PlaneTree ℕ) (f : ℝ → ℝ → ℝ) :
    insertSum α i t (fun s ↦ f (pitchforkCount s) (cherryCount s)) =
      fourTerms α t.leaves.card (pitchforkCount t) (cherryCount t) f := by
  induction t generalizing f with
  | leaf x =>
    simp [fourTerms, insertSum, edgeWeight, pitchforkCount, cherryCount, PlaneTree.leaves]
  | node l r il ir =>
    by_cases h : (PlaneTree.node l r).leaves.card < 4
    · generalize ht : PlaneTree.node l r = t at h ⊢
      rcases small t h with ⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩
      · contradiction
      all_goals
        norm_num [at_node, insertSum, edgeWeight, fourTerms, pitchforkCount, cherryCount,
          PlaneTree.leaves, LinearMap.pi_apply]
        ring
    simp only [PlaneTree.leaves, Multiset.card_add, not_lt] at h
    obtain ⟨ha, hc⟩ := tallies l r h
    let fl := fun a c : ℝ ↦ f (a + pitchforkCount r) (c + cherryCount r)
    let fr := fun a c : ℝ ↦ f (pitchforkCount l + a) (cherryCount l + c)
    have el : insertSum α i l (fun s ↦ f (pitchforkCount (.node s r)) (cherryCount (.node s r))) =
        fourTerms α l.leaves.card (pitchforkCount l) (cherryCount l) fl := by
      rw [← il fl]
      apply insertSum_congr_size
      intro s hs
      obtain ⟨a, c⟩ := tallies s r (by omega)
      simp [fl, a, c]
    have er : insertSum α i r (fun s ↦ f (pitchforkCount (.node l s)) (cherryCount (.node l s))) =
        fourTerms α r.leaves.card (pitchforkCount r) (cherryCount r) fr := by
      rw [← ir fr]
      apply insertSum_congr_size
      intro s hs
      obtain ⟨a, c⟩ := tallies l s (by omega)
      simp [fr, a, c]
    obtain ⟨ar, cr⟩ := tallies (.node l r) (.leaf i) (by
      simp only [PlaneTree.leaves, Multiset.card_add, Multiset.card_singleton]; omega)
    rw [at_node, el, er, ar, cr, ha, hc]
    simp only [PlaneTree.leaves, Multiset.card_add, Nat.cast_add, pitchforkCount, cherryCount,
      add_zero]
    exact combine α _ _ _ _ _ _ f

/-- In the Ford parameter range every insertion has nonnegative weight. -/
theorem insertSum_nonneg (hα : α ∈ Set.Icc (0 : ℝ) 1) (t : PlaneTree ℕ)
    (g : PlaneTree ℕ → ℝ) (hg : ∀ s, 0 ≤ g s) : 0 ≤ insertSum α i t g := by
  induction t generalizing g with
  | leaf x =>
    change 0 ≤ (1 - α) * g (.node (.leaf x) (.leaf i))
    exact mul_nonneg (sub_nonneg.mpr hα.2) (hg _)
  | node l r il ir =>
    rw [at_node]
    exact add_nonneg (add_nonneg (mul_nonneg hα.1 (hg _)) (il _ fun _ ↦ hg _)) (ir _ fun _ ↦ hg _)

/-- The total insertion weight on a tree of `m` leaves is `m - α`. -/
theorem insertSum_one (t : PlaneTree ℕ) :
    insertSum α i t (fun _ ↦ 1) = t.leaves.card - α := by
  rw [insertSum_counts α i t (fun _ _ ↦ 1)]
  unfold fourTerms
  ring

end Domains.Biology.Phylogenetics.FordMoments
