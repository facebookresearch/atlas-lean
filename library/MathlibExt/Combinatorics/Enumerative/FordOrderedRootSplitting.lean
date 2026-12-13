/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Ford's alpha-model: shapes, cladograms and Markov branching -/

@[expose] public section

namespace WantedExt.Biology.FordsAlphaModelWanted

noncomputable section

/-- The distinct ordered drawings of the unordered shape represented by `t`.
The finite set removes duplicates caused by isomorphic child subtrees. -/
def orderings : BinaryTree Unit → Finset (BinaryTree Unit)
  | .nil => {.nil}
  | .node _ l r =>
      (orderings l).biUnion fun l' =>
        (orderings r).biUnion fun r' =>
          {.node () l' r', .node () r' l'}

/-- Insertions on the incoming arc of each vertex, including a stem above the root,
with unnormalized weights `1 - α` for leaves and `α` for internal vertices.
The new leaf is drawn on the left; this choice does not affect the unordered shape.
Repeated entries represent distinct insertion positions and retain their weights. -/
def insertionWeights (α : ℝ) : BinaryTree Unit → List (BinaryTree Unit × ℝ)
  | .nil => [(.node () .nil .nil, 1 - α)]
  | .node _ l r =>
      [(.node () .nil (.node () l r), α)] ++
        (insertionWeights α l).map (fun (t, w) => (.node () t r, w)) ++
        (insertionWeights α r).map (fun (t, w) => (.node () l t, w))

/-- Ford growth histories after forgetting the leaf labels, with their product weights.
Each list occurrence is a separate history: leaf labels are determined by insertion time.
The single leaf and the two-leaf cherry have probability one. Inserting leaf `k + 3`
divides each insertion weight by `k + 2 - α`. The empty list at zero is auxiliary. -/
def growthHistories (α : ℝ) : ℕ → List (BinaryTree Unit × ℝ)
  | 0 => []
  | 1 => [(.nil, 1)]
  | 2 => [(.node () .nil .nil, 1)]
  | k + 3 =>
      (growthHistories α (k + 2)).flatMap fun (t, p) =>
        (insertionWeights α t).map fun (s, w) =>
          (s, p * (w / ((k + 2 : ℕ) - α)))

/-- Weight of an unordered shape: the sum over all histories with that shape. For `1 ≤ n` and
`0 ≤ α ≤ 1` this is Ford's shape probability; for other `n` and `α` it is only an algebraic
weight. -/
def shapeProbability (α : ℝ) (n : ℕ) (t : BinaryTree Unit) : ℝ :=
  ((growthHistories α n).map fun (s, p) => if s ∈ orderings t then p else 0).sum

/-- Ordered shape weight: distribute the shape's weight uniformly over its distinct ordered
preimages. For `1 ≤ n` and `0 ≤ α ≤ 1` this is Ford's ordered shape law; for other `n` and `α` it is
only an algebraic weight. -/
def orderedShapeProbability (α : ℝ) (n : ℕ) (t : BinaryTree Unit) : ℝ :=
  shapeProbability α n t / (orderings t).card

/-- Ford's generalized factorial: `Γα(1) = 1` and
`Γα(n) = (n - 1 - α) * Γα(n - 1)` for every `n ≥ 2`.
In particular `Γα(2) = 1 - α`; the auxiliary value at zero is one. -/
def gamma (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => ((k + 1 : ℕ) - α) * gamma α (k + 1)

/-- The binomial factor in Ford's splitting rule,
φα(a, b) = α / 2 * C(a + b, a) + (1 - 2 * α) * C(a + b - 2, a - 1), for positive a and b. -/
def phi (α : ℝ) (a b : ℕ) : ℝ :=
  α / 2 * (Nat.choose (a + b) a : ℝ) +
    (1 - 2 * α) * (Nat.choose (a + b - 2) (a - 1) : ℝ)

/-- Ford's ordered root-splitting weight qα(a, b) = Γα(a) * Γα(b) / Γα(a + b) * φα(a, b), for
positive a, b and 0 ≤ α < 1. -/
def splitWeight (α : ℝ) (a b : ℕ) : ℝ :=
  gamma α a * gamma α b / gamma α (a + b) * phi α a b


private abbrev Shape := BinaryTree Unit
private abbrev branch (l r : Shape) := BinaryTree.node () l r

private lemma node_mem (x y l r : Shape) : branch x y ∈ orderings (branch l r) ↔
    (x ∈ orderings l ∧ y ∈ orderings r) ∨ (y ∈ orderings l ∧ x ∈ orderings r) := by
  simp [orderings]; aesop

private lemma self_mem (t : Shape) : t ∈ orderings t := by
  induction t with
  | nil => simp [orderings]
  | node _ l r hl hr => exact (node_mem ..).mpr (Or.inl ⟨hl, hr⟩)

private lemma nil_not_node (l r : Shape) : BinaryTree.nil ∉ orderings (branch l r) := by
  simp [orderings]

private lemma orbit_eq {t s : Shape} (h : s ∈ orderings t) : orderings s = orderings t := by
  induction t generalizing s with
  | nil => have : s = .nil := by simpa [orderings] using h
           subst s; rfl
  | node _ l r hl hr =>
    cases s with
    | nil => exact (nil_not_node l r h).elim
    | node _ x y =>
      rcases (node_mem ..).mp h with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · simp only [orderings, hl hx, hr hy]
      · ext z; cases z with
        | nil => exact iff_of_false (nil_not_node x y) (nil_not_node l r)
        | node a u v =>
          cases a
          change branch u v ∈ orderings (branch x y) ↔ branch u v ∈ orderings (branch l r)
          simp only [node_mem, hl hy, hr hx]; tauto

private lemma same_size {t s : Shape} (h : s ∈ orderings t) : s.numNodes = t.numNodes := by
  induction t generalizing s with
  | nil => have : s = .nil := by simpa [orderings] using h
           simp [this]
  | node _ l r hl hr =>
    cases s with
    | nil => exact (nil_not_node l r h).elim
    | node _ x y =>
      rcases (node_mem ..).mp h with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> simp [hl ‹_›, hr ‹_›, add_comm]

private def joins (A B : Finset Shape) := (A ×ˢ B).image (fun p ↦ branch p.1 p.2)
private lemma mem_joins (A B : Finset Shape) (x y : Shape) :
    branch x y ∈ joins A B ↔ x ∈ A ∧ y ∈ B := by
  simp [joins]
private lemma card_joins (A B : Finset Shape) : (joins A B).card = A.card * B.card := by
  have inj : Function.Injective (fun p : Shape × Shape ↦ branch p.1 p.2) := by
    rintro ⟨x, y⟩ ⟨u, v⟩ h; simpa using h
  rw [joins, Finset.card_image_of_injective _ inj, Finset.card_product]
private lemma orbit_node (l r : Shape) : orderings (branch l r) =
    joins (orderings l) (orderings r) ∪ joins (orderings r) (orderings l) := by
  ext z; cases z with
  | nil => simp [orderings, joins]
  | node a x y =>
    cases a
    change branch x y ∈ orderings (branch l r) ↔ branch x y ∈ _
    simp only [node_mem, Finset.mem_union, mem_joins]; tauto

-- The uniform mass of one drawing in the fiber of a target shape.
private def draw (t s : Shape) : ℝ := if s ∈ orderings t then 1 / (orderings t).card else 0
private def sym (f g : Shape → ℝ) : Shape → ℝ
  | .nil => 0
  | .node _ x y => (f x * g y + g x * f y) / 2

-- The two products of child orbits are either identical or disjoint. Averaging the two
-- orders therefore divides by the correct number of distinct drawings in either case.
private lemma draw_join (l r : Shape) : draw (branch l r) = sym (draw l) (draw r) := by
  have hp (t : Shape) : (0 : ℝ) < (orderings t).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨t, self_mem t⟩
  funext t; cases t with
  | nil => simp [draw, nil_not_node, sym]
  | node _ x y =>
    change (if branch x y ∈ orderings (branch l r) then _ else _) = _
    simp only [node_mem, sym, draw]
    by_cases eq : orderings l = orderings r
    · rw [orbit_node, eq, Finset.union_self, card_joins]; push_cast
      by_cases hx : x ∈ orderings r <;> by_cases hy : y ∈ orderings r <;> simp [hx, hy]
    · have no {z} (a : z ∈ orderings l) (b : z ∈ orderings r) :=
        eq ((orbit_eq a).symm.trans (orbit_eq b))
      have dis : Disjoint (joins (orderings l) (orderings r))
          (joins (orderings r) (orderings l)) := by
        apply Finset.disjoint_left.mpr; intro s hs ht
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hs
        exact no (Finset.mem_product.mp huv).1 ((mem_joins ..).mp ht).1
      rw [orbit_node, Finset.card_union_of_disjoint dis, card_joins, card_joins]; push_cast
      by_cases hxl : x ∈ orderings l <;> by_cases hxr : x ∈ orderings r <;>
        by_cases hyl : y ∈ orderings l <;> by_cases hyr : y ∈ orderings r <;>
        try exact (no hxl hxr).elim
      all_goals try exact (no hyl hyr).elim
      all_goals simp_all only [ite_true, ite_false, and_false, and_true, or_false,
          zero_mul, mul_zero, zero_add, add_zero, zero_div, or_true]
      all_goals field_simp [ne_of_gt (hp l), ne_of_gt (hp r)]
      all_goals ring

/-! ### Testing the insertion process against functions of the two subtrees -/

private def evalW (xs : List (Shape × ℝ)) (f : Shape → ℝ) : ℝ :=
  (xs.map (fun p ↦ p.2 * f p.1)).sum
private lemma eval_add (xs : List (Shape × ℝ)) (f g : Shape → ℝ) :
    evalW xs (fun s ↦ f s + g s) = evalW xs f + evalW xs g := by
  simp only [evalW, mul_add, List.sum_map_add]
private lemma eval_scale (xs : List (Shape × ℝ)) (f : Shape → ℝ) (a : ℝ) :
    evalW xs (fun s ↦ a * f s) = a * evalW xs f := by
  simp only [evalW, mul_left_comm _ a, List.sum_map_mul_left]
private lemma eval_congr (xs : List (Shape × ℝ)) {f g : Shape → ℝ}
    (h : ∀ p ∈ xs, f p.1 = g p.1) : evalW xs f = evalW xs g :=
  congrArg List.sum (List.map_congr_left (fun p hp ↦ congrArg (p.2 * ·) (h p hp)))
private lemma eval_map (xs : List (Shape × ℝ)) (f : Shape → ℝ) (b : Shape → Shape) :
    evalW (xs.map (fun p ↦ (b p.1, p.2))) f = evalW xs (fun t ↦ f (b t)) := by
  simp [evalW, List.map_map, Function.comp_def]
private lemma eval_append (xs ys : List (Shape × ℝ)) (f : Shape → ℝ) :
    evalW (xs ++ ys) f = evalW xs f + evalW ys f := by simp [evalW]

private def grow (α : ℝ) (f : Shape → ℝ) (t : Shape) := evalW (insertionWeights α t) f

private lemma grow_nil (α : ℝ) (f : Shape → ℝ) :
    grow α f .nil = (1 - α) * f (branch .nil .nil) := by
  simp [grow, insertionWeights, evalW]
private lemma grow_node (α : ℝ) (f : Shape → ℝ) (l r : Shape) :
    grow α f (branch l r) = α * f (branch .nil (branch l r)) +
      grow α (fun s ↦ f (branch s r)) l + grow α (fun s ↦ f (branch l s)) r := by
  simp only [grow, insertionWeights, eval_append, eval_map]
  simp [evalW, List.map_map, Function.comp_def]

private lemma grow_size (α : ℝ) {t u : Shape} {p : ℝ} (h : (u, p) ∈ insertionWeights α t) :
    u.numNodes = t.numNodes + 1 := by
  induction t generalizing u p with
  | nil => simp [insertionWeights] at h; simp [h.1]
  | node _ l r hl hr =>
    simp only [insertionWeights, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at h
    rcases h with (he | ⟨⟨s, v⟩, hs, he⟩) | ⟨⟨s, v⟩, hs, he⟩
    · cases he; simp
    · cases he; simp [hl hs]; omega
    · cases he; simp [hr hs, add_assoc]

-- Remove the history denominators first. On this scale a growth step is the linear
-- operator summing over all insertion positions, including repetitions.
private def total (α : ℝ) : ℕ → (Shape → ℝ) → ℝ
  | 0, f => f .nil
  | n + 1, f => total α n (grow α f)

private lemma total_congr (α : ℝ) (n : ℕ) {f g : Shape → ℝ}
    (eq : ∀ t : Shape, t.numNodes = n → f t = g t) : total α n f = total α n g := by
  induction n generalizing f g with
  | zero => exact eq .nil rfl
  | succ n ih => apply ih; intro t ht; apply eval_congr; rintro ⟨u, w⟩ hu
                 exact eq u ((grow_size α hu).trans (by rw [ht]))
private lemma total_add (α : ℝ) (n : ℕ) (f g : Shape → ℝ) :
    total α n (fun s ↦ f s + g s) = total α n f + total α n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [total]; rw [← ih]; congr 1; funext t; exact eval_add _ f g
private lemma total_scale (α : ℝ) (n : ℕ) (a : ℝ) (f : Shape → ℝ) :
    total α n (fun s ↦ a * f s) = a * total α n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [total]; rw [← ih]; congr 1; funext t; exact eval_scale _ f a
private lemma total_zero (α : ℝ) (n : ℕ) : total α n (fun _ ↦ 0) = 0 := by
  simpa using total_scale α n 0 (fun _ ↦ 0)

private lemma grow_sym (α : ℝ) (f g : Shape → ℝ) (l r : Shape) :
    grow α (sym f g) (branch l r) =
      (α / 2 * f .nil) * g (branch l r) + (α / 2 * g .nil) * f (branch l r) +
      sym (grow α f) g (branch l r) + sym f (grow α g) (branch l r) := by
  rw [grow_node]; simp only [sym]; unfold grow
  have one (xs : List (Shape × ℝ)) (a b : ℝ) :
      evalW xs (fun t ↦ (f t * a + g t * b) / 2) = (evalW xs f * a + evalW xs g * b) / 2 := by
    induction xs with
    | nil => simp [evalW]
    | cons p xs ih => simp only [evalW, List.map_cons, List.sum_cons] at ih ⊢; linarith only [ih]
  have two (xs : List (Shape × ℝ)) (a b : ℝ) :
      evalW xs (fun t ↦ (a * g t + b * f t) / 2) = (a * evalW xs g + b * evalW xs f) / 2 := by
    simpa only [mul_comm a, mul_comm b, add_comm] using one xs b a
  rw [one, two]; ring

private lemma expand (α : ℝ) (n : ℕ) (hn : 0 < n) (f g : Shape → ℝ) :
    total α (n + 1) (sym f g) =
      α / 2 * f .nil * total α n g + α / 2 * g .nil * total α n f +
        total α n (sym (grow α f) g) + total α n (sym f (grow α g)) := by
  change total α n _ = _; rw [← total_scale, ← total_scale, ← total_add, ← total_add, ← total_add]
  apply total_congr; intro t ht; cases t with
  | nil => simp at ht; omega
  | node _ l r => exact grow_sym α f g l r

private def Supported (f : Shape → ℝ) (n : ℕ) := ∀ t : Shape, t.numNodes ≠ n → f t = 0
private lemma supp_grow (α : ℝ) {n : ℕ} {f : Shape → ℝ} (hf : Supported f (n + 1)) :
    Supported (grow α f) n := by
  intro t h; change evalW _ _ = _
  calc _ = evalW (insertionWeights α t) (fun _ ↦ 0) :=
         eval_congr _ (fun p hp ↦ hf p.1 (by have := grow_size α hp; omega))
       _ = _ := by simp [evalW]
private lemma grow_zero_size (α : ℝ) {f : Shape → ℝ} (hf : Supported f 0) :
    grow α f = fun _ ↦ 0 := by
  funext t; change evalW _ _ = _
  calc _ = evalW (insertionWeights α t) (fun _ ↦ 0) :=
         eval_congr _ (fun p hp ↦ hf p.1 (by have := grow_size α hp; omega))
       _ = _ := by simp [evalW]
private lemma sym_comm (f g : Shape → ℝ) : sym f g = sym g f := by
  funext t; cases t <;> simp [sym, add_comm]
private lemma sym_zero (g : Shape → ℝ) : sym (fun _ ↦ 0) g = fun _ ↦ 0 := by
  funext t; cases t <;> simp [sym]

/-! ### Splitting factors

Index child sizes by their numbers of internal nodes, one less than their leaf counts.
Pascal’s identity governs the interior splits; insertion on the stem contributes $α/2$
to each possible order when one of the subtrees is a leaf.
-/

private def splitFactor (α : ℝ) (i j : ℕ) : ℝ :=
  α / 2 * ((i + j + 2).choose (i + 1) : ℝ) + (1 - 2 * α) * ((i + j).choose i : ℝ)
private lemma factor_phi (α : ℝ) (i j : ℕ) : splitFactor α i j = phi α (i + 1) (j + 1) := by
  simp [splitFactor, phi, show i + 1 + (j + 1) = i + j + 2 by omega]
private lemma factor_sym (α : ℝ) (i j : ℕ) : splitFactor α i j = splitFactor α j i := by
  have h := Nat.choose_symm_add (a := i + 1) (b := j + 1)
  rw [show i + 1 + (j + 1) = i + j + 2 by omega] at h
  simp only [splitFactor, add_comm j i, h, Nat.choose_symm_add (a := i) (b := j)]
private lemma boundary_factor (α : ℝ) (j : ℕ) :
    splitFactor α 0 (j + 1) = α / 2 + splitFactor α 0 j := by simp [splitFactor]; ring
private lemma pascal_factor (α : ℝ) (i j : ℕ) : splitFactor α (i + 1) (j + 1) =
    splitFactor α i (j + 1) + splitFactor α (i + 1) j := by
  simp only [splitFactor, show i + 1 + (j + 1) = (i + j + 1) + 1 by omega,
    show i + 1 + j = i + j + 1 by omega,
    show i + (j + 1) = i + j + 1 by omega]
  rw [Nat.choose_succ_succ (i + j + 3) (i + 1), Nat.choose_succ_succ (i + j + 1) i]
  push_cast; ring

private lemma boundary_total (α : ℝ) (j : ℕ) {f g : Shape → ℝ}
    (hf : Supported f 0) (hg : Supported g j) : total α (j + 1) (sym f g) =
    splitFactor α 0 j * total α 0 f * total α j g := by
  induction j generalizing g with
  | zero =>
    change grow α (sym f g) .nil = _; rw [grow_nil]; norm_num [total, splitFactor, sym]; ring
  | succ j ih =>
    rw [expand α (j + 1) (by omega), grow_zero_size α hf, sym_zero, total_zero,
      ih (supp_grow α hg), boundary_factor]
    have gn : g .nil = 0 := hg .nil (by simp)
    change _ = _ * f .nil * total α j (grow α g)
    simp only [total, gn]; ring

-- Apply the root test to functions supported on fixed child sizes. Only growth of the
-- chosen child contributes to an interior split, so the two terms obey Pascal’s recurrence.
private lemma marked_root (α : ℝ) (i j : ℕ) {f g : Shape → ℝ}
    (hf : Supported f i) (hg : Supported g j) : total α (i + j + 1) (sym f g) =
    splitFactor α i j * total α i f * total α j g := by
  cases i with
  | zero => simpa only [zero_add] using boundary_total α j hf hg
  | succ i =>
    cases j with
    | zero => rw [add_zero, sym_comm, factor_sym, boundary_total α (i + 1) hg hf]; ring
    | succ j =>
      rw [show i + 1 + (j + 1) + 1 = (i + j + 2) + 1 by omega, expand α (i + j + 2) (by omega)]
      have lhs := marked_root α i (j + 1) (supp_grow α hf) hg
      have rhs := marked_root α (i + 1) j hf (supp_grow α hg)
      rw [show i + (j + 1) + 1 = i + j + 2 by omega] at lhs
      rw [show i + 1 + j + 1 = i + j + 2 by omega] at rhs
      rw [lhs, rhs, pascal_factor, hf .nil (by simp), hg .nil (by simp)]
      simp only [total]; ring
termination_by i + j

/-! ### Restoring the history denominators -/

private lemma next_histories (xs : List (Shape × ℝ)) (α d : ℝ) (f : Shape → ℝ) :
    evalW (xs.flatMap (fun p ↦ (insertionWeights α p.1).map fun sw ↦ (sw.1, p.2 * (sw.2 / d)))) f =
      evalW xs (grow α f) / d := by
  induction xs with
  | nil => simp [evalW]
  | cons p xs ih =>
    rw [List.flatMap_cons, eval_append, ih]
    change _ = (p.2 * grow α f p.1 + evalW xs (grow α f)) / d
    rw [add_div]; congr 1; unfold grow
    generalize insertionWeights α p.1 = ws
    induction ws with
    | nil => simp [evalW]
    | cons a ws ih => simp only [evalW, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

private lemma gamma_pos (α : ℝ) (hα : α < 1) (k : ℕ) : 0 < gamma α (k + 1) := by
  induction k with
  | zero => norm_num [gamma]
  | succ k ih => rw [gamma]; apply mul_pos _ ih; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma scale_history (α : ℝ) (hα : α < 1) (k : ℕ) (f : Shape → ℝ) :
    total α k f = gamma α (k + 1) * evalW (growthHistories α (k + 1)) f := by
  induction k generalizing f with
  | zero => simp [evalW, gamma, growthHistories, total]
  | succ k ih =>
    cases k with
    | zero => simp [total, grow_nil, gamma, growthHistories, evalW]
    | succ k =>
      change total α (k + 1) (grow α f) = _; rw [ih, growthHistories, next_histories]
      change gamma α (k + 2) * _ = gamma α (k + 3) * _
      rw [show gamma α (k + 3) = (((k + 2 : ℕ) : ℝ) - α) * gamma α (k + 2) by rfl]
      have hd : ((k + 2 : ℕ) : ℝ) - α ≠ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp

private lemma eval_draw (α : ℝ) (n : ℕ) (t : Shape) :
    evalW (growthHistories α n) (draw t) = orderedShapeProbability α n t := by
  unfold orderedShapeProbability shapeProbability
  generalize growthHistories α n = xs
  induction xs with
  | nil => simp [evalW]
  | cons p xs ih =>
    simp only [evalW, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_div, ← ih]
    by_cases h : p.1 ∈ orderings t <;> simp [draw, h, div_eq_mul_inv]

private lemma ordered_total (α : ℝ) (hα : α < 1) (t : Shape) : total α t.numNodes (draw t) =
    gamma α t.numLeaves * orderedShapeProbability α t.numLeaves t := by
  rw [scale_history α hα, eval_draw, t.numLeaves_eq_numNodes_succ]

private lemma draw_support (t : Shape) : Supported (draw t) t.numNodes := by
  intro s h; exact ite_eq_right (fun hs ↦ h (same_size hs))

/-- **Ford’s Markov branching law for ordered tree shapes.** Under weighted insertion on the
stem and on internal and pendant arcs, distribute each unordered shape’s probability uniformly
among its distinct ordered drawings. The probability of the ordered join of shapes of sizes
$m$ and $n-m$ is the product of their ordered probabilities and Ford’s splitting weight
$q_α(m,n-m)$. The two-leaf cherry is included.

The hypotheses $0 ≤ α < 1$ specify the probabilistic regime with nonsingular denominators.
The algebraic identity only needs the upper bound: negative parameters may give signed
weights rather than probabilities. Positivity of $m$ also follows from the supplied left tree.

Source: T. M. Coronado, A. Mir and F. Rosselló, *The probabilities of trees and cladograms
under Ford’s α-model*, [arXiv:1801.03843v1](https://arxiv.org/pdf/1801.03843v1), §2.2,
pp. 3–4, equation (3) and Proposition 1 (attributed there to Ford, Lemma 27). -/
public theorem orderedShapeProbability_join (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (n m : ℕ) (hm : 0 < m) (hmn : m < n)
    (L R : BinaryTree Unit) (hL : L.numLeaves = m) (hR : R.numLeaves = n - m) :
    orderedShapeProbability α n (.node () L R) =
      splitWeight α m (n - m) * orderedShapeProbability α m L *
        orderedShapeProbability α (n - m) R := by
  clear hα0 hm
  have hh := marked_root α L.numNodes R.numNodes (draw_support L) (draw_support R)
  rw [← draw_join, ← show (branch L R).numNodes = L.numNodes + R.numNodes + 1 from rfl,
    ordered_total α hα1, ordered_total α hα1, ordered_total α hα1, factor_phi,
    ← L.numLeaves_eq_numNodes_succ, ← R.numLeaves_eq_numNodes_succ] at hh
  have size : L.numLeaves + R.numLeaves = n := by omega
  change gamma α (L.numLeaves + R.numLeaves) *
    orderedShapeProbability α (L.numLeaves + R.numLeaves) _ = _ at hh
  rw [size, hL, hR] at hh
  have gp : 0 < gamma α n := by
    rw [← size, L.numLeaves_eq_numNodes_succ, R.numLeaves_eq_numNodes_succ]
    exact gamma_pos α hα1 _
  unfold splitWeight
  rw [show m + (n - m) = n by omega]
  field_simp [gp.ne']
  linear_combination hh

/-! ### Labelled objects

The model's objects with labelled leaves, and the two probability laws on them. The labelled
trees themselves are main's: a drawing is a `PlaneTree`, an ordered cladogram on `[n]` is a
`PlaneTree.On Finset.univ`, and the source's `Tₙ` is `RootedBinaryTree Finset.univ`. -/

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- **The shape of a labelled drawing.** The source's forgetful map that drops the leaf labels,
carrying a drawing to the ordered tree of this module's unlabelled trees.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the forgetful map
`π_*` from ordered cladograms to ordered trees. -/
def shapeOf {L : Type*} : PlaneTree L → BinaryTree Unit
  | .leaf _ => .nil
  | .node l r => .node () (shapeOf l) (shapeOf r)

/-- **The ordered trees with `n` leaves**, the source's `OT*ₙ`, as this module draws them.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2. -/
def orderedShapes (n : ℕ) : Set (BinaryTree Unit) := {t | t.numLeaves = n}

/-- **The trees with `n` leaves**, the source's `T*ₙ`: an unordered tree is the class of its
ordered drawings, so each element here is one such class.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2. -/
def shapes (n : ℕ) : Set (Finset (BinaryTree Unit)) := orderings '' orderedShapes n

/-- **The ordered cladograms on `[n]`**, the source's `OTₙ`: main's drawings whose leaves carry
each label of `Fin n` exactly once.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2. -/
abbrev OrderedCladogram (n : ℕ) : Type := PlaneTree.On (Finset.univ : Finset (Fin n))

/-- **The cladograms on `[n]`**, the source's `Tₙ`: main's rooted binary phylogenetic trees on
`Fin n`, the drawings up to exchanging children.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2. -/
abbrev Cladogram (n : ℕ) : Type := RootedBinaryTree (Finset.univ : Finset (Fin n))

/-- **The numerical split of an ordered tree at its root**, the pair of the numbers of leaves of
its two subtrees, in the order the tree draws them; `none` at a leaf, which is not an internal
vertex.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the numerical split
`NS_T(v)` of an internal vertex of an ordered tree. -/
def orderedNumericalSplit : BinaryTree Unit → Option (ℕ × ℕ)
  | .nil => none
  | .node _ l r => some (l.numLeaves, r.numLeaves)

/-- **The numerical split of an unordered tree at its root**, the same pair written with the
smaller number first, as the source writes it for an unordered tree.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the numerical split of
an internal vertex of an unordered tree. -/
def numericalSplit : BinaryTree Unit → Option (ℕ × ℕ)
  | .nil => none
  | .node _ l r => some (min l.numLeaves r.numLeaves, max l.numLeaves r.numLeaves)

/-- **The multiset of numerical splits of an ordered tree**, `NS(T)` read in the tree's own
order: one ordered numerical split for each internal vertex.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the multiset `NS(T)`
of an ordered tree. -/
def orderedNumericalSplits : BinaryTree Unit → Multiset (ℕ × ℕ)
  | .nil => 0
  | .node _ l r =>
      (l.numLeaves, r.numLeaves) ::ₘ (orderedNumericalSplits l + orderedNumericalSplits r)

/-- **The multiset of numerical splits of an unordered tree**, `NS(T)` for the unordered tree
that `t` draws: one unordered numerical split for each internal vertex.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the multiset `NS(T)`
of an unordered tree. -/
def numericalSplits : BinaryTree Unit → Multiset (ℕ × ℕ)
  | .nil => 0
  | .node _ l r =>
      (min l.numLeaves r.numLeaves, max l.numLeaves r.numLeaves) ::ₘ
        (numericalSplits l + numericalSplits r)

/-- **A symmetric branch point.** An internal vertex of a tree whose two subtrees are
isomorphic, stated here of the root of `t`: one subtree is an ordered drawing of the other.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the symmetric branch
points of a tree. -/
def IsSymmetricBranchPoint : BinaryTree Unit → Prop
  | .nil => False
  | .node _ l r => r ∈ orderings l

/-- **The ordered cladograms of a given shape.** The ordered cladograms on `[n]` whose shape is
the unordered tree that `t` draws: the preimages the source's law on ordered cladograms spreads
a tree's probability over.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.2, p. 3, the preimages under
`π ∘ π_o = π_{o,*} ∘ π_*`. -/
def orderedCladogramsOfShape (n : ℕ) (t : BinaryTree Unit) : Set (OrderedCladogram n) :=
  {c | shapeOf c.1 ∈ orderings t}

/-- **The cladograms of a given shape.** The cladograms on `[n]`, as classes of drawings, whose
shape is the unordered tree that `t` draws: the preimages the source's law on cladograms
spreads a tree's probability over.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.2, p. 3, the preimages under
`π`. -/
def cladogramsOfShape (n : ℕ) (t : BinaryTree Unit) : Set (Cladogram n) :=
  (Quotient.mk (PlaneTree.swapSetoid (Finset.univ : Finset (Fin n)))) ''
    orderedCladogramsOfShape n t

/-- **Ford's law on cladograms**, the source's `P_{α,n}`, for `1 ≤ n` and `0 ≤ α ≤ 1`: the
probability of the tree that `T` has as its shape, spread uniformly over the cladograms of that
shape. For other `n` and `α` the value is only an algebraic weight.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.2, p. 3, which imposes that a
tree's probability is equally distributed among its preimages under `π`. -/
def cladogramProbability (α : ℝ) (n : ℕ) (T : Cladogram n) : ℝ :=
  shapeProbability α n (shapeOf (Quotient.out T).1) /
    (cladogramsOfShape n (shapeOf (Quotient.out T).1)).ncard

/-- **Ford's law on ordered cladograms**, the source's `P^{(o)}_{α,n}`, for `1 ≤ n` and
`0 ≤ α ≤ 1`: the probability of the tree that `c` draws, spread uniformly over the ordered
cladograms of that shape. For other `n` and `α` the value is only an algebraic weight.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.2, p. 3, which imposes that a
tree's probability is equally distributed among its preimages under
`π ∘ π_o = π_{o,*} ∘ π_*`. -/
def orderedCladogramProbability (α : ℝ) (n : ℕ) (c : OrderedCladogram n) : ℝ :=
  shapeProbability α n (shapeOf c.1) / (orderedCladogramsOfShape n (shapeOf c.1)).ncard

end
end WantedExt.Biology.FordsAlphaModelWanted
