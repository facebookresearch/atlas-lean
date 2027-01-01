/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.CodingTreeStructuralEntropy
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Tabulating optimal interval coding trees

The input has `n` bins. Use a unit-cost table model with exact real additions and comparisons,
constant-time index arithmetic, array access and evaluation of a child entropy term. A leaf
score is precomputed by scanning the `n` bins. A tree or sibling list is stored by a pointer:
constructing a leaf, a node or a cons cell never traverses an existing tree. A winning split
stores both its indices and links to its already constructed children. The result is a root
pointer, not a separately serialized copy of the tree.

`binary` and `forest` give the equations for a memoized sweep, not the time of recursive
re-evaluation in Lean. Fill increasing leaf budgets, and for bounded height finish one layer
of trees before its forests. In a forest row `[i,b)` the right endpoint `b` belongs to the
parent `[a,b)`. Only `i` varies independently inside this parent.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.IntervalCost

open CodingTreeStructuralEntropy CodingTree

variable {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)

/-- Cached scalar, pointer to the represented output, minimizing indices and local scan cost.
A leaf or empty list has no split. -/
structure Cell (A : Type) where
  score : ℝ
  out : A
  split : Option (ℕ × ℕ)
  work : ℕ

/-- Padded list of endpoint and leaf-count pairs, including zero and both upper bounds. -/
def slots (n k : ℕ) := List.range (n + 1) ×ˢ List.range (k + 1)

/-- Filter all slots and run `List.argmin` on the surviving indices. One unit per feasibility
check and one per surviving candidate cover the two passes. The cell initializer and final
write are counted separately. Only the winning index is used to construct the output. -/
def scan {A : Type} (xs : List (ℕ × ℕ)) (ok : ℕ × ℕ → Prop) [DecidablePred ok]
    (score : ℕ × ℕ → ℝ) (build : ℕ × ℕ → A) (empty : A) : Cell A :=
  let ys := xs.filter fun i => decide (ok i)
  let work := xs.length + ys.length
  match ys.argmin score with
  | none => ⟨0, empty, none, work⟩
  | some p => ⟨score p, build p, some p, work⟩

private lemma scan_work {A : Type} (xs : List (ℕ × ℕ)) (ok : ℕ × ℕ → Prop) [DecidablePred ok]
    (score : ℕ × ℕ → ℝ) (build : ℕ × ℕ → A) (empty : A) :
    (scan xs ok score build empty).work ≤ 2 * xs.length := by
  have h := List.length_filter_le (fun i => decide (ok i)) xs
  dsimp only [scan]
  split <;> dsimp <;> omega

private lemma scan_spec {A : Type} (xs : List (ℕ × ℕ)) (ok : ℕ × ℕ → Prop) [DecidablePred ok]
    (score : ℕ × ℕ → ℝ) (build : ℕ × ℕ → A) (empty : A) {v : ℝ}
    (cover : ∀ p, ok p → p ∈ xs) (attain : ∃ p, ok p ∧ score p = v)
    (lower : ∀ p, ok p → v ≤ score p) :
    let r := scan xs ok score build empty
    ∃ p, ok p ∧ r.split = some p ∧ r.out = build p ∧ r.score = v ∧ score p = v := by
  let ys := xs.filter fun i => decide (ok i)
  have mem (i) : i ∈ ys ↔ ok i := by
    simp only [ys, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨cover i h, h⟩⟩
  obtain ⟨q, hq, hval⟩ := attain
  have hq' := (mem q).mpr hq
  cases he : ys.argmin score with
  | none => rw [List.argmin_eq_none.mp he] at hq'; contradiction
  | some p =>
    have hm : p ∈ ys.argmin score := Option.mem_def.mpr he
    have hp := (mem p).mp (List.argmin_mem hm)
    have hs := le_antisymm ((List.le_of_mem_argmin hq' hm).trans_eq hval) (lower p hp)
    dsimp only [scan]
    rw [show (xs.filter fun i => decide (ok i)).argmin score = some p from he]
    exact ⟨p, hp, rfl, rfl, hs, hs⟩

private lemma in_slots {k c j : ℕ} (hc : c ≤ n) (hj : j ≤ k) : (c, j) ∈ slots n k := by
  simp only [slots, List.mem_product, List.mem_range]
  omega

/-- Feasible exact budgets for nonempty trees: at height zero only one leaf is possible. -/
abbrev treeOK (w l d : ℕ) : Prop := 1 ≤ l ∧ l ≤ w ∧ (d = 0 → l = 1)

/-- The empty suffix needs zero leaves. Every nonempty suffix can be covered by single leaves. -/
abbrev forestOK (w l : ℕ) : Prop := w = 0 ∧ l = 0 ∨ 1 ≤ l ∧ l ≤ w

private lemma sizes (t : CodingTree) : t.Valid → 1 ≤ t.leaves ∧ t.leaves ≤ t.width := by
  refine CodingTree.rec (motive_1 := fun t => t.Valid → 1 ≤ t.leaves ∧ t.leaves ≤ t.width)
    (motive_2 := fun cs => ValidList cs → cs.length ≤ leavesList cs ∧ leavesList cs ≤ widthList cs)
    ?_ ?_ ?_ ?_ t
  · intro w hw
    exact ⟨le_rfl, hw⟩
  · intro cs ih h
    have hp := List.length_pos_of_ne_nil h.1
    exact ⟨hp.trans_le (ih h.2).1, (ih h.2).2⟩
  · intro _
    exact ⟨le_rfl, le_rfl⟩
  · intro c cs hc ih hv
    have h₁ := hc hv.1
    have h₂ := ih hv.2
    simp only [List.length_cons, leavesList, widthList]
    omega

private lemma forest_sizes (cs : List CodingTree) (hv : ValidList cs) :
    forestOK (widthList cs) (leavesList cs) := by
  induction cs with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons c cs ih =>
    have ht := sizes c hv.1
    have hr := ih hv.2
    unfold forestOK at *
    simp only [widthList, leavesList]
    omega

private lemma flat {w l d : ℕ} (h : forestOK w l) : (heightForests w l d).Nonempty := by
  induction l generalizing w with
  | zero =>
    have : w = 0 := by unfold forestOK at h; omega
    subst w
    exact ⟨[], trivial, rfl, rfl, by simp⟩
  | succ l ih =>
    unfold forestOK at h
    by_cases hl : l = 0
    · subst l
      refine ⟨[leaf w], ?_, ?_, ?_, ?_⟩ <;> simp [ValidList, Valid, widthList, width,
        leavesList, leaves, height]
      omega
    obtain ⟨cs, hv, hw, hc, hd⟩ := ih (w := w - 1) (Or.inr ⟨by omega, by omega⟩)
    refine ⟨leaf 1 :: cs, ⟨le_rfl, hv⟩, ?_, ?_, ?_⟩
    · simp only [widthList, width, hw]; omega
    · simp only [leavesList, leaves, hc]; omega
    · intro c hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact Nat.zero_le _
      · exact hd c hm

private lemma forest_possible {w l d : ℕ} : (heightForests w l d).Nonempty ↔ forestOK w l := by
  refine ⟨?_, flat⟩
  rintro ⟨cs, hv, rfl, rfl, _⟩
  exact forest_sizes cs hv

private lemma node_mem {w l d : ℕ} {cs : List CodingTree}
    (hc : cs ∈ heightForests w l d) (hl : 0 < l) : node cs ∈ heightTrees w l (d + 1) := by
  obtain ⟨hv, hw, he, hd⟩ := hc
  have hne : cs ≠ [] := by rintro rfl; simp [leavesList] at he; omega
  refine ⟨⟨⟨hne, hv⟩, hw, he⟩, Nat.succ_le_succ ?_⟩
  clear hv hw he hne
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    rw [heightList]
    exact max_le (hd c List.mem_cons_self) (ih fun y hy => hd y (List.mem_cons_of_mem _ hy))

private lemma tree_possible {w l d : ℕ} : (heightTrees w l d).Nonempty ↔ treeOK w l d := by
  constructor
  · rintro ⟨t, ⟨hv, rfl, rfl⟩, hd⟩
    refine ⟨(sizes t hv).1, (sizes t hv).2, ?_⟩
    intro h
    cases t with
    | leaf => rfl
    | node => simp [height, h] at hd
  · rintro ⟨hl, hw, hz⟩
    cases d with
    | zero =>
      obtain rfl := hz rfl
      exact ⟨leaf w, ⟨hw, rfl, rfl⟩, le_rfl⟩
    | succ d =>
      obtain ⟨cs, hc⟩ := flat (d := d) (Or.inr ⟨hl, hw⟩ : forestOK w l)
      exact ⟨_, node_mem hc hl⟩

private lemma min_le (hX : IsHiCMatrix X) {a : ℕ} {S : Set CodingTree} {t : CodingTree}
    (ht : t ∈ S) : minEntropy X a S ≤ entropy X a t :=
  csInf_le ⟨0, by rintro _ ⟨t, _, rfl⟩; exact entropy_nonneg hX.2.1 t a⟩ ⟨t, ht, rfl⟩

/-- A cell realizing the exact minimum and containing a witness for that score. -/
def Solved (a : ℕ) (S : Set CodingTree) (r : Cell CodingTree) : Prop :=
  IsOptimal X a S r.out ∧ r.score = minEntropy X a S

/-- Leaf-cell lookup in the shared table of precomputed leaf sums. -/
def baseCell (a b : ℕ) : Cell CodingTree :=
  ⟨entropy X a (leaf (b - a)), leaf (b - a), none, 0⟩

private lemma leaf_opt (hX : IsHiCMatrix X) {a b : ℕ} (hab : a < b)
    {S : Set CodingTree} (hm : leaf (b - a) ∈ S) (hs : S ⊆ codingTrees (b - a) 1) :
    Solved X a S (baseCell X a b) := by
  have lower : ∀ t ∈ S, entropy X a (leaf (b - a)) ≤ entropy X a t := by
    intro t ht
    rw [← minEntropy_heightTrees_one (X := X) (h := t.height) hab]
    exact min_le X hX (S := heightTrees (b - a) 1 t.height) ⟨hs ht, le_rfl⟩
  refine ⟨⟨hm, lower⟩, Eq.symm ?_⟩
  exact IsLeast.csInf_eq ⟨⟨_, hm, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact lower t ht⟩

/-- Tabulate increasing budgets. The reader passed to `step` can access only strictly
smaller budgets, returning the padding value otherwise. -/
def rows {A : Type} (pad : A) (step : ℕ → (ℕ → A) → A) (l : ℕ) : A :=
  Nat.strongRecOn (motive := fun _ => A) l fun m read =>
    step m fun j => if h : j < m then read j h else pad

private lemma rows_eq {A : Type} (pad : A) (step : ℕ → (ℕ → A) → A) (l : ℕ) :
    rows pad step l = step l (fun j => if j < l then rows pad step j else pad) := by
  unfold rows
  rw [Nat.strongRecOn_eq]
  simp only [dite_eq_ite]

/-- A tree table is indexed by leaf budget, left endpoint and exclusive right endpoint. -/
abbrev Trees := ℕ → ℕ → ℕ → Cell CodingTree

/-- Feasible binary split: cut at `p.1`, assigning `p.2` leaves to the left child. -/
abbrev binarySplit (l a b : ℕ) (p : ℕ × ℕ) : Prop :=
  a < p.1 ∧ p.1 < b ∧ 1 ≤ p.2 ∧ p.2 < l ∧ p.2 ≤ p.1 - a ∧ l - p.2 ≤ b - p.1

/-- Binary interval sweep. Both child costs are read from smaller leaf budgets. -/
def binary (k : ℕ) : Trees :=
  rows (fun _ _ => baseCell X 0 0) fun l T a b =>
    if l ≤ 1 then baseCell X a b else
      scan (slots n k) (binarySplit l a b)
        (fun p => (T p.2 a p.1).score + (T (l - p.2) p.1 b).score +
          nodeEntropy X (bins n a p.1) (bins n a b) + nodeEntropy X (bins n p.1 b) (bins n a b))
        (fun p => node [(T p.2 a p.1).out, (T (l - p.2) p.1 b).out]) (leaf 0)

private lemma binary_correct (hX : IsHiCMatrix X) (k l a b : ℕ) (hb : b ≤ n)
    (hl : 1 ≤ l) (hk : l ≤ k) (hw : l ≤ b - a) :
    Solved X a (binaryTrees (b - a) l) (binary X k l a b) := by
  induction l using Nat.strong_induction_on generalizing a b with
  | _ l ih =>
  let pad := fun _ _ : ℕ => baseCell X 0 0
  let T : Trees := fun j => if j < l then binary X k j else pad
  let score := fun p : ℕ × ℕ => (T p.2 a p.1).score + (T (l - p.2) p.1 b).score +
    nodeEntropy X (bins n a p.1) (bins n a b) + nodeEntropy X (bins n p.1 b) (bins n a b)
  let build := fun p : ℕ × ℕ => node [(T p.2 a p.1).out, (T (l - p.2) p.1 b).out]
  rw [binary, rows_eq]
  by_cases ho : l ≤ 1
  · obtain rfl : l = 1 := by omega
    rw [ite_eq_left ho]
    exact leaf_opt X hX (by omega) ⟨⟨by simp [Valid]; omega, rfl, rfl⟩, trivial⟩ fun _ h => h.1
  rw [ite_eq_right ho]
  let r := scan (slots n k) (binarySplit l a b) score build (leaf 0)
  change Solved X a _ r
  have prev (j i m : ℕ) (hj : j < l) (hi : 1 ≤ j) (hm : m ≤ n) (hjw : j ≤ m - i) :
      Solved X i (binaryTrees (m - i) j) (T j i m) := by
    simp only [T, ite_eq_left hj]
    exact ih j hj i m hm hi (by omega) hjw
  have eq (c j : ℕ) (hp : binarySplit l a b (c,j)) :
      score (c,j) = minEntropy X a (binaryTrees (c-a) j) +
        minEntropy X c (binaryTrees (b-c) (l-j)) +
        nodeEntropy X (bins n a c) (bins n a b) + nodeEntropy X (bins n c b) (bins n a b) := by
    obtain ⟨_, hcb, hj, hjl, h₁, h₂⟩ := hp
    exact congrArg₂ (fun x y => x + y + nodeEntropy X (bins n a c) (bins n a b) +
      nodeEntropy X (bins n c b) (bins n a b)) (prev j a c hjl hj (by omega) h₁).2
        (prev (l-j) c b (by omega) (by omega) hb h₂).2
  have least := isLeast_minEntropy_binaryTrees hX.2.1 (a := a) (b := b) (k := l) (by omega) hw
  have result := scan_spec (slots n k) (binarySplit l a b) score build (leaf 0)
    (v := minEntropy X a (binaryTrees (b - a) l))
  obtain ⟨⟨c,j⟩, hp, _, hout, hs, he⟩ := result (by
    rintro ⟨c,j⟩ ⟨_, hcb, _, hjl, _⟩; exact in_slots (by omega) (by omega)) (by
    obtain ⟨c,j,h₁,h₂,h₃,h₄,h₅,h₆,he⟩ := least.1
    have hp : binarySplit l a b (c,j) := ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨(c,j), hp, (eq c j hp).trans he.symm⟩) (by
    rintro ⟨c,j⟩ hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hp
    exact least.2 ⟨c,j,h₁,h₂,h₃,h₄,h₅,h₆,eq c j ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩⟩)
  have e := (eq c j hp).symm.trans he
  obtain ⟨_, hcb, hj, hjl, h₁, h₂⟩ := hp
  have left := (prev j a c hjl hj (by omega) h₁).1
  have right := (prev (l-j) c b (by omega) (by omega) hb h₂).1
  have opt := isOptimal_node hX.2.1 left right e
  refine ⟨?_, hs⟩
  change r.out = build (c,j) at hout
  rw [hout]
  exact ⟨⟨opt.1, rfl, left.1.2, right.1.2, trivial⟩, fun _ h => opt.2 _ h.1⟩

private lemma solved_score {a : ℕ} {s : Set CodingTree} {r : Cell CodingTree}
    (hr : Solved X a s r) : entropy X a r.out = r.score := by
  rw [hr.2]
  symm
  apply IsLeast.csInf_eq
  exact ⟨⟨r.out, hr.1.1, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact hr.1.2 t ht⟩

/-- A first child must fit in its own interval. The remainder is a suffix of the same
parent and has strictly smaller budget, possibly zero. -/
abbrev firstSplit (d l i b : ℕ) (p : ℕ × ℕ) : Prop :=
  i < p.1 ∧ p.1 ≤ b ∧ 1 ≤ p.2 ∧ p.2 ≤ l ∧ treeOK (p.1 - i) p.2 d ∧
    forestOK (b - p.1) (l - p.2)

/-- Suffix table for a fixed parent `[a,b)`, using the completed depth-`d` tree table `T`.
Only the budget and the remaining start index vary inside the parent. -/
def forest (k d : ℕ) (T : Trees) (a b : ℕ) : ℕ → ℕ → Cell (List CodingTree) :=
  rows (fun _ => ⟨0, [], none, 0⟩) fun l F i =>
    if l = 0 then ⟨0, [], none, 0⟩ else
      scan (slots n k) (firstSplit d l i b)
        (fun p => nodeEntropy X (bins n i p.1) (bins n a b) + (T p.2 i p.1).score +
          (F (l - p.2) p.1).score)
        (fun p => (T p.2 i p.1).out :: (F (l - p.2) p.1).out) []

/-- Each positive depth adds one tree layer on top of the previous layer's forests.
The one-leaf columns reuse the same precomputed leaf scores at every depth. -/
def bounded (k : ℕ) : ℕ → Trees
  | 0 => fun _ a b => baseCell X a b
  | d + 1 => fun l a b =>
    if l ≤ 1 then baseCell X a b else
      let r := forest X k d (bounded k d) a b l a
      ⟨r.score, node r.out, none, 0⟩

/-- Every feasible tree entry up to budget `k` realizes its exact minimum at depth `d`. -/
def Layer (k d : ℕ) (T : Trees) : Prop :=
  ∀ l a b, b ≤ n → l ≤ k → treeOK (b - a) l d →
    Solved X a (heightTrees (b - a) l d) (T l a b)

/-- A suffix cell stores a feasible forest with matching score equal to its minimum. -/
def ForestSolved (d a b l i : ℕ) (r : Cell (List CodingTree)) : Prop :=
  r.out ∈ heightForests (b - i) l d ∧ entropyList X (bins n a b) i r.out = r.score ∧
    r.score = minForestEntropy X (bins n a b) i (heightForests (b - i) l d)

private lemma empty_score (d a b : ℕ) : ForestSolved X d a b 0 b ⟨0, [], none, 0⟩ := by
  have hem : heightForests 0 0 d = {[]} := by
    ext cs
    constructor
    · rintro ⟨hv, hw, _, _⟩
      cases cs with
      | nil => rfl
      | cons c cs =>
        have := sizes c hv.1
        rw [widthList] at hw
        omega
    · rintro rfl
      exact ⟨trivial, rfl, rfl, by simp⟩
  simp [ForestSolved, hem, minForestEntropy, entropyList]

private lemma forest_correct (hX : IsHiCMatrix X) {k d : ℕ} {T : Trees} (ht : Layer X k d T)
    (a b l i : ℕ) (hb : b ≤ n) (hai : a ≤ i) (hib : i ≤ b) (hk : l ≤ k)
    (hf : forestOK (b - i) l) : ForestSolved X d a b l i (forest X k d T a b l i) := by
  induction l using Nat.strong_induction_on generalizing i with
  | _ l ih =>
  rw [forest, rows_eq]
  by_cases hz : l = 0
  · have h : i = b := by unfold forestOK at hf; omega
    subst i l
    rw [ite_eq_left rfl]
    exact empty_score X d a b
  rw [ite_eq_right hz]
  have hi : i < b := by unfold forestOK at hf; omega
  let F := fun j => if j < l then forest X k d T a b j else fun _ => ⟨0, [], none, 0⟩
  let P := bins n a b
  let score := fun p : ℕ × ℕ => nodeEntropy X (bins n i p.1) P + (T p.2 i p.1).score +
    (F (l - p.2) p.1).score
  let build := fun p : ℕ × ℕ => (T p.2 i p.1).out :: (F (l - p.2) p.1).out
  let v := minForestEntropy X P i (heightForests (b - i) l d)
  let r := scan (slots n k) (firstSplit d l i b) score build []
  change ForestSolved X d a b l i r
  have sub : bins n i b ⊆ P := by
    intro x hx
    obtain ⟨h, h₁, h₂⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h, hai.trans h₁, h₂⟩
  have least := isLeast_minForestEntropy hX.2.1 hi sub (forest_possible.mpr hf :
    (heightForests (b - i) l d).Nonempty)
  have cells (c j : ℕ) (hp : firstSplit d l i b (c, j)) :
      Solved X i (heightTrees (c - i) j d) (T j i c) ∧
        ForestSolved X d a b (l - j) c (F (l - j) c) := by
    obtain ⟨hic, hcb, hj, hjl, htj, hf'⟩ := hp
    have hlt : l - j < l := by omega
    simp only [F, ite_eq_left hlt]
    exact ⟨ht j i c (by omega) (by omega) htj, ih _ hlt c (by omega) hcb (by omega) hf'⟩
  have eq (c j : ℕ) (hp : firstSplit d l i b (c, j)) :
      score (c, j) = nodeEntropy X (bins n i c) P + minEntropy X i (heightTrees (c - i) j d) +
        minForestEntropy X P c (heightForests (b - c) (l - j) d) := by
    obtain ⟨hc, hr⟩ := cells c j hp
    exact congrArg₂ (fun x y => nodeEntropy X (bins n i c) P + x + y) hc.2 hr.2.2
  have result := scan_spec (slots n k) (firstSplit d l i b) score build [] (v := v)
  obtain ⟨⟨c,j⟩, hp, _, hout, hs, he⟩ := result (by
    rintro ⟨c,j⟩ ⟨_, hcb, _, hjl, _⟩; exact in_slots (by omega) (by omega)) (by
    obtain ⟨c,j,h₁,h₂,h₃,h₄,h₅,h₆,he⟩ := least.1
    have h : firstSplit d l i b (c,j) :=
      ⟨h₁,h₂,h₃,h₄,tree_possible.mp h₅,forest_possible.mp h₆⟩
    exact ⟨(c,j), h, (eq c j h).trans he.symm⟩) (by
    rintro ⟨c,j⟩ hp
    have e := eq c j hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hp
    exact least.2 ⟨c,j,h₁,h₂,h₃,h₄,tree_possible.mpr h₅,forest_possible.mpr h₆,e⟩)
  obtain ⟨hc, hr⟩ := cells c j hp
  obtain ⟨hic, hcb, _, hjl, _⟩ := hp
  obtain ⟨⟨hv, hw, hl⟩, hd⟩ := hc.1.1
  obtain ⟨hv', hw', hl', hd'⟩ := hr.1
  change r.out = (T j i c).out :: (F (l - j) c).out at hout
  change r.score = v at hs
  refine ⟨?_, ?_, hs⟩
  · rw [hout]
    refine ⟨⟨hv, hv'⟩, ?_, ?_, ?_⟩
    · rw [widthList, hw, hw']; omega
    · rw [leavesList, hl, hl']; omega
    · intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hd
      · exact hd' _ hm
  · rw [hout, entropyList, hw, Nat.add_sub_of_le hic.le, solved_score X hc, hr.2.1, hs]
    exact he

private lemma bounded_correct (hX : IsHiCMatrix X) (k d : ℕ) : Layer X k d (bounded X k d) := by
  induction d with
  | zero =>
    rintro l a b _ _ ⟨_, hw, hz⟩
    obtain rfl := hz rfl
    rw [bounded]
    exact leaf_opt X hX (by omega) ⟨⟨hw, rfl, rfl⟩, le_rfl⟩ fun _ h => h.1
  | succ d ih =>
    rintro l a b hb hk ⟨hl, hw, _⟩
    simp only [bounded]
    by_cases h : l ≤ 1
    · rw [ite_eq_left h]
      obtain rfl : l = 1 := by omega
      exact leaf_opt X hX (by omega) ⟨⟨hw, rfl, rfl⟩, Nat.zero_le _⟩ fun _ h => h.1
    rw [ite_eq_right h]
    obtain ⟨hm, he, hs⟩ := forest_correct X hX ih a b l a hb le_rfl (by omega) hk (Or.inr ⟨hl,hw⟩)
    have hh := node_mem hm hl
    have val := hs.trans (minEntropy_heightTrees_succ (X := X) (a := a) (b := b)
      (h := d) (k := l) (by omega)).symm
    refine ⟨⟨hh, ?_⟩, val⟩
    intro t ht
    change entropy X a (node _) ≤ _
    rw [entropy, hm.2.1, Nat.add_sub_of_le (by omega : a ≤ b), he, val]
    exact min_le X hX ht

/-- Final scan over exact leaf counts. The first coordinate of the backpointer is the
selected budget; its second coordinate is unused. -/
def result (k h : ℕ) : Cell CodingTree :=
  scan ((List.range (k + 1)).map fun j => (j, 0))
    (fun p => p.2 = 0 ∧ p.1 ≤ k ∧ treeOK n p.1 h)
    (fun p => (bounded X k h p.1 0 n).score) (fun p => (bounded X k h p.1 0 n).out) (leaf 0)

private lemma result_correct (hX : IsHiCMatrix X) (k h : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ l, 1 ≤ l ∧ l ≤ k ∧ l ≤ n ∧ (result X k h).split = some (l, 0) ∧
      (result X k h).out = (bounded X k h l 0 n).out ∧
      Solved X 0 (heightTreesAtMost n k h) (result X k h) := by
  let T := bounded X k h
  let ok := fun p : ℕ × ℕ => p.2 = 0 ∧ p.1 ≤ k ∧ treeOK n p.1 h
  have entry (l : ℕ) (hle : l ≤ k) (hf : treeOK n l h) :
      Solved X 0 (heightTrees n l h) (T l 0 n) :=
    bounded_correct X hX k h l 0 n le_rfl hle hf
  have least := isLeast_minEntropy_heightTreesAtMost (X := X) (a := 0) (b := n)
    (h := h) hn hk
  have spec := scan_spec ((List.range (k + 1)).map fun j => (j, 0)) ok
    (fun p => (T p.1 0 n).score) (fun p => (T p.1 0 n).out) (leaf 0)
    (v := minEntropy X 0 (heightTreesAtMost n k h))
  obtain ⟨⟨l,u⟩, hp, bp, hout, hs, heq⟩ := spec (by
    rintro ⟨j,y⟩ ⟨hy,hj,_⟩
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), Prod.ext rfl hy.symm⟩)
    (by
      obtain ⟨l, _, hle, hne, e⟩ := least.1
      have hf := tree_possible.mp hne
      exact ⟨(l,0), ⟨rfl,hle,hf⟩, (entry l hle hf).2.trans e.symm⟩) (by
      rintro ⟨l,u⟩ ⟨_, hle, hf⟩
      exact least.2 ⟨l, hf.1, hle, tree_possible.mpr hf, (entry l hle hf).2⟩)
  obtain ⟨hu, hle, hf⟩ := hp
  change u = 0 at hu
  subst u
  have opt := entry l hle hf
  obtain ⟨⟨hv, hw, hl⟩, hd⟩ := opt.1.1
  refine ⟨l, hf.1, hle, hf.2.1, bp, hout, ⟨?_, ?_⟩, hs⟩
  · change (result X k h).out = (T l 0 n).out at hout
    rw [hout]
    exact ⟨hv, hw, hl.trans_le hle, hd⟩
  · intro t ht
    change (T l 0 n).score = minEntropy X 0 (heightTreesAtMost n k h) at heq
    change (result X k h).out = (T l 0 n).out at hout
    rw [hout, solved_score X opt, heq]
    exact min_le X hX ht

/-- Cost of the binary sweep with a dense leaf cache. Each endpoint pair costs one setup
plus `n` bin slots. A unit at each budget cell covers allocation, the winning split and
its links, in addition to the two passes charged by `scan`. -/
def binaryWork (k : ℕ) : ℕ :=
  (n + 1) ^ 3 + ∑ l ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (n + 1),
    ∑ b ∈ Finset.range (n + 1), (1 + (binary X k l a b).work)

/-- Cost of the bounded-height sweep. Count the shared leaf cache, one constant-cost write
for every tree slot, every suffix cell with its actual scan, and the final budget scan.
`i` is the only endpoint of a suffix not fixed by its parent `[a,b)`. -/
def forestWork (k h : ℕ) : ℕ :=
  (n + 1) ^ 3 + (h + 1) * (k + 1) * (n + 1) ^ 2 +
    (∑ d ∈ Finset.range h, ∑ l ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (n + 1),
      ∑ b ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        (1 + (forest X k d (bounded X k d) a b l i).work)) +
    (1 + (result X k h).work)

private lemma binary_cell_work (k l a b : ℕ) :
    1 + (binary X k l a b).work ≤ 3 * ((n + 1) * (k + 1)) := by
  have pos : 0 < (n + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
  suffices (binary X k l a b).work ≤ 2 * (slots n k).length by
    simp only [slots, List.length_product, List.length_range] at this
    omega
  rw [binary, rows_eq]
  split
  · exact Nat.zero_le _
  · apply scan_work

private lemma forest_cell_work (k d a b l i : ℕ) (T : Trees) :
    1 + (forest X k d T a b l i).work ≤ 3 * ((n + 1) * (k + 1)) := by
  have pos : 0 < (n + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
  suffices (forest X k d T a b l i).work ≤ 2 * (slots n k).length by
    simp only [slots, List.length_product, List.length_range] at this
    omega
  rw [forest, rows_eq]
  split
  · exact Nat.zero_le _
  · apply scan_work

private lemma final_work (k h : ℕ) : 1 + (result X k h).work ≤ 3 * (k + 1) := by
  suffices (result X k h).work ≤ 2 * ((List.range (k + 1)).map fun j => (j, 0)).length by
    simp only [List.length_map, List.length_range] at this
    omega
  unfold result
  apply scan_work

private lemma sum_bound {m c : ℕ} {f : ℕ → ℕ} (h : ∀ j, f j ≤ c) :
    ∑ j ∈ Finset.range m, f j ≤ m * c := by
  simpa only [Finset.card_range, smul_eq_mul] using
    Finset.sum_le_card_nsmul (Finset.range m) f c fun i _ => h i

private lemma binary_time (k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    binaryWork X k ≤ 128 * n ^ 3 * k ^ 2 := by
  have H : n + 1 ≤ 2 * n := by omega
  have K : k + 1 ≤ 2 * k := by omega
  have h₀ : (n + 1) ^ 3 ≤ (n + 1) ^ 3 * (k + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  unfold binaryWork
  calc
    _ ≤ (n + 1) ^ 3 * (k + 1) ^ 2 + (k + 1) * ((n + 1) * ((n + 1) *
        (3 * ((n + 1) * (k + 1))))) := by
      exact Nat.add_le_add h₀ (sum_bound fun l => sum_bound fun a =>
        sum_bound fun b => binary_cell_work X k l a b)
    _ = 4 * (n + 1) ^ 3 * (k + 1) ^ 2 := by ring
    _ ≤ 4 * (2 * n) ^ 3 * (2 * k) ^ 2 := by gcongr
    _ = _ := by ring

private lemma forest_time (k h : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hh : 1 ≤ h) :
    forestWork X k h ≤ 576 * n ^ 4 * k ^ 2 * h := by
  have H : n + 1 ≤ 2 * n := by omega
  have K : k + 1 ≤ 2 * k := by omega
  have hd : h + 1 ≤ 2 * h := by omega
  let B := (n + 1) ^ 4 * (k + 1) ^ 2 * h
  have h₀ : (n + 1) ^ 3 ≤ B := by
    calc
      _ ≤ (n + 1) ^ 3 * ((n + 1) * (k + 1) ^ 2 * h) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = B := by unfold B; ring
  have h₁ : (h + 1) * (k + 1) * (n + 1) ^ 2 ≤ 2 * B := by
    calc
      _ ≤ 2 * h * (k + 1) * (n + 1) ^ 2 := by gcongr
      _ ≤ 2 * h * (k + 1) * (n + 1) ^ 2 * ((k + 1) * (n + 1) ^ 2) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by unfold B; ring
  have h₂ : k + 1 ≤ B := by
    calc
      _ ≤ (k + 1) * ((n + 1) ^ 4 * (k + 1) * h) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by unfold B; ring
  unfold forestWork
  calc
    _ ≤ B + 2 * B + (h * ((k + 1) * ((n + 1) * ((n + 1) * ((n + 1) *
        (3 * ((n + 1) * (k + 1)))))))) + 3 * B := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₀ h₁)
        (sum_bound fun d => sum_bound fun l => sum_bound fun a => sum_bound fun b =>
          sum_bound fun i => forest_cell_work X k d a b l i _))
        ((final_work X k h).trans (Nat.mul_le_mul_left 3 h₂))
    _ = 9 * (n + 1) ^ 4 * (k + 1) ^ 2 * h := by unfold B; ring
    _ ≤ 9 * (2 * n) ^ 4 * (2 * k) ^ 2 * h := by gcongr
    _ = _ := by ring

/-- For a symmetric nonnegative zero-diagonal matrix on `n ≥ 1` bins, a positive leaf
budget `k` and a positive height limit `h`, the binary sweep, when `k ≤ n`, produces a
binary optimum among *all* trees with exactly `k` leaves in at most `128 n³ k²` units.
The bounded-height sweep chooses an exact count between `1` and `min k n` and returns
an optimum among arbitrary-arity trees of height at most `h` with at most `k` leaves in
at most `576 n⁴ k² h` units. The constants are derived here in the cached table model of
`binaryWork` and `forestWork`, with unit child-entropy costs and pointer construction.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, *SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information*, Genome Biology
22:45 (2021), Methods, Eqs (1)–(6), Lemmas 1–3 and Theorems 1–2,
https://doi.org/10.1186/s13059-020-02234-6, PMCID PMC7831269 (not read; unverified) -/
theorem costs (k h : ℕ) (hX : IsHiCMatrix X) (hn : 1 ≤ n) (hk : 1 ≤ k) (hh : 1 ≤ h) :
    (k ≤ n → (binary X k k 0 n).out.IsBinary ∧
      IsOptimal X 0 (codingTrees n k) (binary X k k 0 n).out ∧
      binaryWork X k ≤ 128 * n ^ 3 * k ^ 2) ∧
    (∃ l, 1 ≤ l ∧ l ≤ k ∧ l ≤ n ∧ (result X k h).split = some (l, 0) ∧
      (result X k h).out = (bounded X k h l 0 n).out ∧
      Solved X 0 (heightTreesAtMost n k h) (result X k h)) ∧
    forestWork X k h ≤ 576 * n ^ 4 * k ^ 2 * h := by
  refine ⟨?_, result_correct X hX k h hn hk, forest_time X k h hn hk hh⟩
  intro hkn
  have hb := binary_correct X hX k k 0 n le_rfl hk le_rfl hkn
  refine ⟨hb.1.1.2, ⟨hb.1.1.1, ?_⟩, binary_time X k hn hk⟩
  intro t ht
  obtain ⟨s, hbin, hs⟩ := exists_binary_isOptimal_codingTrees hX.2.1 (a := 0) (b := n) hk hkn
  exact (hb.1.2 s ⟨hs.1, hbin⟩).trans (hs.2 t ht)

end Domains.Biology.Omics.IntervalCost
