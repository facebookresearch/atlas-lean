/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.ArenaMemory
public import CSLibExt.Computability.Games.Parity
public import CSLibExt.Computability.Games.UniversalTree
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.List.Lex
public import Mathlib.Order.WellFounded

/-!
# Ordered trees and progress measures

The leaves of an ordered tree `t` of height `h`, each written as the list of its directions from
the root down, are ordered lexicographically, that is from left to right. With `d = 2h`, the
directions of a leaf are indexed by the odd numbers below `d`, as `(D_{d-1}, D_{d-3}, …, D_1)`,
and for each priority `p` the relation `ℓ ◁_p ℓ'` compares the coordinates `D_q` with odd `q ≥ p`,
strictly for odd `p` and non-strictly for even `p`. A top element `⊤` lies above every leaf and
satisfies `y ◁_p ⊤` for every `y`, `⊤` included. These give the step function
`δ_t(y, p) = min {y' : y ◁_p y'}` and, for a parity game, the progress operator `O_t`, which takes
the least value of `δ_t` over the moves from a position of Eve (the even player) and the largest
over the moves from a position of Adam (the odd player).

A *progress measure* over `t` maps each position `u` to a leaf of `t` or `⊤` so that
`μ(v) ◁_p μ(u)` for some move from `u` to `v` if Eve owns `u`, and for every such move if Adam
owns `u`, where `p` is the priority of that move. In `Arena` even parallel edges can have
independent priorities. In `ParityGame` all moves from `u` carry the priority of `u`;
`Arena.isTreeProgressMeasure_source_iff` relates the two definitions.

## Main definitions

* `Cslib.UniversalTreeWanted.Tree.Leaf`: the leaves of a tree, ordered from left to right.
* `Cslib.UniversalTreeWanted.Tree.LeafRel`: the relations `◁_p`, with the top element.
* `Cslib.UniversalTreeWanted.Tree.leafStep`: the step function `δ_t`.
* `Cslib.Games.ParityGame.treeProgressOperator`: the progress operator `O_t`.
* `Cslib.Games.ParityGame.IsTreeProgressMeasure`: progress measures for vertex priorities.
* `Cslib.Games.Arena.IsTreeProgressMeasure` and `Cslib.Games.Arena.treeProgressOperator`: progress
  measures and the operator for edge priorities.

## Main results

* `Cslib.Games.ParityGame.isTreeProgressMeasure_iff_le_and_monotone` and its `Arena` counterpart:
  the progress measures are the pre-fixed points of `O_t`, the maps `μ` with `O_t(μ) ≤ μ`, and
  `O_t` is monotone.

## Implementation notes

* In the `Arena` definitions the tree has height `h` and edge priorities lie in `{1, …, 2h}`.
  The `ParityGame` definitions allow an arbitrary tree, truncation parameter `h` and natural
  priorities. Truncation keeps the first `h - ⌊p/2⌋` directions of a leaf, none when `⌊p/2⌋ ≥ h`.
  For a leaf of `h` directions and `1 ≤ p ≤ 2h`, these are the coordinates `D_q` with odd `q ≥ p`.
* The least values in `δ_t` and `O_t`, and the largest in `O_t`, exist: `y ◁_p ⊤` for every `y`,
  every position has a move, and a tree has finitely many leaves, so the leaves and `⊤` form a
  finite linear order. In particular, the set of step values is finite even for infinite arenas.
-/

@[expose] public section

namespace Cslib.UniversalTreeWanted

namespace Tree

/-! ### Leaves and the relations `◁_p` -/

mutual
-- The leaves of a tree, each as the list of its directions from the root down (the indices of
-- the children taken, counted from `0`), from left to right.
def leafPaths : Tree → List (List ℕ)
  | .leaf => [[]]
  | .node ts => leafPathsFrom 0 ts

-- The leaves below a list of children numbered from `i` on.
def leafPathsFrom : ℕ → List Tree → List (List ℕ)
  | _, [] => []
  | i, t :: ts => (leafPaths t).map (i :: ·) ++ leafPathsFrom (i + 1) ts
end

/-- **Leaves of an ordered tree.** The leaves of a tree `t`, each given by the list of its
directions: the positions, counted from `0`, of the children taken from the root down to the leaf.
They are ordered lexicographically, which orders them from left to right.

Source: N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge
University Press, 2026, numbering of arXiv:2305.10546v2 (the version read), Chapter 2
(J. Fearnley and N. Fijalkow, "Parity games"), Section 2.5, "Ordering the leaves", p. 84. -/
abbrev Leaf (t : Tree) : Type := {ℓ : List ℕ // ℓ ∈ t.leafPaths}

-- The relation `◁_p` between direction lists, `h` being meant as the height of the tree: the
-- first `h - ⌊p/2⌋` directions, which for a leaf of `h` directions are the coordinates `D_q` with
-- odd `q ≥ p` (`d = 2h`), compare strictly for odd `p` and non-strictly for even `p`.
def TruncRel (h p : ℕ) (ℓ ℓ' : List ℕ) : Prop :=
  if p % 2 = 1 then ℓ.take (h - p / 2) < ℓ'.take (h - p / 2)
  else ℓ.take (h - p / 2) ≤ ℓ'.take (h - p / 2)

instance (h p : ℕ) (ℓ ℓ' : List ℕ) : Decidable (TruncRel h p ℓ ℓ') := by
  unfold TruncRel
  infer_instance

/-- **The relations `◁_p` on the leaves of an ordered tree.** For a tree `t` and numbers `h` and
`p`, the relation `◁_p` on the leaves of `t` and a top element `⊤` above them holds for
`y ◁_p y'` when `y' = ⊤`, or when `y` and `y'` are leaves `ℓ` and `ℓ'` whose truncations to their
first `h - ⌊p/2⌋` directions (none when `⌊p/2⌋ ≥ h`) satisfy `ℓ_{≥p} < ℓ'_{≥p}` for odd `p` and
`ℓ_{≥p} ≤ ℓ'_{≥p}` for even `p`, in the lexicographic order.

Source: N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge
University Press, 2026, numbering of arXiv:2305.10546v2 (the version read), Chapter 2
(J. Fearnley and N. Fijalkow, "Parity games"), Section 2.5, "Ordering the leaves", pp. 84–85, and
"Progress measures", p. 86. -/
def LeafRel (t : Tree) (h p : ℕ) (y y' : WithTop t.Leaf) : Prop :=
  y' = ⊤ ∨ ∃ ℓ ℓ' : t.Leaf, y = ℓ ∧ y' = ℓ' ∧ TruncRel h p ℓ.1 ℓ'.1

theorem leafRel_top (t : Tree) (h p : ℕ) (y : WithTop t.Leaf) : t.LeafRel h p y ⊤ :=
  .inl rfl

theorem leafRel_coe_coe (t : Tree) (h p : ℕ) (ℓ ℓ' : t.Leaf) :
    t.LeafRel h p ℓ ℓ' ↔ TruncRel h p ℓ.1 ℓ'.1 := by
  constructor
  · rintro (h' | ⟨a, b, ha, hb, hab⟩)
    · exact absurd h' WithTop.coe_ne_top
    · rw [WithTop.coe_inj] at ha hb
      subst ha hb
      exact hab
  · exact fun hab => .inr ⟨ℓ, ℓ', rfl, rfl, hab⟩

theorem not_leafRel_top_coe (t : Tree) (h p : ℕ) (ℓ : t.Leaf) : ¬ t.LeafRel h p ⊤ ℓ := by
  rintro (h' | ⟨a, b, ha, -, -⟩)
  · exact WithTop.coe_ne_top h'
  · exact WithTop.top_ne_coe ha

-- Truncating to the first `k` entries is monotone for the lexicographic order.
private theorem take_le_take {l l' : List ℕ} (hle : l ≤ l') (k : ℕ) : l.take k ≤ l'.take k := by
  induction k generalizing l l' with
  | zero => simp
  | succ k ih =>
    rcases le_iff_lt_or_eq.mp hle with hlt | rfl
    · cases hlt with
      | nil => exact le_of_lt List.Lex.nil
      | cons hl =>
        simp only [List.take_succ_cons]
        rcases le_iff_lt_or_eq.mp (ih (le_of_lt hl)) with h' | h'
        · exact le_of_lt (List.Lex.cons h')
        · rw [h']
      | rel hab =>
        simp only [List.take_succ_cons]
        exact le_of_lt (List.Lex.rel hab)
    · exact le_rfl

private theorem truncRel_of_le_right {h p : ℕ} {a b c : List ℕ} (hab : TruncRel h p a b)
    (hbc : b ≤ c) : TruncRel h p a c := by
  unfold TruncRel at hab ⊢
  split_ifs at hab ⊢
  · exact lt_of_lt_of_le hab (take_le_take hbc _)
  · exact le_trans hab (take_le_take hbc _)

private theorem truncRel_of_le_left {h p : ℕ} {a b c : List ℕ} (hab : a ≤ b)
    (hbc : TruncRel h p b c) : TruncRel h p a c := by
  unfold TruncRel at hbc ⊢
  split_ifs at hbc ⊢
  · exact lt_of_le_of_lt (take_le_take hab _) hbc
  · exact le_trans (take_le_take hab _) hbc

-- `◁_p` is closed upwards in its second argument.
theorem LeafRel.of_le_right {t : Tree} {h p : ℕ} {y a b : WithTop t.Leaf}
    (hya : t.LeafRel h p y a) (hab : a ≤ b) : t.LeafRel h p y b := by
  induction b using WithTop.recTopCoe with
  | top => exact t.leafRel_top h p y
  | coe lb =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd hab (WithTop.not_top_le_coe _)
    | coe la =>
      rcases hya with h' | ⟨ℓ, ℓ', hy, ha, hrel⟩
      · exact absurd h' WithTop.coe_ne_top
      · rw [WithTop.coe_inj] at ha
        subst ha
        have hle : la ≤ lb := WithTop.coe_le_coe.mp hab
        exact .inr ⟨ℓ, lb, hy, rfl, truncRel_of_le_right hrel (Subtype.coe_le_coe.mpr hle)⟩

-- `◁_p` is closed downwards in its first argument.
theorem LeafRel.of_le_left {t : Tree} {h p : ℕ} {y y' a : WithTop t.Leaf}
    (hyy' : y ≤ y') (hrel : t.LeafRel h p y' a) : t.LeafRel h p y a := by
  induction a using WithTop.recTopCoe with
  | top => exact t.leafRel_top h p y
  | coe la =>
    induction y' using WithTop.recTopCoe with
    | top => exact absurd hrel (t.not_leafRel_top_coe h p la)
    | coe l' =>
      induction y using WithTop.recTopCoe with
      | top => exact absurd hyy' (WithTop.not_top_le_coe _)
      | coe l =>
        rw [leafRel_coe_coe] at hrel ⊢
        have hle : l ≤ l' := WithTop.coe_le_coe.mp hyy'
        exact truncRel_of_le_left (Subtype.coe_le_coe.mpr hle) hrel

/-! ### The step function `δ_t` -/

/-- **The step function `δ_t` of an ordered tree.** For a tree `t`, numbers `h` and `p`, and `y`
a leaf of `t` or the top element `⊤`, `δ_t(y, p)` is the least `y'`, among the leaves of `t`
(ordered from left to right) and `⊤` above them, with `y ◁_p y'`.

Source: N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge
University Press, 2026, numbering of arXiv:2305.10546v2 (the version read), Chapter 2
(J. Fearnley and N. Fijalkow, "Parity games"), Section 2.5, "Progress measures", p. 86. -/
noncomputable def leafStep (t : Tree) (h : ℕ) (y : WithTop t.Leaf) (p : ℕ) : WithTop t.Leaf :=
  wellFounded_lt.min {y' | t.LeafRel h p y y'} ⟨⊤, t.leafRel_top h p y⟩

theorem leafRel_leafStep (t : Tree) (h : ℕ) (y : WithTop t.Leaf) (p : ℕ) :
    t.LeafRel h p y (t.leafStep h y p) :=
  wellFounded_lt.min_mem {y' | t.LeafRel h p y y'} _

-- `δ_t(y, p) ≤ y'` exactly when `y ◁_p y'`.
theorem leafStep_le_iff (t : Tree) (h : ℕ) (y y' : WithTop t.Leaf) (p : ℕ) :
    t.leafStep h y p ≤ y' ↔ t.LeafRel h p y y' := by
  constructor
  · exact fun hle => (t.leafRel_leafStep h y p).of_le_right hle
  · exact fun hrel => not_lt.mp (wellFounded_lt.not_lt_min {y' | t.LeafRel h p y y'} hrel)

-- `δ_t` is monotone in its first argument.
theorem leafStep_mono (t : Tree) (h p : ℕ) : Monotone fun y => t.leafStep h y p := by
  intro y y' hyy'
  exact (t.leafStep_le_iff h y _ p).mpr ((t.leafRel_leafStep h y' p).of_le_left hyy')

end Tree

end Cslib.UniversalTreeWanted

namespace Cslib.Games.ParityGame

open Cslib.UniversalTreeWanted

variable {V : Type*} (G : ParityGame V) (t : Tree) (h : ℕ)

/-! ### The progress operator and progress measures -/

-- The values of `δ_t` over the moves from `u`, each move carrying the priority of `u`.
def treeStepValues (μ : V → WithTop t.Leaf) (u : V) : Set (WithTop t.Leaf) :=
  {y | ∃ v, G.Move u v ∧ t.leafStep h (μ v) (G.priority u) = y}

theorem treeStepValues_nonempty (μ : V → WithTop t.Leaf) (u : V) :
    (G.treeStepValues t h μ u).Nonempty :=
  let ⟨v, hv⟩ := G.serial u
  ⟨_, v, hv, rfl⟩

/-- **The progress operator of a parity game over an ordered tree.** For a parity game, a tree `t`,
a number `h` and a map `μ` from positions to the leaves of `t` and the top element `⊤`, the map
`O_t(μ)` takes a position `u` of Eve (the even player) to the least value of `δ_t(μ(v), p)` over
the moves from `u` to `v`, and a position `u` of Adam (the odd player) to the largest, where `p`
is the priority of `u`.

Source: N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge
University Press, 2026, numbering of arXiv:2305.10546v2 (the version read), Chapter 2
(J. Fearnley and N. Fijalkow, "Parity games"), Section 2.5, "Progress measures", p. 86. -/
noncomputable def treeProgressOperator (μ : V → WithTop t.Leaf) (u : V) : WithTop t.Leaf :=
  match G.owner u with
  | .even => wellFounded_lt.min (G.treeStepValues t h μ u) (G.treeStepValues_nonempty t h μ u)
  | .odd => wellFounded_gt.min (G.treeStepValues t h μ u) (G.treeStepValues_nonempty t h μ u)

/-- **Progress measures over an ordered tree.** For a parity game, a tree `t` and a number `h`, a
progress measure over `t` is a map `μ` from positions to the leaves of `t` and the top element `⊤`
such that, for every position `u` with priority `p`, some move from `u` to a position `v` has
`μ(v) ◁_p μ(u)` if Eve (the even player) owns `u`, and every move from `u` to a position `v` has
`μ(v) ◁_p μ(u)` if Adam (the odd player) owns `u`.

Source: N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge
University Press, 2026, numbering of arXiv:2305.10546v2 (the version read), Chapter 2
(J. Fearnley and N. Fijalkow, "Parity games"), Section 2.5, "Progress measures", p. 86. -/
def IsTreeProgressMeasure (μ : V → WithTop t.Leaf) : Prop :=
  ∀ u, (G.owner u = .even → ∃ v, G.Move u v ∧ t.LeafRel h (G.priority u) (μ v) (μ u)) ∧
    (G.owner u = .odd → ∀ v, G.Move u v → t.LeafRel h (G.priority u) (μ v) (μ u))

-- The progress operator at a position of Eve.
theorem treeProgressOperator_of_even (μ : V → WithTop t.Leaf) {u : V} (hu : G.owner u = .even) :
    G.treeProgressOperator t h μ u =
      wellFounded_lt.min (G.treeStepValues t h μ u) (G.treeStepValues_nonempty t h μ u) := by
  simp only [treeProgressOperator]
  split <;> simp_all

-- The progress operator at a position of Adam.
theorem treeProgressOperator_of_odd (μ : V → WithTop t.Leaf) {u : V} (hu : G.owner u = .odd) :
    G.treeProgressOperator t h μ u =
      wellFounded_gt.min (G.treeStepValues t h μ u) (G.treeStepValues_nonempty t h μ u) := by
  simp only [treeProgressOperator]
  split <;> simp_all

-- At a position of Eve, `O_t(μ)(u) ≤ y` iff some value of `δ_t` over the moves is at most `y`.
private theorem treeProgressOperator_le_iff_of_even (μ : V → WithTop t.Leaf) {u : V}
    (hu : G.owner u = .even) (y : WithTop t.Leaf) :
    G.treeProgressOperator t h μ u ≤ y ↔
      ∃ v, G.Move u v ∧ t.leafStep h (μ v) (G.priority u) ≤ y := by
  rw [G.treeProgressOperator_of_even t h μ hu]
  constructor
  · intro hle
    obtain ⟨v, hv, hval⟩ := wellFounded_lt.min_mem (G.treeStepValues t h μ u) _
    exact ⟨v, hv, hval ▸ hle⟩
  · rintro ⟨v, hv, hle⟩
    exact le_trans
      (not_lt.mp (wellFounded_lt.not_lt_min (G.treeStepValues t h μ u) ⟨v, hv, rfl⟩)) hle

-- At a position of Adam, `O_t(μ)(u) ≤ y` iff every value of `δ_t` over the moves is at most `y`.
private theorem treeProgressOperator_le_iff_of_odd (μ : V → WithTop t.Leaf) {u : V}
    (hu : G.owner u = .odd) (y : WithTop t.Leaf) :
    G.treeProgressOperator t h μ u ≤ y ↔
      ∀ v, G.Move u v → t.leafStep h (μ v) (G.priority u) ≤ y := by
  rw [G.treeProgressOperator_of_odd t h μ hu]
  constructor
  · intro hle v hv
    exact le_trans
      (not_lt.mp (wellFounded_gt.not_lt_min (G.treeStepValues t h μ u) ⟨v, hv, rfl⟩)) hle
  · intro hall
    obtain ⟨v, hv, hval⟩ := wellFounded_gt.min_mem (G.treeStepValues t h μ u) _
    exact hval ▸ hall v hv

/-- **Progress measures are the pre-fixed points of the progress operator.** For a parity game, a
tree `t` and a number `h`, a map `μ` from positions to the leaves of `t` and the top element `⊤` is
a progress measure over `t` exactly when it is a pre-fixed point of the progress operator `O_t`,
`O_t(μ) ≤ μ` for the pointwise order, and `O_t` is monotone for that order. The priority of a
position is read as the priority of each move from it.

Source's version: Fearnley and Fijalkow state this for a tree of height `h` and parity games with
priorities in `{1, …, 2h}` on their edges, where a progress measure is defined as a pre-fixed point
of `O_t`.

Source: N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge
University Press, 2026, numbering of arXiv:2305.10546v2 (the version read), Chapter 2
(J. Fearnley and N. Fijalkow, "Parity games"), Section 2.5, "Progress measures", p. 86. -/
theorem isTreeProgressMeasure_iff_le_and_monotone :
    (∀ μ, G.IsTreeProgressMeasure t h μ ↔ G.treeProgressOperator t h μ ≤ μ) ∧
      Monotone (G.treeProgressOperator t h) := by
  refine ⟨fun μ => ?_, fun μ μ' hμ u => ?_⟩
  · rw [Pi.le_def]
    refine forall_congr' fun u => ?_
    cases hu : G.owner u with
    | even =>
      simp only [true_implies, reduceCtorEq, false_implies, and_true]
      rw [G.treeProgressOperator_le_iff_of_even t h μ hu]
      simp only [Tree.leafStep_le_iff]
    | odd =>
      simp only [reduceCtorEq, false_implies, true_implies, true_and]
      rw [G.treeProgressOperator_le_iff_of_odd t h μ hu]
      simp only [Tree.leafStep_le_iff]
  · cases hu : G.owner u with
    | even =>
      obtain ⟨v, hv, hval⟩ := wellFounded_lt.min_mem (G.treeStepValues t h μ' u) _
      rw [G.treeProgressOperator_le_iff_of_even t h μ hu,
        G.treeProgressOperator_of_even t h μ' hu, ← hval]
      exact ⟨v, hv, t.leafStep_mono h _ (hμ v)⟩
    | odd =>
      rw [G.treeProgressOperator_le_iff_of_odd t h μ hu]
      intro v hv
      exact le_trans (t.leafStep_mono h _ (hμ v))
        ((G.treeProgressOperator_le_iff_of_odd t h μ' hu _).mp le_rfl v hv)

end Cslib.Games.ParityGame

/-! ### Independently prioritised edges -/

namespace Cslib.Games.Arena

open Cslib.UniversalTreeWanted

variable (A : Arena) {h : ℕ} (p : A.Edge → Set.Icc 1 (2 * h)) (t : {t : Tree // HasHeight t h})

/-- **Ordered trees and progress measures for edge priorities.** Let `t` be an ordered tree whose
leaves all have depth `h`. Each vertex of the arena has a move, and each edge `e` has its own
priority `p(e)` from `1` to `2h`. A progress measure labels vertices by leaves or `⊤`. For a move
from `u` to `v` of priority `k`, compare the label of `v` with that of `u`: the former must be
strictly smaller for odd `k` and no larger for even `k`, comparing the first `h - ⌊k/2⌋` directions
from the root lexicographically. A label `⊤` at `u` always passes this test, even against `⊤` at
`v`; a label `⊤` at `v` fails it against any leaf at `u`. At each vertex owned by Eve the test
must pass for some outgoing edge, and at each vertex owned by Adam for every outgoing edge. At
height zero the priority range is empty, so an arena with such a labelling of edges has no vertices.

Source: [J. Fearnley and N. Fijalkow, *Parity games*, in N. Fijalkow (ed.), *Games on Graphs:
From Logic and Automata to Algorithms* (ch. 2, §2.5, definitions before Definition 2.2, ordering
of leaves including Lemma 2.12, and progress measures,
arXiv:2305.10546v2)][fijalkow2026games] (not read; unverified). -/
def IsTreeProgressMeasure (μ : A.Vertex → WithTop t.val.Leaf) : Prop :=
  ∀ u, (A.owner u = .even → ∃ e : A.Move u, t.val.LeafRel h (p e) (μ (A.target e)) (μ u)) ∧
    (A.owner u = .odd → ∀ e : A.Move u, t.val.LeafRel h (p e) (μ (A.target e)) (μ u))

/-- **Progress operator for edge priorities.** On an arena without dead ends and with priorities
in `1, …, 2h`, let `μ` label vertices by leaves of the ordered tree `t` of height `h` or by `⊤`.
Each edge to `v` of priority `k` contributes the least label `y` passing the edge test against
`μ(v)`: either `y = ⊤`, or both labels are leaves and the first `h - ⌊k/2⌋` directions of `μ(v)`
are lexicographically smaller than those of `y` for odd `k`, or no larger for even `k`. Here the
minimum uses the full lexicographic order with `⊤` above the leaves. The operator takes the minimum
of the outgoing contributions at Eve's vertices and the maximum at Adam's. The set of contributions
is finite even if there are infinitely many edges.

Source: [J. Fearnley and N. Fijalkow, *Parity games*, in N. Fijalkow (ed.), *Games on Graphs:
From Logic and Automata to Algorithms* (ch. 2, §2.5, progress measures,
arXiv:2305.10546v2)][fijalkow2026games] (not read; unverified). -/
noncomputable def treeProgressOperator (μ : A.Vertex → WithTop t.val.Leaf) (u : A.Vertex) :
    WithTop t.val.Leaf :=
  let values := Set.range fun e : A.Move u => t.val.leafStep h (μ (A.target e)) (p e)
  have hne : values.toFinite.toFinset.Nonempty := by
    obtain ⟨e, he⟩ := A.total u
    exact values.toFinite.toFinset_nonempty.mpr ⟨_, ⟨e, he⟩, rfl⟩
  match A.owner u with
  | .even => values.toFinite.toFinset.inf' hne id
  | .odd => values.toFinite.toFinset.sup' hne id

-- A proposed upper bound at one vertex can be checked on its outgoing edges.
theorem treeProgressOperator_le_iff (μ : A.Vertex → WithTop t.val.Leaf) (u : A.Vertex)
    (y : WithTop t.val.Leaf) :
    A.treeProgressOperator p t μ u ≤ y ↔
      (A.owner u = .even → ∃ e : A.Move u, t.val.LeafRel h (p e) (μ (A.target e)) y) ∧
      (A.owner u = .odd → ∀ e : A.Move u, t.val.LeafRel h (p e) (μ (A.target e)) y) := by
  cases ho : A.owner u <;>
    simp only [treeProgressOperator, ho, Finset.inf'_le_iff, Finset.sup'_le_iff,
      Set.Finite.mem_toFinset, id_eq, Set.exists_range_iff, Set.forall_mem_range,
      Tree.leafStep_le_iff, true_implies, reduceCtorEq, false_implies, true_and, and_true]

/-- **Pre-fixed points for edge priorities.** For an arena without dead ends, edge priorities in
`1, …, 2h` and an ordered tree of height `h`, the progress operator is monotone in the pointwise
order on labellings by leaves or `⊤`. A labelling is a progress measure exactly when applying the
operator does not increase its value at any vertex.

Source: [J. Fearnley and N. Fijalkow, *Parity games*, in N. Fijalkow (ed.), *Games on Graphs:
From Logic and Automata to Algorithms* (ch. 2, §2.5, progress measures,
arXiv:2305.10546v2)][fijalkow2026games] (not read; unverified). -/
theorem isTreeProgressMeasure_iff_le_and_monotone :
    (∀ μ, A.IsTreeProgressMeasure p t μ ↔ A.treeProgressOperator p t μ ≤ μ) ∧
      Monotone (A.treeProgressOperator p t) := by
  constructor
  · intro μ
    simp only [IsTreeProgressMeasure, Pi.le_def, treeProgressOperator_le_iff]
  · intro μ ν hμ u
    rw [treeProgressOperator_le_iff]
    obtain ⟨he, ho⟩ := (A.treeProgressOperator_le_iff p t ν u _).mp le_rfl
    constructor
    · intro hu
      obtain ⟨e, hrel⟩ := he hu
      exact ⟨e, hrel.of_le_left (hμ _)⟩
    · exact fun hu e => (ho hu e).of_le_left (hμ _)

/-- **Vertex priorities on an arena.** Given a natural number at every vertex, keep the owners
and use these numbers as priorities. A move between two vertices is possible precisely when an
edge joins them in that direction. -/
def withVertexPriorities (q : A.Vertex → ℕ) : ParityGame A.Vertex where
  owner := A.owner
  Move u v := ∃ e : A.Move u, A.target e = v
  priority := q
  serial u := by
    obtain ⟨e, he⟩ := A.total u
    exact ⟨_, ⟨e, he⟩, rfl⟩

/-- **Moving priorities to outgoing edges.** For a tree of height `h` and vertex priorities in
`1, …, 2h`, a labelling by leaves or `⊤` is a progress measure for the vertex game if and only
if it is one for the same arena with each edge labelled by its source's priority. Derived here. -/
theorem isTreeProgressMeasure_source_iff (q : A.Vertex → Set.Icc 1 (2 * h))
    (μ : A.Vertex → WithTop t.val.Leaf) :
    A.IsTreeProgressMeasure (fun e => q (A.source e)) t μ ↔
      (A.withVertexPriorities (fun u => q u)).IsTreeProgressMeasure t.val h μ := by
  apply forall_congr'
  intro u
  have src (e : A.Move u) : A.source e = u := e.property
  simp only [src, withVertexPriorities, existsAndEq, true_and]
  refine and_congr Iff.rfl (imp_congr_right fun _ => ?_)
  constructor
  · rintro hall _ ⟨e, rfl⟩
    exact hall e
  · exact fun hall e => hall _ ⟨e, rfl⟩

end Cslib.Games.Arena
