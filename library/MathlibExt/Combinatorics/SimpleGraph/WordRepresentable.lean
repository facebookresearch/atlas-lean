/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.TransitiveOrientation
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup

/-!
# Word representations and semi-transitive orientations

Words are literal finite lists. Edges are exactly the pairs whose two-letter projections
alternate. The forward implication uses the counts seen in each prefix, including for nonuniform
words. The converse constructs two copies of every vertex in a block for a chosen center;
concatenating blocks preserves all oriented edges and destroys all unwanted alternations.

Source: M. M. Halldórsson, S. Kitaev and A. Pyatkin, *Semi-Transitive Orientations and
Word-Representable Graphs*, [arXiv:1501.07108v1](https://arxiv.org/pdf/1501.07108v1) (2015). The
declarations below cite its locators.
-/
namespace SimpleGraph.WordRepresentable
open Relation Finset
variable {V : Type*}

/-- **Two-letter projection of a word.** Erase every occurrence other than the two indicated
letters, keeping the order and multiplicity of the remaining letters.

Source: Halldórsson, Kitaev and Pyatkin, [*Semi-Transitive Orientations and Word-Representable Graphs*, pp. 1–2](https://arxiv.org/pdf/1501.07108v1#page=1). -/
@[expose] public def project [DecidableEq V] (w : List V) (x y : V) := w.filter fun a => decide
    (a = x ∨ a = y)

/-- **A word represents a graph.** Every vertex occurs. For every two distinct letters,
their projection has no equal consecutive letters precisely when the vertices are adjacent.
No uniform multiplicity is assumed here.

Source: Halldórsson–Kitaev–Pyatkin, [definition, pp. 1–2](https://arxiv.org/pdf/1501.07108v1#page=1). -/
@[expose] public def Represents [DecidableEq V] (w : List V) (G : SimpleGraph V) :=
    (∀ x, x ∈ w) ∧ ∀ x y, x ≠ y → (G.Adj x y ↔ (project w x y).IsChain (· ≠ ·))

end SimpleGraph.WordRepresentable

namespace SimpleGraph
open Relation
variable {V : Type*}

/-- **Word-representability.** Some finite word on the vertices has exactly the edges as
alternating pairs and contains the whole vertex alphabet.

Source: Halldórsson–Kitaev–Pyatkin, [definition, pp. 1–2](https://arxiv.org/pdf/1501.07108v1#page=1). -/
public abbrev IsWordRepresentable [DecidableEq V] (G : SimpleGraph V) :=
  ∃ w : List V, WordRepresentable.Represents w G

/-- **Semi-transitive orientation.** Orient the actual edges, with no positive directed path
back to its start. If an arc shortcuts a directed path, then every earlier vertex has an arc
to every later one. Splitting the path before and after an internal positive subpath expresses
exactly the arbitrary ordered pair of its vertices, endpoints included.

Source: Halldórsson–Kitaev–Pyatkin, [§3, pp. 6–7, Def. 1](https://arxiv.org/pdf/1501.07108v1#page=6). -/
@[expose] public def IsSemiTransitiveOrientation (G : SimpleGraph V) (r : V → V → Prop) :=
    G.IsOrientation r ∧
    (∀ x, ¬TransGen r x x) ∧ ∀ {a x y b}, r a b → ReflTransGen r a x → TransGen r x y →
      ReflTransGen r y b → r x y

end SimpleGraph

namespace SimpleGraph.WordRepresentable
open Relation Finset
variable {V : Type*}

section Forward
variable [DecidableEq V]
private def zig (x y : V) : List V → Prop
  | [] => True
  | a :: l => a = x ∧ zig y x l
omit [DecidableEq V] in
private lemma zig_chain {x y : V} (ne : x ≠ y) {l : List V} (only : ∀ a ∈ l, a = x ∨ a = y) :
    zig x y l ↔ l.IsChain (· ≠ ·) ∧ ∀ a ∈ l.head?, a = x := by
  induction l generalizing x y with
  | nil => simp [zig]
  | cons a t ih =>
    have swap := ih ne.symm (fun z m => (only z (List.mem_cons_of_mem a m)).symm)
    rw [zig, swap]; cases t with
    | nil => simp
    | cons b l =>
      have poss := only b (by simp)
      simp only [List.head?_cons, Option.mem_some_iff, forall_eq', List.isChain_cons_cons]
      constructor
      · rintro ⟨rfl, ch, rfl⟩; exact ⟨⟨ne, ch⟩, rfl⟩
      · rintro ⟨⟨ab, ch⟩, rfl⟩; exact ⟨rfl, ch, poss.resolve_left ab.symm⟩
private lemma proj_only (w : List V) (x y : V) : ∀ z ∈ project w x y, z = x ∨ z = y := by
  intro z m; simpa [project] using (List.mem_filter.mp m).2
private lemma proj_swap (w : List V) (x y : V) : project w x y = project w y x := by
  simp [project, or_comm]
private lemma chain_dirs (w : List V) {x y : V} (ne : x ≠ y) : (project w x y).IsChain
    (· ≠ ·) ↔ zig x y (project w x y) ∨ zig y x (project w y x) := by
  rw [zig_chain ne (proj_only w x y), zig_chain ne.symm (proj_only w y x), ← proj_swap w x y]
  constructor
  · intro h; cases eq : (project w x y).head? with
    | none => exact Or.inl ⟨h, by simp⟩
    | some a =>
      have mem := List.mem_of_mem_head? (l := project w x y) (a := a) (by simp [eq])
      rcases proj_only w x y a mem with e | e
      · exact Or.inl ⟨h, by simp [e]⟩
      · exact Or.inr ⟨h, by simp [e]⟩
  · exact fun h => h.elim And.left And.left
-- A prefix contains either equally many copies of x and y, or one extra x.
private def Prefix (w : List V) (x y : V) := ∀ n : ℕ, (w.take n).count y ≤ (w.take n).count x ∧
    (w.take n).count x ≤ (w.take n).count y + 1
private lemma prefix_zig (w : List V) {x y : V} (ne : x ≠ y) : Prefix w x y ↔ zig x y
    (project w x y) := by
  induction w generalizing x y with
  | nil => simp [Prefix, project, zig]
  | cons a w ih =>
    have step : Prefix (a :: w) x y ↔ ∀ n : ℕ, (a :: w.take n).count y ≤ (a :: w.take n).count x ∧
      (a :: w.take n).count x ≤ (a :: w.take n).count y + 1 :=
        ⟨fun h n => h (n + 1), fun h n => by cases n with | zero => simp | succ n => exact h n⟩
    rw [step]; by_cases ax : a = x
    · subst a
      simp only [project, List.filter_cons, decide_true, ite_true, eq_self, true_or, zig, true_and]
      rw [show w.filter (fun a => decide (a = x ∨ a = y)) = project w y x from
        proj_swap w x y, ← ih ne.symm]
      unfold Prefix; apply forall_congr'; intro n; simp [ne]; omega
    · by_cases ay : a = y
      · subst a
        have impossible : ¬(∀ n : ℕ, (y :: w.take n).count y ≤ (y :: w.take n).count x ∧
          (y :: w.take n).count x ≤ (y :: w.take n).count y + 1) := by
          intro h; have z := (h 0).1; simp [ne.symm] at z
        refine iff_of_false impossible ?_; simp [project, zig, ne.symm]
      · simpa [Prefix, project, List.count_cons, ax, Ne.symm ax, ay, Ne.symm ay] using ih ne
private lemma precedes {w : List V} {x y : V} (ne : x ≠ y) (ym : y ∈ w) (p : Prefix w x y) :
    w.idxOf x < w.idxOf y := by
  let n := w.idxOf y + 1; have yn : y ∈ w.take n := (List.mem_take_iff_idxOf_lt ym).mpr (by omega)
  have cnt := List.count_pos_iff.mpr yn
  have pos := (p n).1
  have xn := List.count_pos_iff.mp (lt_of_lt_of_le cnt pos); have xm := List.mem_of_mem_take xn
  have le := (List.mem_take_iff_idxOf_lt xm).mp xn; change w.idxOf x < w.idxOf y + 1 at le
  have diff : w.idxOf x ≠ w.idxOf y := by
    intro eq; have h := congrArg (fun k => w[k]?) eq; simp [List.getElem?_idxOf, xm, ym, ne] at h
  omega
private lemma step_counts {r : V → V → Prop} {w : List V} (p : ∀ {a b}, r a b → Prefix w a b)
    {x y : V} (walk : ReflTransGen r x y) (n : ℕ) : (w.take n).count y ≤ (w.take n).count x := by
  induction walk with | refl => rfl | tail _ e ih => exact (p e n).1.trans ih
private lemma rise {α : Type*} {r : α → α → Prop} {f : α → ℕ} (up : ∀ {x y}, r x y → f x < f y)
    {a b : α} (p : TransGen r a b) : f a < f b := by
  induction p with | single e => exact up e | tail _ e ih => exact ih.trans (up e)

/-- **Orientation by first occurrence.** Direct each represented edge from the letter whose
first position is earlier to the one whose first position is later.

Source: Halldórsson–Kitaev–Pyatkin, [Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=9). -/
@[expose] public def first (G : SimpleGraph V) (w : List V) (x y : V) :=
    G.Adj x y ∧ w.idxOf x < w.idxOf y

/-- **Every representing word produces a semi-transitive orientation.** Along each directed
path, the counts in every prefix weakly decrease. If its endpoints alternate, the two endpoint
counts differ by at most one, forcing all intervening pairs to alternate in the proper order.

Source: Halldórsson–Kitaev–Pyatkin, [Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=9). -/
public theorem first_semi {G : SimpleGraph V} {w : List V} (rep : Represents w G) :
    G.IsSemiTransitiveOrientation (first G w) := by
  have dirs {x y} (ed : G.Adj x y) : Prefix w x y ∨ Prefix w y x := by
    rw [prefix_zig w ed.ne, prefix_zig w ed.ne.symm, ← chain_dirs w ed.ne]
    exact (rep.2 _ _ ed.ne).mp ed
  have good {x y} (arc : first G w x y) : Prefix w x y :=
    (dirs arc.1).resolve_right (fun p => (precedes arc.1.ne.symm (rep.1 x) p).not_gt arc.2)
  have up {x y} (arc : first G w x y) : w.idxOf x < w.idxOf y := arc.2
  refine ⟨⟨fun _ _ h => h.1, ?_⟩, fun x p => (rise (r := first G w) (f :=
    fun v => w.idxOf v) @up p).false, ?_⟩
  · intro x y ed; rcases dirs ed with p | p
    · have lt := precedes ed.ne (rep.1 y) p; exact Or.inl ⟨⟨ed, lt⟩, fun h => lt.not_gt h.2⟩
    · have lt := precedes ed.ne.symm (rep.1 x) p
      exact Or.inr ⟨⟨ed.symm, lt⟩, fun h => lt.not_gt h.2⟩
  · intro a x y b ab ax xy yb
    have lt := rise (r := first G w) (f := fun v => w.idxOf v) @up xy
    have ne : x ≠ y := fun e => (e ▸ lt).false
    have p : Prefix w x y := by
      intro n
      have u := step_counts (r := first G w) (w := w) @good ax n
      have m := step_counts (r := first G w) (w := w) @good xy.to_reflTransGen n
      have d := step_counts (r := first G w) (w := w) @good yb n
      have z := (good ab n).2; exact ⟨m, by omega⟩
    exact ⟨(rep.2 _ _ ne).mpr ((chain_dirs w ne).mpr (Or.inl ((prefix_zig w ne).mp p))), lt⟩
end Forward

section Blocks
variable [DecidableEq V]
private lemma two_letters {l : List V} (nd : l.Nodup) (all : ∀ v, v ∈ l) {x y : V} (ne : x ≠ y) :
    project l x y = [x, y] ∨ project l x y = [y, x] := by
  apply List.perm_pair.mp
  apply (List.perm_ext_iff_of_nodup (nd.filter _) (by simpa using ne)).mpr; intro a; simp [all]
private lemma topo [Finite V] {G : SimpleGraph V} {r : V → V → Prop} (semi :
    G.IsSemiTransitiveOrientation r) : ∃ l :
    List V, l.Nodup ∧ (∀ x, x ∈ l) ∧ ∀ x y, r x y → project l x y = [x, y] := by
  classical
  -- Sorting by the number of strict predecessors gives a topological order.
  let _ := Fintype.ofFinite V
  let pred (v : V) := univ.filter (fun u => TransGen r u v); let rank (v : V) := (pred v).card
  have up {x y} (e : r x y) : rank x < rank y := by
    apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr; constructor
    · intro z zm; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp zm).2.tail e⟩
    · intro eq
      have m : x ∈ pred y := mem_filter.mpr ⟨mem_univ _, .single e⟩
      rw [← eq] at m; exact semi.2.1 x (mem_filter.mp m).2
  let le (a b : V) := rank a ≤ rank b
  let _ : Std.Total le := ⟨fun a b => le_total (rank a) (rank b)⟩
  let _ : IsTrans V le := ⟨fun _ _ _ ab bc => ab.trans bc⟩
  let l := univ.toList.mergeSort (fun a b => decide (le a b))
  have perm := List.mergeSort_perm (univ : Finset V).toList (fun a b => decide (le a b))
  have nd : l.Nodup := perm.nodup_iff.mpr univ.nodup_toList
  have cover (x : V) : x ∈ l := perm.mem_iff.mpr (by simp)
  refine ⟨l, nd, cover, ?_⟩; intro x y xy; have ne := (semi.1.1 x y xy).ne
  refine (two_letters nd cover ne).resolve_right ?_; intro bad
  have sorted : l.Pairwise le := List.pairwise_mergeSort' le _
  have pair := sorted.filter (fun a => decide (a = x ∨ a = y))
  change (project l x y).Pairwise le at pair; rw [bad, List.pairwise_cons] at pair
  exact (up xy).not_ge (pair.1 x (by simp))

private def spec (r : V → V → Prop) (v x : V) (i : Fin 6) : Prop := match i.val with
  | 0 => TransGen r x v ∧ ¬r x v
  | 1 => r x v
  | 2 => x ≠ v ∧ ¬TransGen r x v ∧ ¬TransGen r v x
  | 3 => x = v
  | 4 => r v x
  | _ => TransGen r v x ∧ ¬r v x
private noncomputable def zone (r : V → V → Prop) (v x : V) : Fin 6 := by
  classical exact if x =
    v then 3 else if r x v then 1 else if r v x then 4 else if TransGen r x v then 0 else if
      TransGen r v x then 5 else 2
private lemma zone_spec (r : V → V → Prop) (v x : V) : spec r v x (zone r v x) := by
  classical
  unfold zone
  split; · assumption
  split; · assumption
  split; · assumption
  split; · exact ⟨by assumption, by assumption⟩
  split <;> simp_all [spec]
/-- **Order of the twelve slices in a two-copy block.** Indices zero through five stand for
`A,I,T,v,O,B`: nonneighbor predecessors, in-neighbors, incomparable vertices, the center,
out-neighbors, and nonneighbor successors. Each index occurs exactly twice.

Source: Halldórsson–Kitaev–Pyatkin, [Lemma 2, p. 8](https://arxiv.org/pdf/1501.07108v1#page=8). -/
@[expose] public def pattern : List (Fin 6) := [0, 1, 2, 0, 3, 4, 1, 3, 5, 2, 4, 5]
private def bits (i j : Fin 6) (l : List Bool) := pattern.flatMap fun t => l.filter
    (fun b => decide ((if b then j else i) = t))
private lemma compatible {G : SimpleGraph V} {r : V → V → Prop} (s :
    G.IsSemiTransitiveOrientation r) (v : V) {x y :
    V} (xy : r x y) : bits (zone r v x) (zone r v y) [false, true] = [false, true, false, true] :=
      by
  have xx := s.2.1 x; have yy := s.2.1 y; have vv := s.2.1 v; have lt := TransGen.single xy
  -- Reachability rules out backward moves among the six classes. The shortcut
  -- condition rules out an edge jumping over a missing internal adjacency.
  have down (q : TransGen r y v) : TransGen r x v := lt.trans q
  have up (q : TransGen r v x) : TransGen r v y := q.trans lt
  have a (xv : TransGen r x v) (vy : TransGen r v y) : r x v ∧ r v y :=
    ⟨s.2.2 xy .refl xv vy.to_reflTransGen, s.2.2 xy xv.to_reflTransGen vy .refl⟩
  have b (xv : r x v) (yv : TransGen r y v) : r y v := s.2.2 xv lt.to_reflTransGen yv .refl
  have c (vy : r v y) (vx : TransGen r v x) : r v x := s.2.2 vy .refl vx lt.to_reflTransGen
  have nonx (p : TransGen r x v) (q : TransGen r v x) : False := xx (p.trans q)
  have nony (p : TransGen r y v) (q : TransGen r v y) : False := yy (p.trans q)
  -- Only the class labels remain in the two-letter template. All allowed
  -- transitions have projection 0101; every other transition contradicts
  -- one of the preceding path constraints.
  have sx := zone_spec r v x; have sy := zone_spec r v y
  generalize zone r v x = i at *; generalize zone r v y = j at *
  fin_cases i <;> fin_cases j <;> first | decide +kernel |
    (simp only [spec] at sx sy; exfalso; grind only [TransGen.single])
private def paint (x y : V) (b : Bool) := if b then y else x
/-- **Expand a block from a vertex classification.** Each occurrence of a class in the
pattern contributes its labels in the given topological order; empty classes contribute nothing.

Source: Halldórsson–Kitaev–Pyatkin, [Lemma 2, p. 8](https://arxiv.org/pdf/1501.07108v1#page=8). -/
@[expose] public def weave (l : List V) (k : V → Fin 6) :=
    pattern.flatMap fun t => l.filter fun x => decide (k x = t)
private lemma projecting {l : List V} {x y : V} {order : List Bool} (h :
    project l x y = order.map (paint x y)) (k : V → Fin 6) : project (weave l k) x y =
      (bits (k x) (k y) order).map (paint x y) := by
  unfold weave bits; generalize pattern = pat; induction pat with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.flatMap_cons, List.map_append]
    unfold project at *; rw [List.filter_append, ih]; congr 1
    rw [List.filter_filter]; conv_lhs => arg 1; ext z; exact Bool.and_comm ..
    rw [← List.filter_filter, h, List.filter_map]
    congr 1; apply List.filter_congr; intro b _; cases b <;> rfl
private lemma block_count {l : List V} (nd : l.Nodup) (all : ∀ x, x ∈ l) (k : V → Fin 6) (x :
    V) : (weave l k).count x = 2 := by
  have piece (t : Fin 6) : (l.filter (fun v => decide (k v = t))).count x = if k x =
    t then 1 else 0 := by
    by_cases eq : k x = t
    · simp only [eq, ite_true]; exact List.count_eq_one_of_mem (nd.filter _) (by simp [all, eq])
    · simp only [eq, ite_false]; apply List.count_eq_zero.mpr; simp [eq]
  unfold weave pattern
  simp only [List.flatMap_cons, List.flatMap_nil, List.count_append, piece, List.count_nil]
  generalize k x = i; fin_cases i <;> decide +kernel
private lemma block_edges {l : List V} {r : V → V → Prop} {G : SimpleGraph V} (s :
    G.IsSemiTransitiveOrientation r)
    (oriented : ∀ x y, r x y → project l x y = [x, y]) (v : V) {x y : V} (xy : r x y) : project
      (weave l (zone r v)) x y = [x, y, x, y] := by
  have p := projecting (order := [false, true]) (x := x) (y := y) (show project l x y =
    [false, true].map (paint x y) from oriented x y xy) (zone r v)
  rw [compatible s v xy] at p; exact p
private lemma block_nonedge {l : List V} {r : V → V → Prop} {G : SimpleGraph V} (s :
    G.IsSemiTransitiveOrientation r)
    (nd : l.Nodup) (all : ∀ x, x ∈ l) {x y : V} (ne : x ≠ y) (no : ¬G.Adj x y) : ¬(project
      (weave l (zone r x)) x y).IsChain (· ≠ ·) := by
  have xk : zone r x x = 3 := by simp [zone]
  have notx : ¬r x y := fun p => no (s.1.1 x y p)
  have noty : ¬r y x := fun p => no (s.1.1 y x p).symm
  have yk : zone r x y = 0 ∨ zone r x y = 2 ∨ zone r x y = 5 := by
    classical by_cases a : TransGen r x y <;> by_cases b : TransGen r y x <;> simp [zone, ne.symm,
      notx, noty, a, b]
  have bad (j : Fin 6) (ord : List Bool) : (j = 0 ∨ j = 2 ∨ j = 5) → (ord = [false, true] ∨ ord =
    [true, false]) → ¬(bits 3 j ord).IsChain (· ≠ ·) := by
    intro h o; rcases h with rfl | rfl | rfl <;> rcases o with rfl | rfl <;> decide +kernel
  rcases two_letters nd all ne with order | order
  · have p := projecting (order := [false, true]) (show project l x y =
      [false, true].map (paint x y) from order) (zone r x)
    rw [xk] at p
    rw [p]
    intro ch
    exact bad _ _ yk (Or.inl rfl) (List.isChain_of_isChain_map (paint x y) (fun _ _ h e => h
      (congrArg _ e)) ch)
  · have p := projecting (order := [true, false]) (show project l x y =
      [true, false].map (paint x y) from order) (zone r x)
    rw [xk] at p
    rw [p]
    intro ch
    exact bad _ _ yk (Or.inr rfl) (List.isChain_of_isChain_map (paint x y) (fun _ _ h e => h
      (congrArg _ e)) ch)
end Blocks

section Assemble
variable [DecidableEq V]
private def repeated (x y : V) : ℕ → List V
  | 0 => []
  | n + 1 => x :: y :: repeated x y n
omit [DecidableEq V] in
private lemma repeated_chain {x y : V} (ne : x ≠ y) (n : ℕ) : (repeated x y n).IsChain (· ≠ ·) := by
  induction n with
  | zero => simp [repeated]
  | succ k ih =>
    cases k with
    | zero => simpa [repeated] using ne
    | succ j => exact List.isChain_cons_cons.mpr ⟨ne, List.isChain_cons_cons.mpr ⟨ne.symm, ih⟩⟩
private def join (l : List V) (z : V → V → Fin 6) (centers : List V) :=
    centers.flatMap fun v => weave l (z v)
private lemma project_append (a b : List V) (x y : V) : project
    (a ++ b) x y = project a x y ++ project b x y := by
  simp [project]
private lemma join_count {l : List V} (nd : l.Nodup) (all : ∀ x, x ∈ l) (k : V → V → Fin 6)
    (centers : List V) (x : V) : (join l k centers).count x = 2 * centers.length := by
  induction centers with
  | nil => rfl
  | cons v cs ih =>
    change (weave l (k v) ++ join l k cs).count x = _
    rw [List.count_append, block_count nd all, ih, List.length_cons]; omega
private lemma join_edges {l : List V} {r : V → V → Prop} {G : SimpleGraph V} (s :
    G.IsSemiTransitiveOrientation r)
    (ordered : ∀ x y, r x y → project l x y = [x, y]) (centers : List V) {x y : V}
      (xy : r x y) : project (join l (zone r) centers) x y = repeated x y (2 * centers.length) := by
  induction centers with
  | nil => rfl
  | cons v cs ih =>
    change project (weave l (zone r v) ++ join l (zone r) cs) x y = _
    rw [project_append, block_edges s ordered v xy, ih, List.length_cons, Nat.mul_succ]; rfl
private lemma join_bad {l : List V} {r : V → V → Prop} {G : SimpleGraph V} (s :
    G.IsSemiTransitiveOrientation r) (nd :
    l.Nodup) (all : ∀ x, x ∈ l) (centers : List V) {x y : V} (xm : x ∈ centers) (ne : x ≠ y)
      (no : ¬G.Adj x y) : ¬(project (join l (zone r) centers) x y).IsChain (· ≠ ·) := by
  induction centers with
  | nil => simp at xm
  | cons v cs ih =>
    change ¬(project (weave l (zone r v) ++ join l (zone r) cs) x y).IsChain _
    rw [project_append]; intro h; rcases List.mem_cons.mp xm with rfl | m
    · exact block_nonedge s nd all ne no h.left_of_append
    · exact ih m h.right_of_append
private lemma join_spec {l : List V} {G : SimpleGraph V} {r : V → V → Prop} (s :
    G.IsSemiTransitiveOrientation r) (nd :
    l.Nodup) (all : ∀ x, x ∈ l) (order : ∀ x y, r x y → project l x y =
      [x, y]) (centers : List V) (live : centers ≠ []) (cover : ∀ x y, x ≠ y → ¬G.Adj x y →
        x ∈ centers ∨ y ∈ centers) : Represents (join l (zone r) centers) G := by
  refine ⟨?_, ?_⟩
  · intro x
    apply List.count_pos_iff.mp; rw [join_count nd all]; have := List.length_pos_iff.mpr live; omega
  · intro x y ne; constructor
    · intro ed; rcases s.1.2 x y ed with ⟨arc, _⟩ | ⟨arc, _⟩
      · rw [join_edges s order centers arc]; exact repeated_chain ne _
      · rw [proj_swap, join_edges s order centers arc]; exact repeated_chain ne.symm _
    · intro ok; by_contra no; rcases cover x y ne no with m | m
      · exact join_bad s nd all centers m ne no ok
      · rw [proj_swap] at ok; exact join_bad s nd all centers m ne.symm (fun e => no e.symm) ok

/-- **A uniform word from centers covering all nonedges.** For a finite semi-transitively
oriented graph, concatenate one two-copy block per center. If the nonempty center list meets
every nonedge, the result is a representation with every letter occurring twice the length
of that list. The input word for the forward direction need not be uniform.

Source: Halldórsson–Kitaev–Pyatkin, [Lemmas 1–2 and Thm. 3, pp. 7–9](https://arxiv.org/pdf/1501.07108v1#page=8). -/
public theorem uniform_of_cover [Finite V] {G : SimpleGraph V} {r : V → V → Prop}
    (s : G.IsSemiTransitiveOrientation r) (centers : List V) (live : centers ≠ [])
    (cover : ∀ x y, x ≠ y → ¬G.Adj x y → x ∈ centers ∨ y ∈ centers) :
    ∃ w : List V, Represents w G ∧ ∀ x, w.count x = 2 * centers.length := by
  obtain ⟨l, nd, all, order⟩ := topo s
  exact ⟨_, join_spec s nd all order centers live cover, join_count nd all _ centers⟩

/-- **Clique-complement bound on representation number.** For a proper clique `K`, taking
all vertices outside it as centers yields a representation with `2(n−|K|)` copies of each
letter. In particular a maximum clique gives the bound in the characterization theorem for
a noncomplete graph. This is an upper bound, not a minimum-multiplicity algorithm.

Source: Halldórsson–Kitaev–Pyatkin, [Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=9). -/
public theorem uniform_of_clique [Fintype V] {G : SimpleGraph V} {r : V → V → Prop}
    (s : G.IsSemiTransitiveOrientation r) (K : Finset V) (clique : G.IsClique (K : Set V))
    (proper : K ≠ univ) : ∃ w : List V, Represents w G ∧
      ∀ x, w.count x = 2 * (Fintype.card V - K.card) := by
  classical
  let C := Kᶜ.toList; have pos : Kᶜ.Nonempty := by
    by_contra! none; apply proper; simpa using congrArg (fun t : Finset V => tᶜ) none
  have live : C ≠ [] := by obtain ⟨x, m⟩ := pos; exact List.ne_nil_of_mem (mem_toList.mpr m)
  have cover (x y : V) (ne : x ≠ y) (no : ¬G.Adj x y) : x ∈ C ∨ y ∈ C := by
    change x ∈ Kᶜ.toList ∨ y ∈ Kᶜ.toList
    simp only [mem_toList, mem_compl]; by_contra! h; exact no (clique h.1 h.2 ne)
  obtain ⟨w, rep, eq⟩ := uniform_of_cover s C live cover
  exact ⟨w, rep, fun x => by simpa [C, card_compl] using eq x⟩

/-- **Word-representable graphs are exactly the semi-transitively orientable graphs.** A
finite graph admits a representing word if and only if its edges admit an acyclic orientation
without shortcuts. The word uses the original vertices as letters; every vertex occurs.

Source: Halldórsson, Kitaev and Pyatkin, [Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=9). -/
public theorem characterization [Finite V] (G : SimpleGraph V) :
    G.IsWordRepresentable ↔ ∃ r, G.IsSemiTransitiveOrientation r := by
  constructor
  · rintro ⟨w, rep⟩; exact ⟨_, first_semi rep⟩
  · rintro ⟨r, s⟩
    classical
    let _ := Fintype.ofFinite V
    cases isEmpty_or_nonempty V with
    | inl empty => exact ⟨[], fun x => empty.elim x, fun x => empty.elim x⟩
    | inr non =>
      obtain ⟨v⟩ := non
      let L := (univ : Finset V).toList
      have live : L ≠ [] := List.ne_nil_of_mem (mem_toList.mpr (mem_univ v))
      obtain ⟨w, rep, _⟩ := uniform_of_cover s L live
        (fun x _ _ _ => Or.inl (mem_toList.mpr (mem_univ x)))
      exact ⟨w, rep⟩
end Assemble

/-- **One copy per letter represents exactly the complete graph.** A permutation of the
entire vertex set projects to `[x,y]` or `[y,x]` on every distinct pair. This treats the
complete-graph boundary of the clique-complement bound without using an empty cover.

Source: Halldórsson–Kitaev–Pyatkin, [following Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=9). -/
public theorem permutation_represents [DecidableEq V] (G : SimpleGraph V) {l : List V} (nd :
    l.Nodup) (all : ∀ x, x ∈ l) : Represents l G ↔ G = ⊤ := by
  have alternates {x y : V} (ne : x ≠ y) : (project l x y).IsChain (· ≠ ·) := by
    rcases two_letters nd all ne with h | h <;> rw [h] <;> simp [ne, ne.symm]
  constructor
  · intro rep
    ext x y; rw [top_adj]; exact ⟨fun e => e.ne, fun ne => (rep.2 x y ne).mpr (alternates ne)⟩
  · rintro rfl; exact ⟨all, fun _ _ ne => iff_of_true ne (alternates ne)⟩

/-- **Transitive orientations are semi-transitive.** A comparability orientation fills all
positive directed paths by transitivity, whether or not their endpoints originally had a
shortcut arc. Semi-transitivity only asks this for paths with an endpoint arc.

Source: Halldórsson–Kitaev–Pyatkin, [§3, p. 6](https://arxiv.org/pdf/1501.07108v1#page=6). -/
public theorem of_transitive {G : SimpleGraph V} {r : V → V → Prop} (h :
    G.IsTransitiveOrientation r) : G.IsSemiTransitiveOrientation r := by
  have direct {x y} (p : TransGen r x y) : r x y := by
    induction p with
    | single e => exact e
    | tail _ e ih => exact h.2.trans _ _ _ ih e
  exact ⟨h.1, fun x p => G.loopless.irrefl x (h.1.1 _ _ (direct p)), fun _ _ xy _ => direct xy⟩

/-- **A three-coloring yields a semi-transitive orientation.** Orient towards increasing
colors. A positive path with three arcs would require four strictly increasing colors,
so a shortcut missing an internal arc cannot occur.

Source: Halldórsson–Kitaev–Pyatkin, [Cor. 3, p. 12](https://arxiv.org/pdf/1501.07108v1#page=12). -/
public theorem orient_three {G : SimpleGraph V} (c : G.Coloring (Fin 3)) :
    G.IsSemiTransitiveOrientation (fun x y => G.Adj x y ∧ c x < c y) := by
  let r (x y : V) := G.Adj x y ∧ c x < c y; let f (x : V) := (c x).val
  have up {x y} (e : r x y) : f x < f y := e.2
  have inc {x y} (p : TransGen r x y) : f x < f y := rise @up p
  refine ⟨⟨fun _ _ e => e.1, ?_⟩, fun x p => (inc p).false, ?_⟩
  · intro x y ed; rcases lt_or_gt_of_ne (c.valid ed) with lt | lt
    · exact Or.inl ⟨⟨ed, lt⟩, fun e => lt.not_gt e.2⟩
    · exact Or.inr ⟨⟨ed.symm, lt⟩, fun e => lt.not_gt e.2⟩
  · intro a x y b ab ax xy yb; cases xy with
    | single e => exact e
    | @tail z y xz zy =>
      have lo := inc xz; have hi := up zy; have endB := (c b).isLt; have endY := (c y).isLt
      rcases reflTransGen_iff_eq_or_transGen.mp ax with rfl | p
      · rcases reflTransGen_iff_eq_or_transGen.mp yb with rfl | q
        · exact ab
        · have := inc q; change f b < 3 at endB; omega
      · have := inc p; change f y < 3 at endY; omega

/-- **Every three-colorable finite graph is word-representable.** A representing word exists
on its vertex alphabet, even when the increasing-color orientation is not transitive.

Source: Halldórsson–Kitaev–Pyatkin, [Cor. 3, p. 12](https://arxiv.org/pdf/1501.07108v1#page=12). -/
public theorem three_colorable [Finite V] [DecidableEq V] {G : SimpleGraph V} (c :
    G.Colorable 3) : ∃ w, Represents w G := (characterization G).mpr ⟨_, orient_three c.some⟩

section Executable
variable [DecidableEq V]
/-- **Decidable first-occurrence arcs.** With decidable adjacency and equality, both the
edge test and the comparison of first positions are decidable.

Source: Halldórsson–Kitaev–Pyatkin, [Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=9); finite orientation computation. -/
public instance decFirst (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) :
    DecidableRel (first G l) := fun x y => by unfold first; infer_instance
/-- **Bounded positive reachability.** After `k` rounds, the finite set contains endpoints
of directed walks of positive length at most `k` from the source. The source is not inserted
by default: the middle segment of a shortcut must be nonempty.

Source: Halldórsson–Kitaev–Pyatkin, [§3, pp. 6–7](https://arxiv.org/pdf/1501.07108v1#page=6); finite implementation of directed reachability. -/
@[expose] public def front [Fintype V] (r : V → V → Prop) [DecidableRel r] (a : V) : ℕ → Finset V
  | 0 => ∅
  | k + 1 => let prior := front r a k; univ.filter (fun b => r a b ∨ ∃ c ∈ prior, r c b)
omit [DecidableEq V] in
private lemma front_sound [Fintype V] {r : V → V → Prop} [DecidableRel r] {a b : V} {k : ℕ} (m :
    b ∈ front r a k) : TransGen r a b := by
  induction k generalizing b with
  | zero => exact (notMem_empty _ m).elim
  | succ k ih =>
    obtain h | ⟨c, cm, cb⟩ := (mem_filter.mp m).2
    · exact .single h
    · exact (ih cm).tail cb
omit [DecidableEq V] in
private lemma front_full [Fintype V] {r : V → V → Prop} [DecidableRel r] (f : V → ℕ) (up : ∀
    {x y}, r x y → f x < f y) {a b : V} (p : TransGen r a b) (k : ℕ)
      (enough : f b < k) : b ∈ front r a k := by
  induction p generalizing k with
  | single e =>
    cases k with
    | zero => omega
    | succ k => exact mem_filter.mpr ⟨mem_univ _, Or.inl e⟩
  | @tail c d p e ih =>
    cases k with
    | zero => omega
    | succ k => exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨c, ih k (by have := up e; omega), e⟩⟩
/-- **Positive reachability in the first-occurrence orientation.** Every arc strictly
increases the first index, so the inventory length plus one is sufficient fuel.

Source: Halldórsson–Kitaev–Pyatkin, [Def. 1, p. 7 and Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=7); bounded computation. -/
@[expose] public def reachable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l :
    List V) (x y : V) := decide (y ∈ front (first G l) x (l.length + 1))
private lemma reachable_spec [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V)
    (x y : V) : reachable G l x y = true ↔ TransGen (first G l) x y := by
  rw [reachable, decide_eq_true_eq]
  exact ⟨front_sound, fun p => front_full (fun v => l.idxOf v) (fun e => e.2) p _
    (Nat.lt_succ_of_le List.idxOf_le_length)⟩
/-- **Classify a vertex relative to a center.** The six classes distinguish immediate arcs
from directed reachability and distinguish incomparable vertices from the center itself.

Source: Halldórsson–Kitaev–Pyatkin, [Lemma 2, p. 8](https://arxiv.org/pdf/1501.07108v1#page=8). -/
@[expose] public def band [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V)
    (v x : V) : Fin 6 := if x =
      v then 3 else if first G l x v then 1 else if first G l v x then 4 else if reachable G l x v
        then 0 else if reachable G l v x then 5 else 2
private lemma band_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) :
    band G l = zone (first G l) := by
  classical
  funext v x
  by_cases a : x = v
  · simp [zone, band, a]
  by_cases b : first G l x v
  · simp [zone, band, a, b]
  by_cases c : first G l v x
  · simp [zone, band, a, b, c]
  by_cases d : TransGen (first G l) x v
  · simp [zone, band, a, b, c, reachable_spec, d]
  by_cases e : TransGen (first G l) v x <;> simp [zone, band, a, b, c, reachable_spec, d, e]

/-- **Build a word from an ordered orientation.** For each center partition a topological
vertex inventory into nonneighbor predecessors `A`, in-neighbors `I`, incomparable vertices
`T`, the center `v`, out-neighbors `O`, and nonneighbor successors `B`. Append the slices in
order `A I T A v O I v B T O B`, preserving order within each slice. The function returns a
list even when the inventory, orientation or centers fail the hypotheses of `buildWord_spec`.

Source: Halldórsson–Kitaev–Pyatkin, [Lemma 2, p. 8](https://arxiv.org/pdf/1501.07108v1#page=8). -/
@[expose] public def buildWord [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l centers :
    List V) : List V := centers.flatMap fun v => weave l (band G l v)
private lemma index_order {G : SimpleGraph V} {l : List V} (nd : l.Nodup) (all : ∀ x, x ∈ l)
    (x y : V) (e : first G l x y) : project l x y = [x, y] := by
  refine (two_letters nd all e.1.ne).resolve_right ?_; intro wrong
  have z : zig y x (project l y x) := by rw [proj_swap, wrong]; simp [zig]
  exact e.2.not_gt (precedes e.1.ne.symm (all x) ((prefix_zig _ e.1.ne.symm).mpr z))

/-- **Correctness of the word built from a semi-transitive orientation.** The inventory must
contain every vertex exactly once, and its first-position orientation must be semi-transitive.
For a nonempty list of centers meeting every nonedge, the result represents the graph,
with each vertex occurring twice the length of the center list.
An edge projects to alternating letters, and for a nonedge a block centered at either of its
endpoints already contains a repeated letter in the projection.

Source: Halldórsson–Kitaev–Pyatkin, [Lemmas 1–2, pp. 7–8 and Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=8). -/
public theorem buildWord_spec [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V}
    (nd : l.Nodup) (all : ∀ x, x ∈ l) (s : G.IsSemiTransitiveOrientation (first G l))
      (centers : List V)
      (live : centers ≠ []) (cover : ∀ x y, x ≠ y → ¬G.Adj x y →
        x ∈ centers ∨ y ∈ centers) : Represents (buildWord G l centers) G ∧
          ∀ x, (buildWord G l centers).count x = 2 * centers.length := by
  change Represents (join l (band G l) centers) G ∧ _
  unfold buildWord
  rw [band_eq]
  exact ⟨join_spec s nd all (index_order nd all) centers live cover, join_count nd all _ centers⟩

/-- **Concrete nonedge witness in one block.** For a pair of distinct nonadjacent vertices,
the block of the first vertex alone already fails to alternate on that pair. This failure
persists in any concatenation containing the block; it does not require testing all words.

Source: Halldórsson–Kitaev–Pyatkin, [Lemma 2, p. 8](https://arxiv.org/pdf/1501.07108v1#page=8). -/
public theorem block_obstructs [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} (nd : l.Nodup) (all : ∀ x, x ∈ l) (s : G.IsSemiTransitiveOrientation (first G l))
    {x y : V} (ne : x ≠ y) (no : ¬G.Adj x y) :
    ¬(project (buildWord G l [x]) x y).IsChain (· ≠ ·) := by
  change ¬(project (join l (band G l) [x]) x y).IsChain _
  rw [band_eq]; exact join_bad s nd all [x] (by simp) ne no

/-- **Finite shortcut check for a supplied vertex order.** Use positive reachability between
the two internal vertices, allowing equality on the outer segments. The checker does not
verify that the list contains every vertex. With full coverage, acceptance certifies the
first-position orientation; rejecting one order does not reject the graph.

Source: Halldórsson–Kitaev–Pyatkin, [Def. 1, p. 7 and Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=7), finite reachability test derived here. -/
@[expose] public def checkOrder [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l :
    List V) : Bool := by
  exact decide (∀ a b x y : V, first G l a b → (a = x ∨ reachable G l a x = true) →
    reachable G l x y = true → (y = b ∨ reachable G l y b = true) → first G l x y)
private lemma first_orient {G : SimpleGraph V} {l : List V} (all : ∀ v, v ∈ l) :
    G.IsOrientation (first G l) := by
  refine ⟨fun _ _ e => e.1, ?_⟩; intro x y ed
  have ne : l.idxOf x ≠ l.idxOf y := by
    intro eq; have h := congrArg (fun k => l[k]?) eq; simp [List.getElem?_idxOf, all, ed.ne] at h
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact Or.inl ⟨⟨ed, lt⟩, fun e => lt.not_gt e.2⟩
  · exact Or.inr ⟨⟨ed.symm, lt⟩, fun e => lt.not_gt e.2⟩

/-- **Shortcut-check equivalence.** On any inventory containing every vertex, first
positions orient every edge acyclically. The finite checker accepts exactly when this
orientation is semi-transitive, using the same path criterion as the word theorem.

Source: Halldórsson–Kitaev–Pyatkin, [Def. 1, p. 7 and Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=7), certificate specification. -/
public theorem checkOrder_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V)
    (all : ∀ v, v ∈ l) : checkOrder G l = true ↔ G.IsSemiTransitiveOrientation (first G l) := by
  rw [checkOrder, decide_eq_true_eq]; simp only [reachable_spec]; constructor
  · intro h
    refine ⟨first_orient all, fun x p => (rise (r := first G l) (f :=
      fun v => l.idxOf v) (fun q => q.2) p).false, ?_⟩
    intro a x y b ab ax xy yb
    exact h a b x y ab ((reflTransGen_iff_eq_or_transGen.mp ax).imp Eq.symm id) xy
      ((reflTransGen_iff_eq_or_transGen.mp yb).imp Eq.symm id)
  · intro s a b x y ab ax xy yb
    exact s.2.2 ab (reflTransGen_iff_eq_or_transGen.mpr (ax.imp Eq.symm id)) xy
      (reflTransGen_iff_eq_or_transGen.mpr (yb.imp Eq.symm id))
end Executable

/-- **Recover an orientation from a topological inventory.** A permutation listing every
arc forward in its two-letter projection reproduces precisely that orientation using first
positions. Reordering witnesses this way loses no semi-transitive orientations.

Source: Halldórsson–Kitaev–Pyatkin, [§3, pp. 7–9](https://arxiv.org/pdf/1501.07108v1#page=7), topological sorts and first occurrences. -/
public theorem exists_order [Finite V] [DecidableEq V] {G : SimpleGraph V} {r : V → V → Prop}
    (s : G.IsSemiTransitiveOrientation r) : ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l) ∧ first G l =
      r := by
  obtain ⟨l, nd, all, order⟩ := topo s; refine ⟨l, nd, all, ?_⟩
  have has {x y} (edge : r x y) : first G l x y := by
    have adj := s.1.1 x y edge; have z : zig x y (project l x y) := by
      rw [order x y edge]; simp [zig]
    exact ⟨adj, precedes adj.ne (all y) ((prefix_zig _ adj.ne).mpr z)⟩
  funext x y; apply propext; refine ⟨?_, has⟩; intro arc
  rcases s.1.2 x y arc.1 with h | h; · exact h.1
  exact (arc.2.not_gt (has h.1).2).elim

/-- **Word representation by a successful vertex permutation.** A finite graph is
word-representable exactly when some permutation of a full vertex inventory passes the
shortcut check. This justifies exhaustive enumeration but makes no efficiency claim.

Source: Halldórsson–Kitaev–Pyatkin, [Thm. 3, p. 9](https://arxiv.org/pdf/1501.07108v1#page=9); finite order-search consequence. -/
public theorem permutation_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (nd : l.Nodup) (all : ∀ v, v ∈ l) :
    G.IsWordRepresentable ↔ ∃ p ∈ l.permutations, checkOrder G p = true := by
  rw [characterization]; constructor
  · rintro ⟨r, s⟩; obtain ⟨p, pn, pa, eq⟩ := exists_order s
    have perm := (List.perm_ext_iff_of_nodup pn nd).mpr (fun a => iff_of_true (pa a) (all a))
    exact ⟨p, List.mem_permutations.mpr perm, (checkOrder_iff G p pa).mpr (eq ▸ s)⟩
  · rintro ⟨p, pm, ok⟩
    exact ⟨_, (checkOrder_iff G p (fun v => (List.mem_permutations.mp pm).mem_iff.mpr
      (all v))).mp ok⟩

/-- **Four-vertex shortcut obstructs a supplied orientation.** A directed chain of three
arcs with an endpoint arc needs both internal diagonals. Absence of either gives a short
negative certificate. This test alone is not a characterization for all graphs.

Source: Halldórsson–Kitaev–Pyatkin, [Def. 1, p. 7](https://arxiv.org/pdf/1501.07108v1#page=7), four-vertex specialization. -/
public theorem diagonals {G : SimpleGraph V} {r : V → V → Prop} (s :
    G.IsSemiTransitiveOrientation r) {a b c d : V}
    (ab : r a b) (bc : r b c) (cd : r c d) (ad : r a d) : r a c ∧ r b d :=
  ⟨s.2.2 ad .refl ((TransGen.single ab).tail bc) (.single cd), s.2.2 ad (.single ab)
    ((TransGen.single bc).tail cd) .refl⟩

end SimpleGraph.WordRepresentable
