/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Tournament score fibers and directed-triangle reversals

A move reverses the three games in a cyclic triangle; every intermediate matrix is a tournament
on the original labels. Longer directed cycles can be reversed using a fan of triangles. At the
end of such a script all its internal chords have their original directions.
-/
namespace TournamentInterchange
open Finset MathlibExt.GraphTheory.TournamentScoreSequenceWanted
variable {n : ℕ}

private abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

private def invert {V : Type*} [DecidableEq V] (T : V → V → Bool) (E : Finset (Sym2 V)) (x y :
    V) := if s(x, y) ∈ E then T y x else T x y

private lemma invert_tourn {T : Mat n} (h : IsTournament T) (E : Finset (Sym2 (Fin n))) :
    IsTournament (invert T E) := by
  constructor
  · intro i; simp [invert, h.1]
  · intro i j ne; have eq : (s(i, j) ∈ E) ↔ s(j, i) ∈ E := by rw [Sym2.eq_swap (a := i) (b := j)]
    by_cases m : s(i, j) ∈ E
    · simpa [invert, m, eq.mp m] using (h.2 i j ne).symm
    · simpa [invert, m, mt eq.mpr m] using h.2 i j ne

private lemma back {T : Mat n} (h : IsTournament T) {x y : Fin n} (f : T x y = true) :
    T y x = false := by
  have ne : x ≠ y := by rintro rfl; rw [h.1 x] at f; contradiction
  have d := h.2 x y ne; cases z : T y x <;> simp_all

private lemma forward {T : Mat n} (h : IsTournament T) {x y : Fin n} (ne : x ≠ y) (f :
    T x y = false) : T y x = true := by
  have d := h.2 x y ne; cases z : T y x <;> simp_all

/-- **Reverse the three comparisons of a triangle.** The triple specifies labels in cyclic
order. The transformation alone does not test the direction; the checked script interpreter
tests all three arcs before accepting a move.

Source: B. Kolesnik, R. Mitchell and T. Przybyłowski, *Coxeter interchange graphs*,
arXiv:2312.04532v3, 2024, [§1.2, pp. 2–3](https://arxiv.org/pdf/2312.04532v3#page=3); cited below as
Kolesnik–Mitchell–Przybyłowski. -/
@[expose] public def flip (T : Fin n → Fin n → Bool) (t : Fin n × Fin n × Fin n) :
    Fin n → Fin n → Bool := fun x y => if s(x, y) ∈ ({s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.2.2,
      t.1)} : Finset (Sym2 (Fin n))) then T y x else T x y

/-- **A legal directed-triangle move.** All three comparisons must go around the triangle
in the indicated order; in a loopless tournament this forces pairwise distinct vertices.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, pp. 2–3](https://arxiv.org/pdf/2312.04532v3#page=3). -/
@[expose] public def cyclic (T : Fin n → Fin n → Bool) (t : Fin n × Fin n × Fin n) : Bool :=
    T t.1 t.2.1 && T t.2.1 t.2.2 && T t.2.2 t.1

/-- **Check and replay a list of directed-triangle reversals.** Return the final labelled
matrix if all moves are cyclic at the moment they are used; at the first illegal move return
none. This checks the three arcs of each move, not whether the input matrix is a tournament.
An empty script returns its input unchanged.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3), finite walks in an interchange graph. -/
@[expose] public def replay (T : Fin n → Fin n → Bool) : List (Fin n × Fin n × Fin n) → Option
    (Fin n → Fin n → Bool)
  | [] => some T
  | t :: p => if cyclic T t then replay (flip T t) p else none

private lemma replay_append {T U W : Mat n} {p q : List (Fin n × Fin n × Fin n)} (a :
    replay T p = some U) (b : replay U q = some W) : replay T (p ++ q) = some W := by
  induction p generalizing T with
  | nil =>
    simp only [replay, Option.some.injEq] at a; subst U; exact b
  | cons t p ih =>
    simp only [replay] at a; split at a
    · rename_i h; simpa [replay, h] using ih a
    · contradiction

private lemma flip_tourn {T : Mat n} (h : IsTournament T) (t : Fin n × Fin n × Fin n) :
    IsTournament (flip T t) := invert_tourn h _

private lemma distinct {T : Mat n} (h : IsTournament T) {a b : Fin n} (arc : T a b = true) :
    a ≠ b := by
  rintro rfl; simp [h.1] at arc

private lemma cyclic_opp {T : Mat n} (h : IsTournament T) {a b c : Fin n} (legal : cyclic T
    (a, b, c)) : T a b = true ∧ T b c = true ∧ T c a = true ∧ T b a = false ∧ T c b = false ∧
      T a c = false := by
  obtain ⟨⟨ab, bc⟩, ca⟩ : (T a b = true ∧ T b c = true) ∧ T c a = true := by
    simpa [cyclic] using legal
  exact ⟨ab, bc, ca, back h ab, back h bc, back h ca⟩

private lemma score_flip {T : Mat n} (h : IsTournament T) {a b c : Fin n} (cy : cyclic T
    (a, b, c)) (v : Fin n) : score (flip T (a, b, c)) v = score T v := by
  obtain ⟨ab, bc, ca, ba, cb, ac⟩ := cyclic_opp h cy
  have u := distinct h ab; have w := distinct h bc; have z := distinct h ca
  let S : Finset (Fin n) := {a, b, c}
  let P (i : Fin n) := T v i = true; let Q (i : Fin n) := flip T (a, b, c) v i = true
  have off : (univ \ S).filter Q = (univ \ S).filter P := by
    ext i; simp only [mem_filter]; apply and_congr_right; intro m; have out := (mem_sdiff.mp m).2
    simp only [S, mem_insert, mem_singleton] at out; simp [P, Q, flip]; tauto
  have on : (S.filter Q).card = (S.filter P).card := by
    by_cases av : v = a
    · subst v
      simp [S, Q, P, flip, filter_insert, filter_singleton, h.1, ab, ca, ba, ac, u, w, w.symm,
        z.symm]
    by_cases bv : v = b
    · subst v
      simp [S, Q, P, flip, filter_insert, filter_singleton, h.1, ab, bc, ba, cb, u.symm, w, z,
        z.symm]
    by_cases cv : v = c
    · subst v
      simp [S, Q, P, flip, filter_insert, filter_singleton, h.1, bc, ca, cb, ac, u, u.symm,
        w.symm, z]
    · simp [S, Q, P, flip, av, bv, cv]
  have partition (R : Fin n → Prop) [DecidablePred R] : ((univ \ S).filter R).card +
    (S.filter R).card = (univ.filter R).card := by
    rw [← card_union_of_disjoint (Finset.disjoint_left.mpr (fun v m t => (mem_sdiff.mp
      (mem_filter.mp m).1).2 (mem_filter.mp t).1)), ← filter_union, sdiff_union_of_subset
        (subset_univ S)]
  change (univ.filter Q).card = (univ.filter P).card
  rw [← partition Q, ← partition P, off, on]

/-- **Score invariance for a replay starting from a tournament.** A cyclic triangle gives
each participating vertex one win and one loss. If the input is a tournament and replay
succeeds, the output is a tournament with the same score at every label.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3). -/
public theorem replay_scores {T U : Fin n → Fin n → Bool} (h : IsTournament T) {p : List
    (Fin n × Fin n × Fin n)} (ok : replay T p = some U) : IsTournament U ∧ ∀ v, score U v =
      score T v := by
  induction p generalizing T with
  | nil =>
    simp only [replay, Option.some.injEq] at ok; subst U; exact ⟨h, fun _ => rfl⟩
  | cons t p ih =>
    rcases t with ⟨a, b, c⟩; simp only [replay] at ok; split at ok
    · rename_i cy
      obtain ⟨g, s⟩ := ih (flip_tourn h _) ok; exact ⟨g, fun v => (s v).trans (score_flip h cy v)⟩
    · contradiction

private def arcs {V : Type*} (a : V) (p : List V) := (a :: p).zip p

private def side {V : Type*} [DecidableEq V] (a : V) (p : List V) := ((arcs a p).map
    (fun e => s(e.1, e.2))).toFinset

private lemma arcs_cons {V : Type*} (a b : V) (p : List V) : arcs a (b :: p) =
    (a, b) :: arcs b p := rfl

private lemma side_cons {V : Type*} [DecidableEq V] (a b : V) (p : List V) : side a
    (b :: p) = insert s(a, b) (side b p) := by
  simp [side, arcs_cons]

private lemma arc_ends {V : Type*} {x y a : V} {p : List V} (m : (x, y) ∈ arcs a p) :
    x ∈ a :: p ∧ y ∈ p := by
  induction p generalizing a with
  | nil => contradiction
  | cons b p ih =>
    rw [arcs_cons, List.mem_cons] at m; rcases m with eq | m
    · cases eq; simp
    · obtain ⟨h, k⟩ := ih m; exact ⟨List.mem_cons_of_mem _ h, List.mem_cons_of_mem _ k⟩

private lemma side_end {V : Type*} [DecidableEq V] {a x y : V} {p : List V} (m :
    s(x, y) ∈ side a p) : x ∈ a :: p := by
  obtain ⟨⟨u, v⟩, h, e⟩ := List.mem_map.mp (List.mem_toFinset.mp m); obtain ⟨um, vm⟩ := arc_ends h
  rcases Sym2.eq_iff.mp e with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact um
  · exact List.mem_cons_of_mem _ vm

private lemma dir_iff {V : Type*} (r : V → V → Prop) (a : V) (p : List V) :
    (a :: p).IsChain r ↔ ∀ x y, (x, y) ∈ arcs a p → r x y := by
  induction p generalizing a with
  | nil =>
    simp [arcs]
  | cons b p ih =>
    rw [List.isChain_cons_cons, ih, arcs_cons]
    simp only [List.mem_cons, Prod.mk.injEq]; constructor
    · rintro ⟨e, h⟩ x y (⟨rfl, rfl⟩ | m)
      · exact e
      · exact h _ _ m
    · intro h; exact ⟨h _ _ (Or.inl ⟨rfl, rfl⟩), fun x y m => h x y (Or.inr m)⟩

private lemma in_side {V : Type*} [DecidableEq V] {a x y : V} {p : List V} (m :
    (x, y) ∈ arcs a p) : s(x, y) ∈ side a p := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, m, rfl⟩)

private def mask {V : Type*} [DecidableEq V] (a b c : V) : Finset (Sym2 V) :=
    {s(a, b), s(b, c), s(c, a)}

private lemma chord_geometry {V : Type*} [DecidableEq V] {a b c d : V} {p : List V} (nd :
    (a :: b :: c :: d :: p).Nodup) :
    Disjoint (mask a b c) (side c (d :: (p ++ [a]))) := by
  have notb : b ∉ c :: d :: (p ++ [a]) := by
    simp only [List.mem_cons, List.mem_append]
    have := nd.notMem; have := nd.of_cons.notMem; simp_all; grind
  have notc : c ∉ d :: (p ++ [a]) := by
    simp only [List.mem_cons, List.mem_append]
    have := nd.notMem; have := nd.of_cons.of_cons.notMem; simp_all; grind
  have ac : a ≠ c := fun e => nd.notMem (by simp [e])
  have ad : a ≠ d := fun e => nd.notMem (by simp [e])
  apply disjoint_left.mpr
  intro e m h; simp only [mask, mem_insert, mem_singleton] at m; rcases m with rfl | rfl | rfl
  · exact notb (side_end (Sym2.eq_swap ▸ h : s(b, a) ∈ _))
  · exact notb (side_end h)
  · rw [side_cons] at h; rcases mem_insert.mp h with e | e
    · rcases Sym2.eq_iff.mp e with d | d
      · exact ad d.2
      · exact ac d.2
    · exact notc (side_end e)

private lemma chord_algebra {V : Type*} [DecidableEq V] (T : V → V → Bool) {a b c : V} (ab :
    a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (S : Finset (Sym2 V)) (dis : Disjoint (mask a b c) S) :
    invert (invert T (mask a b c)) (insert s(a, c) S) =
      invert T (insert s(a, b) (insert s(b, c) S)) ∧
    invert (invert T (insert s(a, c) S)) (mask a b c) =
      invert T (insert s(a, b) (insert s(b, c) S)) := by
  have ac : s(a, c) ∉ S := disjoint_left.mp dis (by simp [mask])
  have ab' : s(a, b) ∉ S := disjoint_left.mp dis (by simp [mask])
  have bc' : s(b, c) ∉ S := disjoint_left.mp dis (by simp [mask])
  have h1 : s(a, b) ≠ s(a, c) := by simp [bc, ca.symm]
  have h2 : s(b, c) ≠ s(a, c) := by simp [ab.symm, bc, ca]
  constructor <;> funext x y <;> simp only [invert, mask, mem_insert, mem_singleton, Sym2.eq_swap
    (a := y) (b := x), Sym2.eq_swap (a := c) (b := a)] <;> split_ifs <;> grind

private lemma unchanged_path {T : Mat n} {c : Fin n} {p : List (Fin n)} {S : Finset (Sym2
    (Fin n))} (dis : Disjoint S (side c p)) (h : (c :: p).IsChain (fun x y => T x y =
      true)) : (c :: p).IsChain (fun x y => invert T S x y = true) := by
  rw [dir_iff] at h ⊢
  intro x y m
  have no : s(x, y) ∉ S := fun hm => disjoint_left.mp dis hm (in_side m)
  simpa [invert, no] using h x y m

/-- **Reverse precisely the games on a cyclic listing.** The first label is explicit and
the closing arc goes from the final label back to it. A simple directed cycle has at least
three labels; the operation also defines a matrix on unchecked input.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, pp. 2–3](https://arxiv.org/pdf/2312.04532v3#page=3) for triangle interchanges; the longer-cycle construction is derived here. -/
@[expose] public def reverseCycle (T : Fin n → Fin n → Bool) (a : Fin n) (l : List (Fin n)) :
    Fin n → Fin n → Bool := fun x y => if s(x, y) ∈ ((((a :: (l ++ [a])).zip (l ++ [a])).map
      (fun e => s(e.1, e.2))).toFinset) then T y x else T x y
/-- **Compile a cycle reversal into a triangle fan.** Each chord at the first vertex
determines whether its triangle is replayed before or after the recursive suffix. The
construction reads only the current tournament, not the target of a later repair.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3); explicit cycle compiler derived here. -/
@[expose] public def triangleFan (T : Fin n → Fin n → Bool) (a b c : Fin n) : List
    (Fin n) → List (Fin n × Fin n × Fin n)
  | [] => [(a, b, c)]
  | d :: p => if T c a then (a, b, c) :: triangleFan (flip T (a, b,
    c)) a c d p else triangleFan T a c d p ++ [(a, b, c)]

/-- **A length-`k` cycle reversal uses `k−2` legal triangle reversals.** Every other game,
including every chord, has its original direction at the end. A chord that points the wrong
way initially is prepared by reversing the smaller cycle before the final triangle.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3), constructive refinement of interchange connectivity. -/
public theorem reverse_cycle_script {T : Fin n → Fin n → Bool} (h : IsTournament T) (a b c :
    Fin n) (p : List (Fin n)) (nd : (a :: b :: c :: p).Nodup) (direct : (a :: b :: c ::
      (p ++ [a])).IsChain (fun x y => T x y = true)) :
    replay T (triangleFan T a b c p) = some (reverseCycle T a (b :: c :: p)) ∧
      (triangleFan T a b c p).length = p.length + 1 := by
  induction p generalizing T b c with
  | nil =>
    have cy : cyclic T (a, b, c) := by simpa [cyclic, and_assoc] using direct
    refine ⟨?_, rfl⟩
    rw [triangleFan]
    rw [replay, ite_eq_left cy, replay]; congr 1; funext x y; simp [flip, reverseCycle, List.zip]
  | cons d p ih =>
    let R := side c (d :: (p ++ [a]))
    let F := mask a b c; let B := insert s(a, c) R; let O := insert s(a, b) (insert s(b, c) R)
    have dis : Disjoint F R := chord_geometry nd
    obtain ⟨ab, bc, rest⟩ := (List.isChain_cons_cons.mp direct).imp_right List.isChain_cons_cons.mp
    have ne₁ : a ≠ b := distinct h ab
    have ne₂ : b ≠ c := distinct h bc; have ne₃ : c ≠ a := fun e => nd.notMem (by simp [e])
    have alg := chord_algebra T ne₁ ne₂ ne₃ R dis
    have smaller : (a :: c :: d :: p).Nodup := List.Nodup.sublist (List.Sublist.cons_cons a
      (List.Sublist.cons b (List.Sublist.refl _))) nd
    have newShape (U : Mat n) : reverseCycle U a (c :: d :: p) = invert U B := by
      change invert U (side a (c :: (d :: (p ++ [a])))) = _; rw [side_cons]
    have oldShape : reverseCycle T a (b :: c :: d :: p) = invert T O := by
      change invert T (side a (b :: c :: (d :: (p ++ [a])))) = _; rw [side_cons, side_cons]
    have tr (U : Mat n) : flip U (a, b, c) = invert U F := rfl
    -- The chord decides which side of the split is already a directed cycle.
    by_cases ca : T c a = true
    · have cy : cyclic T (a, b, c) := by simp [cyclic, ab, bc, ca]
      have rem := unchanged_path dis rest; have ac' : invert T F a c = true := by
        simp [invert, F, mask, ca]
      obtain ⟨ok, len⟩ := ih (invert_tourn h F) c d smaller (List.isChain_cons_cons.mpr ⟨ac', rem⟩)
      rw [triangleFan, ite_eq_left ca, tr]
      refine ⟨?_, by simp [len]⟩
      rw [replay, ite_eq_left cy, tr, oldShape, ← alg.1, ← newShape]; exact ok
    · have ac' := forward h ne₃ (Bool.eq_false_iff.mpr ca)
      obtain ⟨ok, len⟩ := ih h c d smaller (List.isChain_cons_cons.mpr ⟨ac', rest⟩)
      rw [newShape] at ok
      have absent (e : Sym2 (Fin n)) (m : e ∈ F) : e ∉ R := disjoint_left.mp dis m
      have u : s(a, b) ∉ B := by
        simp only [B, mem_insert]
        exact not_or.mpr ⟨by simp [ne₂, ne₃.symm], absent _ (by simp [F, mask])⟩
      have v : s(b, c) ∉ B := by
        simp only [B, mem_insert]
        exact not_or.mpr ⟨by simp [ne₁.symm, ne₂, ne₃], absent _ (by simp [F, mask])⟩
      have ca' : s(c, a) ∈ B := by simp [B]
      have cy : cyclic (invert T B) (a, b, c) := by simp [cyclic, invert, u, v, ca', ab, bc, ac']
      rw [triangleFan, ite_eq_right ca]
      refine ⟨replay_append ok ?_, by simp [len]⟩
      rw [replay, ite_eq_left cy, replay, tr, oldShape, alg.2]

/-- **The directed disagreement set.** An arc belongs to this set if and only if its tail
wins the game in the first matrix and loses it in the second. For tournaments this counts
each differing unordered game exactly once, in its original direction.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.1–1.2, pp. 2–3](https://arxiv.org/pdf/2312.04532v3#page=2), labeled win vectors and interchanges; disagreement accounting derived here. -/
@[expose] public def disagreement (T U : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
    univ.filter (fun e => T e.1 e.2 = true ∧ U e.1 e.2 = false)

private lemma diff_mem {T U : Mat n} {x y : Fin n} :
    (x, y) ∈ disagreement T U ↔ T x y = true ∧ U x y = false := by
  simp [disagreement]

private lemma eq_of_empty {T U : Mat n} (h : IsTournament T) (g : IsTournament U) (empty :
    disagreement T U = ∅) : T = U := by
  have no (i j : Fin n) : ¬(T i j = true ∧ U i j = false) := by
    intro m; have := diff_mem.mpr m
    rw [empty] at this; exact notMem_empty _ this
  funext i j; by_cases ij : i = j
  · subst j; rw [h.1, g.1]
  · cases a : T i j <;> cases b : U i j <;> try rfl
    · exact (no j i ⟨forward h ij a, back g b⟩).elim
    · exact (no i j ⟨a, b⟩).elim

/-- **Local balance of the disagreement digraph.** Equality of the two labeled win totals
at a vertex is equivalent to equality of the counts of incoming and outgoing disagreements
there. Equality only after sorting the scores does not give this balance.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.1, p. 2](https://arxiv.org/pdf/2312.04532v3#page=2), the classical win vector; local cancellation of common wins. -/
public theorem balanced_iff {T U : Fin n → Fin n → Bool} (h : IsTournament T) (g :
    IsTournament U) (x : Fin n) :
    score T x = score U x ↔ (univ.filter (fun y => (x, y) ∈ disagreement T U)).card =
      (univ.filter (fun y => (y, x) ∈ disagreement T U)).card := by
  let A := univ.filter (fun y => T x y = true); let B := univ.filter (fun y => U x y = true)
  have out : univ.filter (fun y => (x, y) ∈ disagreement T U) = A \ B := by
    ext y; simp [A, B, diff_mem]
  have inn : univ.filter (fun y => (y, x) ∈ disagreement T U) = B \ A := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, A, B, diff_mem]; by_cases ne : x = y
    · subst y; simp [h.1, g.1]
    · constructor
      · rintro ⟨t, u⟩; exact ⟨forward g (Ne.symm ne) u, by simp [back h t]⟩
      · rintro ⟨u, t⟩; exact ⟨forward h ne (Bool.eq_false_iff.mpr t), back g u⟩
  rw [out, inn]
  change A.card = B.card ↔ _
  have p := card_sdiff_add_card_inter A B
  have q := card_sdiff_add_card_inter B A; rw [inter_comm B A] at q; omega

/-- **Trace incoming disagreements until a vertex repeats.** The arguments describe an
already-built simple path of directed disagreements with at least two vertices. The tracer
does not validate that initial path. On finding an earlier label,
cut off the unused suffix and return a cycle, with three explicit labels and a remaining
list. A missing predecessor or exhausted extension budget returns none.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3); constructive disagreement search. -/
@[expose] public def traceCycle? (T U : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → List
    (Fin n) → Option (Fin n × Fin n × Fin n × List (Fin n))
  | k, x, y, l => do
    let z ← (List.finRange n).find? (fun z => T z x && !U z x)
    if z ∈ x :: y :: l then return (z, x, y, l.take (l.idxOf z))
    else match k with
    | 0 => none
    | k + 1 => traceCycle? T U k z x (y :: l)

/-- **Find a simple directed disagreement cycle.** Select a differing game in its original
winning direction and follow incoming differing games. With equal labeled scores and a
nonempty difference, every vertex reached has a predecessor and a cycle must be found.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3); constructive disagreement decomposition. -/
@[expose] public def cycle? (T U : Fin n → Fin n → Bool) : Option (Fin n × Fin n × Fin n × List
    (Fin n)) := do
  let e ← ((List.finRange n).flatMap (fun x => (List.finRange n).map (Prod.mk x))).find?
    (fun e => T e.1 e.2 && !U e.1 e.2)
  traceCycle? T U n e.1 e.2 []

private lemma find_hit {α : Type*} (l : List α) (p : α → Bool) {x : α} (m : x ∈ l) (yes : p x) :
    ∃ z, l.find? p = some z ∧ p z = true := by
  cases e : l.find? p with
  | none =>
    have no := List.find?_eq_none.mp e x m; simp_all
  | some z => exact ⟨z, rfl, List.find?_some e⟩

private lemma find_cycle {T U : Mat n} (h : IsTournament T) (g : IsTournament U) (same :
    ∀ x, score T x = score U x) (live : (disagreement T U).Nonempty) :
    ∃ a b c p, cycle? T U = some (a, b, c, p) ∧ (a :: b :: c :: p).Nodup ∧
      (a :: b :: c :: (p ++ [a])).IsChain (fun x y => (x, y) ∈ disagreement T U) := by
  let r (x y : Fin n) := (x, y) ∈ disagreement T U
  have pred {x y : Fin n} (xy : r x y) : ∃ z, r z x := by
    have num := (balanced_iff h g x).mp (same x)
    have pos : 0 < (univ.filter (fun z => (x, z) ∈ disagreement T U)).card :=
      card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, xy⟩⟩
    rw [num] at pos; obtain ⟨z, m⟩ := card_pos.mp pos; exact ⟨z, (mem_filter.mp m).2⟩
  have grow (k : ℕ) (x y : Fin n) (l : List (Fin n)) (nd : (x :: y :: l).Nodup) (ch :
    (x :: y :: l).IsChain r) (cap : n ≤ k + (x :: y :: l).length) : ∃ a b c p,
      traceCycle? T U k x y l = some (a, b, c, p) ∧ (a :: b :: c :: p).Nodup ∧
        (a :: b :: c :: (p ++ [a])).IsChain r := by
    induction k generalizing x y l with | zero => ?_ | succ k ih => ?_
    all_goals
      -- Extend at the front. A repeated predecessor closes a simple cycle.
      obtain ⟨xy, _⟩ := List.isChain_cons_cons.mp ch; obtain ⟨v, vx⟩ := pred xy
      obtain ⟨z, found, bool⟩ := find_hit (List.finRange n) (fun z => T z x && !U z x)
        (List.mem_finRange v) (by simpa using diff_mem.mp vx)
      have zx : r z x := diff_mem.mpr (by simpa using bool)
      by_cases seen : z ∈ x :: y :: l
      · have nx := distinct h (diff_mem.mp zx).1; have ny : z ≠ y := by
          rintro rfl
          have p := back h (diff_mem.mp xy).1
          exact Bool.noConfusion (p.symm.trans (diff_mem.mp zx).1)
        have ml : z ∈ l := by simpa [nx, ny] using seen
        obtain ⟨p, t, rfl⟩ := List.mem_iff_append.mp ml
        have part : ((x :: y :: p) ++ z :: t).Nodup := nd
        have out := (List.nodup_append'.mp part).2.2; have before := (List.nodup_append'.mp part).1
        have cut : z ∉ p := fun m => List.disjoint_left.mp out (by simp [m]) List.mem_cons_self
        have eq : (p ++ z :: t).take ((p ++ z :: t).idxOf z) = p := by
          rw [List.idxOf_append_of_notMem cut]; simp
        refine ⟨z, x, y, p, by rw [traceCycle?, found]; simp [eq], List.nodup_cons.mpr
          ⟨fun m => List.disjoint_left.mp out m List.mem_cons_self, before⟩,
            List.isChain_cons_cons.mpr ⟨zx, ?_⟩⟩
        have chain : ((x :: y :: p) ++ z :: t).IsChain r := ch
        exact (List.isChain_split.mp chain).1
      · have extra := List.nodup_cons.mpr ⟨seen, nd⟩
        have bound := extra.length_le_card; rw [Fintype.card_fin] at bound
        first
        | solve | simp only [List.length_cons] at cap bound; omega
        | simp only [List.mem_cons] at seen
          rw [traceCycle?, found]
          simpa [seen] using ih z x (y :: l) extra (List.isChain_cons_cons.mpr ⟨zx, ch⟩)
            (by simp only [List.length_cons] at cap ⊢; omega)
  obtain ⟨⟨i, j⟩, m⟩ := live
  let pairs := (List.finRange n).flatMap (fun x => (List.finRange n).map (Prod.mk x))
  have mem : (i, j) ∈ pairs := List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j,
    List.mem_finRange _, rfl⟩⟩
  obtain ⟨⟨x, y⟩, found, hit⟩ := find_hit pairs (fun e => T e.1 e.2 && !U e.1 e.2) mem
    (by simpa using diff_mem.mp m)
  have arc : r x y := diff_mem.mpr (by simpa using hit); have ne := distinct h (diff_mem.mp arc).1
  obtain ⟨a, b, c, p, eq, nd, ch⟩ := grow n x y [] (by simp [ne]) (by simpa [r] using
    arc) (by omega)
  exact ⟨a, b, c, p, by simpa [cycle?, pairs] using
    (show (pairs.find? (fun e => T e.1 e.2 && !U e.1 e.2)).bind
      (fun e => traceCycle? T U n e.1 e.2 []) = some (a, b, c, p) by rw [found]; exact eq), nd, ch⟩

private lemma flipped_diff {T U : Mat n} (h : IsTournament T) (g : IsTournament U) {a : Fin n}
    {p : List (Fin n)} (good : (a :: (p ++ [a])).IsChain (fun x y => (x, y) ∈ disagreement T U)) :
    disagreement (reverseCycle T a p) U = disagreement T U \ (arcs a (p ++ [a])).toFinset := by
  let L := arcs a (p ++ [a]); let S := side a (p ++ [a]); have d := (dir_iff ..).mp good
  have has {x y : Fin n} : s(x, y) ∈ S ↔ (x, y) ∈ L ∨ (y, x) ∈ L := by
    constructor
    · intro m
      obtain ⟨⟨i, j⟩, ij, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
      rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ij
      · exact Or.inr ij
    · rintro (m | m)
      · exact in_side m
      · rw [Sym2.eq_swap]; exact in_side m
  ext ⟨x, y⟩
  rw [diff_mem, mem_sdiff, diff_mem, List.mem_toFinset]
  change (invert T S x y = true ∧ U x y = false) ↔ (T x y = true ∧ U x y = false) ∧ (x, y) ∉ L
  by_cases e : s(x, y) ∈ S
  · rw [invert, ite_eq_left e]; rcases has.mp e with f | b
    · have ⟨tf, uf⟩ := diff_mem.mp (d x y f); simp [back h tf, f]
    · have ⟨tb, ub⟩ := diff_mem.mp (d y x b); have fo := forward g (distinct h tb) ub; simp [fo]
  · have not := fun (m : (x, y) ∈ L) => e (has.mpr (Or.inl m))
    simp only [invert, e, ite_false]; tauto

private lemma key_card {V : Type*} [DecidableEq V] (a z : V) (p : List V) (nd : (a :: p).Nodup) :
    (arcs a (p ++ [z])).toFinset.card = p.length + 1 := by
  have project (x : V) (t : List V) : (arcs x (t ++ [z])).map Prod.fst = x :: t := by
    induction t generalizing x with
    | nil => rfl
    | cons b t ih =>
      change x :: (arcs b (t ++ [z])).map Prod.fst = _; rw [ih]
  have unique := List.Nodup.of_map Prod.fst ((project a p).symm ▸ nd : ((arcs a
    (p ++ [z])).map Prod.fst).Nodup)
  rw [List.toFinset_card_of_nodup unique]
  have len := congrArg List.length (project a p); simpa using len

/-- **Repair disagreements by whole directed cycles.** Each round finds one such cycle,
compiles it to legal triangle reversals, and recurses on the updated tournament. Fuel counts
cycle rounds, not triangles. An empty script already solves an identical input pair.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3), constructive refinement for labeled tournaments. -/
@[expose] public def repair (U : Fin n → Fin n → Bool) : ℕ → (Fin n → Fin n → Bool) → Option
    (List (Fin n × Fin n × Fin n))
  | 0, T => if T = U then some [] else none
  | k + 1, T => if T = U then some [] else do
    let (a, b, c, p) ← cycle? T U
    let q ← repair U k (reverseCycle T a (b :: c :: p))
    return triangleFan T a b c p ++ q

/-- **Construct a triangle script between two labeled tournaments.** On tournament inputs,
reject unequal labeled scores and otherwise return a script, using the initial number of
differing games as a round budget. The function does not test the tournament axioms:
equal row sums alone do not guarantee it returns a script for arbitrary Boolean matrices.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, pp. 2–3](https://arxiv.org/pdf/2312.04532v3#page=3), algorithmic form of connectivity. -/
@[expose] public def solve? (T U : Fin n → Fin n → Bool) : Option (List
    (Fin n × Fin n × Fin n)) := if ∀ v, score T v =
      score U v then repair U (disagreement T U).card T else none

private lemma repair_spec {T U : Mat n} (h : IsTournament T) (g : IsTournament U) (same :
    ∀ v, score T v = score U v) (k : ℕ) (cap : (disagreement T U).card ≤ k) :
    ∃ p c, repair U k T = some p ∧ replay T p = some U ∧ p.length + 2 * c =
      (disagreement T U).card ∧ (c = 0 ↔ T = U) := by
  induction k using Nat.strong_induction_on generalizing T with | ind k ih => ?_
  by_cases empty : disagreement T U = ∅
  · have e := eq_of_empty h g empty
    exact ⟨[], 0, by cases k <;> simp [repair, e], by simp [replay, e], by simp [empty],
      by simp [e]⟩
  · obtain ⟨a, b, c, p, found, nd, d⟩ := find_cycle h g same (nonempty_iff_ne_empty.mpr empty)
    let l := b :: c :: p; let D := reverseCycle T a l; let A := (arcs a (l ++ [a])).toFinset
    let q := triangleFan T a b c p
    obtain ⟨ok, len⟩ := reverse_cycle_script h a b c p nd (d.imp (fun _ _ m => (diff_mem.mp m).1))
    change q.length = p.length + 1 at len
    have ⟨hd, scores⟩ := replay_scores h ok
    have smaller : disagreement D U = disagreement T U \ A := flipped_diff h g d
    have subset : A ⊆ disagreement T U := by
      rintro ⟨x, y⟩ m; exact (dir_iff ..).mp d x y (List.mem_toFinset.mp m)
    have size : A.card = p.length + 3 := by simpa [A, l] using key_card a a l nd
    -- This entire cycle is repaired permanently; its fan uses two fewer moves.
    have balance := card_sdiff_add_card_eq_card subset; rw [← smaller, size] at balance
    have ne : T ≠ U := by rintro rfl; exact empty (by ext e; simp [disagreement])
    cases k with
    | zero => omega
    | succ j =>
      obtain ⟨v, cnt, run, ok', len', _⟩ := ih j (by omega) (T :=
        D) hd (fun v => (scores v).trans (same v)) (by omega)
      refine ⟨q ++ v, cnt + 1, ?_, replay_append ok ok', ?_, by simp [ne]⟩
      · rw [repair, ite_eq_right ne, found]
        change (repair U j D).bind _ = _
        rw [run]; rfl
      · rw [List.length_append]; omega

/-- **Bounded triangle-reversal certificate for equal labeled scores.** Let `m` count games
oriented differently. There is a legal replay of length `m−2c`, where `c` is the number of
directed simple cycles removed in repairing the differences. In particular `c≥1` when the
matrices differ. This is a length certificate, not a claim of shortest distance.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3), connectivity; constructive bound obtained by cycle splitting. -/
public theorem bounded_script {T U : Fin n → Fin n → Bool} (h : IsTournament T) (g :
    IsTournament U) (same : ∀ v, score T v = score U v) :
    ∃ p c, solve? T U = some p ∧ replay T p = some U ∧ p.length + 2 * c =
      (disagreement T U).card ∧ (c = 0 ↔ T = U) := by
  rw [solve?, ite_eq_left same]; exact repair_spec h g same _ le_rfl

/-- **Triangle-reversal connectivity of a tournament score fiber.** Two tournaments on the
same finite labeled players are linked by directed-triangle reversals if and only if their
outdegree functions agree at each label. Intermediate tournaments preserve these scores.

Source: R. A. Brualdi and Q. Li, *The interchange graph of tournaments with the same score
vector*, in *Progress in graph theory* (Waterloo, Ont., 1982), Academic Press, Toronto, 1984,
pp. 129–151 (not read; unverified); Kolesnik–Mitchell–Przybyłowski,
[§1.2, pp. 2–3](https://arxiv.org/pdf/2312.04532v3#page=3), connectivity of the interchange graph. -/
public theorem score_iff_script {T U : Fin n → Fin n → Bool} (h : IsTournament T) (g :
    IsTournament U) :
    (∀ v, score T v = score U v) ↔ ∃ p, replay T p = some U := by
  constructor
  · intro s; obtain ⟨p, _, _, ok, _, _⟩ := bounded_script h g s; exact ⟨p, ok⟩
  · rintro ⟨p, ok⟩ v; exact ((replay_scores h ok).2 v).symm

private def inside (T : Mat n) (S : Finset (Fin n)) (x y : Fin n) :=
    if x ∈ S ∧ y ∈ S then T y x else T x y

private lemma inside_twice (T : Mat n) (S : Finset (Fin n)) : inside (inside T S) S = T := by
  funext x y; by_cases a : x ∈ S <;> by_cases b : y ∈ S <;> simp [inside, a, b]

private lemma inside_triple (T : Mat n) (a b c : Fin n) : flip T (a, b, c) = inside T {a, b, c} :=
    by
  funext x y; by_cases eq : x = y
  · subst y; simp [flip, inside]
  simp only [flip, inside, mem_insert, mem_singleton, Sym2.eq_iff]; split_ifs <;> grind

private lemma order_triad {T : Mat n} (h : IsTournament T) {S : Finset (Fin n)} :
    IsCircularTriad T S ↔ ∃ a b c, S = {a, b, c} ∧ cyclic T (a, b, c) = true := by
  constructor
  · rintro ⟨size, win⟩; obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp size
    have u := win a (by simp); have v := win b (by simp); have w := win c (by simp)
    have db := h.2 a b ab; have dc := h.2 b c bc; have da := h.2 c a ac.symm
    by_cases p : T a b = true
    · refine ⟨a, b, c, rfl, ?_⟩
      cases q : T b c <;> cases r : T c a <;> simp_all [cyclic, filter_insert, filter_singleton,
        h.1]
    · refine ⟨a, c, b, by ext; simp; tauto, ?_⟩
      cases q : T b c <;> cases r : T c a <;> simp_all [cyclic, filter_insert, filter_singleton,
        h.1]
  · rintro ⟨a, b, c, rfl, cy⟩
    obtain ⟨ab, bc, ca, ba, cb, ac⟩ := cyclic_opp h cy
    have x := distinct h ab; have y := distinct h bc; have z := distinct h ca
    constructor
    · simp [x, z.symm, y]
    · intro i m
      simp only [mem_insert, mem_singleton] at m
      rcases m with rfl | rfl | rfl <;> simp [filter_insert, filter_singleton, h.1, ab, bc, ca,
        ba, cb, ac]

private lemma turn_back {T : Mat n} (h : IsTournament T) {a b c : Fin n} (cy : cyclic T
    (a, b, c)) : cyclic (flip T (a, b, c)) (a, c, b) = true ∧ flip (flip T (a, b, c)) (a, c, b) =
      T := by
  obtain ⟨ab, bc, ca, _, _, _⟩ := cyclic_opp h cy
  have eq : ({a, c, b} : Finset (Fin n)) = {a, b, c} := by
    ext; simp; tauto
  rw [inside_triple, inside_triple, eq]
  exact ⟨by simp [cyclic, inside, ca, bc, ab], inside_twice ..⟩

private lemma move_ne {T : Mat n} (h : IsTournament T) {a b c : Fin n} (cy : cyclic T
    (a, b, c)) : flip T (a, b, c) ≠ T := by
  obtain ⟨ab, _, _, ba, _, _⟩ := cyclic_opp h cy
  intro eq; have value := congrFun (congrFun eq a) b; simp [flip, ab, ba] at value

/-- **Labeled realizations of a tournament score vector.** The vertices of the interchange
graph are actual tournament matrices on the given players, not isomorphism classes.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, pp. 2–3](https://arxiv.org/pdf/2312.04532v3#page=3). -/
@[expose] public def Fiber (s : Fin n → ℕ) := {T :
    Fin n → Fin n → Bool // IsTournament T ∧ ∀ i, score T i = s i}

/-- **The tournament interchange graph.** Its undirected edges are exactly the changes of
one cyclic triple. Reversing the same triangle in the opposite order undoes a move.

Source: R. A. Brualdi and Q. Li, *The interchange graph of tournaments with the same score
vector*, in *Progress in graph theory* (Waterloo, Ont., 1982), Academic Press, Toronto, 1984,
pp. 129–151 (not read; unverified); Kolesnik–Mitchell–Przybyłowski,
[§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3). -/
public def graph (s : Fin n → ℕ) : SimpleGraph (Fiber s) where
  Adj T U := ∃ t, cyclic T.val t = true ∧ flip T.val t = U.val
  symm := ⟨by
    rintro T U ⟨⟨a, b, c⟩, cy, eq⟩
    obtain ⟨l, r⟩ := turn_back T.prop.1 cy
    exact ⟨(a, c, b), eq ▸ l, eq ▸ r⟩⟩
  loopless := ⟨by rintro T ⟨⟨a, b, c⟩, cy, eq⟩; exact (move_ne T.prop.1 cy) eq⟩

/-- **Adjacency means a single legal interchange.** The cyclic triple is ordered, but the
vertices being compared are whole labeled tournament matrices, so the choice of a starting
label on that triple does not create multiple graph edges.

Source: Kolesnik–Mitchell–Przybyłowski, [§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3). -/
public theorem graph_adj_iff {s : Fin n → ℕ} (T U : Fiber s) :
    (graph s).Adj T U ↔ ∃ t, cyclic T.val t = true ∧ flip T.val t = U.val := Iff.rfl

/-- **Each nonempty score fiber is connected.** Any two realizations of the same fixed
score function lie in the same component. This pairwise formulation is vacuous for
unrealizable vectors and does not postulate their realizability.

Source: R. A. Brualdi and Q. Li, *The interchange graph of tournaments with the same score
vector*, in *Progress in graph theory* (Waterloo, Ont., 1982), Academic Press, Toronto, 1984,
pp. 129–151 (not read; unverified); Kolesnik–Mitchell–Przybyłowski,
[§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3). -/
public theorem fiber_preconnected (s : Fin n → ℕ) : (graph s).Preconnected := by
  intro T U
  obtain ⟨p, ok⟩ := (score_iff_script T.prop.1 U.prop.1).mp (fun v => (T.prop.2 v).trans
    (U.prop.2 v).symm)
  induction p generalizing T with
  | nil =>
    have eq : T.val = U.val := Option.some.inj ok
    exact (Subtype.ext eq : T = U) ▸ SimpleGraph.Reachable.refl _
  | cons t p ih =>
    rcases t with ⟨a, b, c⟩; rw [replay] at ok; split at ok
    · rename_i cy
      let W : Fiber s := ⟨_, flip_tourn T.prop.1 (a, b, c), fun v =>
        (score_flip T.prop.1 cy v).trans (T.prop.2 v)⟩
      exact (show (graph s).Adj T W from ⟨(a, b, c), cy, rfl⟩).reachable.trans (ih W ok)
    · contradiction

private lemma changed_rows {T : Mat n} (h : IsTournament T) {a b c x : Fin n} (legal : cyclic T
    (a, b, c)) : (∃ y, flip T (a, b, c) x y ≠ T x y) ↔ x ∈ ({a, b, c} : Finset (Fin n)) := by
  obtain ⟨ab, bc, ca, ba, cb, ac⟩ := cyclic_opp h legal; rw [inside_triple]; constructor
  · rintro ⟨y, d⟩; by_contra no; simp [inside, no] at d
  · simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl)
    · exact ⟨b, by simp [inside, ba, ab]⟩
    · exact ⟨c, by simp [inside, cb, bc]⟩
    · exact ⟨a, by simp [inside, ac, ca]⟩

/-- **Degree of every realization in its score fiber.** The number of distinct neighbors is
the number of cyclic three-element subsets: all triples except those with a unique winner
against the other two. In particular the interchange graph is regular, with a degree given
by the labeled scores alone.

Source: J. W. Moon, *Topics on tournaments*, Holt, Rinehart and Winston, New York, 1968 (not read;
unverified), for the regularity; Kolesnik–Mitchell–Przybyłowski,
[§1.2, p. 3](https://arxiv.org/pdf/2312.04532v3#page=3), regularity and the count of non-cyclic
triples. -/
public theorem fiber_degree (s : Fin n → ℕ) (T : Fiber s) :
    ((graph s).neighborSet T).ncard = n.choose 3 - ∑ v, (s v).choose 2 := by
  classical
  let A := (univ.powersetCard 3).filter (IsCircularTriad T.val)
  have tri {S : Finset (Fin n)} : S ∈ A ↔ IsCircularTriad T.val S := by
    simp only [A, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨And.right, fun c => ⟨c.1, c⟩⟩
  let mk (S : ↥A) : (graph s).neighborSet T := by
    let V := inside T.val S.val
    have adj : ∃ t, cyclic T.val t = true ∧ flip T.val t = V := by
      obtain ⟨a, b, c, eq, leg⟩ := (order_triad T.prop.1).mp (tri.mp S.prop)
      exact ⟨(a, b, c), leg, by rw [inside_triple, ← eq]⟩
    have hs : IsTournament V ∧ ∀ i, score V i = s i := by
      obtain ⟨⟨a, b, c⟩, leg, new⟩ := adj; rw [← new]
      exact ⟨flip_tourn T.prop.1 _, fun i => (score_flip T.prop.1 leg i).trans (T.prop.2 i)⟩
    exact ⟨⟨V, hs⟩, adj⟩
  have mv (S : ↥A) : (mk S).val.val = inside T.val S.val := by rfl
  have det (S : ↥A) (v : Fin n) : v ∈ S.val ↔ ∃ j, (mk S).val.val v j ≠ T.val v j := by
    obtain ⟨a, b, c, eq, leg⟩ := (order_triad T.prop.1).mp (tri.mp S.prop)
    rw [mv, eq, ← inside_triple]; exact (changed_rows T.prop.1 leg).symm
  have inj : Function.Injective mk := by intro x y e; apply Subtype.ext; ext v; rw [det, det, e]
  have onto : Function.Surjective mk := by
    rintro ⟨V, ⟨⟨a, b, c⟩, leg, eq⟩⟩
    let z : ↥A := ⟨{a, b, c}, tri.mpr ((order_triad T.prop.1).mpr ⟨_, _, _, rfl, leg⟩)⟩
    refine ⟨z, Subtype.ext (Subtype.ext ?_)⟩
    rw [mv]; exact (inside_triple T.val a b c).symm.trans eq
  have sz := Nat.card_congr (Equiv.ofBijective mk ⟨inj, onto⟩)
  rw [Nat.card_coe_set_eq] at sz
  rw [← sz, Nat.card_eq_fintype_card, Fintype.card_coe]
  simpa only [T.prop.2] using card_circularTriads n T.val T.prop.1

end TournamentInterchange
