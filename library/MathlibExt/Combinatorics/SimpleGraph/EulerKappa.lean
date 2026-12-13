/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.CutRank
public import MathlibExt.Combinatorics.EndpointMapMultigraph
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic

/-!
# Kotzig transformations of undirected Euler circuits

Each edge has a name and two ends. A direction bit chooses which end to leave, even on a
loop. Thus reversing an edge never identifies two parallel edges. A circuit has an explicit
base point; we distinguish changing its presentation from reversing a proper closed segment.

`proper_transitive` is Kotzig’s theorem, `circuit_kappa` identifies one move on the actual
circuit with local complementation, and `orbit_iff` gives both directions of the orbit
statement. `applyTurn` and `replay` validate finite certificates on directed edge lists.
-/
namespace SimpleGraph.EulerKappa
open Function Relation
variable {V E : Type*}

/-- **Named edges with two incident ends.** Both ends may be the same vertex. Distinct edge
names remain distinct when their two endpoints coincide as unordered pairs.

Source: Lorenzo Traldi, [*Interlacement in 4-regular graphs: a new approach using nonsymmetric matrices*, §1, pp. 1–2](https://arxiv.org/pdf/1204.0482v3#page=1), half-edge conventions. -/
public abbrev Ends (V E : Type*) := E → Bool → V

variable (F : Ends V E)
private abbrev Arc (E : Type*) := E × Bool
private def src (d : Arc E) := F d.1 d.2
private def dst (d : Arc E) := F d.1 (!d.2)
private def opp (d : Arc E) : Arc E := (d.1,!d.2)
private lemma rev_src (d : Arc E) : src F (opp d) = dst F d := rfl
private lemma rev_dst (d : Arc E) : dst F (opp d) = src F d := by simp [src, dst, opp]
private lemma opp_opp (d : Arc E) : opp (opp d) = d := by simp [opp]

/-- **Walking a specified list of directed edge occurrences.** Every head matches the
next tail. The empty list walks from any vertex to itself. The list records the direction
as well as the edge name; in particular this works for loops.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for traversals by half-edges. -/
@[expose] public def Walk (F : Ends V E) (x : V) : List (E × Bool) → V → Prop
  | [], y => x = y
  | d :: l, y => x = F d.1 d.2 ∧ Walk F (F d.1 (!d.2)) l y

/-- **Reverse traversal of a segment.** Reverse the order of the occurrences and their
individual direction bits, without changing the edge names.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), definition of the κ-transform. -/
@[expose] public def back (l : List (E × Bool)) := l.reverse.map fun d => (d.1,!d.2)

private lemma back_app (l k : List (Arc E)) : back (l ++ k) = back k ++ back l := by simp [back]
private lemma back_cons (d : Arc E) (l) : back (d :: l) = back l ++ [opp d] := by simp [back, opp]
private lemma back_back (l : List (Arc E)) : back (back l) = l := by
  induction l with | nil => rfl | cons d l ih => rw [back_cons, back_app, ih]; simp [back, opp]
private lemma back_ids (l : List (Arc E)) : ((back l).map Prod.fst).Perm (l.map Prod.fst) := by
  simp only [back, List.map_map, List.map_reverse]; exact (l.map Prod.fst).reverse_perm

private lemma walk_split {x y : V} (a : List (Arc E)) (b) :
    Walk F x (a ++ b) y ↔ ∃ z, Walk F x a z ∧ Walk F z b y := by
  induction a generalizing x with
  | nil => simp [Walk]
  | cons d a ih => simp only [List.cons_append, Walk, ih]; aesop
private lemma walk_join {x y z : V} {a b} (p : Walk F x a y) (q : Walk F y b z) :
    Walk F x (a ++ b) z := (walk_split F a b).mpr ⟨y, p, q⟩
private lemma one (d : Arc E) : Walk F (src F d) [d] (dst F d) := ⟨rfl, rfl⟩
private lemma walk_back {x y : V} {l} (p : Walk F x l y) : Walk F y (back l) x := by
  induction l generalizing x with
  | nil => exact p.symm
  | cons d l ih =>
    obtain ⟨rfl, q⟩ := p; rw [back_cons]
    exact walk_join F (ih q) (show Walk F (dst F d) [opp d] (src F d) from
      ⟨rfl, by simp [Walk, opp, src]⟩)
private lemma endpoint {x y z : V} {l} (p : Walk F x l y) (q : Walk F x l z) : y = z := by
  induction l generalizing x with | nil => exact p.symm.trans q | cons d l ih => exact ih p.2 q.2

/-- **Occurrence of a vertex along a traversal.** The split is at an actual boundary
between successive edges; it may be before the first or after the last edge.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for the visits of an Euler circuit. -/
public def Visits (x : V) (l : List (E × Bool)) (y v : V) :=
  ∃ a b, l = a ++ b ∧ Walk F x a v ∧ Walk F v b y
private lemma first {x y : V} {l} (p : Walk F x l y) : Visits F x l y x := ⟨[], l, rfl, rfl, p⟩
private lemma visit_mem {x y : V} {l : List (Arc E)} (p : Walk F x l y) {d : Arc E} (mem : d ∈ l) :
    Visits F x l y (src F d) ∧ Visits F x l y (dst F d) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem mem
  obtain ⟨z, h, q⟩ := (walk_split F a _).mp p; obtain ⟨rfl, tail⟩ := q
  exact ⟨⟨a, d :: b, rfl, h, ⟨rfl, tail⟩⟩, ⟨a ++ [d], b, by simp, walk_join F h (one F d), tail⟩⟩
private lemma same_id {d e : Arc E} (eq : d.1 = e.1) : d = e ∨ d = opp e := by
  rcases d with ⟨k, a⟩; rcases e with ⟨j, b⟩; dsimp at eq; subst j
  cases a <;> cases b <;> simp [opp]
private lemma visit_id {x y : V} {l : List (Arc E)} (p : Walk F x l y) (d : Arc E)
    (mem : d.1 ∈ l.map Prod.fst) : Visits F x l y (src F d) ∧ Visits F x l y (dst F d) := by
  obtain ⟨e, em, eq⟩ := List.mem_map.mp mem
  rcases same_id eq.symm with rfl | rfl
  · exact visit_mem F p em
  · simpa [rev_src, rev_dst] using (visit_mem F p em).symm

/-- **Reversal at a repeated vertex in a linear traversal.** The common prefix and suffix
stay fixed and the intervening closed subwalk is traversed backward. On a four-valent Euler
circuit a nonempty proper segment has exactly the two visits required for a κ-transform;
reversing the whole list only changes its presentation.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for Kotzig transformations. -/
public inductive Turn (F : Ends V E) : List (E × Bool) → List (E × Bool) → Prop where
  /-- **Turn a closed middle segment around.** Either end of the segment is the same vertex.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2). -/
  | segment (a m b : List (E × Bool)) (v : V) (closed : Walk F v m v) :
      Turn F (a ++ m ++ b) (a ++ back m ++ b)

private abbrev Turns (F : Ends V E) := ReflTransGen (Turn F)
private lemma context {a b : List (Arc E)} (t : Turns F a b) (l r : List (Arc E)) :
    Turns F (l ++ a ++ r) (l ++ b ++ r) := by
  induction t with
  | refl => exact .refl
  | tail _ m ih => cases m with
    | segment u v w x closed =>
      apply ih.tail; simpa [List.append_assoc] using Turn.segment (l ++ u) v (w ++ r) x closed

private lemma turn_ids {l k} (t : Turn F l k) : (l.map Prod.fst).Perm (k.map Prod.fst) := by
  cases t with | segment a m b _ _ =>
    simp only [List.map_append]; exact ((back_ids m).symm.append_left _).append_right _
private lemma turn_walk {l k} (t : Turn F l k) {x y} (p : Walk F x l y) : Walk F x k y := by
  cases t with | segment a m b v closed =>
    obtain ⟨u, pre, tail⟩ := (walk_split F a _).mp
      (show Walk F x (a ++ (m ++ b)) y by simpa [List.append_assoc] using p)
    obtain ⟨z, mid, post⟩ := (walk_split F m b).mp tail
    by_cases nil : m = []
    · subst m; simpa [back] using p
    · have eq : u = v := by
        cases m with | nil => contradiction | cons d l => exact mid.1.trans closed.1.symm
      subst u; have eq := endpoint F mid closed; subst z
      exact walk_join F (walk_join F pre (walk_back F closed)) post

-- To align a forward edge hidden behind a closed prefix, the two residual pieces must
-- meet: the target suffix uses their union in one walk. The shared visit permits two
-- reversals that bring the selected named edge to the front in the desired direction.
private lemma meets {s w t : V} {a b r : List (Arc E)} (pa : Walk F s a s) (pb : Walk F w b t)
    (pr : Walk F w r t) (na : a ≠ []) (perm : ((a ++ b).map Prod.fst).Perm (r.map Prod.fst)) :
    ∃ z, Visits F s a s z ∧ Visits F w b t z := by
  classical
  by_contra! disjoint
  have all {x y} {l : List (Arc E)} (q : Walk F x l y) (start : Visits F w b t x)
      (sub : ∀ d ∈ l, d.1 ∈ (a ++ b).map Prod.fst) : ∀ d ∈ l, Visits F w b t (src F d) := by
    induction l generalizing x with
    | nil => simp
    | cons d l ih =>
      have source : Visits F w b t (src F d) := (show x = src F d from q.1) ▸ start
      have m := sub d (List.mem_cons_self ..); rw [List.map_append, List.mem_append] at m
      have dest : Visits F w b t (dst F d) := m.elim
        (fun h => (disjoint _ (visit_id F pa d h).1 source).elim) (fun h => (visit_id F pb d h).2)
      intro e em; rcases List.mem_cons.mp em with rfl | em
      · exact source
      · exact ih q.2 dest (fun d h => sub d (List.mem_cons_of_mem _ h)) e em
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil na
  have mem : d.1 ∈ r.map Prod.fst := perm.subset (by simp)
  obtain ⟨e, em, eq⟩ := List.mem_map.mp mem
  have vis := all pr (first F pb)
    (fun k km => perm.symm.subset (List.mem_map.mpr ⟨k, km, rfl⟩)) e em
  exact disjoint _ (visit_id F pa e (by simp [eq])).1 vis

private lemma backward_first (e : Arc E) {a b : List (Arc E)} (pa : Walk F (src F e) a (dst F e)) :
    Turns F (a ++ opp e :: b) (e :: (back a ++ b)) := by
  have close := walk_join F pa (show Walk F (dst F e) [opp e] (src F e) from
    ⟨rfl, by simp [Walk, opp, src]⟩)
  have tr := Turn.segment [] (a ++ [opp e]) b (src F e) close
  exact .single (by simpa [back_app, back, opp, List.append_assoc] using tr)

private lemma forward_first (e : Arc E) {s z t : V} {a₁ a₂ b₁ b₂ : List (Arc E)}
    (p₁ : Walk F s a₁ z) (p₂ : Walk F z a₂ s) (q₁ : Walk F (dst F e) b₁ z)
    (_q₂ : Walk F z b₂ t) (se : s = src F e) :
    Turns F ((a₁ ++ a₂) ++ e :: (b₁ ++ b₂)) (e :: (b₁ ++ back a₁ ++ back a₂ ++ b₂)) := by
  subst s
  have cl := walk_join F p₂ (show Walk F (src F e) (e :: b₁) z from ⟨rfl, q₁⟩)
  have firstTurn := Turn.segment a₁ (a₂ ++ e :: b₁) b₂ z cl
  have cl' := walk_join F p₁ (walk_join F (walk_back F q₁)
    (show Walk F (dst F e) [opp e] (src F e) from
    ⟨rfl, by simp [Walk, opp, src]⟩))
  have secondTurn := Turn.segment [] (a₁ ++ (back b₁ ++ [opp e])) (back a₂ ++ b₂) (src F e) cl'
  apply ReflTransGen.trans (ReflTransGen.single (b := a₁ ++ back b₁ ++ [opp e] ++ back a₂ ++ b₂) ?_)
    (ReflTransGen.single ?_)
  · simpa only [back_app, back_cons, List.append_assoc, List.cons_append, List.nil_append]
      using firstTurn
  · simpa only [back_app, back_cons, back_back, opp_opp,
      show back ([] : List (Arc E)) = [] from rfl,
      List.append_assoc, List.cons_append, List.nil_append] using secondTurn

private lemma align {s t : V} {l : List (Arc E)} (e : Arc E) (r : List (Arc E)) (pl : Walk F s l t)
    (pt : Walk F s (e :: r) t) (eq : (l.map Prod.fst).Perm ((e :: r).map Prod.fst)) :
    ∃ u, Turns F l (e :: u) := by
  have mem := eq.symm.subset (List.mem_cons_self (a := e.1) (l := r.map Prod.fst))
  obtain ⟨d, dm, ed⟩ := List.mem_map.mp mem
  obtain ⟨a, b, rfl⟩ := List.append_of_mem dm
  obtain ⟨v, pa, pdb⟩ := (walk_split F a _).mp pl; obtain ⟨rfl, pb⟩ := pdb
  rcases same_id ed with rfl | rfl
  · by_cases empty : a = []; · subst a; exact ⟨b, .refl⟩
    have residual : ((a ++ b).map Prod.fst).Perm (r.map Prod.fst) := by
      rw [List.map_append]; apply List.Perm.cons_inv (a := d.1)
      exact (List.perm_middle ..).symm.trans (by simpa [List.map_append] using eq)
    obtain ⟨z, ⟨a₁, a₂, ea, p₁, p₂⟩, ⟨b₁, b₂, eb, q₁, q₂⟩⟩ :=
      meets F (pt.1 ▸ pa) pb pt.2 empty residual
    subst a b; exact ⟨_, forward_first F d p₁ p₂ q₁ q₂ rfl⟩
  · have se : s = src F e := pt.1
    have pp : Walk F (src F e) a (dst F e) := se ▸ pa
    exact ⟨_, backward_first F e pp⟩

/-- **Rooted traversal alignment by closed-segment reversals.** Two undirected traversals
with the same endpoints and edge-name multiset can be aligned without changing their
start or finish. For an Euler circuit this allows repeated-vertex reversals even when a
vertex has degree greater than four. The stronger open-trail statement drives the induction.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for Kotzig's four-valent theorem; the prefix-alignment proof and open-traversal statement are derived here. -/
public theorem align_traversals {s t : V} {l r : List (E × Bool)} (pl : Walk F s l t)
    (pr : Walk F s r t) (eq : (l.map Prod.fst).Perm (r.map Prod.fst)) :
    ReflTransGen (Turn F) l r := by
  induction r generalizing l s with
  | nil =>
    have z := eq.length_eq
    simp only [List.map_nil, List.length_map, List.length_nil, List.length_eq_zero_iff] at z
    subst l; exact .refl
  | cons e r ih =>
    obtain ⟨u, path⟩ := align F e r pl pr eq
    have facts : ∀ {k}, Turns F l k → Walk F s k t ∧ (l.map Prod.fst).Perm (k.map Prod.fst) := by
      intro k q; induction q with
      | refl => exact ⟨pl, .refl _⟩
      | tail _ step h => exact ⟨turn_walk F step h.1, h.2.trans (turn_ids F step)⟩
    obtain ⟨pu, ids⟩ := facts path
    have rest := ih pu.2 pr.2 ((ids.symm.trans eq).cons_inv)
    exact path.trans (by simpa using context F rest [e] [])

/-- **Vertex word of a circuit.** Record the departure of each traversed edge. The common
base point is not repeated at the end; cyclic order, rather than a marked start, matters.

Source: Traldi, [§1, Definition 1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2). -/
@[expose] public def word (l : List (E × Bool)) := l.map fun d => F d.1 d.2

/-- **Euler circuit on named edges.** An oriented list returns to its starting vertex and
uses each edge name exactly once. No simplicity or looplessness is assumed.

Source: Traldi, [§1, pp. 1–2](https://arxiv.org/pdf/1204.0482v3#page=2), for Euler circuits on graphs with loops and parallel edges. -/
@[expose] public def Euler (s : V) (l : List (E × Bool)) :=
  Walk F s l s ∧ (l.map Prod.fst).Nodup ∧ ∀ e : E, e ∈ l.map Prod.fst

private lemma id_perm {s t : V} {a b} (p : Euler F s a) (q : Euler F t b) :
    (a.map Prod.fst).Perm (b.map Prod.fst) := (List.perm_ext_iff_of_nodup p.2.1 q.2.1).mpr
      (fun e => iff_of_true (p.2.2 e) (q.2.2 e))

/-- **Four-valent incidence condition.** Each vertex has four incident half-edges in the
C12 endpoint-map multigraph, counting a loop twice.

Source: Traldi, [§1, pp. 1–2](https://arxiv.org/pdf/1204.0482v3#page=1), for four-regularity by half-edge incidence. -/
public def FourValent [Fintype E] := ∀ v,
  EndpointMapMultigraph.degreeWithin (fun e => F e false) (fun e => F e true) Finset.univ v = 4

private lemma flow {s t : V} {l : List (Arc E)} (p : Walk F s l t) :
    word F l ++ [t] = s :: l.map (dst F) := by
  induction l generalizing s with
  | nil => change [t] = [s]; exact congrArg (fun x => [x]) p.symm
  | cons d l ih =>
    obtain ⟨rfl, tail⟩ := p
    simpa [word, List.cons_append, dst] using congrArg (List.cons (src F d)) (ih tail)

private lemma visits_degree [DecidableEq V] [Fintype E] {s l} (p : Euler F s l) (v : V) :
    EndpointMapMultigraph.degreeWithin (fun e => F e false) (fun e => F e true) Finset.univ v =
      (word F l).count v + (word F l).count v := by
  classical
  let mark (x : V) : ℕ := if x = v then 1 else 0
  have tally (k : List (Arc E)) :
      ((k.map Prod.fst).map (fun e => mark (F e false) + mark (F e true))).sum =
      (word F k).count v + (k.map (dst F)).count v := by
    induction k with
    | nil => simp [word]
    | cons d k ih => rcases d with ⟨e, b⟩; cases b <;> simp only [List.map_cons, List.sum_cons] at *
                     all_goals simp only [word, List.map_cons, List.count_cons, dst] at *
                     all_goals by_cases a : F e true = v <;> by_cases c : F e false = v <;>
                       simp_all [mark] <;> omega
  have balance := congrArg (List.count v) (flow F p.1)
  simp [List.count_cons] at balance
  have equiv : (l.map Prod.fst).Perm (Finset.univ : Finset E).toList :=
    (List.perm_ext_iff_of_nodup p.2.1 (Finset.nodup_toList _)).mpr (fun e => by simp [p.2.2 e])
  have sum := (equiv.map (fun e => mark (F e false) + mark (F e true))).sum_eq
  rw [Finset.sum_map_toList, Finset.sum_add_distrib] at sum
  simp only [mark, Finset.sum_boole] at sum
  have e : EndpointMapMultigraph.degreeWithin
      (fun e => F e false) (fun e => F e true) Finset.univ v =
      (word F l).count v + (l.map (dst F)).count v := by
    rw [← tally, sum]; unfold EndpointMapMultigraph.degreeWithin
    congr 2 <;> ext x <;> simp
  rw [e]; omega

/-- **Double occurrence of each vertex.** Every vertex in the cyclic departure word of a
four-valent Euler circuit occurs exactly twice, including at a vertex incident with loops.

Source: Traldi, [§1, Definition 1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), by counting incidences along the Euler circuit. -/
public theorem double_occurrence [DecidableEq V] [Fintype E] (four : FourValent F) {s l}
    (p : Euler F s l) (v : V) : (word F l).count v = 2 := by
  have d := (visits_degree F p v).symm.trans (four v); omega

private lemma preserves {s l k} (t : Turn F l k) (p : Euler F s l) : Euler F s k :=
  ⟨turn_walk F t p.1, (turn_ids F t).nodup_iff.mp p.2.1, fun e => (turn_ids F t).subset (p.2.2 e)⟩

/-- **Kotzig transitivity with a change of base point.** Rotate one Euler circuit to the
base point of the other. A finite sequence of closed-segment reversals then aligns their
actual directed edge occurrences. On a nonempty proper segment of a four-valent circuit
this is precisely a κ-transform, since the word has only two visits to the chosen vertex.

Source: A. Kotzig, *Eulerian lines in finite 4-valent graphs and their transformations* (1968; not read; unverified); L. Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for Kotzig's theorem. -/
public theorem kotzig [Fintype E] (four : FourValent F) {s t : V} {l k}
    (a : Euler F s l) (b : Euler F t k) : ∃ u v, l = u ++ v ∧ Walk F s u t ∧ Walk F t v s ∧
      Euler F t (v ++ u) ∧ ReflTransGen (Turn F) (v ++ u) k := by
  classical
  have mem : t ∈ word F l := List.count_pos_iff.mp (by rw [double_occurrence F four a t]; decide)
  obtain ⟨d, dm, dt⟩ := List.mem_map.mp mem; obtain ⟨u, v, eq, p, q⟩ := (visit_mem F a.1 dm).1
  change src F d = t at dt; subst t l
  have rot : ((v ++ u).map Prod.fst).Perm ((u ++ v).map Prod.fst) := by
    simp only [List.map_append]; exact List.perm_append_comm
  have c : Euler F (src F d) (v ++ u) :=
    ⟨walk_join F q p, rot.nodup_iff.mpr a.2.1, fun e => rot.symm.subset (a.2.2 e)⟩
  exact ⟨u, v, rfl, p, q, c, align_traversals F c.1 b.1 (id_perm F c b)⟩

section Words
variable [DecidableEq V]

/-- **Projection of the vertex word onto two letters.** Keep the order of occurrences and
represent the first letter by `true`, the second by `false`. Only distinct letters are used
to test interlacement.

Source: Lorenzo Traldi, [§1, Definition 1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for alternation in the cyclic Euler word. -/
@[expose] public def letters (x y : V) : List V → List Bool
  | [] => []
  | a :: w =>
    if a = x then true :: letters x y w else if a = y then false :: letters x y w else letters x y w

private lemma letters_app (x y : V) (a b : List V) :
    letters x y (a ++ b) = letters x y a ++ letters x y b := by
  induction a with
  | nil => rfl
  | cons z a ih => by_cases h : z = x; · subst z; simp [letters, ih]
                   by_cases g : z = y; · subst z; simp [letters, h, ih]
                   simp [letters, h, g, ih]
private lemma letters_rev (x y : V) (a : List V) :
    letters x y a.reverse = (letters x y a).reverse := by
  induction a with
  | nil => rfl
  | cons z a ih => by_cases h : z = x; · subst z; simp [letters, letters_app, ih, List.reverse_cons]
                   by_cases g : z = y
                   · subst z; simp [letters, letters_app, ih, List.reverse_cons, h]
                   simp [letters, letters_app, ih, List.reverse_cons, h, g]
private lemma swap_letters {x y : V} (h : x ≠ y) (w : List V) :
    letters y x w = (letters x y w).map Bool.not := by
  induction w with
  | nil => rfl
  | cons a l ih => by_cases ax : a = x; · subst a; simp [letters, h, ih]
                   by_cases ay : a = y; · subst a; simp [letters, ax, ih]
                   simp [letters, ax, ay, ih]

/-- **Alternating four-letter projection.** The two possible linear spellings allow
either letter to come first; the same predicate therefore works on cyclic words.

Source: Traldi, [§1, Definition 1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2). -/
@[expose] public def Alternates (s : List Bool) : Prop :=
  s = [true, false, true, false] ∨ s = [false, true, false, true]

/-- **Interlacement graph of a double-occurrence word.** Different vertices are adjacent
when the occurrences of one separate the two occurrences of the other on the circuit.

Source: Traldi, [§1, Definition 1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), crediting Bouchet and Read–Rosenstiehl. -/
@[expose] public def interlace (w : List V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ Alternates (letters x y w)
  symm := ⟨by
    rintro x y ⟨ne, h⟩; refine ⟨ne.symm, ?_⟩; rw [swap_letters ne]; rcases h with h | h
    · rw [h]; exact Or.inr rfl
    · rw [h]; exact Or.inl rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma spin (p q : List Bool) (h : Alternates (p ++ q)) : Alternates (q ++ p) := by
  induction p generalizing q with
  | nil => simpa using h
  | cons a p ih =>
    have step (b : Bool) (l : List Bool) (m : Alternates (b :: l)) : Alternates (l ++ [b]) := by
      rcases m with m | m <;> cases m
      · exact Or.inr rfl
      · exact Or.inl rfl
    have m : Alternates (p ++ (q ++ [a])) := by
      simpa only [List.append_assoc] using step a (p ++ q) h
    simpa [List.append_assoc] using ih (q ++ [a]) m

/-- **Base point invariance.** Moving a prefix of the vertex word to the other end leaves
the interlacement graph unchanged on the same labeled carrier.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for cyclic alternation. -/
public theorem rotate_word (p q : List V) : interlace (p ++ q) = interlace (q ++ p) := by
  ext x y; change (_ ∧ Alternates _) ↔ (_ ∧ Alternates _); rw [letters_app, letters_app]
  exact and_congr Iff.rfl ⟨spin _ _, spin _ _⟩

/-- **Reversal invariance.** Reading the entire circuit in reverse leaves the interlacement
graph unchanged, unlike the reversal of only one segment at a four-valent vertex.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for cyclic alternation. -/
public theorem reverse_word (w : List V) : interlace w.reverse = interlace w := by
  have rev {s : List Bool} (h : Alternates s) : Alternates s.reverse := by
    rcases h with rfl | rfl; · exact Or.inr rfl
    exact Or.inl rfl
  ext x y; change (_ ∧ Alternates _) ↔ (_ ∧ Alternates _); rw [letters_rev]
  exact and_congr Iff.rfl ⟨fun h => by simpa using rev h, rev⟩

private lemma counts {x y : V} (h : x ≠ y) (w : List V) :
    (letters x y w).count true = w.count x ∧ (letters x y w).count false = w.count y ∧
      (letters x y w).length = w.count x + w.count y := by
  induction w with
  | nil => simp [letters]
  | cons a w ih =>
    obtain ⟨ht, hf, len⟩ := ih
    by_cases ax : a = x
    · subst a; simp [letters, h, ht, hf, len]; omega
    by_cases ay : a = y
    · subst a; simp [letters, ax, ht, hf, len]; omega
    simp [letters, ax, ay, ht, hf, len]
private lemma absent {v : V} (x : V) (w : List V) (hv : v ∉ w) :
    letters v x w = List.replicate (w.count x) false := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have av : a ≠ v := by rintro rfl; exact hv (by simp)
    have rest : v ∉ w := fun hm => hv (by simp [hm])
    by_cases ax : a = x
    · subst a; simp [letters, av, ih rest, List.replicate_succ]
    · simp [letters, av, ax, ih rest]
private lemma runs (i j : ℕ) :
    Alternates (true :: (List.replicate i false ++ true :: List.replicate j false))
      ↔ i = 1 ∧ j = 1 := by
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [Alternates, List.replicate_succ]
private lemma pivot {v : V} {a b : List V} (ha : v ∉ a) (hb : v ∉ b) (x : V) :
    (interlace (v :: (a ++ v :: b))).Adj v x ↔ v ≠ x ∧ a.count x = 1 ∧ b.count x = 1 := by
  change (_ ∧ Alternates _) ↔ _
  simp only [letters, ite_true, letters_app, absent x a ha, absent x b hb, runs]

private def Cut (p q : List Bool) := Alternates (p.reverse ++ q) ↔
    (Alternates (p ++ q) ↔ ¬((p.count true = 1 ∧ q.count true = 1)
      ∧ (p.count false = 1 ∧ q.count false = 1)))
-- Only four projected letters matter, however long the original circuit is. Enumerate
-- their Boolean values and the five possible cut positions, then lift the result.
private lemma four_cut (p q : List Bool) (len : (p ++ q).length = 4) : Cut p q := by
  have table : ∀ (a b c d : Bool) (k : Fin 5),
      Cut ([a, b, c, d].take k.val) ([a, b, c, d].drop k.val) := by
    unfold Cut Alternates; decide +kernel
  have shape (l : List Bool) (n : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
    rcases l with _ | ⟨a, l⟩; · cases n
    rcases l with _ | ⟨b, l⟩; · cases n
    rcases l with _ | ⟨c, l⟩; · cases n
    rcases l with _ | ⟨d, l⟩; · cases n
    cases l with
    | nil => exact ⟨a, b, c, d, rfl⟩
    | cons => simp at n
  obtain ⟨a, b, c, d, eq⟩ := shape _ len
  have small : p.length < 5 := by rw [List.length_append] at len; omega
  have t := table a b c d ⟨p.length, small⟩; rw [← eq] at t; simpa using t

/-- **Reversing one arc of a double-occurrence word.** In the cyclic word `v A v B`,
reverse `A` only. Adjacencies incident to `v` stay fixed; for other letters alternation toggles
exactly if both have one occurrence in each arc. This is the repository's local complement.

Source: Traldi, [§1, Definitions 1–2, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), identity between the transformed interlacement graph and local complementation. -/
public theorem word_kappa (v : V) (a b : List V) (ha : v ∉ a) (hb : v ∉ b)
    (two : ∀ z, v ≠ z → a.count z + b.count z = 2) :
    interlace (v :: (a.reverse ++ v :: b))
      = (interlace (v :: (a ++ v :: b))).localComplement v := by
  have hr : v ∉ a.reverse := by simpa using ha
  ext x y; rw [localComplement_adj]
  by_cases xy : x = y
  · subst y; simp
  by_cases vx : v = x
  · subst x; rw [pivot hr hb, pivot ha hb, pivot ha hb]; simp
  by_cases vy : v = y
  · subst y
    have adj (l : List V) : (interlace l).Adj x v ↔ (interlace l).Adj v x :=
      (interlace l).adj_comm ..
    rw [adj, adj, pivot hr hb, pivot ha hb]; simp [xy, List.count_reverse]
  obtain ⟨at', af, al⟩ := counts xy a; obtain ⟨bt, bf, bl⟩ := counts xy b
  have n : (letters x y a ++ letters x y b).length = 4 := by
    have := two x vx; have := two y vy; rw [List.length_append, al, bl]; omega
  have rule := four_cut (letters x y a) (letters x y b) n; unfold Cut at rule
  rw [pivot ha hb, pivot ha hb]; change (_ ∧ Alternates _) ↔ (_ ∧ ((_ ∧ Alternates _) ↔ _))
  simpa [letters, letters_app, letters_rev, vx, vy, xy, at', af, bt, bf] using rule

end Words

private lemma word_app (a b : List (Arc E)) : word F (a ++ b) = word F a ++ word F b :=
  List.map_append
private lemma based_back {v : V} {m : List (Arc E)} (closed : Walk F v m v) (ne : m ≠ []) :
    ∃ A, word F m = v :: A ∧ word F (back m) = v :: A.reverse := by
  obtain ⟨d, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨src', tail⟩ := closed; refine ⟨word F l, by simp [word, src'], ?_⟩
  have eq := congrArg List.reverse (flow F tail)
  have names : word F (back (d :: l)) = (List.map (dst F) (d :: l)).reverse := by
    simp [word, back, List.map_reverse, List.map_map, dst]
  rw [names]; simpa [List.reverse_cons, dst] using eq.symm

private lemma rotate_euler {s v : V} {a b : List (Arc E)} (p : Euler F s (a ++ b))
    (wa : Walk F s a v) (wb : Walk F v b s) : Euler F v (b ++ a) := by
  have eq : ((a ++ b).map Prod.fst).Perm ((b ++ a).map Prod.fst) := by
    simp only [List.map_append]; exact List.perm_append_comm
  exact ⟨walk_join F wb wa, eq.nodup_iff.mp p.2.1, fun e => eq.subset (p.2.2 e)⟩

section Effect
variable [DecidableEq V] [Fintype E]
/-- **Interlacement after a specified proper circuit reversal.** If the cyclic list is
split into two nonempty closed traversals based at `v`, reversing the first acts exactly
as local complementation at `v`, with both sides on the original vertex carrier.

Source: Traldi, [§1, Definitions 1–2, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2). -/
public theorem circuit_kappa (four : FourValent F) {v : V} {m n : List (E × Bool)}
    (e : Euler F v (m ++ n)) (wm : Walk F v m v) (wn : Walk F v n v) (hm : m ≠ []) (hn : n ≠ []) :
    interlace (word F (back m ++ n)) = (interlace (word F (m ++ n))).localComplement v := by
  obtain ⟨A, eq, backEq⟩ := based_back F wm hm; obtain ⟨B, eb, _⟩ := based_back F wn hn
  have count (x : V) := double_occurrence F four e x
  simp only [word_app, eq, eb, List.cons_append] at count ⊢; rw [backEq, List.cons_append]
  have t := count v; simp only [List.count_cons_self, List.count_append] at t
  apply word_kappa
  · intro hv; have := List.count_pos_iff.mpr hv; omega
  · intro hv; have := List.count_pos_iff.mpr hv; omega
  · intro x ne; simpa [List.count_cons, ne, Ne.symm ne] using count x

/-- **Effect of a traversal reversal on interlacement.** A nonempty proper κ-transform
induces local complementation at its base vertex. Identity segments and whole-circuit
reversals may instead give literal equality of interlacement graphs.

Source: Traldi, [§1, Definitions 1–2, pp. 2–3](https://arxiv.org/pdf/1204.0482v3#page=2), for the effect and the orbit consequence. -/
public theorem turn_effect (four : FourValent F) {s : V} {l k : List (E × Bool)}
    (e : Euler F s l) (move : Turn F l k) :
    interlace (word F k) = interlace (word F l) ∨
      ∃ v, interlace (word F k) = (interlace (word F l)).localComplement v := by
  cases move with | segment a m b v wm =>
    by_cases m0 : m = []; · subst m; exact Or.inl rfl
    obtain ⟨x, wa, rest⟩ := (walk_split F a (m ++ b)).mp
      (by simpa only [List.append_assoc] using e.1)
    obtain ⟨y, mid, wb⟩ := (walk_split F m b).mp rest
    have eq : x = v := by
      cases m with | nil => contradiction | cons d ms => exact mid.1.trans wm.1.symm
    subst x; have eq := endpoint F mid wm; subst y
    let n := b ++ a; have wn : Walk F v n v := walk_join F wb wa
    have old : Euler F s (a ++ (m ++ b)) := by simpa only [List.append_assoc] using e
    have rot := rotate_euler F old wa (walk_join F wm wb)
    have based : Euler F v (m ++ n) := by simpa [n, List.append_assoc] using rot
    have spin (l : List (Arc E)) :
        interlace (word F (a ++ l ++ b)) = interlace (word F (l ++ n)) := by
      simp only [word_app, n, List.append_assoc]
      simpa only [List.append_assoc] using rotate_word (word F a) (word F l ++ word F b)
    rw [spin, spin]; by_cases n0 : n = []
    · left; rw [n0, List.append_nil, List.append_nil]; obtain ⟨A, mA, revA⟩ := based_back F wm m0
      rw [mA, revA]; calc
        _ = interlace (A.reverse ++ [v]) := rotate_word [v] A.reverse
        _ = interlace ((v :: A).reverse) := by rw [List.reverse_cons]
        _ = _ := reverse_word _
    · exact Or.inr ⟨v, circuit_kappa F four based wm wn m0 n0⟩

/-- **Local equivalence of the Euler-circuit interlacement graphs.** All Euler circuits
of the same connected four-valent multigraph give graphs in one local-complementation
orbit on its original vertex set. No relabeling of the vertices is necessary.

Source: Traldi, [§1, pp. 2–3](https://arxiv.org/pdf/1204.0482v3#page=3), following Kotzig's theorem. -/
public theorem locally_equivalent (four : FourValent F) {s t l k} (a : Euler F s l)
    (b : Euler F t k) :
    (interlace (word F l)).LocallyEquivalent (interlace (word F k)) := by
  obtain ⟨u, v, rfl, _, _, base, path⟩ := kotzig F four a b
  have rot : interlace (word F (u ++ v)) = interlace (word F (v ++ u)) := by
    simp only [word_app]; exact rotate_word ..
  rw [rot]; clear b
  suffices prop : Euler F t k ∧
      (interlace (word F (v ++ u))).LocallyEquivalent (interlace (word F k))
    from prop.2
  induction path with
  | refl => exact ⟨base, .refl⟩
  | tail _ mv ih =>
    refine ⟨preserves F mv ih.1, ?_⟩
    rcases turn_effect F four ih.1 mv with eq | step
    · rw [eq]; exact ih.2
    · exact ReflTransGen.tail ih.2 step

end Effect

section Orbit
variable [DecidableEq V] [Fintype E]

/-- **Realizing a prescribed local complement by one proper Kotzig move.** Rotate the
circuit so that its two visits to `v` start two nonempty closed segments. Reversing the
first gives an Euler circuit with precisely the locally complemented graph. A loop may be
a segment of length one; reversing its direction is permitted.

Source: Traldi, [§1, pp. 2–3](https://arxiv.org/pdf/1204.0482v3#page=2), for the correspondence between a chosen κ-transform and a chosen local complement. -/
public theorem realize_at (four : FourValent F) {s l} (c : Euler F s l) (v : V) :
    ∃ p q a b : List (E × Bool), l = p ++ q ∧ q ++ p = a ++ b ∧ a ≠ [] ∧ b ≠ [] ∧
      Walk F v a v ∧ Walk F v b v ∧ Euler F v (back a ++ b) ∧
      interlace (word F (back a ++ b)) = (interlace (word F l)).localComplement v := by
  have mem : v ∈ word F l := List.count_pos_iff.mp (by rw [double_occurrence F four c v]; decide)
  obtain ⟨d, dm, dv⟩ := List.mem_map.mp mem; change src F d = v at dv
  obtain ⟨p, k, rfl⟩ := List.append_of_mem dm
  obtain ⟨w, pre, rest⟩ := (walk_split F p _).mp c.1
  have wv : w = v := rest.1.trans dv; subst w
  have based := rotate_euler F c pre rest
  let r := k ++ p; have rot : Euler F v (d :: r) := by simpa [r] using based
  have count := double_occurrence F four rot v
  change ((src F d) :: word F r).count v = 2 at count; rw [dv, List.count_cons_self] at count
  have vr : v ∈ word F r := List.count_pos_iff.mp (by omega)
  obtain ⟨e, em, ev⟩ := List.mem_map.mp vr; change src F e = v at ev
  obtain ⟨a, b, rs⟩ := List.append_of_mem em
  let A := d :: a; let B := e :: b
  have split : d :: r = A ++ B := congrArg (List.cons d) rs
  rw [split] at rot; obtain ⟨u, firstWalk, secondWalk⟩ := (walk_split F A B).mp rot.1
  have uv : u = v := secondWalk.1.trans ev; subst u
  have change' : Turn F (A ++ B) (back A ++ B) := by simpa using Turn.segment [] A B v firstWalk
  have spin : interlace (word F (p ++ (d :: k))) = interlace (word F (A ++ B)) := by
    rw [word_app, rotate_word (word F p), ← word_app]
    exact congrArg (fun z => interlace (word F z)) split
  have ha : A ≠ [] := List.cons_ne_nil d a; have hb : B ≠ [] := List.cons_ne_nil e b
  exact ⟨p, d :: k, A, B, rfl, split, ha, hb, firstWalk, secondWalk,
    preserves F change' rot, spin ▸ circuit_kappa F four rot firstWalk secondWalk ha hb⟩

/-- **Full local-complementation orbit of a four-regular multigraph.** A labeled simple
graph occurs as the interlacement graph of an Euler circuit of this same named-edge
multigraph exactly when it is locally equivalent to that of one initial circuit. Both the
base point and direction of the realizing Euler traversal are free.

Source: Traldi, [§1, p. 3](https://arxiv.org/pdf/1204.0482v3#page=3), for the orbit statement. -/
public theorem orbit_iff (four : FourValent F) {s l} (c : Euler F s l) (H : SimpleGraph V) :
    (interlace (word F l)).LocallyEquivalent H ↔ ∃ t k, Euler F t k ∧ interlace (word F k) = H := by
  constructor
  · intro reach; induction reach with
    | refl => exact ⟨s, l, c, rfl⟩
    | tail _ step ih =>
      obtain ⟨v, rfl⟩ := step; obtain ⟨t, k, base, rfl⟩ := ih
      obtain ⟨_, _, a, b, _, _, _, _, _, _, out, effect⟩ := realize_at F four base v
      exact ⟨v, back a ++ b, out, effect⟩
  · rintro ⟨t, k, ok, rfl⟩; exact locally_equivalent F four c ok

/-- **Cut-rank does not depend on the Euler traversal.** On any fixed subset of the
original labeled vertices the interlacement cut-rank is the same for every Euler circuit
of the same four-valent multigraph. This concerns cut-rank, not full adjacency rank.

Source: Traldi, [§1, pp. 2–3](https://arxiv.org/pdf/1204.0482v3#page=3), for local equivalence; combine with the existing cut-rank invariance under local complementation. -/
public theorem cutRank_eq [Fintype V] (four : FourValent F) {s t l k} (a : Euler F s l)
    (b : Euler F t k)
    (X : Set V) : (interlace (word F k)).cutRank X = (interlace (word F l)).cutRank X :=
  (locally_equivalent F four a b).cutRank_eq X

end Orbit

/-- **Proper Kotzig reversal on based edge lists.** Reverse a nonempty closed middle
segment while leaving a nonempty complementary segment. On a four-valent Euler circuit
the pivot cannot occur inside either segment. Empty reversals and full reversals are not
counted as proper transformations.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), definition of the κ-transform. -/
public def Proper (l k : List (E × Bool)) : Prop := ∃ a m b v,
  l = a ++ m ++ b ∧ k = a ++ back m ++ b ∧ Walk F v m v ∧ m ≠ [] ∧ a ++ b ≠ []

private lemma classify {a b : List (Arc E)} (t : Turn F a b) :
    a = b ∨ b = back a ∨ Proper F a b := by
  cases t with | segment p m q v cl =>
    by_cases emp : m = []; · subst m; exact Or.inl rfl
    by_cases out : p ++ q = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp out; exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr ⟨p, m, q, v, rfl, rfl, cl, emp, out⟩)

/-- **Kotzig connectivity modulo circuit presentation.** Any two Euler circuits on the
same named-edge four-valent multigraph are joined using proper κ-transformations, cyclic
rebasing and whole reversal. Every intermediate edge list is itself an Euler circuit of
the same multigraph. The starting vertices are allowed to differ.

Source: A. Kotzig, *Eulerian lines in finite 4-valent graphs and their transformations* (1968; not read; unverified); Traldi, [§1, pp. 2–3](https://arxiv.org/pdf/1204.0482v3#page=2). -/
public theorem proper_transitive [Fintype E] (four : FourValent F) {s t l k}
    (c : Euler F s l) (d : Euler F t k) : ReflTransGen (fun u v => (∃ x, Euler F x v) ∧
      (Proper F u v ∨ v = back u ∨ ∃ a b, u = a ++ b ∧ v = b ++ a)) l k := by
  let R (u v : List (Arc E)) := (∃ x, Euler F x v) ∧
    (Proper F u v ∨ v = back u ∨ ∃ a b, u = a ++ b ∧ v = b ++ a)
  obtain ⟨p, q, eq, _, _, base, path⟩ := kotzig F four c d
  have init : R l (q ++ p) := ⟨⟨t, base⟩, Or.inr (Or.inr ⟨p, q, eq, rfl⟩)⟩
  suffices reach : Euler F t k ∧ ReflTransGen R (q ++ p) k from .head init reach.2
  clear d
  induction path with
  | refl => exact ⟨base, .refl⟩
  | tail _ mv ih =>
    have ok := preserves F mv ih.1; refine ⟨ok, ?_⟩
    rcases classify F mv with rfl | rev | proper
    · exact ih.2
    · exact ih.2.tail ⟨⟨t, ok⟩, Or.inr (Or.inl rev)⟩
    · exact ih.2.tail ⟨⟨t, ok⟩, Or.inl proper⟩

section Check
variable [DecidableEq V]

/-- **Executable endpoint checker.** Follow each directed occurrence from its selected
end and check that the last end is the required finish.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for half-edge traversal; the finite verifier is derived here. -/
@[expose] public def follows (x : V) : List (E × Bool) → V → Bool
  | [], y => decide (x = y)
  | d :: l, y => decide (x = F d.1 d.2) && follows (F d.1 (!d.2)) l y

/-- **Correctness of endpoint checking.** Every accepted edge list is an actual walk with
the specified endpoints, and every such walk is accepted.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2); proof by induction on occurrences. -/
public theorem follows_spec (s t : V) (l : List (E × Bool)) :
    follows F s l t = true ↔ Walk F s l t := by
  induction l generalizing s with
  | nil => simp [follows, Walk]
  | cons d l ih => simp [follows, Walk, ih]

/-- **Verifying an Euler circuit on explicit finite edge identities.** Besides the closed
walk test, check that the edge names are duplicate-free and that every edge is present.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for Euler circuits. -/
@[expose] public def checkEuler [Fintype E] [DecidableEq E] (s : V) (l : List (E × Bool)) : Bool :=
  follows F s l s && decide ((l.map Prod.fst).Nodup ∧ ∀ e : E, e ∈ l.map Prod.fst)

/-- **Soundness and completeness of Euler verification.** The executable test checks the
same graph and circuit as used in the transitivity and local-complementation theorems.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2); finite implementation derived here. -/
public theorem checkEuler_spec [Fintype E] [DecidableEq E] (s : V) (l : List (E × Bool)) :
    checkEuler F s l = true ↔ Euler F s l := by simp [checkEuler, Euler, follows_spec]

/-- **Verifying four-valence.** Check four endpoint incidences at every vertex, including
both incidences when a loop is present.

Source: Traldi, [§1, p. 1](https://arxiv.org/pdf/1204.0482v3#page=1); the finite implementation uses the endpoint-map degree convention. -/
@[expose] public def checkFour [Fintype V] [Fintype E] : Bool := decide (∀ v,
  ((Finset.univ : Finset E).filter (fun e => F e false = v)).card +
    ((Finset.univ : Finset E).filter (fun e => F e true = v)).card = 4)

/-- **Four-valence checker correctness.** In particular this does not conflate support size
with the number of incident half-edges at vertices carrying loops.

Source: Traldi, [§1, p. 1](https://arxiv.org/pdf/1204.0482v3#page=1); the verification is derived here. -/
public theorem checkFour_spec [Fintype V] [Fintype E] : checkFour F = true ↔ FourValent F := by
  classical simp only [checkFour, decide_eq_true_eq, FourValent, EndpointMapMultigraph.degreeWithin]

/-- **Checking a proper reversal certificate.** The two natural numbers give the prefix
length and the segment length. Reject truncated slices, empty or whole segments, and
subwalks whose ends do not meet at the supplied pivot.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2), for a κ-transform; slice validation is derived here. -/
@[expose] public def applyTurn (l : List (E × Bool)) (i n : ℕ) (v : V) : Option (List (E × Bool)) :=
  let m := (l.drop i).take n
  if i + n ≤ l.length ∧ 0 < n ∧ n < l.length ∧ follows F v m v = true then
    some (l.take i ++ back m ++ l.drop (i + n)) else none

/-- **Proper reversal certificates are sound and complete.** A pair of lists is related
by a proper κ-transform exactly when some bounds and pivot make the verifier return the
second list. Checking the original list is Euler is a separate, reusable test.

Source: Traldi, [§1, p. 2](https://arxiv.org/pdf/1204.0482v3#page=2); this exact finite certificate equivalence is derived here. -/
public theorem applyTurn_spec (l k : List (E × Bool)) :
    (∃ i n v, applyTurn F l i n v = some k) ↔ Proper F l k := by
  constructor
  · rintro ⟨i, n, v, h⟩; simp only [applyTurn] at h; split at h
    · rename_i ok; obtain ⟨bounds, pos, proper, valid⟩ := ok; obtain rfl := Option.some.inj h
      refine ⟨l.take i, (l.drop i).take n, l.drop (i + n), v, ?_, rfl,
        (follows_spec ..).mp valid, ?_, ?_⟩
      · simp [List.append_assoc, Nat.add_comm i n]
      · intro eq; have := congrArg List.length eq
        simp only [List.length_drop, List.length_take, List.length_nil] at this; omega
      · intro eq; have := congrArg List.length eq
        simp only [List.length_append, List.length_drop, List.length_take, List.length_nil] at this
        omega
    · contradiction
  · rintro ⟨a, m, b, v, rfl, rfl, cl, non, out⟩; refine ⟨a.length, m.length, v, ?_⟩
    have pos : 0 < m.length := List.length_pos_iff.mpr non
    have proper : m.length < (a ++ m ++ b).length := by
      have h := List.length_pos_iff.mpr out; simp only [List.length_append] at *; omega
    simp only [List.length_append, Nat.add_assoc] at proper
    simp [applyTurn, List.append_assoc, (follows_spec ..).mpr cl, pos, proper]

end Check

/-- **Replay a list of proper κ-transformations.** Each triple contains a prefix length,
a segment length and a pivot. A rejected step rejects the whole script; no implicit rebasing
is performed between steps.

Source: Traldi, [§1, pp. 2–3](https://arxiv.org/pdf/1204.0482v3#page=2), for sequences of κ-transformations; this replay format is derived here. -/
@[expose] public def replay [DecidableEq V] (l : List (E × Bool)) :
    List (ℕ × ℕ × V) → Option (List (E × Bool))
  | [] => some l
  | (i, n, v) :: rest => (applyTurn F l i n v).bind (fun k => replay k rest)

/-- **Exact script semantics.** A finite script succeeds with a given output exactly when
the two edge lists are connected by proper reversals without any rebasing or global
reversal. This distinguishes such scripts from the full orbit modulo presentation.

Source: Traldi, [§1, pp. 2–3](https://arxiv.org/pdf/1204.0482v3#page=2); the finite script correspondence is derived here. -/
public theorem replay_spec [DecidableEq V] (l k : List (E × Bool)) :
    (∃ script, replay F l script = some k) ↔ ReflTransGen (Proper F) l k := by
  constructor
  · rintro ⟨script, ok⟩; induction script generalizing l with
    | nil => obtain rfl := Option.some.inj ok; exact .refl
    | cons s tail ih =>
      rcases s with ⟨i, n, v⟩; simp only [replay, Option.bind_eq_some_iff] at ok
      obtain ⟨j, go, rest⟩ := ok; exact .head ((applyTurn_spec ..).mp ⟨i, n, v, go⟩) (ih j rest)
  · intro path; induction path using ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | head step _ ih =>
      obtain ⟨i, n, v, go⟩ := (applyTurn_spec ..).mpr step; obtain ⟨tail, rest⟩ := ih
      exact ⟨(i, n, v) :: tail, by simp [replay, go, rest]⟩

end SimpleGraph.EulerKappa
