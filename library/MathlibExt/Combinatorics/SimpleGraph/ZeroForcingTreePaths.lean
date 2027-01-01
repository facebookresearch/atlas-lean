/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
import Mathlib.Data.Finset.Sort

/-!
# Zero forcing and disjoint induced path covers of forests

The forcing and schedule results here concern finite graphs.
Prepending each newly forced vertex to the path of its actor records the actual forcing
chains. Conversely, for a forest, cuts at the selected path edges order the forces so that
the other neighbors of the actor have already turned black.

`wins_iff_starts` identifies the possible seed sets. `schedule_from_cover` computes a
chronological list using only the specified path edges. `forest_equality` and
`tree_equality` identify the minima. Row assumes a nonempty vertex set; here
both minima are zero on the empty graph.
-/
namespace SimpleGraph.ForcingPaths
open Finset
variable {V : Type*} (G : SimpleGraph V)

/-- **Legal single-vertex force.** The actor is black and has exactly one white neighbor:
the target. This records both endpoints, not just that the target can eventually turn black.

Source: Darren D. Row, [*Zero forcing number, path cover number, and maximum nullity of cacti*, §1, p. 277](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=2). -/
@[expose] public def Legal (B : Finset V) (u v : V) := u ∈ B ∧ v ∉ B ∧ G.Adj u v ∧
  ∀ w, G.Adj u w → w ≠ v → w ∈ B

/-- **Zero forcing as closure.** Every closed superset of the seed set contains all
vertices. A closed set already contains each target whose actor and other neighbors it
contains.

Source: Row, [§1, pp. 277–278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=2), derived set and zero forcing. -/
@[expose] public def Wins [Fintype V] (S : Finset V) := ∀ B : Finset V, S ⊆ B →
  (∀ u ∈ B, ∀ v, G.Adj u v → (∀ w, G.Adj u w → w ≠ v → w ∈ B) → v ∈ B) → B = univ

/-- **Chronological forcing schedule.** Replay a list of actor–target pairs in order,
checking legality against the current black set and inserting exactly the new target.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), chronological list of forces; this list predicate is derived here. -/
@[expose] public def Plays [DecidableEq V] (B : Finset V) : List (V × V) → Finset V → Prop
  | [], T => B = T
  | (u, v) :: l, T => Legal G B u v ∧ Plays (insert v B) l T

private lemma next [Fintype V] {S B : Finset V} (win : Wins G S) (sub : S ⊆ B) (ne : B ≠ univ) :
    ∃ u v, Legal G B u v := by
  by_contra! stuck; apply ne; apply win B sub; intro u um v e h; by_contra vm
  exact stuck u v ⟨um, vm, e, h⟩

private lemma finish [Fintype V] [DecidableEq V] {S : Finset V} (win : Wins G S) (B : Finset V)
    (sub : S ⊆ B) : ∃ l, Plays G B l univ := by
  by_cases done : B = univ; · exact ⟨[], done⟩
  obtain ⟨u, v, step⟩ := next G win sub done
  have lt := Finset.card_lt_card (ssubset_insert step.2.1)
  have bound := card_le_univ (insert v B)
  obtain ⟨l, h⟩ := finish win (insert v B) (sub.trans (subset_insert ..))
  exact ⟨(u, v) :: l, step, h⟩
termination_by Fintype.card V - B.card

private lemma stays [DecidableEq V] {B T K : Finset V} (sub : B ⊆ K)
    (closed : ∀ u ∈ K, ∀ v, G.Adj u v → (∀ w, G.Adj u w → w ≠ v → w ∈ K) → v ∈ K)
    {l} (h : Plays G B l T) : T ⊆ K := by
  induction l generalizing B with
  | nil => exact h ▸ sub
  | cons cmd l ih =>
    obtain ⟨legal, rest⟩ := h
    have m := closed _ (sub legal.1) _ legal.2.2.1 (fun w e ne => sub (legal.2.2.2 w e ne))
    exact ih (insert_subset m sub) rest

/-- **A winning set in a finite graph admits a complete legal schedule.** Conversely a list that reaches
all vertices certifies zero forcing. In particular, the existential schedule is not a
simultaneous update whose forces rely on each other in the same round.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3). -/
public theorem wins_iff_schedule [Fintype V] [DecidableEq V] (S : Finset V) :
    Wins G S ↔ ∃ l, Plays G S l univ :=
  ⟨fun h => finish G h S (by rfl), fun ⟨_, h⟩ _ sub closed => top_unique (stays G sub closed h)⟩

/-- **Path cover by disjoint induced paths.** Each indexed walk is a path without chords,
and every vertex occurs in the support of exactly one member. A zero-edge walk is a
singleton path, so isolated vertices are counted. The paths already include their endpoints.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), path cover number. -/
@[expose] public def Cover {I : Type*} {a b : I → V} (p : ∀ i, G.Walk (a i) (b i)) :=
  (∀ i, (p i).IsPath ∧ (p i).IsChordless) ∧ ∀ x, ∃! i, x ∈ (p i).support

-- Store growing chains backward: cons adds a fresh target to the current actor's chain.
-- Every earlier actor already has all neighbors black, so cannot act again.
private abbrev Chain (s : V) := Σ x, G.Walk x s
private def Partial {S : Finset V} (B : Finset V) (p : (s : S) → Chain G s.val) :=
  (∀ i, (p i).2.IsPath ∧ (p i).2.IsChordless) ∧
  (∀ i x, x ∈ (p i).2.support → x ∈ B) ∧ (∀ x ∈ B, ∃! i, x ∈ (p i).2.support) ∧
  ∀ i x, x ∈ (p i).2.support → x ≠ (p i).1 → ∀ y, G.Adj x y → y ∈ B

private lemma seed (S : Finset V) : ∃ p : (s : S) → Chain G s.val, Partial G S p := by
  let p (s : S) : Chain G s.val := ⟨s.val, .nil⟩
  refine ⟨p, fun i => ⟨Walk.IsPath.nil, ?_⟩, ?_, ?_, ?_⟩
  · apply Walk.isChordless_iff_forall_mem_edges.mpr; simp [p]
  · intro i x m; have eq : x = i.val := by simpa [p] using m
    exact eq ▸ i.prop
  · intro x m; refine ⟨⟨x, m⟩, by simp [p], ?_⟩; intro j hj
    exact Subtype.ext (Eq.symm (by simpa [p] using hj))
  · intro i x m ne; exact (ne (by simpa [p] using m)).elim

private lemma chord_cons {u v s : V} {p : G.Walk u s} (e : G.Adj v u) (ch : p.IsChordless)
    (only : ∀ x ∈ p.support, G.Adj v x → x = u) : (p.cons e).IsChordless := by
  apply Walk.isChordless_iff_forall_mem_edges.mpr; intro x y hx hy edge
  change x ∈ v :: p.support at hx; change y ∈ v :: p.support at hy
  rcases List.mem_cons.mp hx with ex | ox <;> rcases List.mem_cons.mp hy with ey | oy
  · exact (edge.ne (ex.trans ey.symm)).elim
  · subst x; rw [only _ oy edge]; exact List.mem_cons_self ..
  · subst y; rw [only _ ox edge.symm, Sym2.eq_swap]; exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (ch.mem_edges ox oy edge)

private lemma advance [DecidableEq V] {S B : Finset V} {p : (s : S) → Chain G s.val}
    (h : Partial G B p) {u v : V} (step : Legal G B u v) :
    ∃ q : (s : S) → Chain G s.val, Partial G (insert v B) q := by
  classical
  obtain ⟨paths, black, unique, dark⟩ := h; obtain ⟨um, white, uv, others⟩ := step
  obtain ⟨i, ui, _⟩ := unique u um
  have endEq : u = (p i).1 := by by_contra ne; exact white (dark i u ui ne v uv)
  subst u
  have notin (j : S) : v ∉ (p j).2.support := fun m => white (black j v m)
  let newPath : Chain G i.val := ⟨v, (p i).2.cons uv.symm⟩
  let q := Function.update p i newPath
  have qi : q i = newPath := Function.update_self ..
  have qj {j : S} (ne : j ≠ i) : q j = p j := Function.update_of_ne ne ..
  have mem (j : S) (x : V) : x ∈ (q j).2.support ↔ (x = v ∧ j = i) ∨ x ∈ (p j).2.support := by
    by_cases eq : j = i
    · subst j; rw [qi]; simp [newPath]
    · rw [qj eq]; simp [eq]
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro j; by_cases eq : j = i
    · subst j; rw [qi]; refine ⟨(paths i).1.cons (notin i), chord_cons G uv.symm (paths i).2 ?_⟩
      intro x xm vx; by_contra ne; exact white (dark i x xm ne _ vx.symm)
    · rw [qj eq]; exact paths j
  · intro j x m; rcases (mem j x).mp m with ⟨rfl, _⟩ | old
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (black j x old)
  · intro x m; rcases mem_insert.mp m with rfl | old
    · refine ⟨i, (mem i x).mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      intro j jm; exact ((mem j x).mp jm).resolve_right (notin j) |>.2
    · obtain ⟨j, jm, only⟩ := unique x old
      refine ⟨j, (mem j x).mpr (Or.inr jm), ?_⟩; intro k km
      exact only k (((mem k x).mp km).resolve_left (fun h => white (h.1 ▸ old)))
  · intro j x m ne y xy; rcases (mem j x).mp m with ⟨rfl, rfl⟩ | old
    · exact (ne (by rw [qi])).elim
    · by_cases eq : x = (p j).1
      · by_cases ji : j = i
        · subst j; subst x; by_cases ey : y = v
          · simp [ey]
          · exact mem_insert_of_mem (others y xy ey)
        · exact (ne ((qj ji).symm ▸ eq)).elim
      · exact mem_insert_of_mem (dark j x old eq y xy)

/-- **Forcing chains give an induced path cover.** For any finite simple graph and any
successful chronological list, there is one induced path per seed, ending at that seed
in the stored reverse order.

Source: Row, [§1, Theorem 1.1 and the definition of forcing chains, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), attributing the bound to Hogben. -/
public theorem chains_of_schedule [Fintype V] [DecidableEq V] (S : Finset V) {l}
    (run : Plays G S l univ) : ∃ a : S → V, ∃ p : (i : S) → G.Walk (a i) i.val, Cover G p := by
  have aux (B : Finset V) (p : (i : S) → Chain G i.val) (h : Partial G B p) {l}
      (ok : Plays G B l univ) : ∃ q : (i : S) → Chain G i.val, Partial G univ q := by
    induction l generalizing B p with
    | nil => exact ⟨p, ok ▸ h⟩
    | cons cmd l ih => obtain ⟨q, qh⟩ := advance G h ok.1; exact ih _ q qh ok.2
  obtain ⟨p, ph⟩ := seed G S; obtain ⟨q, h⟩ := aux S p ph run
  exact ⟨fun i => (q i).1, fun i => (q i).2, h.1, fun x => h.2.2.1 x (mem_univ x)⟩

private noncomputable def cuts (M : Finset (V × V)) (x : V) : Finset (V × V) := by
  classical exact M.filter fun z => (G.deleteEdges {s(z.1, z.2)}).Reachable z.2 x

-- Crossing an edge not selected in the forward direction can never increase the
-- number of target sides containing a vertex. All cuts except this edge are unchanged.
private lemma cuts_subset (M : Finset (V × V)) {x y : V} (e : G.Adj x y)
    (no : (x, y) ∉ M) : cuts G M y ⊆ cuts G M x := by
  classical
  rintro ⟨a, b⟩ m; obtain ⟨inM, path⟩ := mem_filter.mp m; apply mem_filter.mpr; refine ⟨inM, ?_⟩
  by_cases eq : s(x, y) = s(a, b)
  · rcases Sym2.eq_iff.mp eq with ⟨xa, yb⟩ | ⟨xb, ya⟩
    · exact (no (by simpa [xa, yb] using inM)).elim
    · subst x; exact .refl _
  · have edge : (G.deleteEdges {s(a, b)}).Adj x y := deleteEdges_adj.mpr ⟨e, by simpa using eq⟩
    exact path.trans edge.symm.reachable

private lemma cuts_lt (forest : G.IsAcyclic) (M : Finset (V × V)) {x y : V}
    (e : G.Adj x y) (yes : (x, y) ∈ M) (no : (y, x) ∉ M) :
    (cuts G M x).card < (cuts G M y).card := by
  classical
  have sub := cuts_subset G M e.symm no
  have extra : (x, y) ∈ cuts G M y := mem_filter.mpr ⟨yes, .refl _⟩
  have miss : (x, y) ∉ cuts G M x := by
    intro m; have br := isAcyclic_iff_forall_adj_isBridge.mp forest e
    exact (isBridge_iff.mp br) (mem_filter.mp m).2.symm
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => miss (eq.symm ▸ extra)⟩)

private theorem cut_progress [Fintype V] (forest : G.IsAcyclic) (M : Finset (V × V)) (S : Finset V)
    (adj : ∀ x y, (x, y) ∈ M → G.Adj x y) (noBack : ∀ x y, (x, y) ∈ M → (y, x) ∉ M)
    (one : ∀ u v w, (u, v) ∈ M → (u, w) ∈ M → v = w)
    (incoming : ∀ v ∉ S, ∃ u, (u, v) ∈ M) {B : Finset V}
    (sub : S ⊆ B) (unfinished : B ≠ univ) : ∃ u v, (u, v) ∈ M ∧ Legal G B u v := by
  classical
  let W := univ \ B
  have white : W.Nonempty := by
    by_contra! no; apply unfinished; apply eq_univ_of_forall; intro x; by_contra out
    have m : x ∈ W := mem_sdiff.mpr ⟨mem_univ _, out⟩; rw [no] at m; exact notMem_empty _ m
  let rank (v : V) := (cuts G M v).card
  obtain ⟨v, vm, minimal⟩ := exists_min_image W rank white
  have fresh := (mem_sdiff.mp vm).2
  have black {x} (lower : rank x < rank v) : x ∈ B := by
    by_contra out; exact lower.not_ge (minimal x (mem_sdiff.mpr ⟨mem_univ _, out⟩))
  obtain ⟨u, m⟩ := incoming v (fun seed => fresh (sub seed))
  have lower : rank u < rank v := cuts_lt G forest M (adj _ _ m) m (noBack _ _ m)
  refine ⟨u, v, m, black lower, fresh, adj _ _ m, ?_⟩; intro w e ne
  exact black ((card_le_card (cuts_subset G M e (fun z => ne (one u v w m z).symm))).trans_lt lower)

/-- **Bridge-cut scheduling criterion.** In a finite forest select directed edges to serve as
forces. Each actor may have at most one designated target, opposite arcs are not both
selected, and every nonseed must have a designated predecessor. Then the seeds win.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), for forcing chains and the tree equality; the bridge-cut scheduling proof is derived here. -/
public theorem wins_of_arcs [Fintype V] (forest : G.IsAcyclic) (M : Finset (V × V)) (S : Finset V)
    (adj : ∀ x y, (x, y) ∈ M → G.Adj x y) (noBack : ∀ x y, (x, y) ∈ M → (y, x) ∉ M)
    (one : ∀ u v w, (u, v) ∈ M → (u, w) ∈ M → v = w)
    (incoming : ∀ v ∉ S, ∃ u, (u, v) ∈ M) : Wins G S := by
  intro B sub closed; by_contra unfinished
  obtain ⟨u, v, _, black, white, e, other⟩ :=
    cut_progress G forest M S adj noBack one incoming sub unfinished
  exact white (closed u black v e other)

private def follows {I : Type*} {a b : I → V} (p : ∀ i, G.Walk (a i) (b i)) (x y : V) :=
  ∃ i, ∃ j < (p i).length, (p i).getVert j = x ∧ (p i).getVert (j + 1) = y

private lemma path_progress [Fintype V] [DecidableEq V] (forest : G.IsAcyclic)
    {I : Type*} [Fintype I]
    {a b : I → V} (p : ∀ i, G.Walk (a i) (b i)) (cover : Cover G p) {B : Finset V}
    (sub : univ.image a ⊆ B) (unfinished : B ≠ univ) : ∃ u v, follows G p u v ∧ Legal G B u v := by
  classical
  let M := (univ : Finset (V × V)).filter fun z => follows G p z.1 z.2
  have mem (x y : V) : (x, y) ∈ M ↔ follows G p x y := by simp [M]
  have owner {x i j} (m : x ∈ (p i).support) (n : x ∈ (p j).support) := (cover.2 x).unique m n
  suffices more : ∃ u v, (u, v) ∈ M ∧ Legal G B u v by
    obtain ⟨u, v, m, h⟩ := more; exact ⟨u, v, (mem u v).mp m, h⟩
  apply cut_progress G forest M (univ.image a) _ _ _ _ sub unfinished
  · intro x y m; obtain ⟨i, k, le, rfl, rfl⟩ := (mem x y).mp m; exact (p i).adj_getVert_succ le
  · intro x y hit back; obtain ⟨i, k, ki, rfl, rfl⟩ := (mem x y).mp hit
    obtain ⟨j, l, lj, ey, ex⟩ := (mem _ _).mp back
    have eq : j = i := owner (ex ▸ (p j).getVert_mem_support _) ((p i).getVert_mem_support k)
    subst j; have inj := (cover.1 i).1.getVert_injOn
    have one := inj (show l ≤ _ from lj.le) (show k + 1 ≤ _ from ki) ey
    have two := inj (show l + 1 ≤ _ from lj) (show k ≤ _ from ki.le) ex
    omega
  · intro u v w uv uw; obtain ⟨i, k, ki, rfl, rfl⟩ := (mem u v).mp uv
    obtain ⟨j, l, lj, eq, rfl⟩ := (mem _ w).mp uw
    have ji : j = i := owner (eq ▸ (p j).getVert_mem_support _) ((p i).getVert_mem_support k)
    subst j; have lk := (cover.1 i).1.getVert_injOn lj.le ki.le eq; subst l; rfl
  · intro v out; obtain ⟨i, m, _⟩ := cover.2 v
    obtain ⟨k, eq, le⟩ := Walk.mem_support_iff_exists_getVert.mp m
    have pos : k ≠ 0 := by
      rintro rfl; rw [Walk.getVert_zero] at eq; exact out (mem_image.mpr ⟨i, mem_univ _, eq⟩)
    have back : k - 1 + 1 = k := by omega
    refine ⟨_, (mem _ _).mpr ⟨i, k - 1, by omega, rfl, ?_⟩⟩; rwa [back]

/-- **Any chosen starts of a path cover of a finite forest force the forest.** Orient each path
from the selected endpoint to the other. The chosen starts, one per path, form a zero
forcing set. No optimality of the cover or joint choice of endpoint directions is needed.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), for tree path covers; the arbitrary-endpoint version follows here from the bridge cuts. -/
public theorem starts_win [Fintype V] [DecidableEq V] (forest : G.IsAcyclic) {I : Type*} [Fintype I]
    {a b : I → V} (p : ∀ i, G.Walk (a i) (b i)) (cover : Cover G p) : Wins G (univ.image a) := by
  intro B sub closed; by_contra unfinished
  obtain ⟨u, v, _, black, white, e, h⟩ := path_progress G forest p cover sub unfinished
  exact white (closed u black v e h)

/-- **Reversing a family of covering paths.** Reversing the paths exchanges
their two endpoints, not their vertex sets. Chordlessness, simplicity and the unique
owner of each vertex are unchanged.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), undirected induced path covers; this orientation bookkeeping is derived here. -/
public theorem reverse_cover {I : Type*} {a b : I → V} (p : ∀ i, G.Walk (a i) (b i))
    (cover : Cover G p) : Cover G (fun i => (p i).reverse) := by
  refine ⟨fun i => ⟨(cover.1 i).1.reverse, ?_⟩, ?_⟩
  · apply Walk.isChordless_iff_forall_mem_edges.mpr; intro x y hx hy e
    simpa using (cover.1 i).2.mem_edges (by simpa using hx) (by simpa using hy) e
  · intro x; simpa using cover.2 x

private lemma reindex {I J : Type*} {a b : I → V} (p : ∀ i, G.Walk (a i) (b i))
    (cover : Cover G p) (e : J ≃ I) : Cover G (fun j => p (e j)) := by
  refine ⟨fun j => cover.1 _, ?_⟩; intro x; obtain ⟨i, m, one⟩ := cover.2 x
  refine ⟨e.symm i, by dsimp only; rw [e.apply_symm_apply]; exact m, ?_⟩
  intro j jm; exact e.injective (by simpa using one (e j) jm)

/-- **A prescribed seed set is exactly a set of starting endpoints.** In a finite
forest a set wins if and only if it is the set of starts of a partition into induced
paths, one from each seed. No vertex may serve as the start of two paths.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), for path covers and maximal forcing chains; the exact prescribed-start criterion for forests is proved here. -/
public theorem wins_iff_starts [Fintype V] (forest : G.IsAcyclic) (S : Finset V) :
    Wins G S ↔ ∃ t : S → V, ∃ p : (i : S) → G.Walk i.val (t i), Cover G p := by
  classical
  constructor
  · intro win; obtain ⟨l, h⟩ := (wins_iff_schedule G S).mp win
    obtain ⟨a, p, cover⟩ := chains_of_schedule G S h; exact ⟨a, _, reverse_cover G p cover⟩
  · rintro ⟨t, p, cover⟩; have h := starts_win G forest p cover
    have eq : univ.image (Subtype.val : S → V) = S := by ext x; simp
    rwa [eq] at h

/-- **Existence of a cover of size `k`.** The indices name the members of a family of
vertex-disjoint induced paths. Empty families are possible only on the empty graph.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), path cover number. -/
@[expose] public def HasCover (k : ℕ) := ∃ a b : Fin k → V, ∃ p : ∀ i, G.Walk (a i) (b i), Cover G p

private lemma full_win [Fintype V] : Wins G univ := fun _ sub _ => top_unique sub

/-- **Forcing chains bound path-cover size in every finite graph.** No acyclicity is needed in
this direction. A winning set with `k` seeds supplies a partition into exactly `k`
induced paths, including any seeds that never perform a force as singleton paths.

Source: Row, [§1, Theorem 1.1 and forcing chains, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), crediting Hogben. -/
public theorem hasCover_of_wins [Fintype V] (S : Finset V) (win : Wins G S) :
    HasCover G S.card := by
  classical
  obtain ⟨l, h⟩ := (wins_iff_schedule G S).mp win
  obtain ⟨a, p, cover⟩ := chains_of_schedule G S h
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact ⟨_, _, _, reindex G p cover e⟩

/-- **Trees and forests: exact feasible sizes.** A forest has a path cover with `k`
members exactly when it has a zero forcing set of size `k`. This statement retains the
full cardinality, not just a bound on the optimum.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), citing the AIM Minimum Rank–Special Graphs Work Group for trees; the exact-size forest form is derived here. -/
public theorem cover_iff_wins [Fintype V] (forest : G.IsAcyclic) (k : ℕ) :
    HasCover G k ↔ ∃ S : Finset V, S.card = k ∧ Wins G S := by
  classical
  constructor
  · rintro ⟨a, b, p, cover⟩; refine ⟨univ.image a, ?_, starts_win G forest p cover⟩
    have inj : Function.Injective a := by
      intro i j eq; exact (cover.2 (a i)).unique (p i).start_mem_support
        (by rw [eq]; exact (p j).start_mem_support)
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · rintro ⟨S, rfl, h⟩; exact hasCover_of_wins G S h

private lemma hasWinningSize [Fintype V] : ∃ k, ∃ S : Finset V, S.card = k ∧ Wins G S :=
  ⟨_, univ, rfl, full_win G⟩
private lemma hasPathSize [Finite V] : ∃ k, HasCover G k := by
  let _ := Fintype.ofFinite V; exact ⟨_, hasCover_of_wins G univ (full_win G)⟩

/-- **Minimum zero forcing number.** Minimize the cardinality of the initial black set
among all sets whose ordinary single-neighbor forcing closure is the full vertex set.

Source: Row, [§1, p. 277](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=2). -/
public noncomputable def forcingNumber [Fintype V] : ℕ := by
  classical exact Nat.find (hasWinningSize G)

/-- **Undirected induced path-cover number.** Minimize the number of members of a
partition of the vertices into disjoint induced paths. On the empty graph the value is zero.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3); the empty-graph convention is included here. -/
public noncomputable def pathNumber [Fintype V] : ℕ := by classical exact Nat.find (hasPathSize G)

/-- **Path-cover lower bound for zero forcing.** The minimum induced path-cover number
never exceeds the minimum zero forcing number, even on graphs with cycles.

Source: Row, [§1, Theorem 1.1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), attributed there to Hogben. -/
public theorem path_le_forcing [Fintype V] : pathNumber G ≤ forcingNumber G := by
  classical
  obtain ⟨S, eq, h⟩ := Nat.find_spec (hasWinningSize G); rw [forcingNumber, ← eq]
  exact Nat.find_min' (hasPathSize G) (hasCover_of_wins G S h)

/-- **Zero forcing equals path cover in forests.** Both minima count singleton paths;
the equality holds componentwise in the sense that connectedness is not needed.
Acyclicity is needed only to schedule a chosen family of paths, not to extract chains.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), crediting AIM (2008) for the tree case; the cut proof covers disconnected forests as well. -/
public theorem forest_equality [Fintype V] (forest : G.IsAcyclic) :
    forcingNumber G = pathNumber G := by
  classical
  exact le_antisymm (Nat.find_min' (hasWinningSize G) ((cover_iff_wins G forest _).mp
    (Nat.find_spec (hasPathSize G)))) (path_le_forcing G)

/-- **Zero forcing number of a tree.** The least number of initially black vertices is
the least number of vertex-disjoint induced paths covering the tree.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), explicitly crediting the AIM Minimum Rank–Special Graphs Work Group (2008). -/
public theorem tree_equality [Fintype V] (tree : G.IsTree) : forcingNumber G = pathNumber G :=
  forest_equality G tree.isAcyclic

section Execute
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- **Test a single candidate force.** In a finite simple graph, return true exactly when the
actor is black, its target is white and adjacent, and every other neighbor is already black.

Source: Row, [§1, p. 277](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=2), for the color-change rule. -/
@[expose] public def canForce (B : Finset V) (z : V × V) : Bool :=
  decide (z.1 ∈ B ∧ z.2 ∉ B ∧ G.Adj z.1 z.2 ∧ ∀ w, G.Adj z.1 w → w ≠ z.2 → w ∈ B)

private lemma test_eq (B : Finset V) (z : V × V) : canForce G B z = true ↔ Legal G B z.1 z.2 :=
  decide_eq_true_iff

/-- **Execute a chronological forcing search.** From the supplied candidate ordered
pairs repeatedly choose the first legal force, insert its target and record the move.
Return both the move list and the resulting black set. Fuel only bounds the number of
moves: each successful step adds a previously white vertex.

Source: Row, [§1, pp. 277–278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), chronological forcing lists; the finite search is derived here. -/
@[expose] public def greedy (moves : List (V × V)) (B : Finset V) : ℕ → List (V × V) × Finset V
  | 0 => ([], B)
  | k + 1 => match moves.find? (canForce G B) with
    | none => ([], B)
    | some z => let rest := greedy moves (insert z.2 B) k; (z :: rest.1, rest.2)

/-- **Replay correctness for the scheduler.** Every recorded step is legal in its own
state, the final set is the one returned by the search, and no pair outside the supplied
list occurs. This is valid even when there is not enough fuel to finish.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3); the scheduler invariant is derived here. -/
public theorem greedy_spec (moves : List (V × V)) (B : Finset V) (k : ℕ) :
    Plays G B (greedy G moves B k).1 (greedy G moves B k).2 ∧ (greedy G moves B k).1 ⊆ moves := by
  induction k generalizing B with
  | zero => exact ⟨rfl, List.nil_subset _⟩
  | succ k ih =>
    cases eq : moves.find? (canForce G B) with
    | none => simp only [greedy, eq]; exact ⟨rfl, List.nil_subset _⟩
    | some z =>
      simp only [greedy, eq]; have next := ih (insert z.2 B)
      exact ⟨⟨(test_eq ..).mp (List.find?_some eq), next.1⟩,
        List.cons_subset.mpr ⟨List.mem_of_find?_eq_some eq, next.2⟩⟩

private lemma greedy_done (moves : List (V × V)) (S : Finset V)
    (progress : ∀ B, S ⊆ B → B ≠ univ → ∃ z ∈ moves, Legal G B z.1 z.2)
    (B : Finset V) (sub : S ⊆ B) (k : ℕ) (fuel : Fintype.card V ≤ B.card + k) :
    (greedy G moves B k).2 = univ := by
  induction k generalizing B with
  | zero => change B = univ; exact eq_univ_of_card _ (by have := card_le_univ B; omega)
  | succ k ih =>
    cases eq : moves.find? (canForce G B) with
    | none =>
      simp only [greedy, eq]; by_contra no; obtain ⟨z, m, h⟩ := progress B sub no
      exact List.find?_eq_none.mp eq z m ((test_eq ..).mpr h)
    | some z =>
      have step := (test_eq ..).mp (List.find?_some eq); simp only [greedy, eq]
      apply ih _ (sub.trans (subset_insert ..)); rw [card_insert_of_notMem step.2.1]; omega

/-- **Candidate forces along a path family.** Extract the consecutive pairs of each
path, in its chosen direction. Ordering the paths differently may change the interleaving
of the final schedule but cannot change whether a forest cover succeeds.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), for ordered forcing chains. -/
@[expose] public def pathMoves {I : Type*} {a b : I → V} (p : ∀ i, G.Walk (a i) (b i))
    (ix : List I) :=
  ix.flatMap fun i =>
    (List.range (p i).length).map fun k => ((p i).getVert k, (p i).getVert (k + 1))

/-- **Construct a complete legal schedule using only the prescribed path edges.** The
graph must be a finite forest, the paths must form a cover, and the list of path indices
must contain every index. The returned moves replay from the chosen starts to all vertices, never
forcing across a link between paths.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3); the cover-directed scheduler and its proof are derived here. -/
public theorem schedule_from_cover (forest : G.IsAcyclic) {I : Type*} [Fintype I] {a b : I → V}
    (p : ∀ i, G.Walk (a i) (b i)) (cover : Cover G p) (ix : List I) (full : ∀ i, i ∈ ix) :
    let m := pathMoves G p ix; let S := univ.image a
    let l := (greedy G m S (Fintype.card V)).1
    Plays G S l univ ∧ l ⊆ m := by
  let S := univ.image a; let m := pathMoves G p ix
  have progress (B : Finset V) (sub : S ⊆ B) (unfinished : B ≠ univ) :
      ∃ z ∈ m, Legal G B z.1 z.2 := by
    obtain ⟨u, v, ⟨i, k, lt, rfl, rfl⟩, h⟩ := path_progress G forest p cover sub unfinished
    exact ⟨_, List.mem_flatMap.mpr ⟨i, full i, List.mem_map.mpr ⟨k, List.mem_range.mpr lt, rfl⟩⟩, h⟩
  have done := greedy_done G m S progress S (by rfl) (Fintype.card V) (by omega)
  simpa only [done] using greedy_spec G m S (Fintype.card V)

/-- **Decide ordinary zero forcing.** Supply an enumeration of the vertices and test
all ordered pairs as candidate moves. A board is winning exactly when the scheduler ends
with all vertices black, with no appeal to a forest assumption.

Source: Row, [§1, p. 277](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=2), ordinary forcing; this decision procedure is derived here. -/
@[expose] public def check (xs : List V) (S : Finset V) : Bool :=
  decide ((greedy G (xs.product xs) S (Fintype.card V)).2 = univ)

/-- **Decision correctness.** The result equals the closure criterion, for any vertex
ordering listing every vertex. Reordering the search cannot turn a losing set into a
winning one or prevent a winning set from finishing.

Source: Row, [§1, pp. 277–278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=2); implementation correctness is derived here. -/
public theorem check_spec (xs : List V) (full : ∀ x, x ∈ xs) (S : Finset V) :
    check G xs S = true ↔ Wins G S := by
  rw [check, decide_eq_true_eq]; constructor
  · intro done; apply (wins_iff_schedule G S).mpr
    exact ⟨_, done ▸ (greedy_spec G (xs.product xs) S (Fintype.card V)).1⟩
  · intro win; apply greedy_done G _ S _ S (by rfl) _ (by omega)
    intro B sub no; obtain ⟨u, v, h⟩ := next G win sub no
    exact ⟨(u, v), List.mem_product.mpr ⟨full u, full v⟩, h⟩

/-- **Exhaustive feasible-size test.** Accept if some seed set of cardinality at most
`k` passes `check` on the supplied vertex list. When the list contains every vertex, acceptance
is equivalent to the existence of a winning set of size at most `k` (`within_spec`).

Source: Row, [§1, p. 277](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=2), minimizing the number of initial vertices. -/
@[expose] public def within (xs : List V) (k : ℕ) : Bool := decide
  (∃ S ∈ (univ : Finset V).powerset, S.card ≤ k ∧ check G xs S = true)

/-- **Verification at the numerical threshold.** Testing all seed sets up to size `k`
decides whether the mathematical zero forcing number is at most `k`, provided that the supplied
list contains every vertex.

Source: Row, [§1, pp. 277–278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3); this threshold test is derived here. -/
public theorem within_spec (xs : List V) (full : ∀ x, x ∈ xs) (k : ℕ) :
    within G xs k = true ↔ forcingNumber G ≤ k := by
  classical
  rw [within, decide_eq_true_eq]; constructor
  · rintro ⟨S, _, le, h⟩
    exact (Nat.find_min' (hasWinningSize G) ⟨S, rfl, (check_spec G xs full _).mp h⟩).trans le
  · intro le; obtain ⟨S, eq, h⟩ := Nat.find_spec (hasWinningSize G)
    exact ⟨S, mem_powerset.mpr (subset_univ _), eq ▸ le, (check_spec G xs full _).mpr h⟩

end Execute

/-- **Each step adds exactly one black vertex.** A successful schedule has precisely
`|V|−|S|` forces, irrespective of the order in which legal steps are chosen. The formula
also tracks partial plays with an arbitrary final set.

Source: Row, [§1, pp. 277–278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=2), the single-target color-change rule. -/
public theorem plays_card [DecidableEq V] {B T : Finset V} {l} (h : Plays G B l T) :
    T.card = B.card + l.length := by
  induction l generalizing B with
  | nil => exact h ▸ (Nat.add_zero _).symm
  | cons z l ih =>
    have e := ih h.2; rw [card_insert_of_notMem h.1.2.1] at e; simp only [List.length_cons]; omega

/-- **Numerical path-cover feasibility.** A concrete path cover with `k` members gives
an upper bound `k`, and the minimum itself is attained. This equivalence accepts a budget
larger than the number of vertices without requiring a cover of exactly that size.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), path-cover minimization. -/
public theorem pathNumber_le_iff [Fintype V] (k : ℕ) :
    pathNumber G ≤ k ↔ ∃ j ≤ k, HasCover G j := by
  classical
  exact ⟨fun le => ⟨_, le, Nat.find_spec (hasPathSize G)⟩,
    fun ⟨_, le, cover⟩ => (Nat.find_min' (hasPathSize G) cover).trans le⟩

/-- **Independent verifier for a proposed chronological list.** Unlike the scheduler,
replay does not choose moves or skip bad ones. It rejects an illegal force immediately;
on success it returns exactly the final black set.

Source: Row, [§1, pp. 277–278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=2), the single-target rule and chronological lists; the verifier is derived here. -/
@[expose] public def replay [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (B : Finset V) :
    List (V × V) → Option (Finset V)
  | [] => some B
  | z :: l => if canForce G B z then replay (insert z.2 B) l else none

/-- **Replay equivalence.** An accepted list is a chronological play with exactly the
reported final set. In particular, a list accepted with all vertices black certifies a
zero forcing set without a path cover or an assumption on the graph.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3); the executable equivalence is derived here. -/
public theorem replay_spec [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (B T : Finset V) (l) :
    replay G B l = some T ↔ Plays G B l T := by
  induction l generalizing B with
  | nil => simp [replay, Plays]
  | cons z l ih =>
    change (if canForce G B z then _ else none) = some T ↔ Legal G B z.1 z.2 ∧ _
    split_ifs with ok
    · simp [ih, (test_eq ..).mp ok]
    · simp [show ¬Legal G B z.1 z.2 from fun h => ok ((test_eq ..).mpr h)]

end SimpleGraph.ForcingPaths
