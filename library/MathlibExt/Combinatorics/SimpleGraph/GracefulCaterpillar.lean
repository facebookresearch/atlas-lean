/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Function
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Graceful caterpillars and cyclic decompositions

Grow the tree along a spine. At a current vertex labeled zero, a new pendant vertex can take
the next unused maximum. When moving the spine tip to that vertex, reflect all labels. This
preserves absolute edge differences and exchanges the two sides of the threshold.
-/
namespace SimpleGraph.GracefulCaterpillar
open Finset Function Set
variable {V : Type*}

/-- **Difference of the endpoint labels.** The induced edge label is the ordinary absolute
difference of two natural numbers. It does not depend on the order of the endpoints.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (p. 2)][benini2012decompositions]. -/
@[expose] public def gap (f : V → ℕ) : Sym2 V → ℕ := Sym2.lift ⟨fun a b => Nat.dist (f a)
    (f b), fun a b => Nat.dist_comm (f a) (f b)⟩

/-- **Graceful vertex labeling into the integers from zero through `m`.** The vertex labels
are injective but need not use every allowed value. It is the absolute edge differences that
must take every value from one through `m`, exactly once. Thus `m` is the edge count.

Source: A. Rosa, *On certain valuations of the vertices of a graph*, Theory of Graphs (Internat.
Symposium, Rome, July 1966), Gordon and Breach / Dunod, 1967, pp. 349–355 (not read; unverified);
[A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized graceful
labelings* (§1, p. 2)][benini2012decompositions], graceful labeling. -/
@[expose] public def Graceful (G : SimpleGraph V) (m : ℕ) (f : V → ℕ) := Injective f ∧
    (∀ v, f v ≤ m) ∧ Set.BijOn (gap f) G.edgeSet (Set.Icc 1 m)

/-- **Size of a graceful starter.** The maximum allowed difference `m` is the actual edge
count, since each integer from one through `m` occurs exactly once.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§1, p. 2)][benini2012decompositions], graceful labeling definition. -/
public theorem edge_count {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (h : Graceful G m f) :
    G.edgeSet.ncard = m := by
  rw [h.2.2.ncard_eq, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- **An alpha labeling.** One threshold separates the two endpoints of *every* edge:
one has label at most the threshold and the other has label strictly above it. The same
labeling must be graceful. An edgeless singleton is allowed with threshold zero.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§1, p. 2)][benini2012decompositions], classical alpha labeling. -/
@[expose] public def Alpha (G : SimpleGraph V) (m c : ℕ) (f : V → ℕ) :=
    Graceful G m f ∧ c ≤ m ∧ ∀ a b, G.Adj a b → ((f a ≤ c) ↔ ¬(f b ≤ c))

/-- **Partial labeling along an ordered spine.** The root is the current tip. The two
finite sets track vertices and undirected edges already introduced; the number, threshold,
and label function record the current assignment. Values on unseen vertices are immaterial.

Source: A. Rosa, *On certain valuations of the vertices of a graph*, Theory of Graphs (Internat.
Symposium, Rome, July 1966), Gordon and Breach / Dunod, 1967, pp. 349–355 (not read; unverified);
[A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized graceful
labelings* (§2, pp. 3–5)][benini2012decompositions]; rooted growth construction derived here. -/
public structure Stage (V : Type*) where
  /-- **Current spine tip.** The next new vertex is attached here.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§2, pp. 3–5)][benini2012decompositions]; partial labeling construction derived
here. -/
  root : V
  /-- **Current edge count.** In a valid stage this equals the maximum allowed label.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§2, pp. 3–5)][benini2012decompositions]; partial labeling construction derived
here. -/
  size : ℕ
  /-- **Current threshold.** Low labels are at most this number; high labels exceed it.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§2, pp. 3–5)][benini2012decompositions]; partial labeling construction derived
here. -/
  cut : ℕ
  /-- **Current vertex assignment.** Only values on the vertices already seen are used.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§2, pp. 3–5)][benini2012decompositions]; partial labeling construction derived
here. -/
  lab : V → ℕ
  /-- **Introduced vertices.** These are the vertices occupied by the partial labeling.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§2, pp. 3–5)][benini2012decompositions]; partial labeling construction derived
here. -/
  seen : Finset V
  /-- **Introduced edges.** These unordered pairs record the edges already given gaps.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§2, pp. 3–5)][benini2012decompositions]; partial labeling construction derived
here. -/
  edges : Finset (Sym2 V)

/-- **Start at one vertex.** The initial vertex has label zero and no edge is present.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§2, pp. 3–5)][benini2012decompositions]; starting state of the growth
construction. -/
@[expose] public def start (r : V) : Stage V := ⟨r, 0, 0, fun _ => 0, {r}, ∅⟩

/-- **Extend a valid stage using a vertex not yet seen.** On these inputs, a `false` move
keeps the tip and gives the new leaf the next maximum; a `true` move reflects the assignment
and makes the new vertex the zero-labeled tip. The update itself does not check freshness:
reusing the tip inserts a diagonal pair and need not preserve a valid labeling.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (Theorem 2.3, p. 5)][benini2012decompositions], caterpillar labelings; reflected
extension derived here. -/
@[expose] public def grow [DecidableEq V] (s : Stage V) (cmd : V × Bool) : Stage V :=
  let v := cmd.1
  let next := s.size + 1
  { root := if cmd.2 then v else s.root
    size := next
    cut := if cmd.2 then s.size - s.cut else s.cut
    lab := fun x => if x =
      v then (if cmd.2 then 0 else next) else if cmd.2 then next - s.lab x else s.lab x
    seen := insert v s.seen
    edges := insert s(s.root, v) s.edges }

private structure Good (s : Stage V) : Prop where
  root_mem : s.root ∈ s.seen
  zero : s.lab s.root = 0
  cut_le : s.cut ≤ s.size
  bounded : ∀ x ∈ s.seen, s.lab x ≤ s.size
  inj : Set.InjOn s.lab (s.seen : Set V)
  ends : ∀ a b, s(a, b) ∈ s.edges → a ∈ s.seen ∧ b ∈ s.seen ∧ (s.lab a ≤ s.cut ↔ ¬s.lab b ≤ s.cut)
  gaps : Set.BijOn (gap s.lab) (s.edges : Set (Sym2 V)) (Set.Icc 1 s.size)
  cardV : s.seen.card = s.size + 1
  cardE : s.edges.card = s.size

private lemma initial (r : V) : Good (start r) := by
  constructor <;> simp [start, Set.InjOn, Set.BijOn, Set.MapsTo, Set.SurjOn]

private lemma preserve [DecidableEq V] {s : Stage V} (g : Good s) (v : V) (move : Bool) (fresh :
    v ∉ s.seen) : Good (grow s (v, move)) := by
  let t := grow s (v, move); have neq {x : V} (h : x ∈ s.seen) : x ≠ v := fun e => fresh (e ▸ h)
  have old {x : V} (hx : x ∈ s.seen) : t.lab x =
    (if move then s.size + 1 - s.lab x else s.lab x) := by
    simp [t, grow, neq hx]
  have new : t.lab v = (if move then 0 else s.size + 1) := by simp [t, grow]
  have root := old g.root_mem; rw [g.zero] at root
  have edge : s(s.root, v) ∉ s.edges := fun e => fresh (g.ends _ _ e).2.1
  have split {x : V} (hx : x ∈ t.seen) : x = v ∨ x ∈ s.seen := mem_insert.mp hx
  have saved {a b : V} (h : s(a, b) ∈ s.edges) : gap s.lab s(a, b) = gap t.lab s(a, b) := by
    obtain ⟨a', b', _⟩ := g.ends a b h
    have a0 := g.bounded a a'
    have b0 := g.bounded b b'
    change Nat.dist _ _ = Nat.dist _ _; rw [old a', old b']; cases move <;> simp [Nat.dist] ; omega
  have gapNew : gap t.lab s(s.root, v) = s.size + 1 := by
    change Nat.dist _ _ = _; rw [root, new]; cases move <;> simp [Nat.dist]
  have agree : Set.EqOn (gap s.lab) (gap t.lab) (s.edges : Set (Sym2 V)) := by
    intro e he; induction e using Sym2.ind with
    | _ a b => exact saved he
  have bij := g.gaps.congr agree
  have born : gap t.lab s(s.root, v) ∉ Set.Icc 1 s.size := by rw [gapNew]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases move <;> simp [grow, g.root_mem]
  · change t.lab (if move then v else s.root) = 0; cases move <;> simp_all
  · have cap := g.cut_le; cases move <;> simp [grow] <;> omega
  · intro x hx; rcases split hx with eq | mem
    · subst x; change t.lab v ≤ s.size + 1; rw [new]; cases move <;> simp
    · have bd := g.bounded _ mem
      change t.lab x ≤ s.size + 1; rw [old mem]; cases move <;> simp ; omega
  · intro x hx y hy eq
    change t.lab x = t.lab y at eq; rcases split hx with rfl | xm <;> rcases split hy with rfl | ym
    · rfl
    · have bd := g.bounded _ ym; rw [new, old ym] at eq; cases move <;> simp_all <;> omega
    · have bd := g.bounded _ xm; rw [old xm, new] at eq; cases move <;> simp_all ; omega
    · apply g.inj xm ym
      have bx := g.bounded _ xm
      have by' := g.bounded _ ym; rw [old xm, old ym] at eq; cases move <;> simp_all ; omega
  · intro a b mem
    change s(a, b) ∈ insert s(s.root, v) s.edges at mem; rcases mem_insert.mp mem with eq | h
    · have rr : s.root ∈ t.seen := mem_insert_of_mem g.root_mem
      have vv : v ∈ t.seen := mem_insert_self ..
      have cross : t.lab s.root ≤ t.cut ↔ ¬t.lab v ≤ t.cut := by
        rw [root, new]; have cap := g.cut_le; cases move <;> simp [t, grow] ; omega
      rcases Sym2.eq_iff.mp eq with ⟨ra, rb⟩ | ⟨ra, rb⟩
      · subst a; subst b; exact ⟨rr, vv, cross⟩
      · subst a; subst b; exact ⟨vv, rr, by change t.lab v ≤ t.cut ↔ ¬t.lab s.root ≤ t.cut; tauto⟩
    · obtain ⟨am, bm, cross⟩ := g.ends a b h
      refine ⟨mem_insert_of_mem am, mem_insert_of_mem bm, ?_⟩
      change t.lab a ≤ t.cut ↔ ¬t.lab b ≤ t.cut
      rw [old am, old bm]
      have ba := g.bounded a am
      have bb := g.bounded b bm; have cap := g.cut_le; cases move <;> simp [t, grow] <;> omega
  · change Set.BijOn (gap t.lab) (↑(insert s(s.root, v) s.edges)) (Set.Icc 1 (s.size + 1))
    rw [coe_insert]
    convert bij.insert born using 1
    ext d; rw [gapNew]; simp only [Set.mem_insert_iff, Set.mem_Icc]; omega
  · change (insert v s.seen).card = s.size + 1 + 1; rw [card_insert_of_notMem fresh, g.cardV]
  · change (insert s(s.root, v) s.edges).card = s.size + 1; rw [card_insert_of_notMem edge, g.cardE]

/-- **Run a sequence of leaf additions and spine advances.** A valid growth script uses each
new vertex once and none from the starting stage. The fold does not check these conditions.
`true` advances the tip; `false` keeps it. The resulting stage includes labels and threshold.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§2, pp. 3–5)][benini2012decompositions]; explicit growth version derived here.
-/
@[expose] public def run [DecidableEq V] (s : Stage V) (cmd : List (V × Bool)) := cmd.foldl grow s

private lemma vis [DecidableEq V] (cmd : List (V × Bool)) (s : Stage V) (v : V) : v ∈
    (run s cmd).seen ↔ v ∈ s.seen ∨ v ∈ cmd.map Prod.fst := by
  induction cmd generalizing s with
  | nil => simp [run]
  | cons p cmd ih => change v ∈ (run (grow s p) cmd).seen ↔ _; rw [ih]; simp [grow]; tauto

private lemma run_good [DecidableEq V] (cmd : List (V × Bool)) {s : Stage V} (g : Good s) (nd :
    (cmd.map Prod.fst).Nodup) (dis : ∀ v ∈ cmd.map Prod.fst, v ∉ s.seen) : Good (run s cmd) := by
  induction cmd generalizing s with
  | nil => exact g
  | cons p cmd ih =>
    obtain ⟨v, b⟩ := p
    change Good (run (grow s (v, b)) cmd); obtain ⟨new, tail⟩ := List.nodup_cons.mp nd
    refine ih (preserve g v b (dis v (by simp))) tail ?_
    intro w hw h; rcases Finset.mem_insert.mp h with e | m
    · subst w; exact new hw
    · exact dis _ (List.mem_cons_of_mem _ hw) m

private def Legal (G : SimpleGraph V) (r : V) : List (V × Bool) → Prop
  | [] => True
  | (v, b) :: ps => G.Adj r v ∧ Legal G (if b then v else r) ps

private lemma subedges [DecidableEq V] {G : SimpleGraph V} (cmd : List (V × Bool)) (s :
    Stage V) (old : (s.edges : Set (Sym2 V)) ⊆ G.edgeSet) (ok : Legal G s.root cmd) :
      ((run s cmd).edges : Set (Sym2 V)) ⊆ G.edgeSet := by
  induction cmd generalizing s with
  | nil => exact old
  | cons p cmd ih =>
    obtain ⟨v, b⟩ := p; apply ih (grow s (v,
      b)) _ ok.2; intro e he; rcases Finset.mem_insert.mp he with eq | h; · exact eq ▸ ok.1
    exact old h

private lemma from_run [Finite V] [DecidableEq V] {G : SimpleGraph V} (tree : G.IsTree) (r : V)
    (cmd : List (V × Bool)) (nd : (r :: cmd.map Prod.fst).Nodup) (full : ∀ v,
      v ∈ r :: cmd.map Prod.fst) (ok : Legal G r cmd) : let s := run (start r) cmd
    Alpha G G.edgeSet.ncard s.cut s.lab := by
  classical
  let _ := Fintype.ofFinite V
  let s := run (start r) cmd
  obtain ⟨notr, tail⟩ := List.nodup_cons.mp nd
  have g : Good s := run_good cmd (initial r) tail (by
    intro v hv m
    have eq : v = r := Finset.mem_singleton.mp m
    exact notr (eq ▸ hv))
  have seen (v : V) : v ∈ s.seen := by rw [vis]; simpa [start] using full v
  have all : s.seen = Finset.univ := eq_univ_of_forall seen
  have sub := subedges cmd (start r) (G := G) (by simp [start]) ok
  have size : s.size = G.edgeSet.ncard := by
    have c := g.cardV
    rw [all, Finset.card_univ] at c
    have t := tree.ncard_edgeSet_add_one; rw [Nat.card_eq_fintype_card] at t; omega
  have card : G.edgeFinset.card = G.edgeSet.ncard :=
    (G.edgeFinset_card).trans (Set.fintypeCard_eq_ncard _)
  have eq : s.edges = G.edgeFinset := Finset.eq_of_subset_of_card_le
    (fun e he => G.mem_edgeFinset.mpr (sub he)) (by rw [g.cardE, size, card])
  have es : (s.edges : Set (Sym2 V)) = G.edgeSet := by rw [eq, G.coe_edgeFinset]
  refine ⟨⟨fun x y e => g.inj (seen x) (seen y) e, fun x => size ▸ g.bounded x (seen x), ?_⟩,
    size ▸ g.cut_le, ?_⟩
  · rw [← size, ← es]; exact g.gaps
  · intro a b ed; apply (g.ends a b _).2.2; rw [eq]; exact G.mem_edgeFinset.mpr ed

/-- **Commands from an ordered spine and its leaf lists.** Introduce all leaves at one
spine vertex before advancing to the next. An empty list of leaves is permitted anywhere,
so the same construction includes paths and stars.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§2, Def. 2.1, pp. 3–4)][benini2012decompositions], ordered caterpillar spine.
-/
@[expose] public def commands (legs : V → List V) (r : V) (rest : List V) : List (V × Bool) :=
  (legs r).map (fun v => (v, false)) ++ rest.flatMap (fun c => (c, true) :: (legs c).map (fun v =>
    (v, false)))

private lemma targets (legs : V → List V) (r : V) (rest : List V) : r ::
    (commands legs r rest).map Prod.fst = (r :: rest).flatMap (fun v => v :: legs v) := by
  induction rest generalizing r with
  | nil => simp [commands, List.map_map, Function.comp_def]
  | cons a l ih => simp [commands, List.map_flatMap, List.map_map, Function.comp_def]

private lemma leaf_legal (G : SimpleGraph V) (r : V) (l : List V) (tail : List (V × Bool)) (adj :
    ∀ w ∈ l, G.Adj r w) (ok : Legal G r tail) : Legal G r (l.map (fun v => (v, false)) ++ tail) :=
      by
  induction l with
  | nil => exact ok
  | cons v l ih => exact ⟨adj _ (by simp), ih (fun x hx => adj _ (by simp [hx]))⟩

private lemma legal_spine (G : SimpleGraph V) (legs : V → List V) (r : V) (rest : List V)
    (chain : (r :: rest).IsChain G.Adj) (adj : ∀ c ∈ r :: rest, ∀ v ∈ legs c,
      G.Adj c v) : Legal G r (commands legs r rest) := by
  induction rest generalizing r with
  | nil => exact leaf_legal G r _ [] (adj _ (by simp)) trivial
  | cons c l ih =>
    apply leaf_legal _ _ _ _ (adj _ (by simp)); refine ⟨(List.isChain_cons_cons.mp chain).1, ?_⟩
    exact ih c (List.isChain_cons_cons.mp chain).2 (fun x hx => adj _ (List.mem_cons_of_mem _ hx))

/-- **Rosa labeling from an explicit caterpillar spine.** In a finite tree, list the
vertices of a path in order and the leaves attached at each. If these rows cover the vertex
set exactly once, the returned labels are graceful and the returned threshold separates
every edge. No assumption about a labeling, or any bound on the leaf multiplicities, is used.

Source: A. Rosa, *On certain valuations of the vertices of a graph*, Theory of Graphs (Internat.
Symposium, Rome, July 1966), Gordon and Breach / Dunod, 1967, pp. 349–355 (not read; unverified);
[A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized graceful
labelings* (§2, pp. 3–5)][benini2012decompositions], classical caterpillar alpha labeling. -/
public theorem alpha_of_spine [Finite V] [DecidableEq V] {G : SimpleGraph V} (tree : G.IsTree)
    (legs : V → List V) (r : V) (rest : List V) (chain : (r :: rest).IsChain G.Adj)
      (adj : ∀ c ∈ r :: rest, ∀ v ∈ legs c, G.Adj c v) (once : ((r :: rest).flatMap
        fun c => c :: legs c).Nodup) (cover : ∀ v, v ∈ (r :: rest).flatMap
          (fun c => c :: legs c)) : let s := run (start r) (commands legs r rest)
    Alpha G G.edgeSet.ncard s.cut s.lab := by
  apply from_run tree _ _ _ _ (legal_spine G legs r rest chain adj)
  · rwa [targets]
  · rwa [targets]

/-- **A tree with a spine containing every nonleaf.** After choosing a simple path, each
vertex outside its support has at most one neighbor. The spine may consist of just a single
vertex. This covers ordinary undirected caterpillars, not just binary or rooted ones.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (Def. 2.1 and the following paragraph, p. 3)][benini2012decompositions]. -/
@[expose] public def IsCaterpillar (G : SimpleGraph V) := G.IsTree ∧ ∃ a b : V, ∃ p :
    G.Walk a b, p.IsPath ∧ ∀ v ∉ p.support, ∀ x y, G.Adj v x → G.Adj v y → x = y

private lemma dominated {G : SimpleGraph V} (tree : G.IsTree) {a b : V} (p : G.Walk a b) (leaf :
    ∀ v ∉ p.support, ∀ x y, G.Adj v x → G.Adj v y → x =
      y) {v : V} (out : v ∉ p.support) : ∃ c ∈ p.support, G.Adj c v := by
  obtain ⟨q, path, _⟩ := tree.existsUnique_path v a; cases q with
  | nil => exact (out p.start_mem_support).elim
  | @cons _ c _ vc q => cases q with
    | nil => exact ⟨a, p.start_mem_support, vc.symm⟩
    | @cons _ z _ cz q =>
      refine ⟨c, ?_, vc.symm⟩
      by_contra miss
      have eq := leaf c miss v z vc.symm cz
      have ne := (Walk.cons_isPath_iff ..).mp path |>.2
      exact ne (eq.symm ▸ List.mem_cons_of_mem c q.start_mem_support)

/-- **Every finite caterpillar admits an alpha labeling.** Choose any simple spine
containing the nonleaves, group each remaining vertex at a neighboring spine vertex, and
apply the reflected extension construction. This is an existence theorem on the graph's
original labels; `alpha_of_spine` certifies the executable construction `run` on the given rows.

Source: A. Rosa, *On certain valuations of the vertices of a graph*, Theory of Graphs (Internat.
Symposium, Rome, July 1966), Gordon and Breach / Dunod, 1967, pp. 349–355 (not read; unverified);
[A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized graceful
labelings* (Def. 2.1, p. 3, and Theorem 2.3, p. 5)][benini2012decompositions]. -/
public theorem exists_alpha [Finite V] {G : SimpleGraph V} (cat : IsCaterpillar G) :
    ∃ f c, Alpha G G.edgeSet.ncard c f := by
  classical
  obtain ⟨tree, a, b, p, path, leaf⟩ := cat
  let _ := Fintype.ofFinite V
  let par (v : V) := if h : v ∈ p.support then v else (dominated tree p leaf h).choose
  let legs (c : V) := (Finset.univ.filter (fun v => v ∉ p.support ∧ par v = c)).toList
  have mem (v c : V) : v ∈ legs c ↔ v ∉ p.support ∧ par v = c := by simp [legs]
  have chosen {v : V} (out : v ∉ p.support) : par v ∈ p.support ∧ G.Adj (par v) v := by
    simpa [par, out] using (dominated tree p leaf out).choose_spec
  have owns {c v : V} (hc : c ∈ p.support) (hv : v ∈ c :: legs c) : par v = c := by
    rcases List.mem_cons.mp hv with eq | m
    · subst v; simp [par, hc]
    · exact ((mem _ _).mp m).2
  have nd : (p.support.flatMap (fun c => c :: legs c)).Nodup := by
    apply List.nodup_flatMap.mpr; constructor
    · intro c hc; exact List.nodup_cons.mpr ⟨fun h => ((mem ..).mp h).1 hc, Finset.nodup_toList _⟩
    · apply path.support_nodup.imp_of_mem
      intro x y hx hy ne v vx vy; exact ne ((owns hx vx).symm.trans (owns hy vy))
  have full (v : V) : v ∈ p.support.flatMap (fun c => c :: legs c) := by
    apply List.mem_flatMap.mpr; by_cases m : v ∈ p.support; · exact ⟨v, m, by simp⟩
    exact ⟨par v, (chosen m).1, List.mem_cons_of_mem _ ((mem ..).mpr ⟨m, rfl⟩)⟩
  have adj (c : V) (_ : c ∈ p.support) (v : V) (hv : v ∈ legs c) : G.Adj c v := by
    obtain ⟨out, eq⟩ := (mem ..).mp hv; exact eq ▸ (chosen out).2
  have chain := p.isChain_adj_support; cases e : p.support with
  | nil => exact (p.support_ne_nil e).elim
  | cons r rs =>
    rw [e] at nd full adj chain; exact ⟨_, _, alpha_of_spine tree legs r rs chain adj nd full⟩

private abbrev K (m : ℕ) := ZMod (2 * m + 1)

private lemma mod_inj {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) (eq : (a : K m) = b) : a = b := by
  have h := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt (by omega : a < 2 * m + 1), ZMod.val_natCast_of_lt
    (by omega : b < 2 * m + 1)] at h

private lemma short_ne_neg {m d e : ℕ} (hd : d ∈ Set.Icc 1 m) (he : e ∈ Set.Icc 1 m) : (d :
    K m) ≠ -(e : K m) := by
  intro eq; have de : ((d + e:ℕ):K m) = 0 := by rw [Nat.cast_add, eq, neg_add_cancel]
  have da := hd.1; have db := hd.2; have ea := he.1; have eb := he.2
  have val := congrArg ZMod.val de
  rw [ZMod.val_natCast_of_lt (by omega : d + e < 2 * m + 1), ZMod.val_zero] at val; omega

private lemma val_short {m : ℕ} {x y : K m} (ne : x ≠ y) (long : ¬(y - x).val ≤ m) :
    (x - y).val ≤ m := by
  have nz : y - x ≠ 0 := sub_ne_zero.mpr ne.symm; have alt : x - y=-(y - x) := by abel
  rw [alt, ZMod.neg_val, ite_eq_right nz]; omega

/-- **Short orientation in the odd cyclic group.** Orient an unordered nonloop pair so
that its forward modular difference has representative in `1,…,m`. Exactly one direction
is that short in a cycle of length `2m+1`.

Source: A. Rosa, *On certain valuations of the vertices of a graph*, Theory of Graphs (Internat.
Symposium, Rome, July 1966), Gordon and Breach / Dunod, 1967, pp. 349–355 (not read; unverified);
[A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized graceful
labelings* (§1, p. 1)][benini2012decompositions], cyclic systems from graceful labelings; explicit
orientation derived here. -/
@[expose] public def shortPair {m : ℕ} (x y : ZMod (2 * m + 1)) := if (y - x).val ≤ m then
    (x, y) else (y, x)

private lemma short_spec {m : ℕ} {x y : K m} (ne : x ≠ y) : let q := shortPair (m := m) x y
(q.2 - q.1).val ∈ Set.Icc 1 m ∧ s(q.1, q.2) = s(x, y) := by
  dsimp only; unfold shortPair; split <;> rename_i d
  · refine ⟨⟨?_, d⟩, rfl⟩
    change 1 ≤ (y - x).val
    have : y - x ≠ 0 := sub_ne_zero.mpr ne.symm
    have : (y - x).val ≠ 0 := fun eq => this (by rw [← ZMod.natCast_zmod_val (y - x), eq]; simp)
    omega
  · refine ⟨⟨?_, val_short ne d⟩, Sym2.eq_swap⟩
    change 1 ≤ (x - y).val
    have : x - y ≠ 0 := sub_ne_zero.mpr ne
    have : (x - y).val ≠ 0 := fun eq => this (by rw [← ZMod.natCast_zmod_val (x - y), eq]; simp)
    omega

private lemma oriented {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) (e :
    G.edgeSet) : ∃ a b, G.Adj a b ∧ f a < f b ∧ e.val = s(a, b) := by
  obtain ⟨e, he⟩ := e; induction e using Sym2.ind with
  | _ a b =>
    change G.Adj a b at he; rcases lt_or_gt_of_ne (g.1.ne he.ne) with lt | gt
    · exact ⟨a, b, he, lt, rfl⟩
    · exact ⟨b, a, he.symm, gt, Sym2.eq_swap⟩

private lemma gap_rise {f : V → ℕ} {a b : V} (h : f a < f b) : gap f s(a, b) = f b - f a :=
    Nat.dist_eq_sub_of_le h.le

/-- **Translate the vertex labels of the starter.** At shift `t`, the label `f(v)` is
placed at `t+f(v)` modulo `2m+1`. This map is injective for a graceful labeling, even if
the graph has isolated vertices.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§1, pp. 1–2)][benini2012decompositions], cyclic decompositions. -/
@[expose] public def place {m : ℕ} (f : V → ℕ) (t : ZMod (2 * m + 1)) (v : V) := t + (f v:ZMod
    (2 * m + 1))

private lemma place_inj {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) (t : K m) :
    Injective (place f t) := fun a b eq => g.1 (mod_inj (g.2.1 a) (g.2.1 b) (add_left_cancel eq))

private lemma rise_diff {m : ℕ} {f : V → ℕ} (t : K m) {a b : V} (lt : f a < f b) :
    place f t b - place f t a = ((f b - f a:ℕ):K m) := by
  rw [Nat.cast_sub lt.le]; unfold place; abel

private lemma edge_inj {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) : Injective
    (fun p : K m × G.edgeSet => Sym2.map (place f p.1) p.2.val) := by
  rintro ⟨t, e⟩ ⟨u, h⟩ eq
  obtain ⟨a, b, ab, lt, E⟩ := oriented g e; obtain ⟨c, d, cd, lt', H⟩ := oriented g h
  change Sym2.map (place f t) e.val = Sym2.map (place f u) h.val at eq
  rw [E, H] at eq; rcases Sym2.eq_iff.mp eq with same | swap
  · obtain ⟨ac, bd⟩ := same; have modEq := rise_diff t lt; rw [ac, bd, rise_diff u lt'] at modEq
    have dif := mod_inj (m := m) (Nat.sub_le .. |>.trans (g.2.1 d)) (Nat.sub_le .. |>.trans
      (g.2.1 b)) modEq
    have edge : s(a, b) = s(c, d) := g.2.2.injOn (show s(a, b) ∈ G.edgeSet from
      ab) (show s(c, d) ∈ G.edgeSet from cd) (by rw [gap_rise lt, gap_rise lt', dif])
    have xeq : a = c := by
      rcases Sym2.eq_iff.mp edge with h | ⟨h1, h2⟩
      · exact h.1
      · subst c; subst d; omega
    have shift : t = u := by subst c; exact add_right_cancel ac
    exact Prod.ext shift (Subtype.ext (E.trans (edge.trans H.symm)))
  · obtain ⟨ad, bc⟩ := swap
    have modEq := rise_diff t lt
    rw [ad, bc, show place f u c - place f u d=-(place f u d - place f u c) by abel,
      rise_diff u lt'] at modEq
    have bd := g.2.1 b
    have dd := g.2.1 d
    exact (short_ne_neg (m := m) (d := f b - f a) (e :=
      f d - f c) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ modEq.symm).elim

private lemma rise_exists {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) {k : ℕ}
    (hk : k ∈ Set.Icc 1 m) : ∃ a b, G.Adj a b ∧ f a + k = f b := by
  obtain ⟨e, mem, eq⟩ := g.2.2.surjOn hk
  obtain ⟨a, b, ab, lt, E⟩ := oriented g ⟨e, mem⟩
  change e = s(a, b) at E; rw [E, gap_rise lt] at eq; exact ⟨a, b, ab, by omega⟩

private lemma decode_exists {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) {x y :
    K m} (ne : x ≠ y) : ∃ p : K m × G.edgeSet, Sym2.map (place f p.1) p.2.val = s(x, y) := by
  let q := shortPair (m := m) x y
  obtain ⟨hd, pair⟩ := short_spec ne; obtain ⟨a, b, ed, sum⟩ := rise_exists g hd
  let t : K m := q.1 - (f a:K m); refine ⟨⟨t, ⟨s(a, b), ed⟩⟩, ?_⟩; have lo : place f t a = q.1 := by
    unfold place t; abel
  have add : (f a:K m) + (q.2 - q.1) = f b := by
    rw [← ZMod.natCast_zmod_val (q.2 - q.1), ← Nat.cast_add, sum]
  have hi : place f t b = q.2 := by unfold place t; rw [← add]; abel
  change s(place f t a, place f t b) = _; rw [lo, hi]; exact pair

/-- **Unique base edge and translate of every edge of the complete graph.** Each unordered
nonloop pair modulo `2m+1` has exactly one representation by an unordered edge of the base
graph in a translated copy. This is a partition of actual edges, not only an edge-count identity.

Source: A. Rosa, *On certain valuations of the vertices of a graph*, Theory of Graphs (Internat.
Symposium, Rome, July 1966), Gordon and Breach / Dunod, 1967, pp. 349–355 (not read; unverified);
[A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized graceful
labelings* (§1, p. 1)][benini2012decompositions], cyclic systems of order `2m+1`. -/
public theorem unique_translate {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f)
    {x y : ZMod (2 * m + 1)} (ne : x ≠ y) : ∃! p : ZMod (2 * m + 1) × G.edgeSet, Sym2.map
      (place f p.1) p.2.val = s(x, y) := by
  obtain ⟨p, h⟩ := decode_exists g ne; exact ⟨p, h, fun z hz => edge_inj g (hz.trans h.symm)⟩

/-- **The translated copy as an actual subgraph.** The vertices are the translated labels
and the edges are exactly the translates of base edges. This retains any isolated vertices
of the starter. It does not take the induced graph on the placed labels.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§1, p. 1)][benini2012decompositions], blocks of a graph decomposition. -/
@[expose] public def copy {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) (t :
    ZMod (2 * m + 1)) : (⊤ : SimpleGraph (ZMod (2 * m + 1))).Subgraph where
  verts := Set.range (place f t)
  Adj x y := ∃ a b, G.Adj a b ∧ place f t a = x ∧ place f t b = y
  adj_sub := by rintro x y ⟨a, b, edge, rfl, rfl⟩; exact (place_inj g t).ne edge.ne
  edge_vert := by rintro x y ⟨a, b, edge, eq, eq'⟩; exact ⟨a, eq⟩
  symm := ⟨by rintro x y ⟨a, b, ed, eq, eq'⟩; exact ⟨b, a, ed.symm, eq', eq⟩⟩

/-- **Each block is a copy of the starter.** Translation is a bijection onto the subgraph's
own vertex type and preserves and reflects its adjacency, including for nonspanning starters.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§1, p. 1)][benini2012decompositions], isomorphic blocks. -/
public noncomputable def copyIso {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f)
    (t : ZMod (2 * m + 1)) : G ≃g (copy g t).coe where
  toEquiv := Equiv.ofInjective _ (place_inj g t)
  map_rel_iff' := by
    intro a b
    change (∃ u v, G.Adj u v ∧ place f t u = place f t a ∧ place f t v = place f t b) ↔ G.Adj a b
    constructor
    · rintro ⟨u, v, ed, ua, vb⟩; rw [← place_inj g t ua, ← place_inj g t vb]; exact ed
    · intro ed; exact ⟨a, b, ed, rfl, rfl⟩

private lemma edge_copy {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) (t : K m)
    (x y : K m) : (copy g t).Adj x y ↔ ∃ e : G.edgeSet, Sym2.map (place f t) e.val = s(x, y) := by
  constructor
  · rintro ⟨a, b, ed, rfl, rfl⟩; exact ⟨⟨s(a, b), ed⟩, rfl⟩
  · rintro ⟨e, eq⟩; obtain ⟨a, b, ed, _, E⟩ :=
      oriented g e; rw [E] at eq; rcases Sym2.eq_iff.mp eq with h | h; · exact ⟨a, b, ed, h.1, h.2⟩
    exact ⟨b, a, ed.symm, h.2, h.1⟩

private lemma copy_partition {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) (e :
    (⊤ : SimpleGraph (K m)).edgeSet) : ∃! t : K m, e.val ∈ (copy g t).edgeSet := by
  obtain ⟨e, he⟩ := e; induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨⟨t, b⟩, mem, unique⟩ := unique_translate g (x := x) (y := y) he
    change ∃! t, (copy g t).Adj x y
    refine ⟨t, (edge_copy ..).mpr ⟨b, mem⟩, ?_⟩
    intro u h; obtain ⟨c, eq⟩ := (edge_copy ..).mp h; exact congrArg Prod.fst (unique (u, c) eq)

private lemma distinct_copies {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) (hm :
    0 < m) : Injective (copy g) := by
  obtain ⟨a, b, ed, _⟩ := rise_exists g (k := 1) ⟨le_rfl, hm⟩
  intro t u eq; let x := place f t a; let y := place f t b
  have ne : x ≠ y := (place_inj g t).ne ed.ne
  let e : (⊤ : SimpleGraph (K m)).edgeSet := ⟨s(x, y), ne⟩
  have mem : e.val ∈ (copy g t).edgeSet := ⟨a, b, ed, rfl, rfl⟩
  exact (copy_partition g e).unique mem (eq ▸ mem)

private lemma shift {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) (d t x y :
    K m) : (copy g (d + t)).Adj (d + x) (d + y) ↔ (copy g t).Adj x y := by
  change (∃ a b, G.Adj a b ∧ d + t + (f a:K m) = d + x ∧ d + t + (f b:K m) = d + y) ↔
    (∃ a b, G.Adj a b ∧ t + (f a:K m) = x ∧ t + (f b:K m) = y)
  simp only [add_assoc, add_right_inj]

private lemma shift_verts {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g : Graceful G m f) (d t x :
    K m) : d + x ∈ (copy g (d + t)).verts ↔ x ∈ (copy g t).verts := by
  change (∃ a, d + t + (f a:K m) = d + x) ↔ (∃ a, t + (f a:K m) = x)
  simp only [add_assoc, add_right_inj]

/-- **Cyclic decomposition from any graceful labeling.** For positive size `m`, all `2m+1`
shifts give distinct isomorphic subgraphs of the complete graph. Each unordered edge belongs
to exactly one block. Translation by any group element carries the vertices and adjacency of
one block to the next indicated block; in particular adding one cyclically permutes them.

Source: A. Rosa, *On certain valuations of the vertices of a graph*, Theory of Graphs (Internat.
Symposium, Rome, July 1966), Gordon and Breach / Dunod, 1967, pp. 349–355 (not read; unverified);
[A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized graceful
labelings* (§1, p. 1)][benini2012decompositions], the cyclic `G`-system of order `2m+1`. -/
public theorem cyclic_decomposition {G : SimpleGraph V} {m : ℕ} {f : V → ℕ} (g :
    Graceful G m f) (hm : 0 < m) : Injective (copy g) ∧ (∀ t, Nonempty (G ≃g (copy g t).coe)) ∧
      (∀ e : (⊤ : SimpleGraph (ZMod (2 * m + 1))).edgeSet, ∃! t, e.val ∈ (copy g t).edgeSet) ∧
        (∀ d t x, d + x ∈ (copy g (d + t)).verts ↔ x ∈ (copy g t).verts) ∧
          ∀ d t x y, (copy g (d + t)).Adj (d + x) (d + y) ↔ (copy g t).Adj x y :=
            ⟨distinct_copies g hm, fun t => ⟨copyIso g t⟩, copy_partition g, shift_verts g, shift g⟩

/-- **Decode a pair of residues.** Pick the short orientation, look up its positive gap,
and subtract the smaller base label from the first residue to obtain each candidate shift.
For a graceful labeling and distinct residues there is exactly one result. The decoder does
not verify gracefulness; a loop always gives the empty set.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§1, pp. 1–2)][benini2012decompositions]; direct finite decoder derived here. -/
@[expose] public def decode [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (f : V →
      ℕ) (x y : ZMod (2 * m + 1)) : Finset (ZMod (2 * m + 1) × Sym2 V) :=
  let q := shortPair (m := m) x y
  let d := (q.2 - q.1).val
  if x = y then ∅ else ((Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧
    f p.1 + d = f p.2)).image (fun p => (q.1 - (f p.1:ZMod (2 * m + 1)), s(p.1, p.2)))

private lemma decode_sound [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (f : V → ℕ) {x y : K m} {z : K m × Sym2 V}
      (mem : z ∈ decode G m f x y) : z.2 ∈ G.edgeSet ∧ Sym2.map (place f z.1) z.2 = s(x, y) := by
  classical
  by_cases eq : x = y; · simp [decode, eq] at mem
  let q := shortPair (m := m) x y
  rw [decode, ite_eq_right eq] at mem
  obtain ⟨⟨a, b⟩, ok, rfl⟩ := mem_image.mp mem; obtain ⟨ed, sum⟩ := (mem_filter.mp ok).2
  refine ⟨ed, ?_⟩; have add : (f a:K m) + (q.2 - q.1) = f b := by
    rw [← ZMod.natCast_zmod_val (q.2 - q.1), ← Nat.cast_add, sum]
  change s(q.1 - (f a:K m) + f a, q.1 - (f a:K m) + f b) = _
  rw [sub_add_cancel, ← add, show q.1 - (f a:K m) + ((f a:K m) + (q.2 - q.1)) = q.2 by abel]
  exact (short_spec eq).2

/-- **Exact decoder semantics.** For a graceful labeling and distinct residues, membership
in the decoder output is equivalent to being a base edge whose indicated translate equals
the given pair. Thus the decoder actually returns the unique owner in `unique_translate`.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§1, p. 1)][benini2012decompositions]; verified finite inversion of the cyclic
partition. -/
public theorem mem_decode_iff [Fintype V] [DecidableEq V] {G :
    SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {f : V →
      ℕ} (g : Graceful G m f) {x y : ZMod (2 * m + 1)} (ne : x ≠ y) (z : ZMod
        (2 * m + 1) × Sym2 V) : z ∈ decode G m f x y ↔ z.2 ∈ G.edgeSet ∧
          Sym2.map (place f z.1) z.2 = s(x, y) := by
  refine ⟨decode_sound f, ?_⟩
  rintro ⟨mem, eq⟩
  let q := shortPair (m := m) x y; obtain ⟨a, b, ab, sum⟩ := rise_exists g (short_spec ne).1
  let w : K m × Sym2 V := (q.1 - (f a:K m), s(a, b)); have win : w ∈ decode G m f x y := by
    rw [decode, ite_eq_right ne]
    exact mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, ab, sum⟩, rfl⟩
  have we := decode_sound f win
  have same := edge_inj g (a₁ := (w.1, ⟨w.2, we.1⟩)) (a₂ := (z.1, ⟨z.2, mem⟩)) (we.2.trans eq.symm)
  have wz : w = z := congrArg (fun p : K m × G.edgeSet => (p.1, p.2.val)) same; exact wz ▸ win

/-- **A cyclic caterpillar system with an alpha-labeled starter.** For each nontrivial
finite caterpillar there are a labeling and one threshold, and its translated copies give
a partition of the edges of the complete graph of order twice the edge count plus one.
The copies are isomorphic on their own vertex sets, not on all the ambient vertices.

Source: A. Rosa, *On certain valuations of the vertices of a graph*, Theory of Graphs (Internat.
Symposium, Rome, July 1966), Gordon and Breach / Dunod, 1967, pp. 349–355 (not read; unverified);
[A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized graceful
labelings* (§1, p. 1 and §2, p. 3)][benini2012decompositions], the classical cyclic system and
caterpillar results. -/
public theorem caterpillar_system [Finite V] {G : SimpleGraph V} (cat : IsCaterpillar G) (pos :
    0 < G.edgeSet.ncard) : ∃ f c, ∃ h : Alpha G G.edgeSet.ncard c f, Injective (copy h.1) ∧
      (∀ t, Nonempty (G ≃g (copy h.1 t).coe)) ∧ ∀ e : (⊤ : SimpleGraph (ZMod
        (2 * G.edgeSet.ncard + 1))).edgeSet, ∃! t, e.val ∈ (copy h.1 t).edgeSet := by
  obtain ⟨f, c, h⟩ := exists_alpha cat
  have th := cyclic_decomposition h.1 pos; exact ⟨f, c, h, th.1, th.2.1, th.2.2.1⟩

/-- **Check a proposed alpha labeling on finite data.** Check vertex injectivity, bounds,
coverage and nonrepetition of the actual edge gaps, and separation by the supplied threshold.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (definitions, §1, p. 2)][benini2012decompositions]; finite certificate check. -/
@[expose] public def checkAlpha [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] (m c : ℕ) (f : V → ℕ) : Bool :=
  let S := G.edgeFinset
  let D := Finset.Icc 1 m
  decide ((∀ a b, f a = f b → a = b) ∧ (∀ v, f v ≤ m) ∧ S.image (gap f) = D ∧
    (∀ a ∈ S, ∀ b ∈ S, gap f a = gap f b → a = b) ∧ c ≤ m ∧ ∀ a b, G.Adj a b → (f a ≤ c ↔ ¬f b ≤ c))

/-- **Correctness of the finite labeling check.** A passing computation certifies a
bijection from unordered edges to the whole difference interval, not merely distinct vertex
labels or distinct edge differences.

Source: [A. Benini and A. Pasotti, *Decompositions of complete multipartite graphs via generalized
graceful labelings* (§1, p. 2)][benini2012decompositions]; exact finite certificate interpretation.
-/
public theorem checkAlpha_iff [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] (m c : ℕ) (f : V → ℕ) : checkAlpha G m c f = true ↔
      Alpha G m c f := by
  unfold checkAlpha; rw [decide_eq_true_eq]; constructor
  · rintro ⟨inj, bd, img, one, cap, cross⟩
    have eq := congrArg (fun s : Finset ℕ => (s : Set ℕ)) img
    rw [coe_image, G.coe_edgeFinset, coe_Icc] at eq
    exact ⟨⟨fun _ _ => inj _ _, bd, fun e he => eq ▸ Set.mem_image_of_mem _ he,
      fun a ha b hb => one a (G.mem_edgeFinset.mpr ha) b (G.mem_edgeFinset.mpr hb), eq.ge⟩, cap,
        cross⟩
  · rintro ⟨⟨inj, bd, bij⟩, cap, cross⟩
    refine ⟨fun _ _ e => inj e, bd, ?_, fun _ ha _ hb => bij.injOn (G.mem_edgeFinset.mp ha)
      (G.mem_edgeFinset.mp hb), cap, cross⟩
    apply Finset.coe_injective; rw [coe_image, G.coe_edgeFinset, coe_Icc, bij.image_eq]

end SimpleGraph.GracefulCaterpillar
