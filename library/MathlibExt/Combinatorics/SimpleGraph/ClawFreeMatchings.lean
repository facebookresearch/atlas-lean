/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ClawFreeIndependencePoly
public import MathlibExt.Combinatorics.Matching.GallaiEdmonds
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finset.Max

/-!
# Sumner–Las Vergnas matchings in claw-free graphs

Work in each connected component of a finite claw-free graph separately. Start with a simple
path on a preconnected induced carrier, growing end first. If neither adding a new neighbor
nor swapping the first two vertices and adding a new neighbor is possible, deleting the end
edge leaves the remainder preconnected. Repeating in each component gives a matching on the
original labels, leaving one uncovered vertex precisely in odd components.

The blocked-edge proof separates the two-vertex path case from the longer one.
On a longer path its remaining prefix lies in a single component. A different
component must have a neighbor of the predecessor, since it cannot touch the end.
Avoiding an induced claw then supplies the missing shortcut for a swap-extension.

The implementation scans the supplied labels and restarts a path after every pair;
it makes no linear-time claim. Its replay checker independently verifies the actual
matching and the parity-sized set of uncovered vertices.
-/
namespace SimpleGraph.ClawFreeMatchings
open Finset Function
open MathlibExt.Combinatorics.Matching
variable {V : Type*} (G : SimpleGraph V)

private def Reach (S : Finset V) (x y : V) := ∃ (xm : x ∈ S) (ym : y ∈ S), (G.induce (S :
    Set V)).Reachable ⟨x, xm⟩ ⟨y, ym⟩
private lemma self {S : Finset V} {x : V} (xm : x ∈ S) : Reach G S x x := ⟨xm, xm, .refl _⟩
private lemma back {S : Finset V} {x y : V} : Reach G S x y ↔ Reach G S y x := by
  constructor <;> rintro ⟨a, b, p⟩ <;> exact ⟨b, a, p.symm⟩
private lemma link {S : Finset V} {x y z : V} (p : Reach G S x y) (q : Reach G S y z) :
    Reach G S x z := by
  obtain ⟨a, _, p⟩ := p; obtain ⟨_, c, q⟩ := q; exact ⟨a, c, p.trans q⟩
private lemma step {S : Finset V} {x y : V} (xm : x ∈ S) (ym : y ∈ S) (e : G.Adj x y) :
    Reach G S x y := ⟨xm, ym, (show (G.induce (S : Set V)).Adj ⟨x, xm⟩ ⟨y, ym⟩ from e).reachable⟩
private lemma all_reach {S : Finset V} : (G.induce (S :
    Set V)).Preconnected ↔ ∀ x ∈ S, ∀ y ∈ S, Reach G S x y := by
  refine ⟨fun h _ xm _ ym => ⟨xm, ym, h _ _⟩, ?_⟩
  intro h x y; obtain ⟨_, _, p⟩ := h x.val x.prop y.val y.prop; exact p
private lemma separation {S : Finset V} {P : V → Prop} (conn : (G.induce (S :
    Set V)).Preconnected) {x y : V} (xm : x ∈ S) (ym : y ∈ S) (px : P x) (py : ¬P y) : ∃ u ∈ S,
      ∃ v ∈ S, P u ∧ ¬P v ∧ G.Adj u v := by
  by_contra! no
  obtain ⟨p⟩ := conn ⟨x, xm⟩ ⟨y, ym⟩
  have keep {a b : ↥(S : Set V)} (q : (G.induce (S : Set V)).Walk a b) (ha : P a.val) : P b.val :=
    by
    induction q with
    | nil => exact ha
    | @cons a b _ e _ ih =>
      apply ih; by_contra bad; exact no a a.prop b b.prop ha bad e
  exact py (keep p px)

/-- **A simple path on a supplied induced carrier.** The path is stored in
reverse traversal order: the first entry is the end being extended. All labels
are distinct and every consecutive pair is an edge of the ambient graph.

Source: Chaplick, Fürst, Maffray and Rautenbach, [*On some Graphs with a Unique Perfect Matching*, Lemma 2.3, p. 4](https://arxiv.org/pdf/1712.04228v1#page=4). -/
@[expose] public def PathOn (S : Finset V) (l : List V) :=
    l.Nodup ∧ l.IsChain G.Adj ∧ ∀ x ∈ l, x ∈ S

/-- **Both local extensions are blocked.** For the end edge `u–v` with growing
end `v`, a fresh neighbor of `v` is an end-extension. A fresh neighbor of `u`
permits a swap-extension if `v` sees the third vertex; without a third vertex
there is no swap. Freshness is relative to the path inside the surviving carrier.

Source: Chaplick et al., [definitions preceding Lemma 2.3, p. 4](https://arxiv.org/pdf/1712.04228v1#page=4). -/
@[expose] public def Blocked (S : Finset V) (v u : V) (tail : List V) :=
    ∀ x ∈ S, x ∉ v :: u :: tail → ¬G.Adj v x ∧ ∀ w ∈ tail.head?, G.Adj v w → ¬G.Adj u x
private lemma no_claw (cf : G.IsClawFree) {c a b d : V} (ca : G.Adj c a) (cb : G.Adj c b) (cd :
    G.Adj c d) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (nab : ¬G.Adj a b)
      (nad : ¬G.Adj a d) : G.Adj b d := by
  by_contra no; exact cf ⟨c, a, b, d, ca.ne, cb.ne, cd.ne, ab, ad, bd, ca, cb, cd, nab, nad, no⟩
private lemma chain_reach {R : Finset V} {w : V} {t : List V} (ch : (w :: t).IsChain G.Adj)
    (inside : ∀ x ∈ w :: t, x ∈ R) : ∀ x ∈ w :: t, Reach G R w x := by
  induction t generalizing w with
  | nil =>
    intro x xm; obtain rfl := List.mem_singleton.mp xm; exact self G (inside _ List.mem_cons_self)
  | cons v t ih =>
    intro x xm; rcases List.mem_cons.mp xm with rfl | mem
    · exact self G (inside _ List.mem_cons_self)
    have ch' := List.isChain_cons_cons.mp ch
    exact link G (step G (inside _ List.mem_cons_self) (inside _ (by simp)) ch'.1) (ih ch'.2
      (fun x m => inside x (List.mem_cons_of_mem _ m)) x mem)
section Erase
variable [DecidableEq V]
private lemma attaches {S : Finset V} (conn : (G.induce (S : Set V)).Preconnected) {v u z : V}
    (vs : v ∈ S) (zm : z ∈ (S.erase v).erase u) : let R := (S.erase v).erase u
∃ y ∈ R, Reach G R z y ∧ (G.Adj u y ∨ G.Adj v y) := by
  let R := (S.erase v).erase u
  have out : ¬Reach G R z v := by rintro ⟨_, vr, _⟩; exact (mem_erase.mp (mem_erase.mp vr).2).1 rfl
  obtain ⟨y, _, x, xs, reach, non, ed⟩ := separation G conn (mem_erase.mp
    (mem_erase.mp zm).2).2 vs (self G zm) out
  have yr : y ∈ R := reach.choose_spec.choose; refine ⟨y, yr, reach, ?_⟩
  by_cases xu : x = u; · exact Or.inl (xu ▸ ed.symm)
  by_cases xv : x = v; · exact Or.inr (xv ▸ ed.symm)
  exact (non (link G reach (step G yr (mem_erase.mpr ⟨xu, mem_erase.mpr ⟨xv, xs⟩⟩) ed))).elim

/-- **Deleting the end edge of a blocked path preserves preconnectedness.**
If the current induced graph is connected and claw-free, erasing both vertices
of a blocked end edge leaves all survivors mutually reachable (vacuously if
there are none). This local step does not require even order.

Source: Chaplick et al., [Lemma 2.3 and its proof, p. 4](https://arxiv.org/pdf/1712.04228v1#page=4), path extension and the connected remainder. -/
public theorem erase_blocked (cf : G.IsClawFree) {S : Finset V} (conn : (G.induce (S :
    Set V)).Preconnected) {v u : V} {t : List V} (p : PathOn G S (v :: u :: t))
      (stop : Blocked G S v u t) : (G.induce (↑((S.erase v).erase u) : Set V)).Preconnected := by
  let R := (S.erase v).erase u
  have vs := p.2.2 v List.mem_cons_self; have vu := (List.isChain_cons_cons.mp p.2.1).1
  have vr {y : V} (ym : y ∈ R) : y ≠ v ∧ y ≠ u ∧ y ∈ S := by
    obtain ⟨yu, h⟩ := mem_erase.mp ym; obtain ⟨yv, ys⟩ := mem_erase.mp h; exact ⟨yv, yu, ys⟩
  have tailR : ∀ y ∈ t, y ∈ R := by
    intro y yt; have h := List.nodup_cons.mp p.1; have hu := (List.nodup_cons.mp h.2).1
    exact mem_erase.mpr ⟨fun e => hu (e ▸ yt), mem_erase.mpr ⟨fun e => h.1 (by simp [← e, yt]),
      p.2.2 _ (by simp [yt])⟩⟩
  rw [all_reach]; cases t with
  | nil =>
    have witness {x : V} (xm : x ∈ R) : ∃ a ∈ R, Reach G R x a ∧ G.Adj u a ∧ ¬G.Adj a v := by
      obtain ⟨a, am, path, ed⟩ := attaches G conn vs xm
      have no := (stop a (vr am).2.2 (by simp [(vr am).1, (vr am).2.1])).1
      exact ⟨a, am, path, ed.resolve_right no, fun e => no e.symm⟩
    intro x xm y ym
    by_contra miss
    obtain ⟨a, ar, xa, ua, av⟩ := witness xm; obtain ⟨b, br, yb, ub, bv⟩ := witness ym
    have sep : ¬Reach G R a b := fun ab => miss (link G xa (link G ab ((back G).mp yb)))
    have ne : a ≠ b := fun e => sep (e ▸ self G ar)
    have ab : ¬G.Adj a b := fun e => sep (step G ar br e)
    exact bv (no_claw G cf ua ub vu.symm ne (vr ar).1 (vr br).1 ab av)
  | cons w t =>
    have wr := tailR w List.mem_cons_self
    have chain := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp p.2.1).2)
    -- Everything left of the terminal pair stays with the third vertex.
    have prefix' := chain_reach G chain.2 tailR
    have all (x : V) (xm : x ∈ R) : Reach G R w x := by
      by_contra miss; obtain ⟨a, ar, xa, adj⟩ := attaches G conn vs xm
      -- A different component cannot touch the end or the retained path.
      have wa : ¬Reach G R w a := fun ok => miss (link G ok ((back G).mp xa))
      have fresh : a ∉ v :: u :: w :: t := by
        intro h; rcases List.mem_cons.mp h with e | h; · exact (vr ar).1 e
        rcases List.mem_cons.mp h with e | h; · exact (vr ar).2.1 e
        exact wa (prefix' a h)
      have cut := stop a (vr ar).2.2 fresh; have ua := adj.resolve_right cut.1
      have aw : a ≠ w := fun eq => wa (eq ▸ self G ar); have wv : w ≠ v := (vr wr).1
      have edge := no_claw G cf ua vu.symm chain.1 (vr ar).1 aw wv.symm (fun e => cut.1 e.symm)
        (fun e => wa (step G wr ar e.symm))
      exact cut.2 w rfl edge ua
    exact fun x xm y ym => link G ((back G).mp (all x xm)) (all y ym)
end Erase

/-- **End pair and preceding path.** `v` is the growing end, `u` is its
predecessor, and `rest` continues backwards to the start. Starting with an edge
ensures that a blocked path always exposes a matching edge.

Source: Chaplick et al., [Lemma 2.3 and Algorithm 1, pp. 4–5](https://arxiv.org/pdf/1712.04228v1#page=4). -/
public structure Tip (V : Type*) where
  /-- Growing end. -/
  v : V
  /-- Preceding vertex. -/
  u : V
  /-- Remaining vertices in reverse order. -/
  rest : List V

/-- **The labeled path held at an extension step.** Its first pair is the edge
that is committed only after end- and swap-extension are exhausted.

Source: Chaplick et al., [Lemma 2.3, p. 4](https://arxiv.org/pdf/1712.04228v1#page=4). -/
@[expose] public def Tip.path (p : Tip V) := p.v :: p.u :: p.rest

/-- **Legal fresh vertex for either extension.** First allow a direct neighbor
of the end; otherwise require a neighbor of its predecessor and a shortcut from
the end to the third vertex. No visited vertex is used a second time.

Source: Chaplick et al., [definitions preceding Lemma 2.3, p. 4](https://arxiv.org/pdf/1712.04228v1#page=4). -/
@[expose] public def Legal (S : Finset V) (p : Tip V) (x : V) := x ∈ S ∧ x ∉ p.path ∧
    (G.Adj p.v x ∨ G.Adj p.u x ∧ ∃ w ∈ p.rest.head?, G.Adj p.v w)

/-- **One labeled path update.** When the legal move is direct, prepend the
fresh vertex. Otherwise interchange the two tip vertices before prepending it.

Source: Chaplick et al., [Algorithm 1, p. 5](https://arxiv.org/pdf/1712.04228v1#page=5). -/
@[expose] public def advance [DecidableRel G.Adj] (p : Tip V) (x : V) : Tip V :=
    if G.Adj p.v x then ⟨x, p.v, p.u :: p.rest⟩ else ⟨x, p.u, p.v :: p.rest⟩
private lemma advance_ok [DecidableRel G.Adj] {S : Finset V} {p : Tip V} {x : V} (path :
    PathOn G S p.path) (h : Legal G S p x) : PathOn G S (advance G p x).path ∧
      (advance G p x).path.length = p.path.length + 1 := by
  obtain ⟨v, u, t⟩ := p
  obtain ⟨xs, fresh, ok⟩ := h; have vu := (List.isChain_cons_cons.mp path.2.1).1
  by_cases vx : G.Adj v x
  · simp only [advance, vx, ite_true, Tip.path]
    exact ⟨⟨List.nodup_cons.mpr ⟨fresh, path.1⟩, List.isChain_cons_cons.mpr ⟨vx.symm, path.2.1⟩,
      fun y m => (List.mem_cons.mp m).elim (fun e => e ▸ xs) (path.2.2 y)⟩, rfl⟩
  · obtain ⟨ux, w, wm, shortcut⟩ := ok.resolve_left vx; cases t with
    | nil => cases wm
    | cons z t =>
      obtain rfl := Option.mem_some_iff.mp wm
      have old := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp path.2.1).2).2
      have chain := List.isChain_cons_cons.mpr ⟨ux.symm, List.isChain_cons_cons.mpr ⟨vu.symm,
        List.isChain_cons_cons.mpr ⟨shortcut, old⟩⟩⟩
      have pm : (u :: v :: z :: t).Perm (v :: u :: z :: t) := List.Perm.swap ..
      have ext' : (x :: u :: v :: z :: t).Nodup := List.nodup_cons.mpr ⟨fun m => fresh
        (pm.mem_iff.mp m), pm.nodup_iff.mpr path.1⟩
      have sub : ∀ y ∈ x :: u :: v :: z :: t, y ∈ S :=
        fun y m => (List.mem_cons.mp m).elim (fun e => e ▸ xs) (fun m => path.2.2 _
          (pm.mem_iff.mp m))
      simpa [advance, vx, Tip.path] using (show PathOn G S (x :: u :: v :: z :: t) ∧
        (x :: u :: v :: z :: t).length = (v :: u :: z :: t).length + 1 from
          ⟨⟨ext', chain, sub⟩, rfl⟩)

/-- **First legal extension in a supplied inventory.** The inventory can be in
any order. When it covers the surviving carrier, failure rules out both local moves.

Source: Chaplick et al., [Algorithm 1, p. 5](https://arxiv.org/pdf/1712.04228v1#page=5); finite scan version. -/
@[expose] public def next? [DecidableEq V] [DecidableRel G.Adj] (labels : List V) (S :
    Finset V) (p : Tip V) : Option V := by
  letI (x : V) : Decidable (Legal G S p x) := by unfold Legal; infer_instance
  exact labels.find? fun x => decide (Legal G S p x)
private lemma next_none [DecidableEq V] [DecidableRel G.Adj] {l : List V} {S p} (cover :
    ∀ x ∈ S, x ∈ l) (no : next? G l S p = none) : Blocked G S p.v p.u p.rest := by
  let (x : V) : Decidable (Legal G S p x) := by unfold Legal; infer_instance
  unfold next? at no
  intro x xs fresh
  have notLegal : ¬Legal G S p x := fun h => List.find?_eq_none.mp no x (cover x xs)
    (decide_eq_true h)
  exact ⟨fun e => notLegal ⟨xs, fresh, .inl e⟩, fun w wm shortcut ux => notLegal ⟨xs, fresh, .inr
    ⟨ux, w, wm, shortcut⟩⟩⟩

/-- **Grow a path to a blocked end.** Start with a valid simple path on `S` and labels covering
`S`. Each successful step adds one vertex and stays inside the carrier. Fuel equal to the
number of surviving vertices suffices; no Hamiltonian path is assumed.

Source: Chaplick et al., [Algorithm 1, p. 5 and Thm. 2.4, pp. 5–6](https://arxiv.org/pdf/1712.04228v1#page=5); bounded reference implementation. -/
@[expose] public def grow [DecidableEq V] [DecidableRel G.Adj] (labels : List V) (S : Finset V) :
    ℕ → Tip V → Tip V
  | 0, p => p
  | k + 1, p =>
    match next? G labels S p with
    | none => p
    | some x => grow labels S k (advance G p x)

/-- **Correctness of bounded path growth.** Given labels covering `S`, a valid starting path
and fuel whose sum with the path length exceeds `S.card`, the result is a simple path on the
same allowed carrier that cannot be extended by either move.

Source: Chaplick et al., [Lemma 2.3 and Thm. 2.4, pp. 4–6](https://arxiv.org/pdf/1712.04228v1#page=5). -/
public theorem grow_spec [DecidableEq V] [DecidableRel G.Adj] (labels : List V) (S : Finset V)
    (cover : ∀ v ∈ S, v ∈ labels) (fuel : ℕ) (p : Tip V) (ok : PathOn G S p.path)
      (enough : S.card < fuel + p.path.length) :
    let q := grow G labels S fuel p; PathOn G S q.path ∧ Blocked G S q.v q.u q.rest := by
  induction fuel generalizing p with
  | zero =>
    have le : p.path.length ≤ S.card := by
      rw [← List.toFinset_card_of_nodup ok.1]
      exact card_le_card (fun x m => ok.2.2 x (List.mem_toFinset.mp m))
    omega
  | succ k ih =>
    rw [grow]; split
    · rename_i no; exact ⟨ok, next_none G cover no⟩
    · rename_i x eq
      let (y : V) : Decidable (Legal G S p y) := by unfold Legal; infer_instance
      unfold next? at eq; have yes := List.find?_some eq
      have upd := advance_ok G ok (of_decide_eq_true yes)
      exact ih _ upd.1 (by rw [upd.2]; omega)
private lemma start_edge {S : Finset V} (conn : (G.induce (S : Set V)).Preconnected) (size :
    2 ≤ S.card) : ∃ v ∈ S, ∃ u ∈ S, G.Adj v u := by
  obtain ⟨x, xm, y, ym, ne⟩ := one_lt_card.mp size
  obtain ⟨a, am, b, bm, _, _, ed⟩ := separation G (P := fun v => v = x) conn xm ym rfl ne.symm
  exact ⟨a, am, b, bm, ed⟩

section Algorithm
variable [DecidableEq V] [DecidableRel G.Adj]
/-- **Seed edge on surviving labels.** Search a supplied inventory for an
oriented adjacent pair in the carrier. When the subgraph induced on the carrier is
preconnected, failure is possible only on zero or one surviving vertex, provided the
inventory covers it.

Source: Chaplick et al., [Algorithm 1, p. 5](https://arxiv.org/pdf/1712.04228v1#page=5); bounded reference scan. -/
@[expose] public def seed? (labels : List V) (S : Finset V) :=
    (labels.flatMap fun a => labels.map (Prod.mk a)).find? fun p => decide (p.1 ∈ S ∧ p.2 ∈ S ∧
      G.Adj p.1 p.2)
private lemma seed_good {l : List V} {S : Finset V} {a b : V} (found : seed? G l S = some
    (a, b)) : PathOn G S [a, b] := by
  unfold seed? at found
  have yes := List.find?_some found; obtain ⟨am, bm, ed⟩ := of_decide_eq_true yes
  refine ⟨by simpa using ed.ne, by simpa using ed, ?_⟩
  intro v vm; rcases List.mem_cons.mp vm with rfl | one
  · exact am
  · obtain rfl := List.mem_singleton.mp one; exact bm
private lemma seed_none {l : List V} {S : Finset V} (cover : ∀ v ∈ S, v ∈ l) (conn : (G.induce
    (S : Set V)).Preconnected) (none : seed? G l S = Option.none) : S.card ≤ 1 := by
  by_contra! big; obtain ⟨a, am, b, bm, ab⟩ := start_edge G conn big
  have m : (a, b) ∈ l.flatMap (fun a => l.map (Prod.mk a)) :=
    List.mem_flatMap.mpr ⟨a, cover a am, List.mem_map.mpr ⟨b, cover b bm, rfl⟩⟩
  exact List.find?_eq_none.mp none _ m (decide_eq_true ⟨am, bm, ab⟩)

/-- **Construct a path-deletion transcript and an exposed remainder.** At each
round grow a path from a surviving edge, commit the two tip labels as one matching
edge, erase both, and start the next round. The fuel is only a recursion bound.

Source: Chaplick et al., [Algorithm 1 and Thm. 2.4, pp. 5–6](https://arxiv.org/pdf/1712.04228v1#page=5); this reference version rescans and does not claim the paper's linear time. -/
@[expose] public def run (labels : List V) : ℕ → Finset V → List (Tip V) × Finset V
  | 0, S => ([], S)
  | k + 1, S => match seed? G labels S with
    | none => ([], S)
    | some (a, b) =>
      let q := grow G labels S (S.card + 1) ⟨a, b, []⟩
      let result := run labels k ((S.erase q.v).erase q.u)
      (q :: result.1, result.2)
end Algorithm

/-- **Replayable matching transcript.** Each path is checked on the carrier
left by previous rounds. A stop is legitimate only with at most one vertex left.
The exposed set is part of the conclusion and is not specified in advance.

Source: Chaplick et al., [Lemma 2.3 and Algorithm 1, pp. 4–5](https://arxiv.org/pdf/1712.04228v1#page=4); original-label transcript derived here. -/
public inductive Replay [DecidableEq V] (G : SimpleGraph V) : Finset V → List
    (Tip V) → Finset V → Prop where
  /-- The unmatched remainder has order zero or one. -/
  | stop {S} (small : S.card ≤ 1) : Replay G S [] S
  /-- Peel a verified blocked end edge, retaining its path witness. -/
  | peel {S t U q} (path : PathOn G S q.path) (blocked : Blocked G S q.v q.u q.rest)
    (later : Replay G ((S.erase q.v).erase q.u) t U) : Replay G S (q :: t) U
private lemma tip_data {S : Finset V} {q : Tip V} (h : PathOn G S q.path) :
    q.v ∈ S ∧ q.u ∈ S ∧ G.Adj q.v q.u := ⟨h.2.2 _ List.mem_cons_self, h.2.2 _
      (List.mem_cons_of_mem _ List.mem_cons_self), (List.isChain_cons_cons.mp h.2.1).1⟩
private lemma rem_size [DecidableEq V] {S : Finset V} {q : Tip V} (h : PathOn G S q.path) :
    ((S.erase q.v).erase q.u).card + 2 = S.card := by
  obtain ⟨vm, um, ed⟩ := tip_data G h
  have m := mem_erase.mpr (show q.u ≠ q.v ∧ q.u ∈ S from ⟨ed.ne.symm, um⟩)
  have e₁ := card_erase_add_one vm; have e₂ := card_erase_add_one m; omega

/-- **Completeness of the constructive peeling algorithm.** On a preconnected induced carrier
`S` in a claw-free graph, labels covering `S` and fuel at least `S.card` suffice for a valid
replay. Each deletion leaves an induced carrier of the original graph, so the same claw-free
hypothesis applies.

Source: Chaplick et al., [Lemma 2.3 and Thm. 2.4, pp. 4–6](https://arxiv.org/pdf/1712.04228v1#page=5); labeled bounded implementation. -/
public theorem run_spec [DecidableEq V] [DecidableRel G.Adj] (cf : G.IsClawFree) (labels :
    List V) (fuel : ℕ) {S : Finset V} (cover : ∀ v ∈ S, v ∈ labels) (conn : (G.induce
      (S : Set V)).Preconnected) (enough : S.card ≤ fuel) : Replay G S (run G labels fuel S).1
        (run G labels fuel S).2 := by
  induction fuel generalizing S with
  | zero => exact .stop (by omega)
  | succ k ih =>
    rw [run]; split
    · rename_i no; exact .stop (seed_none G cover conn no)
    · rename_i a b eq; let p : Tip V := ⟨a, b, []⟩; let q := grow G labels S (S.card + 1) p
      have base : PathOn G S p.path := seed_good G eq
      have ends := grow_spec G labels S cover (S.card + 1) p base (by omega)
      have sz := rem_size G ends.1
      change ((S.erase q.v).erase q.u).card + 2 = S.card at sz
      apply Replay.peel ends.1 ends.2
      apply ih (fun x m => cover x (mem_erase.mp (mem_erase.mp m).2).2)
        (erase_blocked G cf conn ends.1 ends.2)
      change ((S.erase q.v).erase q.u).card ≤ k; omega

/-- **One edge per peeling round.** Keep the actual unordered tip edges, not
merely their number. An accepted transcript never selects the same vertex twice.

Source: Chaplick et al., [Algorithm 1, p. 5](https://arxiv.org/pdf/1712.04228v1#page=5), matching obtained by adding terminal edges. -/
@[expose] public def selected [DecidableEq V] (t : List (Tip V)) :=
    (t.map fun q => s(q.v, q.u)).toFinset
private lemma one_match {v u : V} (ed : G.Adj v u) : (G.subgraphOfAdj ed).IsMatching := by
  intro x xm; change x = v ∨ x = u at xm; rcases xm with e | e
  · subst x; refine ⟨u, rfl, ?_⟩; intro w adj; change s(v, u) = s(v, w) at adj
    exact (Sym2.eq_iff.mp adj).elim (fun h => h.2.symm) (fun h => (ed.ne.symm h.2).elim)
  · subst x; refine ⟨v, Sym2.eq_swap, ?_⟩; intro w adj; change s(v, u) = s(u, w) at adj
    exact (Sym2.eq_iff.mp adj).elim (fun h => (ed.ne h.1).elim) (fun h => h.1.symm)

/-- **Every valid replay yields a Mathlib matching with the specified edges.**
Its vertex set consists of exactly the initial carrier minus the exposed remainder.
The identities `2·length + |U| = |S|` and `|U| ≤ 1` certify the parity and the size.

Source: Chaplick et al., [Lemma 2.3 and Algorithm 1, pp. 4–5](https://arxiv.org/pdf/1712.04228v1#page=4); exact labeled matching invariant derived here. -/
public theorem replay_matching [DecidableEq V] {S U : Finset V} {t : List (Tip V)} (cert :
    Replay G S t U) : U ⊆ S ∧ U.card ≤ 1 ∧ 2 * t.length + U.card = S.card ∧
      ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = (↑(S \ U) : Set V) ∧ M.edgeSet =
        (↑(selected t) : Set (Sym2 V)) := by
  classical
  induction cert with
  | @stop S small => exact ⟨Subset.rfl, small, by simp, ⊥, fun _ h => h.elim, by simp,
    by simp [selected]⟩
  | @peel S t U q path _ _ ih =>
    obtain ⟨sub, small, eq, M, matchM, verts, edges⟩ := ih; obtain ⟨vS, uS, ed⟩ := tip_data G path
    have sz := rem_size G path; let L := G.subgraphOfAdj ed
    have dis : Disjoint L.support M.support := by
      rw [(one_match G ed).support_eq_verts, matchM.support_eq_verts, verts]
      apply Set.disjoint_left.mpr; intro x xm ym
      have m := mem_erase.mp (mem_sdiff.mp ym).1
      change x = q.v ∨ x = q.u at xm; exact xm.elim (mem_erase.mp m.2).1 m.1
    refine ⟨sub.trans ((erase_subset _ _).trans (erase_subset _ _)), small, by simp; omega, L ⊔ M,
      (one_match G ed).sup matchM dis, ?_, ?_⟩
    · rw [Subgraph.verts_sup, verts]
      ext x; change (x = q.v ∨ x = q.u) ∨ x ∈ ((S.erase q.v).erase q.u) \ U ↔ x ∈ S \ U
      simp only [mem_sdiff, mem_erase]
      have uv : q.v ∉ U := fun m => (mem_erase.mp (mem_erase.mp (sub m)).2).1 rfl
      have uu : q.u ∉ U := fun m => (mem_erase.mp (sub m)).1 rfl
      by_cases v : x = q.v <;> by_cases u : x = q.u <;> simp_all
    · rw [Subgraph.edgeSet_sup, edges, show L.edgeSet = {s(q.v, q.u)} from edgeSet_subgraphOfAdj ed]
      ext e; simp [selected]

/-- **Matching on a connected carrier, with exact parity remainder.** In a claw-free
graph take a finite carrier whose induced subgraph is preconnected. If its order is even it is
saturated. If its order is odd precisely one vertex is left unsaturated;
there is no assertion that this vertex may be prescribed arbitrarily.

Source: Chaplick et al., [Lemma 2.3 and Algorithm 1, pp. 4–5](https://arxiv.org/pdf/1712.04228v1#page=4); the odd-carrier conclusion follows by the same deletion step. -/
public theorem connected_matching [DecidableEq V] (cf : G.IsClawFree) (S : Finset V) (conn :
    (G.induce (S : Set V)).Preconnected) : ∃ (U : Finset V) (M : G.Subgraph), U ⊆ S ∧ U.card =
      S.card % 2 ∧ M.IsMatching ∧ M.verts = (↑(S \ U) : Set V) := by
  classical
  let l := S.toList; have cover : ∀ x ∈ S, x ∈ l := fun _ m => Finset.mem_toList.mpr m
  obtain ⟨sub, small, eq, M, hm, vs, _⟩ := replay_matching G
    (run_spec G cf l S.card cover conn le_rfl)
  exact ⟨_, M, sub, by omega, hm, vs⟩

/-- **Sumner–Las Vergnas perfect matching theorem.** A connected finite simple
claw-free graph of even order admits a spanning perfect matching. The conclusion
uses the library matching subgraph, not a pairing that forgets adjacency.

Source: D. P. Sumner, *Graphs with 1-factors* (not read; unverified); M. Las Vergnas, *A note on matchings in graphs* (not read; unverified); Chaplick et al., [Lemma 2.3 and Thm. 2.4, pp. 4–6](https://arxiv.org/pdf/1712.04228v1#page=4). -/
public theorem perfect [Finite V] (cf : G.IsClawFree) (conn : G.Connected) (even : Even
    (Nat.card V)) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  let _ := Fintype.ofFinite V; let S : Finset V := univ
  have pc : (G.induce (S : Set V)).Preconnected := by
    change (G.induce (↑(univ : Finset V) : Set V)).Preconnected
    rw [Finset.coe_univ]; exact (G.induceUnivIso.connected_iff.mpr conn).preconnected
  obtain ⟨U, M, _, card, hm, vs⟩ := connected_matching G cf S pc
  have zero : U = ∅ := by
    apply card_eq_zero.mp
    simpa [S, ← Nat.card_eq_fintype_card, Nat.even_iff.mp even] using card
  refine ⟨M, hm, ?_⟩; intro v; rw [vs, zero]; simp [S]

open MathlibExt.Combinatorics.Matching.GallaiEdmonds

/-- **Unmatched vertices in one actual connected component.** For a finite component,
count the labels in its support that are absent from the matching subgraph's vertex set; in general
this uses `Set.ncard`, which is zero for an infinite difference.
For matchings this coincides with not being incident to any selected edge.

Source: Chaplick et al., [Lemma 2.3 and Thm. 2.4, pp. 4–6](https://arxiv.org/pdf/1712.04228v1#page=4); componentwise parity refinement derived here. -/
public noncomputable def exposed (M : G.Subgraph) (c : G.ConnectedComponent) :=
    (c.supp \ M.verts).ncard
private lemma sum_exposed [Finite V] [Fintype G.ConnectedComponent] (M : G.Subgraph) :
    (M.vertsᶜ).ncard = ∑ c, exposed G M c := by
  classical
  let _ := Fintype.ofFinite V
  let T := (M.vertsᶜ).toFinset
  have card : T.card = (M.vertsᶜ).ncard := by rw [Set.ncard_eq_toFinset_card']
  rw [← card, Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t :=
    univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro c _; unfold exposed; rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [T, and_comm]
private lemma sum_parity [Fintype G.ConnectedComponent] : ∑ c :
    G.ConnectedComponent, c.supp.ncard % 2 = G.oddComponents.ncard := by
  classical
  let O := (univ : Finset G.ConnectedComponent).filter fun c => Odd c.supp.ncard
  have eq : (↑O : Set G.ConnectedComponent) = G.oddComponents := by
    ext c
    change c ∈ univ.filter (fun q : G.ConnectedComponent => Odd q.supp.ncard) ↔ Odd c.supp.ncard
    simp only [mem_filter, mem_univ, true_and]
  rw [← eq, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply sum_congr rfl; intro c _; change c.supp.ncard % 2 = if Odd c.supp.ncard then 1 else 0; split
  · rename_i odd; exact Nat.odd_iff.mp odd
  · rename_i no; have ne := mt Nat.odd_iff.mpr no; omega
private lemma lower_exposed [Finite V] {M : G.Subgraph} (hm : M.IsMatching) (c :
    G.ConnectedComponent) : c.supp.ncard % 2 ≤ exposed G M c := by
  classical
  let N := M.induce (M.verts ∩ c.supp); have hN : N.IsMatching := hm.induce_connectedComponent c
  have even := matching_verts_ncard_eq G hN
  change (M.verts ∩ c.supp).ncard = 2 * N.edgeSet.ncard at even
  have eq : c.supp \ (M.verts ∩ c.supp) = c.supp \ M.verts := by ext x; simp
  have add := Set.ncard_sdiff_add_ncard_of_subset (show M.verts ∩ c.supp ⊆ c.supp from
    Set.inter_subset_right)
  rw [eq, even] at add; unfold exposed; omega
private lemma optimal_exact [Finite V] {M : G.Subgraph} (hm : M.IsMatching) (exactC :
    ∀ c, exposed G M c = c.supp.ncard % 2) : IsMaximumMatching G M := by
  classical
  let _ := Fintype.ofFinite V; refine ⟨hm, ?_⟩; intro N hn
  have le : (M.vertsᶜ).ncard ≤ (N.vertsᶜ).ncard := by
    rw [sum_exposed, sum_exposed]
    exact sum_le_sum (fun c _ => (exactC c).symm ▸ lower_exposed G hn c)
  have h := matching_exposed_add G hm; have n := matching_exposed_add G hn; omega

/-- **One matching simultaneously attains each component's parity bound.**
In a finite claw-free graph it has no exposed labels in even components and exactly one in
every odd component. Disjoint component matchings are combined as a Mathlib matching
subgraph and compared to all competing matchings, giving maximum edge count.

Source: Chaplick et al., [Lemma 2.3 and Algorithm 1, pp. 4–5](https://arxiv.org/pdf/1712.04228v1#page=4); componentwise maximum-matching consequence derived here. -/
public theorem component_maximum [Finite V] (cf : G.IsClawFree) : ∃ M :
    G.Subgraph, IsMaximumMatching G M ∧ ∀ c, exposed G M c = c.supp.ncard % 2 := by
  classical
  let _ := Fintype.ofFinite V
  let C (c : G.ConnectedComponent) := c.supp.toFinset
  have local' (c : G.ConnectedComponent) := connected_matching G cf (C c) (show (G.induce
    (↑(C c) : Set V)).Preconnected by change (G.induce
      (↑c.supp.toFinset : Set V)).Preconnected; rw [Set.coe_toFinset]; exact
        c.connected_toSimpleGraph.preconnected)
  choose U N sub size valid verts using local'
  have inside (c : G.ConnectedComponent) : (N c).verts ⊆ c.supp := by
    rw [verts]; exact fun x m => Set.mem_toFinset.mp (mem_sdiff.mp m).1
  -- Component supports are disjoint, so their individual matchings can be
  -- combined as a single matching subgraph on the original labels.
  let M := ⨆ c, N c; have cover : M.verts=⋃ c, (N c).verts := Subgraph.verts_iSup
  have matchM : M.IsMatching := Subgraph.IsMatching.iSup valid (by
    intro c d ne
    rw [(valid c).support_eq_verts, (valid d).support_eq_verts]
    exact (G.pairwise_disjoint_supp_connectedComponent ne).mono (inside c) (inside d))
  have exactC (c : G.ConnectedComponent) : exposed G M c = c.supp.ncard % 2 := by
    have eq : c.supp \ M.verts = (↑(U c) : Set V) := by
      ext x; rw [cover]; constructor
      · rintro ⟨xc, out⟩
        by_contra no
        apply out
        apply Set.mem_iUnion.mpr
        refine ⟨c, ?_⟩; rw [verts]; exact mem_sdiff.mpr ⟨Set.mem_toFinset.mpr xc, no⟩
      · intro xu; have xc := Set.mem_toFinset.mp (sub c xu); refine ⟨xc, ?_⟩; intro covered
        obtain ⟨d, dm⟩ := Set.mem_iUnion.mp covered
        have id := ConnectedComponent.eq_of_common_vertex xc (inside d dm)
        subst d; rw [verts] at dm; exact (mem_sdiff.mp dm).2 xu
    rw [exposed, eq, Set.ncard_coe_finset, size]; simp [C, Set.ncard_eq_toFinset_card']
  exact ⟨M, optimal_exact G matchM exactC, exactC⟩

/-- **All maximum matchings leave the parity minimum in each component.** In a
finite claw-free graph a matching cannot improve on parity in another component to compensate
for two extra misses in one. Thus the componentwise test also characterizes maximum size,
not merely inclusion-maximality.

Source: Chaplick et al., [Lemma 2.3 and Thm. 2.4, pp. 4–6](https://arxiv.org/pdf/1712.04228v1#page=4); exact component parity criterion derived here. -/
public theorem maximum_iff [Finite V] (cf : G.IsClawFree) {M : G.Subgraph} (hm : M.IsMatching) :
    IsMaximumMatching G M ↔ ∀ c, exposed G M c = c.supp.ncard % 2 := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨?_, optimal_exact G hm⟩; intro maxM c
  obtain ⟨N, maxN, par⟩ := component_maximum G cf; have sz := maxM.ncard_eq maxN
  have eq : (M.vertsᶜ).ncard = (N.vertsᶜ).ncard := by
    have := matching_exposed_add G hm; have := matching_exposed_add G maxN.1; omega
  rw [sum_exposed, sum_exposed] at eq
  by_contra bad; have lt : exposed G N c < exposed G M c := by
    rw [par]; exact lt_of_le_of_ne (lower_exposed G hm c) (Ne.symm bad)
  exact eq.not_gt (Finset.sum_lt_sum (fun i _ => (par i).symm ▸ lower_exposed G hm i) ⟨c,
    mem_univ _, lt⟩)

/-- **The matching deficiency is exactly the number of odd components.**
This holds for every finite claw-free graph. The component count is the library's
`oddComponents.ncard`, and the deficiency is its existing maximum-matching deficiency. No
connectedness or nonemptiness hypothesis is needed for this identity.

Source: Chaplick et al., [Lemma 2.3 and Thm. 2.4, pp. 4–6](https://arxiv.org/pdf/1712.04228v1#page=4); global counting consequence derived here. -/
public theorem deficiency [Finite V] (cf : G.IsClawFree) :
    matchingDeficiency G = G.oddComponents.ncard := by
  classical
  let _ := Fintype.ofFinite V; obtain ⟨M, maxM, par⟩ := component_maximum G cf
  rw [deficiency_eq_exposed_of_isMaximum G maxM, sum_exposed]; simpa only [par] using sum_parity G

/-- **Perfect matchability without a connectivity assumption.** A finite
claw-free graph has a perfect matching if and only if each connected component
has even order. Even total order alone is insufficient for disconnected graphs.

Source: D. P. Sumner and M. Las Vergnas (not read; unverified); Zhang, Wang and Yuan, [*Even cycles and perfect matchings in claw-free plane graphs*, §1, p. 2](https://arxiv.org/pdf/2001.10674v3#page=2); component criterion derived here. -/
public theorem perfect_iff [Finite V] (cf : G.IsClawFree) : (∃ M :
    G.Subgraph, M.IsPerfectMatching) ↔ ∀ c : G.ConnectedComponent, Even c.supp.ncard := by
  classical
  let _ := Fintype.ofFinite V; constructor
  · rintro ⟨M, hm⟩ c
    simpa [Set.ncard_eq_toFinset_card'] using
      SimpleGraph.ConnectedComponent.even_card_of_isPerfectMatching c hm
  · intro all; obtain ⟨M, maxM, par⟩ := component_maximum G cf
    refine ⟨M, maxM.1, ?_⟩; intro v; by_contra out; let c := G.connectedComponentMk v
    have m : v ∈ c.supp \ M.verts := ⟨ConnectedComponent.connectedComponentMk_mem, out⟩
    have pos := Set.ncard_pos (s := c.supp \ M.verts) |>.mpr (show
      (c.supp \ M.verts).Nonempty from ⟨v, m⟩)
    have zero := par c; rw [Nat.even_iff.mp (all c)] at zero; exact (Nat.ne_of_gt pos) zero

/-- **Some perfect matching contains this particular blocked edge.** When the
carrier is the whole of a finite connected claw-free graph of even order, a locally blocked
path does more than prove existence: its specified end edge can be committed before selecting any
of the later edges. It need not belong to every perfect matching.

Source: Chaplick et al., [Lemma 2.3, p. 4](https://arxiv.org/pdf/1712.04228v1#page=4). -/
public theorem blocked_edge_extends [Fintype V] {q : Tip V} (cf : G.IsClawFree) (conn :
    G.Connected) (even : Even (Fintype.card V)) (path : PathOn G univ q.path)
      (blocked : Blocked G univ q.v q.u q.rest) : ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        M.Adj q.v q.u := by
  classical
  have pc : (G.induce (↑(univ : Finset V) : Set V)).Preconnected := by
    rw [Finset.coe_univ]; exact (G.induceUnivIso.connected_iff.mpr conn).preconnected
  let R := ((univ : Finset V).erase q.v).erase q.u; let L := R.toList
  have rem := erase_blocked G cf pc path blocked
  have later := run_spec G cf L R.card (fun x (m : x ∈ R) => Finset.mem_toList.mpr m) rem le_rfl
  let t := (run G L R.card R).1; let U := (run G L R.card R).2
  have cert : Replay G univ (q :: t) U := .peel path blocked later
  obtain ⟨_, small, sz, M, matching, vs, es⟩ := replay_matching G cert
  have z := Nat.even_iff.mp even
  rw [card_univ] at sz; have zero : U = ∅ := card_eq_zero.mp (by omega)
  refine ⟨M, ⟨matching, ?_⟩, ?_⟩
  · intro x; rw [vs, zero]; simp
  · rw [← Subgraph.mem_edgeSet, es]; simp [selected]

/-- **Check a candidate peeling transcript.** Verify the path and both blocking
conditions on the current induced carrier, then replay the deletion on the next
round. Acceptance checks the final unmatched labels too.

Source: Chaplick et al., [Algorithm 1 and Thm. 2.4, pp. 5–6](https://arxiv.org/pdf/1712.04228v1#page=5); independent replay check derived here. -/
@[expose] public def check [DecidableEq V] [DecidableRel G.Adj] (U : Finset V) : List
    (Tip V) → Finset V → Bool
  | [], S => decide (S = U ∧ S.card ≤ 1)
  | q :: t, S => by
    letI : Decidable (PathOn G S q.path) := by unfold PathOn; infer_instance
    letI : Decidable (Blocked G S q.v q.u q.rest) := by unfold Blocked; infer_instance
    exact decide (PathOn G S q.path ∧ Blocked G S q.v q.u q.rest) && check U t
      ((S.erase q.v).erase q.u)

/-- **Replay checker soundness and completeness.** Test results do not rely on
the heuristic that produced a transcript. An accepted transcript encodes a matching
even on a graph where claw-freeness was not given.

Source: Chaplick et al., [Lemma 2.3 and Algorithm 1, pp. 4–5](https://arxiv.org/pdf/1712.04228v1#page=4); finite certificate specification derived here. -/
public theorem check_iff [DecidableEq V] [DecidableRel G.Adj] {U S : Finset V} {t : List
    (Tip V)} : check G U t S = true ↔ Replay G S t U := by
  induction t generalizing S with
  | nil =>
    rw [check, decide_eq_true_eq]; constructor
    · rintro ⟨rfl, s⟩; exact .stop s
    · intro h; cases h with | stop small => exact ⟨rfl, small⟩
  | cons q t ih =>
    let : Decidable (PathOn G S q.path) := by unfold PathOn; infer_instance
    let : Decidable (Blocked G S q.v q.u q.rest) := by unfold Blocked; infer_instance
    rw [check, Bool.and_eq_true, decide_eq_true_eq, ih]; constructor
    · rintro ⟨⟨p, b⟩, h⟩; exact .peel p b h
    · intro h; cases h with | peel p b h => exact ⟨⟨p, b⟩, h⟩

/-- **Exact number of edges in any maximum matching.** In a finite claw-free graph,
twice its size plus the number of odd components is the total number of vertices. Unlike the
connected even-order theorem, this deals explicitly with isolated vertices and empty input.

Source: Zhang, Wang and Yuan, [§1, p. 2](https://arxiv.org/pdf/2001.10674v3#page=2), Sumner–Las Vergnas theorem; componentwise counting consequence derived here. -/
public theorem maximum_size [Finite V] (cf : G.IsClawFree) {M : G.Subgraph} (maxM :
    IsMaximumMatching G M) : 2 * M.edgeSet.ncard + G.oddComponents.ncard = Nat.card V := by
  have size := matching_exposed_add G maxM.1
  rw [← deficiency_eq_exposed_of_isMaximum G maxM, deficiency G cf] at size; omega

/-- **An accepted trace is a maximum matching on its own carrier.** Every
reported edge round counts exactly once, and no matching supported on the initial
labels has more edges. This optimality check uses only the transcript and parity.
A claw-free graph and a preconnected induced carrier guarantee that a transcript can be
produced; neither is needed to certify a finished one. On an empty or singleton carrier the
trace is empty.

Source: Chaplick et al., [Algorithm 1 and Thm. 2.4, pp. 5–6](https://arxiv.org/pdf/1712.04228v1#page=5); the labeled cardinality certificate is derived here. -/
public theorem replay_optimal [Finite V] [DecidableEq V] {S U : Finset V} {t : List (Tip V)}
    (cert : Replay G S t U) : (selected t).card = t.length ∧ ∃ M : G.Subgraph, M.IsMatching ∧
      M.edgeSet = (selected t : Set (Sym2 V)) ∧ M.verts = (↑(S \ U) : Set V) ∧
        ∀ N : G.Subgraph, N.IsMatching → N.verts ⊆ (S : Set V) → N.edgeSet.ncard ≤
          M.edgeSet.ncard := by
  obtain ⟨sub, small, eq, M, hm, verts, edges⟩ := replay_matching G cert
  have cnt := matching_verts_ncard_eq G hm
  rw [verts, Set.ncard_coe_finset, card_sdiff_of_subset sub] at cnt
  have edgeCount : M.edgeSet.ncard = t.length := by omega
  refine ⟨by rw [← edgeCount, edges, Set.ncard_coe_finset], M, hm, edges, verts, ?_⟩
  intro N hn ns
  have top := Set.ncard_le_ncard ns
  rw [Set.ncard_coe_finset, matching_verts_ncard_eq G hn] at top; omega

end SimpleGraph.ClawFreeMatchings
