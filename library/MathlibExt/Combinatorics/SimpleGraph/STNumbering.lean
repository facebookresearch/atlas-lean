/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.EarDecomposition
public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Sort

/-!
# Numberings and bipolar orientations with prescribed poles

Throughout the numbering and reachability results the graph is finite.
The poles are part of the input, not chosen after constructing an order. An open ear can
be inserted in either direction according to the order of its endpoints. This permits a
construction beginning with the prescribed edge.

On graphs with at least three vertices,
`numbering_iff` characterizes two-vertex-connectivity for adjacent poles.
Under the same size condition, `augmented_iff` treats nonadjacent poles by adding
only the terminal edge in the
connectivity test. `topological_iff` relates all numberings to their induced orientations;
`check_spec` and `find_spec` connect this theory to finite lists.
-/
namespace SimpleGraph.STOrder
open Finset Function Relation
variable {V : Type*} {G : SimpleGraph V}

/-- **Neighbor witnesses for an st-order.** Every vertex except the source has a lower
neighbor, and every vertex except the sink has a higher neighbor. Both witnesses must lie
in the current vertex set. Values need not be consecutive at intermediate construction steps.

Source: Binucci, Liotta, Montecchiani, Ortali and Piselli, [*On the Parameterized Complexity of Computing st-Orientations with Few Transitive Edges*, §1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), for st-ordering and orientation; the partial-set formulation is derived here. -/
@[expose] public def Witnesses (G : SimpleGraph V) (S : Set V) (s t : V) (f : V → ℕ) : Prop :=
  (∀ x ∈ S, x ≠ s → ∃ y ∈ S, G.Adj y x ∧ f y < f x) ∧
  (∀ x ∈ S, x ≠ t → ∃ y ∈ S, G.Adj x y ∧ f x < f y)

private lemma index_at [DecidableEq V] {a b : V} {p : G.Walk a b}
    (path : p.IsPath) {i : ℕ} (hi : i ≤ p.length) :
    p.support.idxOf (p.getVert i) = i := by
  have m := p.getVert_mem_support i
  have lt := List.idxOf_lt_length_iff.mpr m
  rw [Walk.length_support] at lt
  exact path.getVert_injOn (show p.support.idxOf (p.getVert i) ≤ p.length by omega) hi
    (p.getVert_support_idxOf m)

private lemma extend_up {H : G.Subgraph} {a b s t : V} {p : G.Walk a b} (ear : H.IsOpenEar p)
    {f : V → ℕ} (inj : Set.InjOn f H.verts) (old : Witnesses G H.verts s t f) (lt : f a < f b) :
    ∃ g, Set.InjOn g (H ⊔ p.toSubgraph).verts ∧ Witnesses G (H ⊔ p.toSubgraph).verts s t g ∧
      ∀ x ∈ H.verts, ∀ y ∈ H.verts, (g x < g y ↔ f x < f y) := by
  classical
  let N := p.length + 1
  let g (x : V) := if x ∈ H.verts then f x * N else f a * N + p.support.idxOf x
  have pos : 0 < N := Nat.succ_pos _
  have inc {x y} (l : f x < f y) : f x * N < f y * N := Nat.mul_lt_mul_of_pos_right l pos
  have gap {x} (l : f a < f x) : (f a + 1) * N ≤ f x * N := Nat.mul_le_mul_right _ l
  have oldVal {x} (h : x ∈ H.verts) : g x = f x * N := ite_eq_left h
  have fresh {i : ℕ} (lo : 0 < i) (hi : i < p.length) : p.getVert i ∉ H.verts := by
    intro mem; rcases ear.only_ends _ (p.getVert_mem_support i) mem with eq | eq
    · have e := ear.isPath.getVert_injOn hi.le (show 0 ≤ p.length from Nat.zero_le _)
        (eq.trans p.getVert_zero.symm)
      omega
    · have e := ear.isPath.getVert_injOn hi.le (le_refl p.length) (eq.trans p.getVert_length.symm)
      omega
  have get {i : ℕ} (hi : i < p.length) : g (p.getVert i) = f a * N + i := by
    by_cases zero : i = 0
    · subst i; simp [oldVal ear.start_mem]
    · simp [g, fresh (by omega : 0 < i) hi, index_at ear.isPath hi.le]
  have increases (i : ℕ) (hi : i < p.length) : g (p.getVert i) < g (p.getVert (i + 1)) := by
    rw [get hi]; by_cases last : i + 1 = p.length
    · rw [last, p.getVert_length, oldVal ear.end_mem]; have le := gap lt
      rw [Nat.add_mul, Nat.one_mul] at le; dsimp [N] at *; omega
    · rw [get (by omega : i + 1 < p.length)]; omega
  let S := (H ⊔ p.toSubgraph).verts
  have split {x} (m : x ∈ S) : x ∈ H.verts ∨ x ∈ p.support :=
    (show x ∈ H.verts ∨ x ∈ p.toSubgraph.verts from m).imp_right p.mem_verts_toSubgraph.mp
  have oldMem {x} (m : x ∈ H.verts) : x ∈ S := Or.inl m
  have pathMem (i) : p.getVert i ∈ S :=
    Or.inr (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i))
  have idx {x} (xm : x ∈ S) (out : x ∉ H.verts) : ∃ i, 0 < i ∧ i < p.length ∧ p.getVert i = x := by
    obtain ⟨i, e, le⟩ := Walk.mem_support_iff_exists_getVert.mp ((split xm).resolve_left out)
    refine ⟨i, ?_, ?_, e⟩
    · by_contra! bad
      have z : i = 0 := by omega
      rw [z, p.getVert_zero] at e; exact out (e ▸ ear.start_mem)
    · by_contra! bad
      have z : i = p.length := by omega
      rw [z, p.getVert_length] at e; exact out (e ▸ ear.end_mem)
  have noCollision {x y} (xm : x ∈ H.verts) (ym : y ∈ S) (out : y ∉ H.verts) : g x ≠ g y := by
    obtain ⟨i, lo, hi, rfl⟩ := idx ym out; rw [oldVal xm, get hi]
    by_cases l : f a < f x
    · have le := gap l; rw [Nat.add_mul, Nat.one_mul] at le; dsimp [N] at *; omega
    · have le := Nat.mul_le_mul_right N (Nat.le_of_not_gt l); omega
  refine ⟨g, ?_, ⟨?_, ?_⟩, fun x xm y ym => by
    rw [oldVal xm, oldVal ym]; exact Nat.mul_lt_mul_right pos⟩
  · intro x xm y ym eq; by_cases xo : x ∈ H.verts <;> by_cases yo : y ∈ H.verts
    · rw [oldVal xo, oldVal yo] at eq; exact inj xo yo (Nat.eq_of_mul_eq_mul_right pos eq)
    · exact (noCollision xo ym yo eq).elim
    · exact (noCollision yo xm xo eq.symm).elim
    · obtain ⟨i, _, hi, rfl⟩ := idx xm xo; obtain ⟨j, _, hj, rfl⟩ := idx ym yo
      rw [get hi, get hj] at eq; exact congrArg _ (Nat.add_left_cancel eq)
  · intro x m ne; by_cases xo : x ∈ H.verts
    · obtain ⟨y, ym, e, l⟩ := old.1 x xo ne
      exact ⟨y, oldMem ym, e, by rw [oldVal ym, oldVal xo]; exact inc l⟩
    · obtain ⟨i, lo, hi, rfl⟩ := idx m xo
      have e := p.adj_getVert_succ (by omega : i - 1 < p.length)
      have l := increases (i - 1) (by omega); have pred : i - 1 + 1 = i := by omega
      rw [pred] at e l; exact ⟨_, pathMem _, e, l⟩
  · intro x m ne; by_cases xo : x ∈ H.verts
    · obtain ⟨y, ym, e, l⟩ := old.2 x xo ne
      exact ⟨y, oldMem ym, e, by rw [oldVal xo, oldVal ym]; exact inc l⟩
    · obtain ⟨i, lo, hi, rfl⟩ := idx m xo
      exact ⟨_, pathMem _, p.adj_getVert_succ hi, increases i hi⟩

/-- **Inserting an open ear into a partial numbering.** Orient the ear from the lower
old endpoint toward the higher, and place its new vertices in that gap. The old ordering
is preserved, and every new vertex gains an earlier and a later neighbor.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), for st-numberings; this extension of `Subgraph.IsOpenEar` is proved here. -/
public theorem insert_ear {H : G.Subgraph} {a b s t : V} {p : G.Walk a b} (ear : H.IsOpenEar p)
    {f : V → ℕ} (inj : Set.InjOn f H.verts) (old : Witnesses G H.verts s t f) :
    ∃ g, Set.InjOn g (H ⊔ p.toSubgraph).verts ∧ Witnesses G (H ⊔ p.toSubgraph).verts s t g ∧
      ∀ x ∈ H.verts, ∀ y ∈ H.verts, (g x < g y ↔ f x < f y) := by
  have ne := fun eq => ear.distinct (inj ear.start_mem ear.end_mem eq)
  rcases lt_or_gt_of_ne ne with ab | ba; · exact extend_up ear inj old ab
  have rev : H.IsOpenEar p.reverse := by
    refine ⟨ear.isPath.reverse, ear.distinct.symm, ear.end_mem, ear.start_mem, ?_, ?_⟩
    · intro x mem h; exact (ear.only_ends _ (by simpa using mem) h).symm
    · intro l; exact fun e => ear.new_edge (by simpa using l) e.symm
  simpa only [p.toSubgraph_reverse] using extend_up rev inj old ba

-- A maximal partial numbering spans: cross its boundary at a-v and return to the old
-- vertices avoiding a. The first old vertex on this return path is a different endpoint.
private lemma return_ear [Fintype V] (hc : G.IsVertexConnected 2) {H : G.Subgraph}
    {a v z : V} (av : G.Adj a v) (oldA : a ∈ H.verts) (newV : v ∉ H.verts)
    (oldZ : z ∈ H.verts) (za : z ≠ a) : ∃ b, ∃ p : G.Walk a b, H.IsOpenEar p ∧ v ∈ p.support := by
  classical
  let U := (↑({a} : Finset V) : Set V)ᶜ
  let X : U := ⟨v, by simpa [U] using av.ne.symm⟩; let Y : U := ⟨z, by simpa [U] using za⟩
  obtain ⟨p, path⟩ := (hc.connected_compl_singleton (by decide) a).exists_isPath X Y
  let e : G.induce U ↪g G := Embedding.induce U
  let q : G.Walk v z := p.map e.toHom
  have qp : q.IsPath := path.map e.injective
  have avoid : a ∉ q.support := by
    intro m; obtain ⟨w, _, eq⟩ := List.mem_map.mp
      ((p.support_map e.toHom).symm ▸ m : a ∈ p.support.map e.toHom)
    exact w.prop (by simpa [eq, U] using (show w.val = a from eq))
  let S := H.verts.toFinset
  obtain ⟨b, oldB, m, first⟩ := q.exists_mem_support_forall_mem_support_imp_eq S
    ⟨z, mem_filter.mpr ⟨Set.mem_toFinset.mpr oldZ, q.end_mem_support⟩⟩
  let r := q.takeUntil b m
  have ar : a ∉ r.support := fun n => avoid (q.support_takeUntil_subset_support m n)
  refine ⟨b, r.cons av, ⟨(qp.takeUntil m).cons ar, fun eq => avoid (eq ▸ m), oldA,
    Set.mem_toFinset.mp oldB, ?_, ?_⟩, List.mem_cons_of_mem _ r.start_mem_support⟩
  · intro w wm wo; rcases List.mem_cons.mp wm with eq | rest
    · exact Or.inl eq
    · exact Or.inr (first w (Set.mem_toFinset.mpr wo) rest)
  · intro len; have zero : r.length = 0 := by simpa using len
    exact (newV (r.eq_of_length_eq_zero zero ▸ Set.mem_toFinset.mp oldB)).elim

private lemma potential [Fintype V] (hc : G.IsVertexConnected 2) {s t : V} (st : G.Adj s t) :
    ∃ f : V → ℕ, Injective f ∧ Witnesses G Set.univ s t f := by
  classical
  let P (H : G.Subgraph) := s ∈ H.verts ∧ t ∈ H.verts ∧
    ∃ f : V → ℕ, Set.InjOn f H.verts ∧ Witnesses G H.verts s t f
  let H₀ := G.subgraphOfAdj st
  have seed : P H₀ := by
    have mem (x : V) : x ∈ H₀.verts ↔ x = s ∨ x = t := by simp [H₀, subgraphOfAdj]
    let f (v : V) : ℕ := if v = s then 0 else 1
    have l : f s < f t := by simp [f, st.ne.symm]
    have sm := (mem s).mpr (Or.inl rfl); have tm := (mem t).mpr (Or.inr rfl)
    refine ⟨sm, tm, f, ?_, ?_, ?_⟩
    · intro x xm y ym eq; have hx := (mem x).mp xm; have hy := (mem y).mp ym; grind
    · intro x xm ne; obtain rfl := ((mem _).mp xm).resolve_left ne; exact ⟨s, sm, st, l⟩
    · intro x xm ne; obtain rfl := ((mem _).mp xm).resolve_right ne; exact ⟨t, tm, st, l⟩
  let C : Set G.Subgraph := {H | P H}
  obtain ⟨H, maxi⟩ := C.toFinite.exists_maximal (show C.Nonempty from ⟨H₀, seed⟩)
  change Maximal P H at maxi; obtain ⟨sm, tm, f, inj, old⟩ := maxi.1
  have full (x : V) : x ∈ H.verts := by
    by_contra out; obtain ⟨w⟩ := hc.connected (by decide) s x
    obtain ⟨d, _, a, v⟩ := w.exists_boundary_dart H.verts sm out
    have other : ∃ z ∈ H.verts, z ≠ d.fst := by
      by_cases eq : s = d.fst
      · exact ⟨t, tm, by simpa [← eq] using st.ne.symm⟩
      · exact ⟨s, sm, eq⟩
    obtain ⟨z, zm, ne⟩ := other
    obtain ⟨b, p, ear, pm⟩ := return_ear hc d.adj a v zm ne
    obtain ⟨g, j, gold, _⟩ := insert_ear ear inj old
    have bigger : P (H ⊔ p.toSubgraph) := ⟨Or.inl sm, Or.inl tm, g, j, gold⟩
    exact v ((maxi.le_of_ge bigger le_sup_left).1 (Or.inr (p.mem_verts_toSubgraph.mpr pm)))
  have all : H.verts = Set.univ := Set.eq_univ_of_forall full
  rw [all] at inj old; exact ⟨f, fun _ _ eq => inj (Set.mem_univ _) (Set.mem_univ _) eq, old⟩

/-- **Prescribed st-numbering.** A bijection with consecutive positions places `s` first
and `t` last. Every vertex except the source has a lower neighbor and every vertex except
the sink has a higher one. This also defines the order for terminals not already adjacent.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), for st-numberings and the terminal-edge augmentation convention. -/
@[expose] public def Numbering [Fintype V] (G : SimpleGraph V) (s t : V)
    (q : V ≃ Fin (Fintype.card V)) :=
  (∀ x, q s ≤ q x ∧ q x ≤ q t) ∧ Witnesses G Set.univ s t (fun x => (q x).val)

private lemma poles [Fintype V] {q : V ≃ Fin (Fintype.card V)} {s t : V}
    (w : Witnesses G Set.univ s t (fun x => (q x).val)) : Numbering G s t q := by
  classical
  let _ : Nonempty V := ⟨s⟩
  obtain ⟨a, _, low⟩ := exists_min_image univ (fun x => (q x).val) univ_nonempty
  obtain ⟨b, _, high⟩ := exists_max_image univ (fun x => (q x).val) univ_nonempty
  have eqA : a = s := by
    by_contra ne; obtain ⟨y, _, _, lt⟩ := w.1 a (Set.mem_univ _) ne
    exact lt.not_ge (low y (mem_univ _))
  have eqB : b = t := by
    by_contra ne; obtain ⟨y, _, _, lt⟩ := w.2 b (Set.mem_univ _) ne
    exact lt.not_ge (high y (mem_univ _))
  subst a b; exact ⟨fun x => ⟨low x (mem_univ _), high x (mem_univ _)⟩, w⟩

private lemma normalize [Fintype V] {s t : V} {f : V → ℕ} (inj : Injective f)
    (w : Witnesses G Set.univ s t f) :
    ∃ q, Numbering G s t q := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' f inj
  let e := (Fintype.orderIsoFinOfCardEq V rfl).symm
  refine ⟨e.toEquiv, poles ⟨?_, ?_⟩⟩
  · intro x xm ne; obtain ⟨y, ym, adj, lt⟩ := w.1 x xm ne; exact ⟨y, ym, adj, e.strictMono lt⟩
  · intro x xm ne; obtain ⟨y, ym, adj, lt⟩ := w.2 x xm ne; exact ⟨y, ym, adj, e.strictMono lt⟩

/-- **Existence for a prescribed edge in a two-vertex-connected graph.**
Both endpoints of the designated edge are fixed
in advance; the order is not constructed first and the poles chosen afterward.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), crediting Lempel–Even–Cederbaum and Even–Tarjan. The proof here grows open ears from the designated edge. -/
public theorem exists_numbering [Fintype V] (hc : G.IsVertexConnected 2) {s t : V}
    (st : G.Adj s t) :
    ∃ q, Numbering G s t q := by obtain ⟨f, j, w⟩ := potential hc st; exact normalize j w

-- Strict descent terminates inside any set that retains a lower neighbor. Return the
-- membership proof of the pole together with a walk in the induced graph.
private lemma descend (U : Set V) (f : V → ℕ) (a : V)
    (step : ∀ x ∈ U, x ≠ a → ∃ y ∈ U, G.Adj x y ∧ f y < f x)
    (x : V) (xm : x ∈ U) : ∃ am : a ∈ U, (G.induce U).Reachable ⟨x, xm⟩ ⟨a, am⟩ := by
  by_cases eq : x = a
  · subst x; exact ⟨xm, .refl _⟩
  obtain ⟨y, ym, e, l⟩ := step x xm eq; obtain ⟨am, path⟩ := descend U f a step y ym
  exact ⟨am, (show (G.induce U).Adj ⟨x, xm⟩ ⟨y, ym⟩ from e).reachable.trans path⟩
termination_by f x

private lemma down_path [Fintype V] {s t : V} {q : V ≃ Fin (Fintype.card V)}
    (order : Numbering G s t q)
    (U : Set V) (down : ∀ {x y}, x ∈ U → q y < q x → y ∈ U) (x : V) (xm : x ∈ U) :
    ∃ sm : s ∈ U, (G.induce U).Reachable ⟨x, xm⟩ ⟨s, sm⟩ := by
  apply descend U (fun x => (q x).val) s _ x xm
  intro v vm ne; obtain ⟨u, _, e, l⟩ := order.2.1 v (Set.mem_univ _) ne
  exact ⟨u, down vm l, e.symm, l⟩
private lemma up_path [Fintype V] {s t : V} {q : V ≃ Fin (Fintype.card V)}
    (order : Numbering G s t q)
    (U : Set V) (up : ∀ {x y}, x ∈ U → q x < q y → y ∈ U) (x : V) (xm : x ∈ U) :
    ∃ tm : t ∈ U, (G.induce U).Reachable ⟨x, xm⟩ ⟨t, tm⟩ := by
  apply descend U (fun x => Fintype.card V - (q x).val) t _ x xm
  intro v vm ne; obtain ⟨u, _, e, l⟩ := order.2.2 v (Set.mem_univ _) ne
  exact ⟨u, up vm l, e, by change (q v).val < (q u).val at l; have := (q u).isLt; omega⟩

/-- **Two connected sides of every numbering cut.** Every nonempty initial interval of
an st-numbering induces a connected subgraph, and so does every nonempty final interval.
In particular the two sides of a cut between consecutive positions are connected.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), for st-numberings; the interval connectivity argument is derived here. -/
public theorem connected_sides [Fintype V] {s t : V} {q : V ≃ Fin (Fintype.card V)}
    (order : Numbering G s t q) (v : V) :
    (G.induce {x | q x ≤ q v}).Connected ∧ (G.induce {x | q v ≤ q x}).Connected := by
  have aux (U : Set V) (r : V) (rm : r ∈ U) (paths : ∀ x : U, (G.induce U).Reachable x ⟨r, rm⟩) :
      (G.induce U).Connected := by
    let _ : Nonempty U := ⟨⟨r, rm⟩⟩; exact ⟨fun a b => (paths a).trans (paths b).symm⟩
  constructor
  · refine aux _ s (order.1 v).1 (fun x => ?_)
    exact (down_path order _ (fun h l => le_trans l.le h) x.val x.prop).choose_spec
  · refine aux _ t (order.1 v).2 (fun x => ?_)
    exact (up_path order _ (fun h l => le_trans h l.le) x.val x.prop).choose_spec

private lemma connected_of_numbering [Fintype V] {s t : V} {q} (order : Numbering G s t q) :
    G.Connected := by
  let _ : Nonempty V := ⟨s⟩
  have toS (x : V) : G.Reachable x s := ((down_path order Set.univ (fun _ _ => Set.mem_univ _)
    x (Set.mem_univ _)).choose_spec).map (Embedding.induce Set.univ).toHom
  exact ⟨fun x y => (toS x).trans (toS y).symm⟩

/-- **Deletion of one vertex preserves connectivity for a numbered pole edge.** Vertices
below a deleted vertex can still reach the source, and vertices above it can still reach
the sink. When both poles survive, the prescribed edge joins the two parts.

Source: Binucci et al., [§1, p. 1](https://arxiv.org/pdf/2306.03196v2#page=1), for the biconnectivity criterion; this proof tracks the two surviving sides. -/
public theorem deletion_connected [Fintype V] {s t : V} (st : G.Adj s t) {q}
    (order : Numbering G s t q)
    (v : V) : (G.induce {x | x ≠ v}).Connected := by
  let U := {x | x ≠ v}
  have esc (x : U) : (∃ hs : s ∈ U, (G.induce U).Reachable x ⟨s, hs⟩) ∨
      ∃ ht : t ∈ U, (G.induce U).Reachable x ⟨t, ht⟩ := by
    have ne : q x.val ≠ q v := q.injective.ne x.prop
    rcases lt_or_gt_of_ne ne with lo | hi
    · let A := {y | q y < q v}
      have sub : A ⊆ U := by intro a m eq; subst a; exact lt_irrefl (q v) m
      obtain ⟨m, path⟩ := down_path order A (fun h l => lt_trans l h) x.val lo
      exact Or.inl ⟨sub m, path.map (G.induceHomOfLE sub).toHom⟩
    · let B := {y | q v < q y}
      have sub : B ⊆ U := by intro a m eq; subst a; exact lt_irrefl (q v) m
      obtain ⟨m, path⟩ := up_path order B (fun h l => lt_trans h l) x.val hi
      exact Or.inr ⟨sub m, path.map (G.induceHomOfLE sub).toHom⟩
  have join (sm : s ∈ U) (tm : t ∈ U) : (G.induce U).Reachable ⟨s, sm⟩ ⟨t, tm⟩ :=
    (show (G.induce U).Adj ⟨s, sm⟩ ⟨t, tm⟩ from st).reachable
  have non : Nonempty U := by
    by_cases sm : s = v
    · exact ⟨⟨t, show t ≠ v from sm ▸ st.ne.symm⟩⟩
    · exact ⟨⟨s, sm⟩⟩
  constructor; intro x y
  rcases esc x with ⟨sx, px⟩ | ⟨tx, px⟩ <;> rcases esc y with ⟨sy, py⟩ | ⟨ty, py⟩
  · exact px.trans py.symm
  · exact px.trans ((join sx ty).trans py.symm)
  · exact px.trans ((join sy tx).symm.trans py.symm)
  · exact px.trans py.symm

/-- **Prescribed st-numbering characterization of two-vertex-connectivity.** For a fixed
ordered adjacent pair and at least three vertices, the graph is two-vertex-connected if
and only if it has an st-numbering with precisely those first and last vertices.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), for the classical equivalence after adding the terminal edge. -/
public theorem numbering_iff [Fintype V] (big : 2 < Fintype.card V) {s t : V} (st : G.Adj s t) :
    (∃ q, Numbering G s t q) ↔ G.IsVertexConnected 2 := by
  classical
  refine ⟨fun ⟨q, h⟩ => isVertexConnected_two_iff.mpr ⟨big, connected_of_numbering h, ?_⟩,
    fun hc => exists_numbering hc st⟩
  intro v; have eq : (↑({v} : Finset V) : Set V)ᶜ = {x | x ≠ v} := by ext; simp
  rw [eq]; exact deletion_connected st h v

/-- **Exact positions of the named poles.** With positions counted from zero, the source
gets zero and the sink gets `n−1`. The equivalence in a numbering occupies all positions.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), for the pole convention of an st-numbering. -/
public theorem pole_positions [Fintype V] {s t : V} {q} (h : Numbering G s t q) :
    (q s).val = 0 ∧ (q t).val + 1 = Fintype.card V := by
  let _ : Nonempty V := ⟨s⟩; have pos := Fintype.card_pos (α := V)
  obtain ⟨a, ea⟩ := q.surjective ⟨0, pos⟩
  obtain ⟨b, eb⟩ := q.surjective ⟨Fintype.card V - 1, by omega⟩
  have l := (h.1 a).1; rw [ea] at l; have z : (q s).val ≤ 0 := l
  have r := (h.1 b).2; rw [eb] at r; have last : Fintype.card V - 1 ≤ (q t).val := r
  have := (q t).isLt; omega

/-- **Bipolar orientation with prescribed poles.** The digraph orients exactly the edges
of the supplied graph, is acyclic, and has no incoming edge exactly at `s` and no outgoing
edge exactly at `t`. No planarity or graph drawing is part of the definition.

Source: Binucci et al., [§1, p. 1](https://arxiv.org/pdf/2306.03196v2#page=1), definition of bipolar orientation. -/
@[expose] public def Bipolar (G : SimpleGraph V) (s t : V) (D : Digraph V) : Prop :=
  G.IsOrientation D.Adj ∧ D.IsAcyclic ∧ (∀ x, (∀ y, ¬D.Adj y x) ↔ x = s) ∧
    ∀ x, (∀ y, ¬D.Adj x y) ↔ x = t

/-- **Orienting every edge by increasing rank.** Only original edges receive an arc. A
numbering is a bijection, so ties are impossible between endpoints of any edge.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), for the relation between st-orientations and numberings. -/
@[expose] public def upward [Fintype V] (G : SimpleGraph V)
    (q : V ≃ Fin (Fintype.card V)) : Digraph V :=
  ⟨fun x y => G.Adj x y ∧ q x < q y⟩

private lemma top_up [Fintype V] (q : V ≃ Fin (Fintype.card V)) :
    (upward G q).IsTopologicalOrder q :=
  fun _ _ a => a.2

/-- **A numbering induces a bipolar orientation.** Positive-length directed cycles are
excluded by strict rank increase; every nonpole has the required incoming or outgoing arc.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1). -/
public theorem bipolar_upward [Fintype V] {s t : V} {q} (h : Numbering G s t q) :
    Bipolar G s t (upward G q) := by
  refine ⟨⟨fun _ _ a => a.1, ?_⟩, (top_up q).isAcyclic, ?_, ?_⟩
  · intro x y e; rcases lt_or_gt_of_ne (q.injective.ne e.ne) with l | l
    · exact Or.inl ⟨⟨e, l⟩, fun back => l.asymm back.2⟩
    · exact Or.inr ⟨⟨e.symm, l⟩, fun back => l.asymm back.2⟩
  · intro x; constructor
    · intro src; by_contra ne; obtain ⟨y, _, a, l⟩ := h.2.1 x (Set.mem_univ _) ne
      exact src y ⟨a, l⟩
    · rintro rfl y a; exact (h.1 y).1.not_gt a.2
  · intro x; constructor
    · intro sink; by_contra ne; obtain ⟨y, _, a, l⟩ := h.2.2 x (Set.mem_univ _) ne
      exact sink y ⟨a, l⟩
    · rintro rfl y a; exact (h.1 y).2.not_gt a.2

/-- **Topological orders of a fixed bipolar orientation.** These are precisely the
st-numberings that induce the given directions. The statement concerns all topological
orders, not just one selected linear extension.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1); this fiber description of the correspondence is derived here. -/
public theorem topological_iff [Fintype V] {s t : V} {D : Digraph V} (h : Bipolar G s t D)
    (q : V ≃ Fin (Fintype.card V)) :
    D.IsTopologicalOrder q ↔ Numbering G s t q ∧ upward G q = D := by
  constructor
  · intro top; refine ⟨poles ⟨?_, ?_⟩, ?_⟩
    · intro x _ ne; have someIn : ∃ y, D.Adj y x := by by_contra! no; exact ne ((h.2.2.1 x).mp no)
      obtain ⟨y, a⟩ := someIn; exact ⟨y, Set.mem_univ _, h.1.1 _ _ a, top a⟩
    · intro x _ ne; have someOut : ∃ y, D.Adj x y := by by_contra! no; exact ne ((h.2.2.2 x).mp no)
      obtain ⟨y, a⟩ := someOut; exact ⟨y, Set.mem_univ _, h.1.1 _ _ a, top a⟩
    · ext x y; constructor
      · rintro ⟨e, l⟩; rcases h.1.2 x y e with ⟨yes, _⟩ | ⟨back, _⟩
        · exact yes
        · exact (l.asymm (top back)).elim
      · intro a; exact ⟨h.1.1 _ _ a, top a⟩
  · rintro ⟨_, rfl⟩; exact top_up q

/-- **Equivalence of numbering and orientation existence.** A finite DAG admits a
topological order; for a bipolar DAG each such order recovers both prescribed poles.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), for the equivalent concepts. -/
public theorem bipolar_iff_numbering [Fintype V] (s t : V) :
    (∃ D, Bipolar G s t D) ↔ ∃ q, Numbering G s t q := by
  constructor
  · rintro ⟨D, h⟩; obtain ⟨q, top⟩ := h.2.1.exists_isTopologicalOrder
    exact ⟨q, ((topological_iff h q).mp top).1⟩
  · rintro ⟨q, h⟩; exact ⟨_, bipolar_upward h⟩

/-- **Bipolar orientation characterization for a pole edge.** For at least three vertices
and a specified adjacent ordered pair, such an orientation exists exactly when deleting
any single vertex preserves connectivity.

Source: Binucci et al., [§1, p. 1](https://arxiv.org/pdf/2306.03196v2#page=1). -/
public theorem bipolar_iff [Fintype V] (big : 2 < Fintype.card V) {s t : V} (st : G.Adj s t) :
    (∃ D, Bipolar G s t D) ↔ G.IsVertexConnected 2 :=
  (bipolar_iff_numbering ..).trans (numbering_iff big st)

/-- **Restriction after adjoining a missing terminal edge.** Adding the edge from the first
to the last vertex does not affect whether a given order is a numbering, provided there
are at least three vertices. The vertices in second and penultimate position supply the
two terminal witnesses even if that edge is removed.

Source: Binucci et al., [§1, p. 1](https://arxiv.org/pdf/2306.03196v2#page=1), terminal-edge augmentation; the preservation of the same order is derived here. -/
public theorem add_edge [Fintype V] (big : 2 < Fintype.card V) {s t : V}
    (q : V ≃ Fin (Fintype.card V)) : Numbering (G ⊔ edge s t) s t q ↔ Numbering G s t q := by
  constructor
  · intro h; obtain ⟨zero, last⟩ := pole_positions h
    have interior {u v} (a : (G ⊔ edge s t).Adj u v) (ns : u ≠ s) (nt : u ≠ t) : G.Adj u v := by
      rcases a with a | extra; · exact a
      rcases ((edge_adj ..).mp extra).1 with ⟨eq, _⟩ | ⟨eq, _⟩ <;> contradiction
    have incoming : ∃ p, G.Adj p t ∧ q p < q t := by
      obtain ⟨p, ep⟩ := q.surjective ⟨Fintype.card V - 2, by omega⟩
      have pv := congrArg Fin.val ep; dsimp at pv
      have ps : p ≠ s := by rintro rfl; omega
      have pt : p ≠ t := by rintro rfl; omega
      obtain ⟨v, _, a, l⟩ := h.2.2 p (Set.mem_univ _) pt
      have vt : v = t := q.injective (Fin.ext (by
        change (q v).val = (q t).val; have := (q v).isLt; change (q p).val < (q v).val at l
        omega))
      subst v; exact ⟨p, interior a ps pt, l⟩
    have outgoing : ∃ p, G.Adj s p ∧ q s < q p := by
      obtain ⟨p, ep⟩ := q.surjective ⟨1, by omega⟩
      have pv := congrArg Fin.val ep; dsimp at pv
      have ps : p ≠ s := by rintro rfl; omega
      have pt : p ≠ t := by rintro rfl; omega
      obtain ⟨v, _, a, l⟩ := h.2.1 p (Set.mem_univ _) ps
      have vs : v = s := q.injective (Fin.ext (by
        change (q v).val = (q s).val; change (q v).val < (q p).val at l; omega))
      subst v; exact ⟨p, (interior a.symm ps pt).symm, l⟩
    refine ⟨h.1, ?_, ?_⟩
    · intro x _ ne; by_cases eq : x = t
      · subst x; obtain ⟨p, e, l⟩ := incoming; exact ⟨p, Set.mem_univ _, e, l⟩
      · obtain ⟨p, _, e, l⟩ := h.2.1 x (Set.mem_univ _) ne
        exact ⟨p, Set.mem_univ _, (interior e.symm ne eq).symm, l⟩
    · intro x _ ne; by_cases eq : x = s
      · subst x; obtain ⟨p, e, l⟩ := outgoing; exact ⟨p, Set.mem_univ _, e, l⟩
      · obtain ⟨p, _, e, l⟩ := h.2.2 x (Set.mem_univ _) ne
        exact ⟨p, Set.mem_univ _, interior e eq ne, l⟩
  · rintro ⟨bounds, lo, hi⟩
    refine ⟨bounds, fun x m ne => ?_, fun x m ne => ?_⟩
    · obtain ⟨y, ym, e, l⟩ := lo x m ne; exact ⟨y, ym, Or.inl e, l⟩
    · obtain ⟨y, ym, e, l⟩ := hi x m ne; exact ⟨y, ym, Or.inl e, l⟩

/-- **Augmented-graph criterion for distinct terminals on at least three vertices.**
When `s,t` need not
be adjacent, it is the graph after adding `st`, not necessarily the original graph, that
must be two-vertex-connected. The orientation itself is on the original graph.

Source: Binucci et al., [§1, p. 1](https://arxiv.org/pdf/2306.03196v2#page=1), explicitly including the missing-edge case. -/
public theorem augmented_iff [Fintype V] (big : 2 < Fintype.card V) {s t : V} (ne : s ≠ t) :
    (∃ D, Bipolar G s t D) ↔ (G ⊔ edge s t).IsVertexConnected 2 := by
  rw [bipolar_iff_numbering]
  have st : (G ⊔ edge s t).Adj s t := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, ne⟩)
  rw [← numbering_iff big st]; exact exists_congr (fun q => (add_edge big q).symm)

private lemma from_src [Fintype V] {s t : V} {D : Digraph V} (h : Bipolar G s t D)
    (q : V ≃ Fin (Fintype.card V)) (top : D.IsTopologicalOrder q) (x : V) :
    ReflTransGen D.Adj s x := by
  by_cases eq : x = s; · subst x; exact .refl
  have prev : ∃ y, D.Adj y x := by by_contra! no; exact eq ((h.2.2.1 x).mp no)
  obtain ⟨y, e⟩ := prev; have dec : (q y).val < (q x).val := top e
  exact (from_src h q top y).tail e
termination_by (q x).val
private lemma to_sink [Fintype V] {s t : V} {D : Digraph V} (h : Bipolar G s t D)
    (q : V ≃ Fin (Fintype.card V)) (top : D.IsTopologicalOrder q) (x : V) :
    ReflTransGen D.Adj x t := by
  by_cases eq : x = t; · subst x; exact .refl
  have next : ∃ y, D.Adj x y := by by_contra! no; exact eq ((h.2.2.2 x).mp no)
  obtain ⟨y, e⟩ := next; have lt : (q x).val < (q y).val := top e
  have dec : Fintype.card V - (q y).val < Fintype.card V - (q x).val := by have := (q y).isLt; omega
  exact .head e (to_sink h q top y)
termination_by Fintype.card V - (q x).val

/-- **All vertices lie between the poles in directed reachability.** In a finite graph,
the source reaches every vertex and every vertex reaches the sink; either part can have length zero at a pole.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), for unique-source unique-sink DAGs; this consequence follows by monotone traversal. -/
public theorem between [Finite V] {s t : V} {D : Digraph V} (h : Bipolar G s t D) (x : V) :
    ReflTransGen D.Adj s x ∧ ReflTransGen D.Adj x t := by
  let _ := Fintype.ofFinite V; obtain ⟨q, top⟩ := h.2.1.exists_isTopologicalOrder
  exact ⟨from_src h q top x, to_sink h q top x⟩

/-- **Closing a bipolar orientation by a return arc.** In a finite graph, adjoining `t → s`
makes the resulting digraph strongly connected. Conversely, for an acyclic orientation of the
original graph, this single return arc suffices only when the original poles are `s,t`.
This is an added arc, not a claim that a bipolar orientation is itself strong.

Source: Binucci et al., [§1, p. 1](https://arxiv.org/pdf/2306.03196v2#page=1), for bipolar orientations; this return-arc criterion is derived here. -/
public theorem return_arc_iff [Finite V] {D : Digraph V} (orient : G.IsOrientation D.Adj)
    (acyclic : D.IsAcyclic) (s t : V) : Bipolar G s t D ↔
      ∀ x y, ReflTransGen (fun a b => D.Adj a b ∨ (a = t ∧ b = s)) x y := by
  constructor
  · intro h x y; let R (a b : V) := D.Adj a b ∨ (a = t ∧ b = s)
    have inc {a b} (p : ReflTransGen D.Adj a b) : ReflTransGen R a b :=
      ReflTransGen.mono (fun _ _ e => Or.inl e) a b p
    exact (inc (between h x).2).trans (.head (Or.inr ⟨rfl, rfl⟩) (inc (between h y).1))
  · intro all; let _ := Fintype.ofFinite V; let _ : Nonempty V := ⟨s⟩
    obtain ⟨q, top⟩ := acyclic.exists_isTopologicalOrder
    have inc (x) (ne : x ≠ s) : ∃ y, D.Adj y x := by
      rcases ReflTransGen.cases_tail (all s x) with eq | ⟨y, _, e | ⟨_, eq⟩⟩
      · exact (ne (by grind)).elim
      · exact ⟨y, e⟩
      · contradiction
    have out (x) (ne : x ≠ t) : ∃ y, D.Adj x y := by
      rcases ReflTransGen.cases_head (all x t) with eq | ⟨y, e | ⟨eq, _⟩, _⟩
      · exact (ne (by grind)).elim
      · exact ⟨y, e⟩
      · contradiction
    have w : Witnesses G Set.univ s t (fun x => (q x).val) := by
      constructor <;> intro x _ ne
      · obtain ⟨y, e⟩ := inc x ne; exact ⟨y, Set.mem_univ _, orient.1 _ _ e, top e⟩
      · obtain ⟨y, e⟩ := out x ne; exact ⟨y, Set.mem_univ _, orient.1 _ _ e, top e⟩
    have order := poles w
    refine ⟨orient, acyclic, fun x => ⟨fun no => ?_, ?_⟩, fun x => ⟨fun no => ?_, ?_⟩⟩
    · by_contra ne; obtain ⟨y, e⟩ := inc x ne; exact no y e
    · rintro rfl y e; exact (order.1 y).1.not_gt (top e)
    · by_contra ne; obtain ⟨y, e⟩ := out x ne; exact no y e
    · rintro rfl y e; exact (order.1 y).2.not_gt (top e)

section Enumeration
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- **Checking a proposed vertex list.** Require a full duplicate-free enumeration, a
strictly earlier neighbor for each nonsource and a strictly later neighbor for each nonsink.
The source and sink positions follow from these tests, rather than from a promise about the list.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1), for the local conditions; the verifier is derived here. -/
@[expose] public def check (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) (l : List V) := decide
  (l.Nodup ∧ (∀ x, x ∈ l) ∧ (∀ x, x ≠ s → ∃ y, G.Adj y x ∧ l.idxOf y < l.idxOf x) ∧
    ∀ x, x ≠ t → ∃ y, G.Adj x y ∧ l.idxOf x < l.idxOf y)

omit [DecidableEq V] in
private lemma card_list {l : List V} (nd : l.Nodup) (full : ∀ x, x ∈ l) :
    l.length = Fintype.card V := by
  classical
  have cover : l.toFinset = univ := eq_univ_of_forall fun x => List.mem_toFinset.mpr (full x)
  rw [← List.toFinset_card_of_nodup nd, cover, card_univ]

/-- **Exact certificate semantics.** An accepted list is exactly the ordered vertex list
of a genuine normalized st-numbering. Repetitions, omissions and a wrong pole order all
matter to acceptance.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1); this position-certificate equivalence is derived here. -/
public theorem check_spec (s t : V) (l : List V) : check G s t l = true ↔
    ∃ q, Numbering G s t q ∧ l = List.ofFn q.symm := by
  rw [check, decide_eq_true_eq]; constructor
  · rintro ⟨nd, full, lo, hi⟩; have len := card_list nd full
    let pos (x : V) : Fin (Fintype.card V) :=
      ⟨l.idxOf x, len ▸ List.idxOf_lt_length_iff.mpr (full x)⟩
    have inj : Injective pos := by
      intro x y eq; have e : l.idxOf x = l.idxOf y := congrArg Fin.val eq
      have xeq := List.getElem_idxOf (xs := l) (x := x) (List.idxOf_lt_length_iff.mpr (full x))
      simpa only [e, List.getElem_idxOf] using xeq.symm
    let q := Equiv.ofBijective pos
      ((Fintype.bijective_iff_injective_and_card pos).mpr ⟨inj, by simp⟩)
    have w : Witnesses G Set.univ s t (fun x => (q x).val) := by
      constructor <;> intro x _ ne
      · obtain ⟨y, e, d⟩ := lo x ne; exact ⟨y, Set.mem_univ _, e, d⟩
      · obtain ⟨y, e, d⟩ := hi x ne; exact ⟨y, Set.mem_univ _, e, d⟩
    refine ⟨q, poles w, ?_⟩; apply List.ext_getElem (by simp [len]); intro i hl hr
    rw [List.getElem_ofFn]; apply q.injective; rw [q.apply_symm_apply]; apply Fin.ext
    exact List.get_idxOf nd ⟨i, hl⟩
  · rintro ⟨q, h, rfl⟩
    have nd : (List.ofFn q.symm).Nodup := by rw [List.nodup_ofFn]; exact q.symm.injective
    have full (x : V) : x ∈ List.ofFn q.symm := List.mem_ofFn.mpr ⟨q x, q.symm_apply_apply x⟩
    have idx (x : V) : (List.ofFn q.symm).idxOf x = (q x).val := by
      have e := List.get_idxOf nd (⟨(q x).val, by simp⟩ : Fin (List.ofFn q.symm).length)
      simpa using e
    refine ⟨nd, full, fun x ne => ?_, fun x ne => ?_⟩
    · obtain ⟨y, _, e, l⟩ := h.2.1 x (Set.mem_univ _) ne; exact ⟨y, e, by simpa [idx] using l⟩
    · obtain ⟨y, _, e, l⟩ := h.2.2 x (Set.mem_univ _) ne; exact ⟨y, e, by simpa [idx] using l⟩

/-- **Finite st-numbering search.** Try the permutations of a supplied vertex enumeration
and return the first valid one. This is an exhaustive reference implementation, not the
linear-time Even–Tarjan algorithm.

Source: Binucci et al., [§1, p. 2](https://arxiv.org/pdf/2306.03196v2#page=2), for the distinction between st-numbering existence and efficient computation; the search is derived here. -/
@[expose] public def findOrder (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V)
    (vertices : List V) :=
  vertices.permutations'.find? (check G s t)

/-- **Soundness and completeness of the search.** On a full permutation input, the
returned orders are valid certificates and failure means no prescribed ordering exists.

Source: Binucci et al., [§1, pp. 1–2](https://arxiv.org/pdf/2306.03196v2#page=1); the permutation-search verification is derived here. -/
public theorem find_spec (s t : V) (vertices : List V)
    (nd : vertices.Nodup) (full : ∀ x, x ∈ vertices) :
    (∃ l, findOrder G s t vertices = some l) ↔ ∃ q, Numbering G s t q := by
  constructor
  · rintro ⟨l, got⟩; exact ((check_spec s t l).mp (List.find?_some got)).imp fun q h => h.1
  · rintro ⟨q, h⟩; let l := List.ofFn q.symm
    have nd' : l.Nodup := by rw [List.nodup_ofFn]; exact q.symm.injective
    have perm : l.Perm vertices := (List.perm_ext_iff_of_nodup nd' nd).mpr fun x => by
      simp [l, List.mem_ofFn, full x, q.symm.surjective x]
    have accept := (check_spec s t l).mpr ⟨q, h, rfl⟩
    cases eq : findOrder G s t vertices with
    | some l => exact ⟨l, rfl⟩
    | none => have no := List.find?_eq_none.mp eq l (List.mem_permutations'.mpr perm); simp_all

end Enumeration
end SimpleGraph.STOrder
