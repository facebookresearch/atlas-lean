/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.List.Permutation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.List.Chain

/-!
# Thomason's parity theorem

Fix the first oriented edge `a,b`. A state records the middle word, starting at `b`, and the
terminal vertex separately. A pivot in the middle reverses the remaining suffix. The new
terminal is the old successor of the pivot, so the move is reversible and has no fixed points.

The credits to Björklund, Kaski and Nederlof below refer to A. Björklund, P. Kaski and
J. Nederlof, *Another Hamiltonian Cycle in Bipartite Pfaffian Graphs*, arXiv:2308.01574v2 (2024).
-/
namespace SimpleGraph.Thomason
open Finset Function
variable {V : Type*} {G : SimpleGraph V} {a b : V}

/-- **An anchored Hamilton path state.** The word `a :: middle ++ [tip]` visits every vertex
once in graph order, with `middle` beginning at `b`. There are at least three vertices;
a two-vertex backtrack is not a Hamilton cycle of a simple graph.

Source: Björklund, Kaski and Nederlof, [*Another Hamiltonian Cycle in Bipartite Pfaffian Graphs*, §3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=18),
arXiv:2308.01574v2 (2024), anchored-path description. -/
@[expose] public def Valid (G : SimpleGraph V) (a b : V) (middle : List V) (tip : V) : Prop :=
  let l := a :: (middle ++ [tip]); middle.head? = some b ∧ l.Nodup ∧ l.IsChain G.Adj ∧ ∀ v, v ∈ l

/-- **Vertices of the lollipop graph.** The terminal vertex is stored separately so each
rotation gives a precise change of endpoint. Closing states have a final edge back to `a`.

Source: Björklund–Kaski–Nederlof, [§3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=18). -/
public abbrev State (G : SimpleGraph V) (a b : V) := {p : List V × V // Valid G a b p.1 p.2}
private abbrev mid (p : State G a b) := p.val.1
private abbrev tip (p : State G a b) := p.val.2
private def word (p : State G a b) := a :: (mid p ++ [tip p])
private lemma mid_nd (p : State G a b) : (mid p).Nodup :=
    List.Nodup.of_append_left p.prop.2.1.of_cons
private lemma not_start (p : State G a b) : a ∉ mid p := fun m => p.prop.2.1.notMem
    (List.mem_append_left _ m)
private lemma not_tip (p : State G a b) : tip p ∉ mid p := by
  have d := (List.nodup_append.mp p.prop.2.1.of_cons).2.2
  exact fun m => d _ m _ (List.mem_singleton_self _) rfl
private lemma mid_live (p : State G a b) : mid p ≠ [] := by
  intro e; have h : (mid p).head?=some b := p.prop.1; rw [e] at h; contradiction
private lemma word_inj : Injective (word (G := G) (a := a) (b := b)) := by
  intro p q eq; change a :: (mid p ++ [tip p]) = a :: (mid q ++ [tip q]) at eq
  have rev := congrArg List.reverse (List.cons.inj eq).2
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at rev
  exact Subtype.ext (Prod.ext (List.reverse_inj.mp rev.2) rev.1)
/-- **Finiteness of the anchored state space.** The spanning word of a state is a permutation
of the vertex inventory. An anchored state is recovered from that word and its last label.

Source: Björklund–Kaski–Nederlof, [§3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=18); finiteness of the lollipop graph. -/
public instance stateFinite [Finite V] : Finite (State G a b) := by
  classical
  let _ := Fintype.ofFinite V; let l : List V := univ.toList
  have pm (p : State G a b) : (word p).Perm l :=
    (List.perm_ext_iff_of_nodup p.prop.2.1 univ.nodup_toList).mpr (fun v => iff_of_true
      (p.prop.2.2.2 v) (by simp))
  let f (p : State G a b) : ↥(l.permutations.toFinset) :=
    ⟨word p, List.mem_toFinset.mpr (List.mem_permutations.mpr (pm p))⟩
  exact Finite.of_injective f (fun p q e => word_inj (congrArg Subtype.val e))

/-- **One anchored rotation, with its pivot.** The old middle list splits before `v`, then
continues with `x` and a remaining list. Use the edge from the pivot to the old tip, reverse
the suffix, and finish at `x`. The pivot is neither the start nor the penultimate vertex.

Source: Björklund–Kaski–Nederlof, [§3.3, printed pp. 17–18](https://arxiv.org/pdf/2308.01574v2#page=18), reversible lollipop step. -/
@[expose] public def Pivot (p q : State G a b) (v : V) := G.Adj v p.val.2 ∧
  ∃ L R : List V, p.val.1 = L ++ v :: q.val.2 :: R ∧ q.val.1 = L ++ v :: p.val.2 :: R.reverse
private lemma pivot_back {p q : State G a b} {v : V} (h : Pivot p q v) : Pivot q p v := by
  obtain ⟨_, L, R, old, new⟩ := h
  have ch := p.prop.2.2.1; change (a :: (mid p ++ [tip p])).IsChain G.Adj at ch
  change mid p = L ++ v :: tip q :: R at old
  rw [old, List.append_assoc] at ch
  refine ⟨(List.isChain_cons_append_cons_cons.mp ch).2.1, L, R.reverse, new, by simpa using old⟩
private lemma pivot_ne {p q : State G a b} {v : V} (h : Pivot p q v) : p ≠ q := by
  rintro rfl
  obtain ⟨_, L, R, eq, _⟩ := h
  apply not_tip p; change mid p = L ++ v :: tip p :: R at eq; rw [eq]; simp

/-- **Thomason's lollipop graph.** Two spanning anchored paths are neighbors when one
rotation transforms one into the other. The graph is simple and undirected; loops and two
opposite descriptions of one transition must not alter its degree.

Source: Björklund–Kaski–Nederlof, [§3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=18). -/
public def rotations (G : SimpleGraph V) (a b : V) : SimpleGraph (State G a b) where
  Adj p q := ∃ v, Pivot p q v
  symm := ⟨fun _ _ ⟨v, h⟩ => ⟨v, pivot_back h⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => pivot_ne h rfl⟩

/-- **Adjacency in the lollipop graph is witnessed by a pivot.** A single reversible
rotation, not an arbitrary path between states, is one edge of the auxiliary graph.

Source: Björklund–Kaski–Nederlof, [§3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=18). -/
public theorem rotations_adj (p q : State G a b) : (rotations G a b).Adj p q ↔ ∃ v, Pivot p q v :=
    by
  rfl

private lemma split_eq {A B C D : List V} {v : V} (nd : (A ++ v :: B).Nodup) (e :
    A ++ v :: B = C ++ v :: D) : A = C ∧ B = D := by
  obtain ⟨_, t, dis⟩ := List.nodup_append.mp nd
  have no := t.notMem; have nA : v ∉ A := fun m => dis _ m _ List.mem_cons_self rfl
  obtain ⟨eq, _, eq'⟩ := (List.append_cons_inj_of_notMem nA no).mp e; exact ⟨eq, eq'⟩
private lemma pivot_unique {p q : State G a b} {u v : V} (h : Pivot p q u) (g : Pivot p q v) :
    u = v := by
  obtain ⟨_, L, R, old, _⟩ := h; obtain ⟨_, L', R', other, _⟩ := g
  have e : (L ++ [u]) ++ tip q :: R = (L' ++ [v]) ++ tip q :: R' := by
    simpa using old.symm.trans other
  have nd : ((L ++ [u]) ++ tip q :: R).Nodup := by simpa using (old ▸ mid_nd p)
  have same := (split_eq nd e).1; exact Option.some.inj (by simpa using congrArg List.getLast? same)
private lemma target_unique {p q q' : State G a b} {v : V} (h : Pivot p q v) (g : Pivot p q' v) :
    q = q' := by
  obtain ⟨_, L, R, old, new⟩ := h; obtain ⟨_, L', R', other, new'⟩ := g
  obtain ⟨rfl, ends⟩ := split_eq (old ▸ mid_nd p) (old.symm.trans other)
  obtain ⟨t, rfl⟩ := List.cons.inj ends
  exact Subtype.ext (Prod.ext (new.trans new'.symm) t)
private lemma new_target (p : State G a b) {v x : V} (adj : G.Adj v (tip p)) (L R : List V)
    (split : mid p = L ++ v :: x :: R) : ∃ q, Pivot p q v := by
  let m := L ++ v :: tip p :: R.reverse
  have same : (a :: (m ++ [x])).Perm (word p) := by
    change (a :: (m ++ [x])).Perm (a :: (mid p ++ [tip p]))
    rw [split]
    apply List.Perm.cons
    simp only [m, List.append_assoc, List.cons_append, List.perm_append_left_iff, List.perm_cons]
    simpa [List.reverse_cons] using List.reverse_perm (x :: (R ++ [tip p]))
  have head : m.head?=some b := by
    have h : (mid p).head?=some b := p.prop.1; rw [split] at h; cases L <;> simpa [m] using h
  have chain : (a :: (m ++ [x])).IsChain G.Adj := by
    have ch := p.prop.2.2.1; change (a :: (mid p ++ [tip p])).IsChain G.Adj at ch; rw [split] at ch
    simp only [List.append_assoc, List.cons_append] at ch
    have s := List.isChain_cons_append_cons_cons.mp ch
    simp only [m, List.append_assoc, List.cons_append]
    apply List.isChain_cons_append_cons_cons.mpr; refine ⟨s.1, adj, ?_⟩
    have rev := List.isChain_reverse.mpr (s.2.2.imp (fun _ _ e => e.symm))
    simpa [List.reverse_append, List.reverse_cons] using rev
  let q : State G a b := ⟨(m, x), head, same.nodup_iff.mpr p.prop.2.1, chain,
    fun y => same.mem_iff.mpr (p.prop.2.2.2 y)⟩
  exact ⟨q, adj, L, R, split, rfl⟩

private def pred (p : State G a b) := (mid p).getLast (mid_live p)
private lemma pred_mem (p : State G a b) : pred p ∈ mid p := List.getLast_mem _
private lemma pred_edge (p : State G a b) : G.Adj (pred p) (tip p) :=
  p.prop.2.2.1.tail.rel_getLast_head_of_append (mid_live p) (List.cons_ne_nil _ _)
private lemma last_ne {v x : V} {L R : List V} {p : State G a b} (eq :
    mid p = L ++ v :: x :: R) : v ≠ pred p := by
  have nd := (eq ▸ mid_nd p : (L ++ v :: x :: R).Nodup)
  have excluded := (List.nodup_append.mp nd).2.1.notMem
  have last : pred p ∈ (mid p).getLast? := List.getLast_mem_getLast? _
  rw [eq, List.getLast?_append_cons, List.getLast?_cons_cons] at last
  exact fun same => excluded (same ▸ List.mem_of_mem_getLast? last)
private lemma possible (p : State G a b) (v : V) : (∃ q, Pivot p q v) ↔ G.Adj
    (tip p) v ∧ v ≠ a ∧ v ≠ pred p := by
  constructor
  · rintro ⟨q, ed, L, R, old, _⟩; change mid p = L ++ v :: tip q :: R at old
    have vm : v ∈ mid p := by rw [old]; simp
    exact ⟨ed.symm, fun eq => not_start p (eq ▸ vm), last_ne old⟩
  · rintro ⟨ed, na, np⟩; have cover := p.prop.2.2.2 v
    have vm : v ∈ mid p := by simpa [na, ed.ne.symm] using cover
    obtain ⟨L, T, eq⟩ := List.mem_iff_append.mp vm; cases T with
    | nil =>
      exfalso
      apply np
      have last := List.getLast?_eq_getLast_of_ne_nil (mid_live p)
      change (mid p).getLast?=some (pred p) at last; rw [eq] at last; simpa using last
    | cons x R => exact new_target p ed.symm L R eq
private noncomputable def pivotMap (p : State G a b) (q : (rotations G a b).neighborSet p) :=
    (show ∃ v, Pivot p q.val v from q.prop).choose
private noncomputable def pivotEquiv (p : State G a b) : (rotations G a b).neighborSet p ≃ {v :
    V // G.Adj (tip p) v ∧ v ≠ a ∧ v ≠ pred p} := by
  let h (q : (rotations G a b).neighborSet p) : Pivot p q.val (pivotMap p q) :=
    (show ∃ v, Pivot p q.val v from q.prop).choose_spec
  let f (q : (rotations G a b).neighborSet p) : {v : V // G.Adj (tip p) v ∧ v ≠ a ∧ v ≠ pred p} :=
    ⟨pivotMap p q, (possible p _).mp ⟨_, h q⟩⟩
  apply Equiv.ofBijective f; constructor
  · intro x y eq
    apply Subtype.ext
    have same : pivotMap p x = pivotMap p y := congrArg Subtype.val eq
    exact target_unique (same ▸ h x) (h y)
  · intro v
    obtain ⟨q, qv⟩ := (possible p v.val).mpr v.prop
    let z : (rotations G a b).neighborSet p := ⟨q, ⟨_, qv⟩⟩
    exact ⟨z, Subtype.ext (pivot_unique (h z) qv)⟩

/-- **Degree of a rotation state.** Count all neighbors of the terminal vertex except the
penultimate vertex and, if present, the start. The second exclusion is exactly the edge that
would close the spanning path; the first would only retrace its last edge.

Source: Björklund–Kaski–Nederlof, [§3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=18); the general degree formula specializes there to the cubic lollipop graph. -/
public theorem rotation_degree [Fintype V] [DecidableRel G.Adj] (p : State G a b) :
    ((rotations G a b).neighborSet p).ncard + 1 + (if G.Adj p.val.2 a then 1 else 0) =
      G.degree p.val.2 := by
  classical
  let S := G.neighborFinset (tip p); let D := (S.erase (pred p)).erase a
  have eq : (↑D : Set V) = {v : V | G.Adj (tip p) v ∧ v ≠ a ∧ v ≠ pred p} := by
    ext v; simp only [D, S, mem_coe, mem_erase, mem_neighborFinset, Set.mem_ofPred_eq]; tauto
  -- Exactly one auxiliary neighbor corresponds to each eligible pivot.
  have sz := Nat.card_congr (pivotEquiv p)
  change Nat.card ↥((rotations G a b).neighborSet p) = Nat.card ↥({v : V | G.Adj (tip p) v ∧
    v ≠ a ∧ v ≠ pred p} : Set V) at sz
  rw [← eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset] at sz; rw [sz]
  have pm : pred p ∈ S := (G.mem_neighborFinset ..).mpr (pred_edge p).symm
  have na : a ≠ pred p := fun e => not_start p ((congrArg (fun z => z ∈ mid p) e).mpr (pred_mem p))
  have one := card_erase_add_one pm; have size : S.card = G.degree p.val.2 := rfl
  by_cases ed : G.Adj p.val.2 a
  · have am : a ∈ S.erase (pred p) := mem_erase.mpr ⟨na, (G.mem_neighborFinset ..).mpr ed⟩
    have two := card_erase_add_one am; change D.card + 1 = _ at two; simp only [ed, ite_true]; omega
  · have no : a ∉ S.erase (pred p) := fun m => ed ((G.mem_neighborFinset ..).mp
      (mem_of_mem_erase m))
    change ((S.erase (pred p)).erase a).card + 1 + _ = _
    rw [erase_eq_of_notMem no]; simp [ed, one, size]

/-- **Number of closing paths in the fixed orientation.** Requiring `a,b` first removes the
rotation and reversal multiplicities of a cyclic listing. The closing edge is from the stored
tip to `a`, not a second use of the marked first edge.

Source: Björklund–Kaski–Nederlof, [§1.1, printed p. 1 and §3.3, printed pp. 17–18](https://arxiv.org/pdf/2308.01574v2#page=18). -/
public noncomputable def count (G : SimpleGraph V) (a b : V) := Nat.card {p :
    State G a b // G.Adj p.val.2 a}
private lemma tip_ne_start (p : State G a b) : tip p ≠ a := fun e => p.prop.2.1.notMem
    (List.mem_append_right _ (List.mem_singleton.mpr e.symm))
private lemma tip_ne_second (p : State G a b) : tip p ≠ b := by
  intro e; apply not_tip p; rw [e]; apply List.mem_of_mem_head?; exact p.prop.1

private lemma parity_at [Fintype V] [DecidableRel G.Adj] (p : State G a b) (odd : Odd
    (G.degree p.val.2)) :
    Odd ((rotations G a b).neighborSet p).ncard ↔ G.Adj p.val.2 a := by
  have d := rotation_degree p
  rw [Nat.odd_iff] at odd ⊢
  by_cases e : G.Adj p.val.2 a <;> simp only [e, ite_true, ite_false, iff_true,
    iff_false] at d ⊢ <;> omega

/-- **Thomason's parity theorem through a fixed edge.** If all vertices except possibly
the two marked endpoints have odd degree, the number of Hamilton cycles through that edge
is even. In particular this holds when every degree is odd. The count may be zero.

Source: A. G. Thomason, *Hamiltonian cycles and uniquely edge colourable graphs*, in B. Bollobás
(ed.), *Advances in Graph Theory*, Annals of Discrete Mathematics 3, Elsevier, 1978, pp. 259–268
(not read; unverified); Björklund, Kaski and Nederlof, [§1.1, printed p.
1](https://arxiv.org/pdf/2308.01574v2#page=2), parity through an edge; the endpoint relaxation
follows from the state degree formula. -/
public theorem parity [Fintype V] [DecidableRel G.Adj] (a b : V) (odd :
    ∀ v, v ≠ a → v ≠ b → Odd (G.degree v)) : Even (count G a b) := by
  classical
  let T := rotations G a b; let _ := Fintype.ofFinite (State G a b)
  have iff (p : State G a b) : Odd (T.degree p) ↔ G.Adj p.val.2 a := by
    rw [← T.ncard_neighborSet]; exact parity_at p (odd _ (tip_ne_start p) (tip_ne_second p))
  have h := T.even_card_odd_degree_vertices
  simp only [iff] at h; unfold count; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact h

section EdgeSets
variable [DecidableEq V]
/-- **Unordered edges traversed by a listing.** Each consecutive pair supplies an edge.
Taking a finite set removes any direction or multiplicity; the last-to-first closing edge
is included only when the first vertex has actually been appended at the end.

Source: Björklund–Kaski–Nederlof, [§3.3, printed pp. 17–18](https://arxiv.org/pdf/2308.01574v2#page=18), path and cycle edge sets. -/
@[expose] public def edges (l : List V) := (List.zipWith (s(·, ·)) l l.tail).toFinset
private lemma edges_cons (x y : V) (l : List V) : edges (x :: y :: l) = insert s(x, y) (edges
    (y :: l)) := by
  simp [edges]
private lemma edge_mem {x y : V} {l : List V} (m : s(x, y) ∈ edges l) : x ∈ l := by
  induction l using List.twoStepInduction with
  | nil => simp [edges] at m
  | singleton a => simp [edges] at m
  | cons_cons u v l _ ih =>
    rw [edges_cons] at m; rcases mem_insert.mp m with eq | em
    · rcases Sym2.eq_iff.mp eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · exact List.mem_cons_of_mem _ (ih _ em)
private lemma path_inj {x : V} {l t : List V} (n : (x :: l).Nodup) (d : (x :: t).Nodup) (eq :
    edges (x :: l) = edges (x :: t)) : l = t := by
  induction l generalizing x t with
  | nil =>
    cases t with
    | nil => rfl
    | cons y t =>
      have m := mem_insert_self s(x, y) (edges (y :: t))
      rw [← edges_cons, ← eq] at m; simp [edges] at m
  | cons y l ih =>
    cases t with
    | nil =>
      have m := mem_insert_self s(x, y) (edges (y :: l))
      rw [← edges_cons, eq] at m; simp [edges] at m
    | cons z t =>
      rw [edges_cons, edges_cons] at eq
      have m : s(x, y) ∈ insert s(x, z) (edges (z :: t)) := eq ▸ mem_insert_self ..
      have same : y = z := by
        rcases mem_insert.mp m with hit | hit
        · rcases Sym2.eq_iff.mp hit with h | h
          · exact h.2
          · exact h.2.trans h.1
        · exact (d.notMem (edge_mem hit)).elim
      subst z; have cut := congrArg (fun E : Finset (Sym2 V) => E.erase s(x, y)) eq
      have lno : s(x, y) ∉ edges (y :: l) := fun em => n.notMem (edge_mem em)
      have tno : s(x, y) ∉ edges (y :: t) := fun em => d.notMem (edge_mem em)
      rw [erase_insert lno, erase_insert tno] at cut
      exact congrArg (y::·) (ih n.of_cons d.of_cons cut)
omit [DecidableEq V] in
private lemma tail_form (p : State G a b) : ∃ t : List V, mid p = b :: t := by
  have h : (mid p).head?=some b := p.prop.1; cases e : mid p with
  | nil => rw [e] at h; contradiction
  | cons x l => rw [e] at h; exact ⟨l, congrArg (·::l) (Option.some.inj h)⟩
private def cycleList (p : State G a b) := a :: (mid p ++ [tip p, a])
omit [DecidableEq V] in
private lemma linear_nd (p : State G a b) : (mid p ++ [tip p, a]).Nodup := by
  have perm : (mid p ++ [tip p, a]).Perm (word p) := by
    simpa [word, List.append_assoc] using (List.perm_append_comm (l₁ := mid p ++ [tip p]) (l₂ :=
      [a]))
  exact perm.nodup_iff.mpr p.prop.2.1
private lemma marker_inj (p q : State G a b) (e : edges (cycleList p) = edges (cycleList q)) :
    p = q := by
  obtain ⟨u, pu⟩ := tail_form p; obtain ⟨v, qv⟩ := tail_form q
  -- Once the anchor is removed, one is left with a simple path starting
  -- at b. Its unordered edge set determines the next vertex at each step.
  have data (t : List V) (p : State G a b) (pt : mid p = b :: t) : edges (cycleList p) =
    insert s(a, b) (edges (b :: (t ++ [tip p, a]))) ∧ s(a, b) ∉ edges (b :: (t ++ [tip p, a])) := by
    refine ⟨by simp [cycleList, pt, edges_cons], ?_⟩
    have nd := linear_nd p; rw [pt] at nd; change (b :: (t ++ [tip p, a])).Nodup at nd
    cases t with
    | nil =>
      rw [List.nil_append, edges_cons]; intro m; rcases mem_insert.mp m with h | h
      · rcases Sym2.eq_iff.mp h with h | h
        · exact (tip_ne_second p) h.2.symm
        · exact (tip_ne_start p) h.1.symm
      · exact nd.notMem (edge_mem (Sym2.eq_swap ▸ h : s(b, a) ∈ edges [tip p, a]))
    | cons z t =>
      rw [List.cons_append, edges_cons]; intro m; rcases mem_insert.mp m with h | h
      · have za : z ≠ a := fun h => not_start p (by rw [pt]; simp [h])
        have ab : a ≠ b := fun h => not_start p (by rw [pt, h]; simp)
        exact (Sym2.eq_iff.mp h).elim (fun e => ab e.1) (fun e => za e.1.symm)
      · exact nd.notMem (edge_mem (Sym2.eq_swap ▸ h : s(b, a) ∈ edges (z :: (t ++ [tip p, a]))))
  obtain ⟨ps, pn⟩ := data u p pu; obtain ⟨qs, qn⟩ := data v q qv; rw [ps, qs] at e
  have cut := congrArg (fun E : Finset (Sym2 V) => E.erase s(a, b)) e
  rw [erase_insert pn, erase_insert qn] at cut
  have lhs := linear_nd p; have rhs := linear_nd q; rw [pu] at lhs; rw [qv] at rhs
  have same := path_inj lhs rhs cut; change u ++ [tip p, a] = v ++ [tip q, a] at same
  have rev := congrArg List.reverse same
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.cons.injEq] at rev
  apply Subtype.ext; apply Prod.ext
  · change mid p = mid q; rw [pu, qv, List.reverse_inj.mp rev.2.2]
  · exact rev.2.1
private lemma cycle_witness (p : State G a b) (close : G.Adj (tip p) a) :
    ∃ w : G.Walk a a, w.IsHamiltonianCycle ∧ w.support = cycleList p := by
  let l := cycleList p; have start : l.head (by simp [l, cycleList]) = a := rfl
  have finish : l.getLast (by simp [l, cycleList]) = a := by simp [l, cycleList]
  have ch : l.IsChain G.Adj := by
    have path := p.prop.2.2.1; change (word p).IsChain G.Adj at path
    have ch' : (word p ++ [a]).IsChain G.Adj := path.append (by simp) (by
      have last : (word p).getLast?=some (tip p) := by
        exact List.getLast?_append_cons (a :: mid p) (tip p) []
      simpa [last] using close)
    simpa [word, l, cycleList, List.append_assoc] using ch'
  let w : G.Walk a a := (Walk.ofSupport l (by simp [l, cycleList]) ch).copy start finish
  have support : w.support = l := by simp [w]
  refine ⟨w, ?_, support⟩
  apply Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr; refine ⟨?_, ?_⟩
  · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr; constructor
    · apply Walk.IsPath.mk'
      have nonempty : ¬w.Nil := by
        intro h; have eq := w.nil_iff_support_eq.mp h
        rw [support] at eq; simp [l, cycleList] at eq
      rw [w.support_tail_of_not_nil nonempty, support]
      exact linear_nd p
    · have len := w.length_support
      rw [support] at len
      change (cycleList p).length = w.length + 1 at len
      simp [cycleList] at len; have pos := List.length_pos_iff.mpr (mid_live p); omega
  · intro x; rw [support]; have m := p.prop.2.2.2 x; change x ∈ word p at m
    have extended := List.mem_append_left [a] m
    simpa [l, word, cycleList, List.append_assoc] using extended

/-- **Undirected Hamilton cycles through a marked edge.** An element is a finite set of
unordered edges, witnessed by a genuine Mathlib Hamiltonian cycle at any starting point.
Cyclic shifts and reversal of a walk do not give new elements of this family.

Source: Björklund–Kaski–Nederlof, [§1.1, printed p. 1 and §3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=2). -/
@[expose] public def Through (G : SimpleGraph V) (a b : V) (E : Finset (Sym2 V)) : Prop :=
    s(a, b) ∈ E ∧ ∃ (u : V) (w : G.Walk u u), w.IsHamiltonianCycle ∧ w.edges.toFinset = E
private lemma close_through (p : State G a b) (close : G.Adj (tip p) a) : Through G a b (edges
    (cycleList p)) := by
  obtain ⟨w, ok, supp⟩ := cycle_witness p close; obtain ⟨t, eq⟩ := tail_form p
  refine ⟨by simp [cycleList, eq, edges_cons], a, w, ok, ?_⟩
  rw [Walk.edges_eq_zipWith_support, supp]; rfl

private lemma orient {u : V} (w : G.Walk u u) (ok : w.IsHamiltonianCycle) (edge :
    s(a, b) ∈ w.edges) : ∃ q : G.Walk a a, q.IsHamiltonianCycle ∧ q.snd = b ∧ q.edges.toFinset =
      w.edges.toFinset := by
  let q := w.rotate a (ok.mem_support a)
  have good : q.IsHamiltonianCycle := (Walk.isHamiltonianCycle_rotate _).mpr ok
  have eq : q.edges.toFinset = w.edges.toFinset := by
    ext e
    exact List.mem_toFinset.trans (((w.rotate_edges a _).perm.mem_iff).trans List.mem_toFinset.symm)
  have m : s(a, b) ∈ q.edges := List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr edge)
  have inN : b ∈ q.toSubgraph.neighborSet a := q.mem_edges_toSubgraph.mpr m
  rw [good.isCycle.neighborSet_toSubgraph_endpoint] at inN
  change b = q.snd ∨ b = q.penultimate at inN
  rcases inN with h | h
  · exact ⟨q, good, h.symm, eq⟩
  · exact ⟨q.reverse, good.reverse, (q.snd_reverse).trans h.symm,
      by simpa only [Walk.edges_reverse, List.toFinset_reverse] using eq⟩
private lemma unclose (q : G.Walk a a) (ok : q.IsHamiltonianCycle) (start : q.snd = b) : ∃ p :
    State G a b, G.Adj (tip p) a ∧ cycleList p = q.support := by
  let t := q.tail
  let T := t.support.dropLast; have tailEq : T ++ [a] = t.support := t.dropLast_support_concat
  have whole : a :: t.support = q.support := q.cons_support_tail ok.not_nil
  have long := ok.three_le_length
  have len := q.length_support
  rw [← whole, ← tailEq] at len
  simp only [List.length_cons, List.length_append, List.length_nil] at len
  have lenT : 2 ≤ T.length := by omega
  have live : T ≠ [] := by intro e; simp [e] at lenT
  let z := T.getLast live
  let M := T.dropLast; have decomp : M ++ [z] = T := List.dropLast_append_getLast live
  have non : M ≠ [] := by intro e; have h := congrArg List.length decomp; simp [e] at h; omega
  have form : M ++ [z, a] = t.support := by simpa [← decomp, List.append_assoc] using tailEq
  have head : M.head?=some b := by
    have h := t.head_support; have opt : t.support.head?=some b := by
      rw [List.head?_eq_some_head t.support_ne_nil, h, start]
    rwa [← form, List.head?_append_of_ne_nil _ non] at opt
  have path : (a :: (M ++ [z])).Perm t.support := by
    rw [← form]
    simpa [List.append_assoc] using (List.perm_append_comm (l₁ := [a]) (l₂ := M ++ [z]))
  have all := ok.isHamiltonian_tail; have ch := q.isChain_adj_support; rw [← whole, ← form] at ch
  have cut : ((a :: (M ++ [z])) ++ [a]).IsChain G.Adj := by simpa [List.append_assoc] using ch
  have ed : G.Adj z a := by
    have last := List.isChain_cons_split.mp ch; exact List.isChain_pair.mp last.2
  let p : State G a b := ⟨(M, z), head, path.nodup_iff.mpr all.isPath.support_nodup,
    cut.left_of_append, fun v => path.mem_iff.mpr (all.mem_support v)⟩
  exact ⟨p, ed, by change a :: (M ++ [z, a]) = _; rw [form, whole]⟩

/-- **Normalization counts undirected cycles exactly once.** Closing anchored paths are in
bijection with the distinct edge sets of Mathlib Hamiltonian cycles through the marked edge.
For surjectivity, rotate any witnessing cycle to the marked start and reverse it if needed;
for injectivity, delete the marked edge and reconstruct the remaining simple path from `b`.

Source: Björklund–Kaski–Nederlof, [anchored cycles and paths, §3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=18); formal edge-set normalization. -/
public noncomputable def normalize (G : SimpleGraph V) (a b : V) : {p :
    State G a b // G.Adj p.val.2 a} ≃ {E : Finset (Sym2 V) // Through G a b E} := by
  let f (p : {p : State G a b // G.Adj p.val.2 a}) : {E : Finset (Sym2 V) // Through G a b E} :=
    ⟨edges (cycleList p.val), close_through p.val p.prop⟩
  apply Equiv.ofBijective f; constructor
  · intro p q eq; exact Subtype.ext (marker_inj _ _ (congrArg Subtype.val eq))
  · rintro ⟨E, edge, u, w, ok, rfl⟩
    obtain ⟨q, good, snd, eq⟩ := orient w ok (List.mem_toFinset.mp edge)
    obtain ⟨p, close, form⟩ := unclose q good snd; refine ⟨⟨p, close⟩, Subtype.ext ?_⟩
    change edges (cycleList p) = w.edges.toFinset
    rw [form, ← eq, Walk.edges_eq_zipWith_support]; rfl

/-- **Fixed-edge count equals the cardinality of the undirected edge-set family.** Counting
closing anchored paths does not count both orientations, nor multiple rotations of one cycle.

Source: Björklund–Kaski–Nederlof, [§3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=18), anchored enumeration. -/
public theorem count_edgeSets (G : SimpleGraph V) (a b : V) : count G a b = Nat.card {E :
    Finset (Sym2 V) // Through G a b E} := Nat.card_congr (normalize G a b)

/-- **Even number of undirected Hamilton cycles containing a given edge.** Count actual
unordered edge sets of Hamiltonian cycles, without multiplicities from choosing an initial
vertex or a direction. If the marked pair is absent, the count is zero. The statement includes
Smith's cubic case and needs odd degrees only away from the marked endpoints.

Source: A. G. Thomason, *Hamiltonian cycles and uniquely edge colourable graphs*, in B. Bollobás
(ed.), *Advances in Graph Theory*, Annals of Discrete Mathematics 3, Elsevier, 1978, pp. 259–268
(not read; unverified); Björklund, Kaski and Nederlof, [§1.1, printed p.
1](https://arxiv.org/pdf/2308.01574v2#page=2). -/
public theorem even_edgeSets [Fintype V] [DecidableRel G.Adj] (a b : V) (odd :
    ∀ v, v ≠ a → v ≠ b → Odd (G.degree v)) : Even (Nat.card {E : Finset
      (Sym2 V) // Through G a b E}) := by
  rw [← count_edgeSets]; exact parity a b odd

/-- **A second cycle with a genuinely different edge set.** Suppose every vertex other than
the two marked endpoints has odd degree. If a Hamilton cycle uses the marked edge, a second
one uses that edge and has a different set of unordered edges. Reversing the first does not count.

Source: Björklund–Kaski–Nederlof, [§1.1, printed p. 1 and §3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=2), second-cycle consequence of Thomason parity. -/
public theorem another [Fintype V] [DecidableRel G.Adj] {E : Finset (Sym2 V)} (first :
    Through G a b E) (odd : ∀ v, v ≠ a → v ≠ b → Odd (G.degree v)) : ∃ E' : Finset (Sym2 V),
      Through G a b E' ∧ E' ≠ E := by
  classical
  let T := {E : Finset (Sym2 V) // Through G a b E}; let x : T := ⟨E, first⟩
  have ev := even_edgeSets a b odd; have size : 2 ≤ Nat.card T := by
    let _ : Nonempty T := ⟨x⟩
    have pos := Nat.card_pos (α := T)
    change Even (Nat.card T) at ev; rw [Nat.even_iff] at ev; omega
  have non : Nontrivial T := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, ne⟩ := exists_ne x; exact ⟨y.val, y.prop, fun e => ne (Subtype.ext e)⟩

omit [DecidableEq V] in
/-- **Another closing path is reachable by rotations.** A closing state in an odd-degree
graph has a distinct closing state in its own lollipop component. Thus there is a finite
sequence of legal rotations joining them. No running-time bound is implied.

Source: Björklund–Kaski–Nederlof, [§1.1, printed p. 1; §3.3, printed pp. 17–19](https://arxiv.org/pdf/2308.01574v2#page=18); componentwise handshaking argument. -/
public theorem another_reachable [Fintype V] [DecidableRel G.Adj] (p : State G a b) (closed :
    G.Adj p.val.2 a) (odd : ∀ v, v ≠ a → v ≠ b → Odd (G.degree v)) : ∃ q : State G a b, q ≠ p ∧
      G.Adj q.val.2 a ∧ (rotations G a b).Reachable p q := by
  classical
  let T := rotations G a b; let _ := Fintype.ofFinite (State G a b)
  let c := T.connectedComponentMk p
  let s : c.supp := ⟨p, ConnectedComponent.connectedComponentMk_mem⟩
  have iff (u : c.supp) : Odd (c.toSimpleGraph.degree u) ↔ G.Adj u.val.val.2 a := by
    let e : c.toSimpleGraph.neighborSet u ≃ T.neighborSet u.val :=
      { toFun := fun z => ⟨z.val.val, z.prop⟩
        invFun := fun z => ⟨⟨z.val, c.mem_supp_of_adj_mem_supp u.prop z.prop⟩, z.prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← c.toSimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e,
      T.card_neighborSet_eq_degree, ← T.ncard_neighborSet]
    exact parity_at u.val (odd _ (tip_ne_start _) (tip_ne_second _))
  obtain ⟨v, ne, vc⟩ := c.toSimpleGraph.exists_ne_odd_degree_of_exists_odd_degree s
    ((iff s).mpr closed)
  exact ⟨v.val, fun h => ne (Subtype.ext h), (iff v).mp vc, ConnectedComponent.exact v.prop.symm⟩

/-- **Cubic second-cycle theorem (Smith).** A Hamilton cycle in a cubic simple graph can be
replaced by another one containing any given edge of that cycle. The witness differs as a
set of undirected edges.

Source: Smith's theorem, as credited through W. T. Tutte, *On Hamiltonian circuits*, J. London Math.
Soc. 21 (1946), 98–101 (not read; unverified); Björklund–Kaski–Nederlof, [§1.1, printed p.
1](https://arxiv.org/pdf/2308.01574v2#page=2). -/
public theorem cubic_another [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3) {E :
    Finset (Sym2 V)} (h : Through G a b E) : ∃ E', Through G a b E' ∧ E' ≠ E :=
  another h (fun v _ _ => by rw [reg.degree_eq v]; decide)

/-- **Enumerate undirected Hamilton cycles through a fixed edge.** Enumerate a terminal
vertex and permutations of the remaining non-start labels; test the anchored path and its
closing edge, then return its undirected edge set. This is an exhaustive evaluator, not an
efficient second-cycle algorithm.

Source: Björklund–Kaski–Nederlof, [anchored paths, §3.3, printed p. 17](https://arxiv.org/pdf/2308.01574v2#page=18); finite reference enumeration derived here. -/
@[expose] public def enumerate [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (labels :
    List V) (a b : V) : Finset (Finset (Sym2 V)) := by
  letI (m : List V) (z : V) : Decidable (Valid G a b m z) := by
    unfold Valid; dsimp only; infer_instance
  exact labels.toFinset.biUnion fun z =>
    ((((labels.erase a).erase z).permutations'.toFinset.filter fun m => Valid G a b m z ∧
      G.Adj z a).image (fun m => edges (a :: (m ++ [z, a]))))

/-- **Soundness and completeness of the cycle enumeration.** With a full inventory without
repetitions, an edge set appears exactly when a genuine Hamilton cycle uses it and the fixed
edge belongs to it. The result does not depend on the order of the inventory.

Source: Björklund–Kaski–Nederlof, [§3.3, printed pp. 17–18](https://arxiv.org/pdf/2308.01574v2#page=18); enumeration specification. -/
public theorem mem_enumerate [Fintype V] [DecidableRel G.Adj] (labels : List V) (nd :
    labels.Nodup) (all : ∀ x, x ∈ labels) (E : Finset (Sym2 V)) : E ∈ enumerate G labels a b ↔
      Through G a b E := by
  let (m : List V) (z : V) : Decidable (Valid G a b m z) := by
    unfold Valid; dsimp only; infer_instance
  unfold enumerate; rw [mem_biUnion]; constructor
  · rintro ⟨z, _, m⟩
    obtain ⟨l, ok, rfl⟩ := mem_image.mp m; obtain ⟨_, valid, close⟩ := mem_filter.mp ok
    exact close_through (⟨(l, z), valid⟩ : State G a b) close
  · intro h; obtain ⟨u, w, ok, eq⟩ := h.2; have marker := h.1; rw [← eq] at marker
    obtain ⟨q, good, snd, eq'⟩ := orient w ok (List.mem_toFinset.mp marker)
    obtain ⟨p, close, form⟩ := unclose q good snd
    refine ⟨tip p, List.mem_toFinset.mpr (all _), mem_image.mpr ⟨mid p, mem_filter.mpr ⟨?_,
      p.prop, close⟩, ?_⟩⟩
    · apply List.mem_toFinset.mpr
      apply List.mem_permutations'.mpr
      apply (List.perm_ext_iff_of_nodup (mid_nd p) ((nd.erase _).erase _)).mpr
      intro v
      rw [List.Nodup.mem_erase_iff ((nd.erase a)), List.Nodup.mem_erase_iff nd]; constructor
      · intro m; exact ⟨fun e => not_tip p (e ▸ m), fun e => not_start p (e ▸ m), all v⟩
      · rintro ⟨nt, na, _⟩; have m := p.prop.2.2.2 v; simpa [na, nt] using m
    · change edges (cycleList p) = E; rw [form, ← eq, ← eq', Walk.edges_eq_zipWith_support]; rfl

/-- **The computed count is even.** Use a full inventory without repetitions, and suppose every
vertex away from the marked endpoints has odd degree. The number of returned undirected edge
sets is even. It is not doubled by counting both orientations.

Source: A. G. Thomason, *Hamiltonian cycles and uniquely edge colourable graphs*, in B. Bollobás
(ed.), *Advances in Graph Theory*, Annals of Discrete Mathematics 3, Elsevier, 1978, pp. 259–268
(not read; unverified); Björklund–Kaski–Nederlof, [§1.1, printed p.
1](https://arxiv.org/pdf/2308.01574v2#page=2). -/
public theorem even_enumerate [Fintype V] [DecidableRel G.Adj] (labels : List V) (nd :
    labels.Nodup) (all : ∀ x, x ∈ labels) (odd : ∀ v, v ≠ a → v ≠ b →
      Odd (G.degree v)) : Even (enumerate G labels a b).card := by
  classical
  let e : ↥(enumerate G labels a b) ≃ {E : Finset (Sym2 V) // Through G a b E} :=
    Equiv.subtypeEquivRight (fun E => mem_enumerate labels nd all E)
  have eq := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at eq; rw [eq]; exact even_edgeSets a b odd

/-- **A Hamiltonian odd-degree graph has at least three distinct cycles.** Two different
undirected cycle edge sets disagree on an edge. Apply the fixed-edge parity theorem there
to obtain a third set, different from both. No parity assertion about the total number of
Hamilton cycles is made: the complete graph on four vertices has three.

Source: A. G. Thomason, *Hamiltonian cycles and uniquely edge colourable graphs*, in B. Bollobás
(ed.), *Advances in Graph Theory*, Annals of Discrete Mathematics 3, Elsevier, 1978, pp. 259–268
(not read; unverified); Björklund–Kaski–Nederlof, [§1.1, printed p.
1](https://arxiv.org/pdf/2308.01574v2#page=2); three-cycle consequence of fixed-edge parity. -/
public theorem third [Fintype V] [DecidableRel G.Adj] {E : Finset (Sym2 V)} (first :
    Through G a b E) (odd : ∀ v, Odd (G.degree v)) : ∃ E' E'' : Finset (Sym2 V),
      Through G a b E' ∧ E' ≠ E ∧ E'' ≠ E ∧ E'' ≠ E' ∧
        ∃ (u : V) (w : G.Walk u u), w.IsHamiltonianCycle ∧ w.edges.toFinset = E'' := by
  classical
  obtain ⟨F, f, ne⟩ := another first (fun v _ _ => odd v)
  have ext : ∃ e : Sym2 V, (e ∈ E ∧ e ∉ F) ∨ (e ∈ F ∧ e ∉ E) := by
    by_contra! none; apply ne; ext e; specialize none e; tauto
  obtain ⟨e, em⟩ := ext; induction e using Sym2.inductionOn with
  | _ x y =>
    rcases em with ⟨m, n⟩ | ⟨m, n⟩
    · obtain ⟨Q, hit, diff⟩ := another (show Through G x y E from ⟨m, first.2⟩) (fun v _ _ => odd v)
      exact ⟨F, Q, f, ne, diff, fun eq => n (eq ▸ hit.1), hit.2⟩
    · obtain ⟨Q, hit, diff⟩ := another (show Through G x y F from ⟨m, f.2⟩) (fun v _ _ => odd v)
      exact ⟨F, Q, f, ne, fun eq => n (eq ▸ hit.1), diff, hit.2⟩
end EdgeSets
end SimpleGraph.Thomason
