/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.Kruskal
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The Penrose tree–graph identity via Kruskal fibers

Use one fixed order of edge occurrences throughout; restricting the input mask never
renumbers parallel edges or changes their tie breaks. The order used for the scan need
not have any relation to the weights in the generating function.

The forest disjointness, tree characterization, partition, size and generating-function
claims assume `L.Nodup` and masks contained in `L.toFinset`; the occurrence criterion itself
needs no `Nodup`.
-/
namespace Cslib.Algorithms.Lean.Kruskal.Penrose
open UnionFind Finset
variable {n : ℕ}

private abbrev start (n : ℕ) : State n := ⟨initialForest n, []⟩

private abbrev mask (L : List (WeightedEdge n)) (A : Finset (WeightedEdge n)) :=
  L.filter fun e => decide (e ∈ A)

private def pick (s : State n) (A : Finset (WeightedEdge n)) :
    List (WeightedEdge n) → List (WeightedEdge n)
  | [] => []
  | e :: L => if Equivalent s.forest e.source e.target then pick s A L
      else if e ∈ A then e :: pick (s.step e) A L else pick s A L

-- Passing the mask and initial state to the fold also gives its value on any suffix.
local notation "activityStep" => fun {k : ℕ} (A : Finset (WeightedEdge k)) (e : WeightedEdge k)
    (next : State k → Finset (WeightedEdge k)) (s : State k) =>
  ite (Equivalent (State.forest s) (WeightedEdge.source e) (WeightedEdge.target e))
    (insert e (next s)) (ite (e ∈ A) (next (State.step s e)) (next s))

/-- **External activity in increasing Kruskal order.** Collect every ambient edge whose
endpoints are already joined when it is reached in a scan restricted to the proposed tree.
If `L.Nodup` and the mask is a forest contained in `L.toFinset`, none of these edges belong to it; a
loop is always externally active.
Here the active edge is the *last* edge on its fundamental cycle, according to the scan order.

Source: Daniel Ueltschi, [*An improved tree-graph bound*, p. 2, before (5)](https://arxiv.org/pdf/1705.05353v1#page=2), for the last-edge criterion. -/
@[expose] public def active (L : List (WeightedEdge n)) (T : Finset (WeightedEdge n)) :=
  L.foldr (activityStep T) (fun _ => ∅) ⟨initialForest n, []⟩

private abbrev extra (s : State n) (A : Finset (WeightedEdge n)) (L : List (WeightedEdge n)) :=
  L.foldr (activityStep A) (fun _ => ∅) s

private lemma extra_nil (s : State n) (A : Finset (WeightedEdge n)) : extra s A [] = ∅ := rfl

private lemma extra_cons (s : State n) (A : Finset (WeightedEdge n)) (e : WeightedEdge n) (L) :
    extra s A (e :: L) = if Equivalent s.forest e.source e.target then insert e (extra s A L)
      else if e ∈ A then extra (s.step e) A L else extra s A L := rfl

private lemma pick_sub (s : State n) (A : Finset (WeightedEdge n)) (L : List (WeightedEdge n)) :
    (pick s A L).Sublist (mask L A) := by
  induction L generalizing s with
  | nil => exact .slnil
  | cons e L ih =>
    by_cases j : Equivalent s.forest e.source e.target <;> by_cases a : e ∈ A <;>
      simp only [pick, mask, List.filter_cons, j, a, decide_true, decide_false,
        Bool.false_eq_true, ite_false, ite_true, List.cons_sublist_cons] <;>
        first | exact (ih _).cons _ | exact ih _

private lemma in_pick {s : State n} {A : Finset (WeightedEdge n)} {L : List (WeightedEdge n)}
    {e} (h : e ∈ pick s A L) :
    e ∈ L ∧ e ∈ A := by simpa [mask] using (pick_sub s A L).mem h

private lemma in_extra {s : State n} {A : Finset (WeightedEdge n)} {L : List (WeightedEdge n)}
    {e} (h : e ∈ extra s A L) :
    e ∈ L := by
  induction L generalizing s with
  | nil => simp [extra_nil] at h
  | cons f l ih =>
    by_cases j : Equivalent s.forest f.source f.target <;> by_cases a : f ∈ A <;>
      simp only [extra_cons, j, a, ite_true, ite_false, mem_insert] at h <;> grind

private lemma scan_pick (s : State n) (A : Finset (WeightedEdge n)) (L : List (WeightedEdge n)) :
    (scan s (mask L A)).chosenRev = (pick s A L).reverse ++ s.chosenRev := by
  induction L generalizing s with
  | nil => rfl
  | cons e L ih =>
    by_cases j : Equivalent s.forest e.source e.target <;> by_cases a : e ∈ A <;>
      simp only [mask, List.filter_cons] <;>
      simp [pick, j, a, scan, ih, State.step, List.append_assoc, mask] at *

-- At a rejected head either mask can have either bit. At an accepted head its presence
-- is forced; distinctness makes disagreement visible in the final edge list.
private lemma compare (s : State n) (L : List (WeightedEdge n)) (distinct : L.Nodup)
    (A B : Finset (WeightedEdge n)) :
    pick s A L = pick s B L ↔ ∀ e ∈ L,
      (e ∈ pick s B L → e ∈ A) ∧ (e ∈ A → e ∈ pick s B L ∨ e ∈ extra s B L) := by
  induction L generalizing s with
  | nil => simp [pick]
  | cons e L ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp distinct
    have np (s : State n) (B : Finset (WeightedEdge n)) : e ∉ pick s B L :=
      fun h => fresh (in_pick h).1
    have na (s : State n) (B : Finset (WeightedEdge n)) : e ∉ extra s B L :=
      fun h => fresh (in_extra h)
    rw [List.forall_mem_cons]
    by_cases join : Equivalent s.forest e.source e.target
    · simp only [pick, extra_cons, ite_eq_left join, mem_insert]
      rw [ih s nd]; constructor
      · intro h; refine ⟨⟨fun m => (np _ _ m).elim, fun _ => Or.inr (Or.inl trivial)⟩, ?_⟩
        intro f hf; exact ⟨(h _ hf).1, fun a => ((h _ hf).2 a).imp_right Or.inr⟩
      · intro h f hf; exact ⟨(h.2 _ hf).1, fun a => by
          rcases (h.2 _ hf).2 a with p | rfl | p
          · exact Or.inl p
          · exact (fresh hf).elim
          · exact Or.inr p⟩
    · simp only [pick, extra_cons, ite_eq_right join]
      by_cases b : e ∈ B <;> by_cases a : e ∈ A
      · simp only [ite_eq_left a, ite_eq_left b, List.cons.injEq, true_and, List.mem_cons]
        rw [ih _ nd]; constructor
        · intro h; refine ⟨⟨fun _ => a, fun _ => Or.inl (Or.inl trivial)⟩, ?_⟩
          intro f hf; have ne : f ≠ e := fun eq => fresh (eq ▸ hf); simpa [ne] using h f hf
        · intro h f hf; have ne : f ≠ e := fun eq => fresh (eq ▸ hf); simpa [ne] using h.2 f hf
      · simp only [ite_eq_right a, ite_eq_left b]; constructor
        · intro eq; exact (np _ _ (eq ▸ List.mem_cons_self)).elim
        · intro h; exact (a (h.1.1 List.mem_cons_self)).elim
      · simp only [ite_eq_left a, ite_eq_right b]; constructor
        · intro eq; exact (np _ _ (eq ▸ List.mem_cons_self)).elim
        · intro h; exact ((h.1.2 a).elim (np _ _) (na _ _)).elim
      · simp [a, b, np, na, ih s nd]

private lemma filter_sub {α : Type*} [DecidableEq α] {p l : List α} (h : p.Sublist l)
    (nd : l.Nodup) : l.filter (fun e => decide (e ∈ p)) = p := by
  induction h with
  | slnil => rfl
  | @cons p l a h ih =>
    have no := (List.nodup_cons.mp nd).1; have ha : a ∉ p := fun hp => no (h.mem hp)
    simp [ha, ih (List.nodup_cons.mp nd).2]
  | @cons_cons p l a h ih =>
    have no := (List.nodup_cons.mp nd).1
    have same : l.filter (fun e => decide (e ∈ a :: p)) = l.filter (fun e => decide (e ∈ p)) := by
      apply List.filter_congr; intro x hx; have ne : x ≠ a := fun eq => no (eq ▸ hx); simp [ne]
    rw [List.filter_cons_of_pos (by simp), same, ih (List.nodup_cons.mp nd).2]

private lemma pick_mask (s : State n) (L : List (WeightedEdge n)) (nd : L.Nodup)
    (A : Finset (WeightedEdge n)) :
    mask L (pick s A L).toFinset = pick s A L := by
  simpa [mask] using filter_sub ((pick_sub s A L).trans (List.filter_sublist)) nd

private lemma disj (s : State n) (A : Finset (WeightedEdge n)) (L : List (WeightedEdge n))
    (nd : L.Nodup) : Disjoint (pick s A L).toFinset (extra s A L) := by
  rw [Finset.disjoint_left]; induction L generalizing s with
  | nil => simp [pick]
  | cons e L ih =>
    obtain ⟨fresh, dist⟩ := List.nodup_cons.mp nd
    intro x hx; simp only [List.mem_toFinset] at hx
    by_cases j : Equivalent s.forest e.source e.target <;> by_cases a : e ∈ A <;>
      simp only [pick, extra_cons, j, a, ite_true, ite_false, mem_insert, not_or,
        List.mem_cons] at hx ⊢
    · exact ⟨fun eq => fresh (eq ▸ (in_pick hx).1), ih s dist (List.mem_toFinset.mpr hx)⟩
    · exact ⟨fun eq => fresh (eq ▸ (in_pick hx).1), ih s dist (List.mem_toFinset.mpr hx)⟩
    · rcases hx with rfl | hx
      · exact fun h => fresh (in_extra h)
      · exact ih _ dist (List.mem_toFinset.mpr hx)
    · exact ih _ dist (List.mem_toFinset.mpr hx)

private abbrev Match (s : State n) (p : List (WeightedEdge n)) :=
  ∀ x y, Equivalent s.forest x y ↔ ConnectedRev p x y

private lemma init_match : Match (start n) [] := by
  intro x y; simp [Equivalent, initialForest, find, ConnectedRev]

private lemma advance {s : State n} {p : List (WeightedEdge n)} (h : Match s p)
    (e : WeightedEdge n) : Match (s.step e) (e :: p) := by
  intro x y; by_cases j : Equivalent s.forest e.source e.target
  · simp only [State.step, ConnectedRev, ← h, Equivalent] at *; grind
  · simp only [State.step, ite_eq_right j, equivalent_union_iff, ConnectedRev, ← h]

private lemma scan_match (s : State n) (p es : List (WeightedEdge n)) (h : Match s p) :
    Match (scan s es) (es.reverse ++ p) := by
  induction es generalizing s p with
  | nil => exact h
  | cons e L ih =>
    simpa only [scan, List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (s.step e) (e :: p) (advance h e)

private lemma pick_match (s : State n) (p L : List (WeightedEdge n)) (A : Finset (WeightedEdge n))
    (h : Match s p) :
    Match (scan s (mask L A)) ((pick s A L).reverse ++ p) := by
  induction L generalizing s p with
  | nil => exact h
  | cons e L ih =>
    by_cases a : e ∈ A <;> by_cases j : Equivalent s.forest e.source e.target <;>
      simp only [mask, List.filter_cons, pick, a, j, decide_true, decide_false,
        Bool.false_eq_true, ite_false, ite_true, scan, List.reverse_cons, List.append_assoc,
        List.singleton_append] <;>
      first | exact ih _ _ h | exact ih _ _ (advance h e) | simpa [State.step, j] using ih s p h

private lemma ac_tail (L p : List (WeightedEdge n)) (h : AcyclicRev (L ++ p)) : AcyclicRev p := by
  induction L with
  | nil => exact h
  | cons e l ih => exact ih h.2

private lemma ac_pick (s : State n) (p L : List (WeightedEdge n)) (A : Finset (WeightedEdge n))
    (h : Match s p) (good : AcyclicRev p) :
    AcyclicRev ((pick s A L).reverse ++ p) := by
  induction L generalizing s p with
  | nil => exact good
  | cons e L ih =>
    by_cases j : Equivalent s.forest e.source e.target <;> by_cases a : e ∈ A <;>
      simp only [pick, j, a, ite_true, ite_false, List.reverse_cons, List.append_assoc,
        List.singleton_append] <;>
        first | exact ih s p h good | exact ih _ _ (advance h e) ⟨fun m => j ((h _ _).mpr m), good⟩

private lemma full (s : State n) (p L : List (WeightedEdge n)) (A : Finset (WeightedEdge n))
    (h : Match s p) (good : AcyclicRev p) :
    AcyclicRev ((mask L A).reverse ++ p) → pick s A L = mask L A := by
  induction L generalizing s p with
  | nil => simp [pick, mask]
  | cons e L ih =>
    by_cases a : e ∈ A
    · simp only [mask, List.filter_cons, decide_eq_true a, ite_true, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      intro ac; have ed := ac_tail _ (e :: p) ac
      have j : ¬Equivalent s.forest e.source e.target := fun m => ed.1 ((h _ _).mp m)
      simp only [pick, ite_eq_right j, ite_eq_left a]
      exact congrArg (e :: ·) (ih _ _ (advance h e) ed ac)
    · by_cases j : Equivalent s.forest e.source e.target <;>
        simpa [mask, pick, a, j] using ih s p h good

/-! ## The interval belonging to one edge set -/

/-- **Kruskal selection on a fixed list of labeled edges.** Scan the edges in their given
order, keeping the original input labels when restricting to a subset. The result is the set
of edges accepted by the persistent union-find scan.

Source: Jackson, Procacci and Sokal, [§4, pp. 9–10, Proposition 4.1](https://arxiv.org/pdf/0810.4703v3#page=10), for partition schemes; here the scheme is determined by a fixed edge order. -/
@[expose] public def selected (L : List (WeightedEdge n)) (A : Finset (WeightedEdge n)) :=
  (scan ⟨initialForest n, []⟩ (L.filter fun e => decide (e ∈ A))).chosenRev.toFinset

private lemma selected_eq (L : List (WeightedEdge n)) (A : Finset (WeightedEdge n)) :
    selected L A = (pick (start n) A L).toFinset := by
  change (scan (start n) (mask L A)).chosenRev.toFinset = _; rw [scan_pick]; simp

/-- **External activity by earlier tree edges.** An edge is active precisely when some occurrence
has endpoints joined by earlier filtered edges. This statement uses the edge-list connectivity
relation itself, not a comparison between total weights.

Source: Daniel Ueltschi, [p. 2, preceding (5)](https://arxiv.org/pdf/1705.05353v1#page=2), for the characterization of extra edges by their tree paths. -/
public theorem active_iff (L : List (WeightedEdge n)) (T : Finset (WeightedEdge n))
    (e : WeightedEdge n) :
    e ∈ active L T ↔ ∃ p q, L = p ++ e :: q ∧
      Connected (p.filter fun f => decide (f ∈ T)) e.source e.target := by
  suffices gen : ∀ (s : State n) L, e ∈ extra s T L ↔
      ∃ p q, L = p ++ e :: q ∧ Equivalent (scan s (mask p T)).forest e.source e.target by
    change e ∈ extra (start n) T L ↔ _
    rw [gen]; apply exists_congr; intro p; apply exists_congr; intro q
    apply and_congr_right; intro _
    simpa [Connected] using scan_match (start n) [] (mask p T) init_match e.source e.target
  intro s l; induction l generalizing s with
  | nil => simp [extra_nil]
  | cons f l ih =>
    let step := if f ∈ T then s.step f else s
    have tail (p) : scan s (mask (f :: p) T) = scan step (mask p T) := by
      by_cases a : f ∈ T <;> simp [step, mask, scan, a]
    have eq : extra s T (f :: l) =
        (if Equivalent s.forest f.source f.target then {f} else ∅) ∪ extra step T l := by
      by_cases j : Equivalent s.forest f.source f.target <;> by_cases a : f ∈ T <;>
        simp [extra_cons, step, State.step, j, a]
    rw [eq, mem_union, ih]; constructor
    · rintro (head | ⟨p, q, rfl, h⟩)
      · split_ifs at head with j
        · obtain rfl := mem_singleton.mp head; exact ⟨[], l, rfl, j⟩
        · simp at head
      · exact ⟨f :: p, q, rfl, (tail p).symm ▸ h⟩
    · rintro ⟨_ | ⟨a, p⟩, q, k, h⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj k
        exact Or.inl (by simp [show Equivalent s.forest f.source f.target from h])
      · obtain ⟨rfl, kTail⟩ := List.cons.inj k; exact Or.inr ⟨p, q, kTail, tail p ▸ h⟩

private lemma mask_set (L : List (WeightedEdge n)) {A : Finset (WeightedEdge n)}
    (sub : A ⊆ L.toFinset) : (mask L A).toFinset = A := by
  ext e
  simp only [mask, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun h => List.mem_toFinset.mp (sub h)

private lemma selected_list (L : List (WeightedEdge n)) (nd : L.Nodup) (A) :
    mask L (selected L A) = pick (start n) A L := by
  rw [selected_eq, pick_mask _ _ nd]

private lemma selected_sub (L : List (WeightedEdge n)) (A) : selected L A ⊆ L.toFinset := by
  rw [selected_eq]; intro e he; exact List.mem_toFinset.mpr (in_pick (List.mem_toFinset.mp he)).1

private lemma fixed (L : List (WeightedEdge n)) (nd : L.Nodup) {A} (sub : A ⊆ L.toFinset) :
    selected L A = A ↔ Acyclic (mask L A) := by
  constructor
  · intro eq; have ac := ac_pick (start n) [] L A init_match (by trivial)
    rw [← selected_list L nd, eq, List.append_nil] at ac; exact ac
  · intro ac
    rw [selected_eq, full (start n) [] L A init_match (by trivial) (by simpa [Acyclic] using ac),
      mask_set L sub]

private lemma idem (L : List (WeightedEdge n)) (nd : L.Nodup) (A) :
    selected L (selected L A) = selected L A := by
  apply (fixed L nd (selected_sub L A)).mpr; rw [selected_list L nd]
  simpa [Acyclic] using ac_pick (start n) [] L A init_match (by trivial)

/-- **Kruskal fibers are Boolean intervals.** For a duplicate-free list of edge labels (`L.Nodup`)
and a forest $T$ contained in `L.toFinset`, the edge sets contained in `L.toFinset` that give
exactly $T$ in the scan are the sets between $T$ and $T$ together with its active edges.
This is a statement about equality of the entire selected set, not just minimum total weight.
Distinct parallel occurrences remain distinct, including ties in their original weights.

Source: Jackson, Procacci and Sokal, [§4, p. 10, Proposition 4.1](https://arxiv.org/pdf/0810.4703v3#page=10), for intervals of a partition scheme; here the selection map is Kruskal's scan. -/
public theorem interval {L : List (WeightedEdge n)} (nd : L.Nodup) {T A : Finset (WeightedEdge n)}
    (tree : Kruskal.Acyclic (L.filter fun e => decide (e ∈ T)))
    (t : T ⊆ L.toFinset) (a : A ⊆ L.toFinset) :
    selected L A = T ↔ T ⊆ A ∧ A ⊆ T ∪ active L T := by
  have sel := (fixed L nd t).mpr tree
  have pk : (pick (start n) T L).toFinset = T := (selected_eq L T).symm.trans sel
  have eq : selected L A = T ↔ pick (start n) A L = pick (start n) T L := by
    constructor
    · intro h; rw [← selected_list L nd, ← selected_list L nd T, sel, h]
    · intro h; rw [selected_eq, h, pk]
  rw [eq, compare _ _ nd]; simp_rw [← List.mem_toFinset (l := pick (start n) T L), pk]
  constructor
  · intro h
    exact ⟨fun _ m => (h _ (List.mem_toFinset.mp (t m))).1 m,
      fun _ m => mem_union.mpr ((h _ (List.mem_toFinset.mp (a m))).2 m)⟩
  · rintro ⟨lo, hi⟩ e _; exact ⟨fun m => lo m, fun m => mem_union.mp (hi m)⟩

/-- **Connected spanning edge subsets.** Filter the subsets of the ambient edge list by
connectivity on the full nonempty vertex set. Only the scan order is inherited; there is no
choice of a separate vertex set or renumbering of selected edges.

Source: Jackson, Procacci and Sokal, [§4, pp. 9–10, (4.1)](https://arxiv.org/pdf/0810.4703v3#page=9). -/
@[expose] public def connectedSets (L : List (WeightedEdge n)) :=
  L.toFinset.powerset.filter fun A =>
    0 < n ∧ ∀ x y,
      Equivalent (scan ⟨initialForest n, []⟩ (L.filter fun e => decide (e ∈ A))).forest x y

/-- **Spanning tree family.** These are the connected spanning masks fixed by Kruskal's
selection. When `L.Nodup`, equivalently their filtered edge lists are acyclic and
connect all vertices. Loop and parallel-edge cycles are detected before forgetting
edge labels.

Source: Jackson, Procacci and Sokal, [§4, pp. 9–10, (4.2)](https://arxiv.org/pdf/0810.4703v3#page=9). -/
@[expose] public def trees (L : List (WeightedEdge n)) :=
  (connectedSets L).filter fun T => selected L T = T

/-- **Graph interpretation of the connected masks.** The finite family enumerates exactly
the spanning edge sets whose associated simple graph is connected in Mathlib's sense.

Source: Jackson, Procacci and Sokal, [§4, p. 9, (4.1)](https://arxiv.org/pdf/0810.4703v3#page=9). -/
public theorem connected_spec (L : List (WeightedEdge n)) (A) :
    A ∈ connectedSets L ↔ A ⊆ L.toFinset ∧
    (edgeListGraph (L.filter fun e => decide (e ∈ A))).Connected := by
  simp only [connectedSets, mem_filter, mem_powerset]; apply and_congr_right; intro _
  have rel (x y : Fin n) := (scan_match (start n) [] (mask L A) init_match x y)
  simp only [List.append_nil] at rel; constructor
  · rintro ⟨pos, hh⟩; let _ : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
    exact ⟨fun u v => (connected_iff_reachable_edgeListGraph ..).mp ((rel u v).mp (hh u v))⟩
  · intro gr; obtain ⟨z⟩ := gr.nonempty
    exact ⟨by have := z.isLt; omega, fun u v =>
      (rel u v).mpr ((connected_iff_reachable_edgeListGraph ..).mpr (gr.preconnected u v))⟩

/-- **Graph interpretation of the tree masks.** When `L.Nodup`, the masks are exactly the
connected spanning sets acyclic in Kruskal's edge-list sense, so neither loops nor two parallel
labels are silently admitted as tree edges.

Source: Jackson, Procacci and Sokal, [§4, p. 10](https://arxiv.org/pdf/0810.4703v3#page=10), for the spanning trees indexing the partition. -/
public theorem tree_spec {L : List (WeightedEdge n)} (nd : L.Nodup) (T) : T ∈ trees L ↔
    T ∈ connectedSets L ∧ Acyclic (L.filter fun e => decide (e ∈ T)) := by
  rw [trees, mem_filter]; apply and_congr_right; intro h
  exact fixed L nd ((connected_spec ..).mp h).1

private lemma same_conn {L : List (WeightedEdge n)} (nd : L.Nodup) {A} (a : A ⊆ L.toFinset) :
    selected L A ∈ connectedSets L ↔ A ∈ connectedSets L := by
  have rel (x y) := (pick_match (start n) [] L A init_match x y).trans (by
    simp only [List.append_nil, ← selected_list L nd]
    simpa using (scan_match (start n) [] (mask L (selected L A)) init_match x y).symm : _ ↔ _)
  simp only [connectedSets, mem_filter, mem_powerset, and_iff_right (selected_sub L A),
    and_iff_right a]
  exact and_congr_right fun _ => forall₂_congr fun x y => (rel x y).symm

private lemma to_tree (L : List (WeightedEdge n)) (nd : L.Nodup) {A} (h : A ∈ connectedSets L) :
    selected L A ∈ trees L :=
  mem_filter.mpr ⟨(same_conn nd ((connected_spec ..).mp h).1).mpr h, idem L nd A⟩

private lemma tree_disj {L : List (WeightedEdge n)} {T} (nd : L.Nodup) (h : T ∈ trees L) :
    Disjoint T (active L T) := by
  have eq := (selected_eq L T).symm.trans (mem_filter.mp h).2
  have d := disj (start n) T L nd; rw [eq] at d; exact d

private lemma active_sub (L : List (WeightedEdge n)) (T) : active L T ⊆ L.toFinset :=
  fun _ h => List.mem_toFinset.mpr (in_extra h)

/-- **Unique spanning-tree interval.** Each connected spanning subset belongs to the
interval of exactly one tree, namely its Kruskal selection. Conversely every subset in
such an interval is connected. This is the disjoint partition before any weights are summed.

Source: Jackson, Procacci and Sokal, [§4, p. 10, before Proposition 4.1](https://arxiv.org/pdf/0810.4703v3#page=10). -/
public theorem partition {L : List (WeightedEdge n)} (nd : L.Nodup) (A : Finset (WeightedEdge n)) :
    A ∈ connectedSets L ↔ ∃! T, T ∈ trees L ∧ T ⊆ A ∧ A ⊆ T ∪ active L T := by
  have spec {T} (h : T ∈ trees L) (low : T ⊆ A) (high : A ⊆ T ∪ active L T) :
      selected L A = T ∧ A ∈ connectedSets L := by
    obtain ⟨c, ac⟩ := (tree_spec nd T).mp h; have t := ((connected_spec ..).mp c).1
    have a := high.trans (union_subset t (active_sub L T))
    have eq := (interval nd ac t a).mpr ⟨low, high⟩
    exact ⟨eq, (same_conn nd a).mp (eq ▸ c)⟩
  constructor
  · intro h; have tr := to_tree L nd h; obtain ⟨c, ac⟩ := (tree_spec nd _).mp tr
    have inc := (interval nd ac (selected_sub L A) ((connected_spec ..).mp h).1).mp rfl
    exact ⟨_, ⟨tr, inc⟩, fun T ⟨tree, lo, hi⟩ => (spec tree lo hi).1.symm⟩
  · rintro ⟨T, ⟨tr, lo, hi⟩, _⟩; exact (spec tr lo hi).2

-- The bijection sends an optional subset B to T ∪ B; its inverse subtracts T.
private lemma fiber {L : List (WeightedEdge n)} (nd : L.Nodup) {T} (tree : T ∈ trees L) :
    ((connectedSets L).filter fun A => selected L A = T) = (active L T).powerset.image (T ∪ ·) := by
  obtain ⟨c, ac⟩ := (tree_spec nd T).mp tree; have t := ((connected_spec ..).mp c).1
  ext A; constructor
  · intro h; obtain ⟨hc, eq⟩ := mem_filter.mp h
    obtain ⟨lo, hi⟩ := (interval nd ac t ((connected_spec ..).mp hc).1).mp eq
    refine mem_image.mpr ⟨A \ T, mem_powerset.mpr ?_, ?_⟩
    · intro e he; exact (mem_union.mp (hi (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
    · ext e; simp only [mem_union, mem_sdiff]; have := @lo e; tauto
  · intro h; obtain ⟨B, hB, rfl⟩ := mem_image.mp h; have b := mem_powerset.mp hB
    have sub := union_subset t (b.trans (active_sub L T))
    have eq := (interval nd ac t sub).mpr ⟨subset_union_left, union_subset_union_right b⟩
    exact mem_filter.mpr ⟨(same_conn nd sub).mp (by rw [eq]; exact c), eq⟩

private lemma inj_union {L : List (WeightedEdge n)} (nd : L.Nodup) {T} (tr : T ∈ trees L) :
    Set.InjOn (T ∪ ·) (↑(active L T).powerset : Set (Finset (WeightedEdge n))) := by
  intro B hb C hc eq; have db := Finset.disjoint_left.mp (tree_disj nd tr)
  ext e; have same := Finset.ext_iff.mp eq e; simp only [mem_union] at same
  by_cases t : e ∈ T
  · exact ⟨fun eb => (db t (mem_powerset.mp hb eb)).elim,
      fun ec => (db t (mem_powerset.mp hc ec)).elim⟩
  · simpa [t] using same

/-- **Size of one Kruskal fiber.** If `L.Nodup` and a tree has $a$ active edges, exactly $2^a$
labeled connected spanning sets give that particular tree. The exponent does not depend on the
weights assigned to the variables in the generating function.

Source: Jackson, Procacci and Sokal, [§4, p. 10, Boolean intervals and (4.3a)](https://arxiv.org/pdf/0810.4703v3#page=10). -/
public theorem fiber_card {L : List (WeightedEdge n)} (nd : L.Nodup) {T} (tree : T ∈ trees L) :
    ((connectedSets L).filter fun A => selected L A = T).card = 2 ^ (active L T).card := by
  rw [fiber nd tree, card_image_of_injOn (inj_union nd tree), card_powerset]

/-- **Penrose's multivariate tree–graph identity.** When `L.Nodup`, the generating function of all
connected spanning edge subsets is a sum indexed only by spanning trees. An edge in the tree
contributes its weight, an active non-tree edge contributes one plus its weight, and other edges
contribute one. The identity needs neither division nor subtraction.

Source: O. Penrose, *Convergence of fugacity expansions for classical systems* (1967), pp. 101–109 (not read; unverified). Jackson, Procacci and Sokal, [§4, Proposition 4.1, (4.3a–b), p. 10](https://arxiv.org/pdf/0810.4703v3#page=10), for the partition identity. The present partition scheme scans the specified edge order. -/
public theorem tree_graph {R : Type*} [CommSemiring R] {L : List (WeightedEdge n)} (nd : L.Nodup)
    (w : WeightedEdge n → R) :
    (∑ A ∈ connectedSets L, ∏ e ∈ A, w e) =
      ∑ T ∈ trees L, (∏ e ∈ T, w e) * ∏ e ∈ active L T, (1 + w e) := by
  rw [← sum_fiberwise_of_maps_to (fun A h => to_tree L nd h) (fun s => ∏ e ∈ s, w e)]
  apply sum_congr rfl; intro T tr
  rw [fiber nd tr, sum_image (inj_union nd tr), prod_one_add, mul_sum]
  apply sum_congr rfl; intro b hb
  exact prod_union ((tree_disj nd tr).mono_right (mem_powerset.mp hb))

/-- **Two-state reliability expansion.** For a duplicate-free list of edge labels (`L.Nodup`), give
each edge separate present and absent weights.
For a given tree its edges must be present, externally inactive non-tree edges must be absent,
and active edges admit either state. Thus the all-terminal reliability polynomial can be
evaluated without division even if some individual edge probabilities equal zero or one.

Source: Jackson, Procacci and Sokal, [§4, Proposition 4.1, p. 10](https://arxiv.org/pdf/0810.4703v3#page=10); this form gives both states weights in the same Boolean intervals. -/
public theorem reliability {R : Type*} [CommSemiring R] {L : List (WeightedEdge n)} (nd : L.Nodup)
    (on off : WeightedEdge n → R) :
    (∑ A ∈ connectedSets L, (∏ e ∈ A, on e) * (∏ e ∈ L.toFinset \ A, off e)) =
      ∑ T ∈ trees L, (∏ e ∈ T, on e) * (∏ e ∈ L.toFinset \ (T ∪ active L T), off e) *
        (∏ e ∈ active L T, (on e + off e)) := by
  classical
  rw [← sum_fiberwise_of_maps_to (fun A h => to_tree L nd h)
    (fun A => (∏ e ∈ A, on e) * (∏ e ∈ L.toFinset \ A, off e))]
  apply sum_congr rfl; intro T tr; let U := active L T; let D := L.toFinset \ (T ∪ U)
  rw [fiber nd tr, sum_image (inj_union nd tr), Finset.prod_add, mul_sum]
  apply sum_congr rfl; intro B hb
  have b := mem_powerset.mp hb; have dis := tree_disj nd tr; have u := active_sub L T
  have parts : L.toFinset \ (T ∪ B) = D ∪ (U \ B) := by
    ext e; simp only [D, mem_sdiff, mem_union]
    have ne : e ∈ T → e ∉ U := fun h => Finset.disjoint_left.mp dis h
    have sb : e ∈ B → e ∈ U := fun h => b h
    have sub : e ∈ U → e ∈ L.toFinset := fun h => u h; tauto
  have sep : Disjoint D (U \ B) := Finset.disjoint_left.mpr fun e hd hu =>
     (mem_sdiff.mp hd).2 (mem_union_right _ (mem_sdiff.mp hu).1)
  rw [parts, prod_union (dis.mono_right b), prod_union sep]; dsimp [D, U]; ac_rfl

/-- **Penrose's tree bound.** For complex edge weights with $|1+w_e|\leq1$ the absolute
value of the connected spanning-subgraph sum is bounded by the sum of absolute tree weights.
The partition removes all dependence on the number of optional edges in this estimate.

Source: Jackson, Procacci and Sokal, [§4, Proposition 4.2, (4.4), p. 10](https://arxiv.org/pdf/0810.4703v3#page=10), crediting Penrose. -/
public theorem tree_bound {L : List (WeightedEdge n)} (nd : L.Nodup) (w : WeightedEdge n → ℂ)
    (bound : ∀ e ∈ L, ‖1 + w e‖ ≤ 1) :
    ‖∑ A ∈ connectedSets L, ∏ e ∈ A, w e‖ ≤ ∑ T ∈ trees L, ∏ e ∈ T, ‖w e‖ := by
  rw [tree_graph nd]; apply (norm_sum_le ..).trans; apply sum_le_sum; intro T _
  rw [norm_mul, norm_prod, norm_prod]
  apply mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _)
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun e h => bound _ (in_extra h))

/-! ## The standard Kruskal input order -/

private lemma origin (o : ℕ) (raw : List RawEdge) :
    (validEdgesFrom n o raw).Nodup ∧ ∀ e ∈ validEdgesFrom n o raw, o ≤ e.ordinal := by
  induction raw generalizing o with
  | nil => simp [validEdgesFrom]
  | cons r l ih =>
    obtain ⟨nd, lower⟩ := ih (o + 1); simp only [validEdgesFrom]; cases eq : decodeAt n o r with
    | none => exact ⟨nd, fun e h => (Nat.le_succ _).trans (lower e h)⟩
    | some e =>
      have id : e.ordinal = o := by
        unfold decodeAt at eq; split at eq <;> (try split at eq) <;> cases eq; rfl
      refine ⟨List.nodup_cons.mpr ⟨fun he => by have := lower e he; omega, nd⟩, ?_⟩
      intro f hf; rcases List.mem_cons.mp hf with rfl | hf
      · exact id.ge
      · exact (Nat.le_succ _).trans (lower _ hf)

private lemma ord_perm (g : Graph n) : (orderedEdges g).Perm (validEdges g) :=
  List.mergeSort_perm ..

private lemma ordered_nd (g : Graph n) : (orderedEdges g).Nodup :=
  (ord_perm g).nodup_iff.mpr (origin 0 g.rawEdges).1

/-- **Agreement with the standard Kruskal algorithm.** With all valid occurrences enabled,
the interval selector returns exactly the label set in the existing sorted Kruskal output.
Invalid raw endpoints are omitted and equal numerical weights are ordered by original ordinal.

Source: Ueltschi, [*An improved tree-graph bound*, p. 2, preceding (5)](https://arxiv.org/pdf/1705.05353v1#page=2), for the increasing-edge Kruskal scheme. -/
public theorem select_all (g : Graph n) :
    selected (orderedEdges g) (orderedEdges g).toFinset = (kruskal g).toFinset := by
  rw [selected, kruskal, List.filter_eq_self.mpr (fun e he => by simpa using he),
    List.toFinset_reverse]

/-- **Spanning-tree indices on a connected Kruskal input.** Once the full graph is connected,
a submask is a tree index precisely when it is within the validated edge set and its ordered
restriction is an `IsSpanningForest` of the input graph. This uses the multigraph occurrence
labels, not an acyclicity test after collapsing parallel edges.

Source: Ueltschi, [p. 2, preceding (5)](https://arxiv.org/pdf/1705.05353v1#page=2), for spanning trees in the ordered partition. -/
public theorem graph_indices (g : Graph n) (hc : (edgeListGraph (validEdges g)).Connected)
    (T : Finset (WeightedEdge n)) :
    T ∈ trees (orderedEdges g) ↔ T ⊆ (validEdges g).toFinset ∧
      IsSpanningForest g ((orderedEdges g).filter fun e => decide (e ∈ T)) := by
  let L := orderedEdges g; have perm := ord_perm g
  have setEq : (orderedEdges g).toFinset = (validEdges g).toFinset := by
    ext; simp only [List.mem_toFinset]; exact perm.mem_iff
  rw [tree_spec (ordered_nd g), connected_spec, setEq]; constructor
  · rintro ⟨⟨sub, conn⟩, acy⟩; refine ⟨sub, ?_, acy, ?_⟩
    · intro e he; exact perm.mem_iff.mp (List.mem_filter.mp he).1
    · intro e _; exact (connected_iff_reachable_edgeListGraph ..).mpr (conn.preconnected _ _)
  · rintro ⟨sub, _, acy, span⟩; let F := edgeListGraph (mask L T)
    have link {u v : Fin n} (h : (edgeListGraph (validEdges g)).Adj u v) : F.Reachable u v := by
      obtain ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · exact (connected_iff_reachable_edgeListGraph ..).mp (span e he)
      · exact ((connected_iff_reachable_edgeListGraph ..).mp (span e he)).symm
    have reach {u v : Fin n} (p : (edgeListGraph (validEdges g)).Walk u v) : F.Reachable u v := by
      induction p with
      | nil => exact .rfl
      | cons adj _ ih => exact (link adj).trans ih
    let _ := hc.nonempty; exact ⟨⟨sub, ⟨fun u v => (hc.preconnected u v).elim reach⟩⟩, acy⟩

/-- **Penrose identity on validated weighted multigraph input.** Sorting the input by its
Kruskal keys automatically supplies a duplicate-free order of the retained occurrences. The
activity weights in the generating function may be chosen independently of the sorting keys.

Source: Jackson, Procacci and Sokal, [Proposition 4.1, p. 10](https://arxiv.org/pdf/0810.4703v3#page=10); Ueltschi, [p. 2, (5)](https://arxiv.org/pdf/1705.05353v1#page=2), for the ordered scheme. -/
public theorem graph_identity {R : Type*} [CommSemiring R] (g : Graph n) (w : WeightedEdge n → R) :
    (∑ A ∈ connectedSets (orderedEdges g), ∏ e ∈ A, w e) =
      ∑ T ∈ trees (orderedEdges g), (∏ e ∈ T, w e) * ∏ e ∈ active (orderedEdges g) T, (1 + w e) :=
  tree_graph (ordered_nd g) w

/-- **Cancellation at weight minus one.** For a duplicate-free list of edge labels (`L.Nodup`), a
tree with even a single externally active edge contributes zero to the alternating
connected-subgraph sum. All remaining trees contribute one sign according to their edge count. In
particular a loop kills the whole sum.

Source: Jackson, Procacci and Sokal, [Proposition 4.1, (4.3b), p. 10](https://arxiv.org/pdf/0810.4703v3#page=10), specialized to constant weight $-1$. -/
public theorem alternating {L : List (WeightedEdge n)} (nd : L.Nodup) :
    (∑ A ∈ connectedSets L, (-1 : ℤ) ^ A.card) =
      ∑ T ∈ (trees L).filter (fun T => (active L T).card = 0), (-1 : ℤ) ^ T.card := by
  simpa [sum_filter, zero_pow_eq, ite_mul, mul_ite] using tree_graph nd (fun _ => (-1 : ℤ))

/-- **Connected spanning subsets by edge count.** For a duplicate-free list of edge labels
(`L.Nodup`): in the interval above a tree $T$, an
edge set of size $k$ chooses $k-|T|$ of its externally active edges. Summing the binomial
coefficients gives the exact rank counts, with no contribution from trees larger than $k$.

Source: Jackson, Procacci and Sokal, [§4, Proposition 4.1, (4.3a), p. 10](https://arxiv.org/pdf/0810.4703v3#page=10), by grouping each interval by cardinality. -/
public theorem size_count {L : List (WeightedEdge n)} (nd : L.Nodup) (k : ℕ) :
    ((connectedSets L).filter fun A => A.card = k).card = ∑ T ∈ trees L,
      if T.card ≤ k then (active L T).card.choose (k - T.card) else 0 := by
  classical
  let C := (connectedSets L).filter fun A => A.card = k
  have maps : ∀ A ∈ C, selected L A ∈ trees L := fun _ h => to_tree L nd (mem_filter.mp h).1
  change C.card = _; rw [card_eq_sum_card_fiberwise maps]; apply sum_congr rfl; intro T tr
  let U := active L T
  have eq : (C.filter (fun A => selected L A = T)) =
      ((U.powerset.filter fun B => T.card + B.card = k).image (T ∪ ·)) := by
    ext A; simp only [C, mem_filter, mem_image]; constructor
    · rintro ⟨⟨c, sz⟩, sel⟩
      have inF : A ∈ (connectedSets L).filter (fun A => selected L A = T) := mem_filter.mpr ⟨c, sel⟩
      rw [fiber nd tr] at inF; obtain ⟨B, hB, rfl⟩ := mem_image.mp inF
      exact ⟨B, ⟨hB,
        (card_union_of_disjoint ((tree_disj nd tr).mono_right (mem_powerset.mp hB))).symm.trans sz⟩,
        rfl⟩
    · rintro ⟨B, ⟨hB, sz⟩, rfl⟩; have inF := mem_image_of_mem (T ∪ ·) hB
      change T ∪ B ∈ (active L T).powerset.image (T ∪ ·) at inF; rw [← fiber nd tr] at inF
      obtain ⟨c, sel⟩ := mem_filter.mp inF
      exact ⟨⟨c,
        (card_union_of_disjoint ((tree_disj nd tr).mono_right (mem_powerset.mp hB))).trans sz⟩, sel⟩
  change (C.filter _).card = _
  rw [eq, card_image_of_injOn ((inj_union nd tr).mono (filter_subset ..))]
  by_cases le : T.card ≤ k
  · rw [ite_eq_left le]
    have ranks : U.powerset.filter (fun B => T.card + B.card = k) =
        powersetCard (k - T.card) U := by
      ext B; simp only [mem_filter, mem_powerset, mem_powersetCard]
      apply and_congr_right; intro _; omega
    rw [ranks, card_powersetCard]
  · rw [ite_eq_right le, card_eq_zero, filter_eq_empty_iff]; intro b _ sz; omega

/-- **The grouped expansion is independent of the scanning order.** For a duplicate-free list of
edge labels (`L.Nodup`), different orders can produce different active sets, interval sizes, and
trees for a particular mask, but the sum of the tree contributions stays the same for the same
ambient labeled edges.

Source: Ueltschi, [p. 2, preceding (5)](https://arxiv.org/pdf/1705.05353v1#page=2), for the arbitrary edge order; Jackson, Procacci and Sokal, [§4, (4.3b), p. 10](https://arxiv.org/pdf/0810.4703v3#page=10). -/
public theorem permute {R : Type*} [CommSemiring R] {L M : List (WeightedEdge n)} (nd : L.Nodup)
    (perm : L.Perm M) (w : WeightedEdge n → R) :
    (∑ T ∈ trees L, (∏ e ∈ T, w e) * ∏ e ∈ active L T, (1 + w e)) =
      ∑ T ∈ trees M, (∏ e ∈ T, w e) * ∏ e ∈ active M T, (1 + w e) := by
  rw [← tree_graph nd, ← tree_graph (perm.nodup_iff.mp nd)]; congr 1; ext A
  rw [connected_spec, connected_spec]
  have eq : L.toFinset = M.toFinset := by ext; simp only [List.mem_toFinset]; exact perm.mem_iff
  rw [eq]; apply and_congr_right; intro _
  suffices same : edgeListGraph (mask L A) = edgeListGraph (mask M A) by
    rw [same]
  ext u v; change (_ ∧ ∃ e, _ ∧ _) ↔ (_ ∧ ∃ e, _ ∧ _)
  apply and_congr_right; intro _; apply exists_congr; intro e
  apply and_congr_left; intro _; exact (perm.filter _).mem_iff

end Cslib.Algorithms.Lean.Kruskal.Penrose
