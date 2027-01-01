/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BottleneckSearch.Core
public import CSLibExt.Algorithms.Lean.Selection.MedianOfMedians.Events
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

/-!
# Linear work for bottleneck path search

For linearly ordered keys and in-range source, target and edge endpoints, `bottleneckPathLinear`
returns the same result as `bottleneckPathRefined` and charges at most `17 * n + 13808 * m + 1`
events on `n` vertices and `m` edges. For distinct source and target, indexing breaks ties and
the measured search trims each reduced graph before recursing. A successful trim leaves at most
twice as many vertices as edges. Coincident endpoints cost one event.

## References

* S. Har-Peled, *Geometric Approximation Algorithms*, Chapter 33, Exercise 33.6.1,
  <https://sarielhp.org/book/chapters/frechet.pdf>.
-/

public section

namespace Cslib.Algorithms.Lean.BottleneckSearch

private def ConnectedByEdges {α : Type*} (edges : List (IndexedEdge α)) (u v : Nat) : Prop :=
  Relation.ReflTransGen (fun x y ↦ ∃ e ∈ edges, incident e x y) u v

/-- Keep and renumber the source component, or stop if it does not contain the target. -/
private def trimConnected {α : Type*} (g : SearchState α) : Option (SearchState α) :=
  let f := forest (adjacency g.vertexCount g.edges)
  if f.label.getD g.source 0 == f.label.getD g.target 0 then
    some (keepComponent g g.edges f.label)
  else none

private theorem trimConnected_eq_some_iff {α : Type*} {g child : SearchState α}
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) :
    trimConnected g = some child ↔ ConnectedByEdges g.edges g.source g.target ∧
      keepComponent g g.edges (forest (adjacency g.vertexCount g.edges)).label = child := by
  simp only [trimConnected, ConnectedByEdges, ← (forest_adjacency_labels hin).2.2.2.2 _ _ hs]
  split <;> simp_all

/-- Trimming preserves every threshold on the original endpoints, not just connectivity. -/
private theorem trimConnected_spec {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount)
    (hne : g.source ≠ g.target) {child : SearchState α} (h : trimConnected g = some child) :
    (child.source < child.vertexCount ∧ child.target < child.vertexCount ∧
      (∀ e ∈ child.edges, e.left < child.vertexCount ∧ e.right < child.vertexCount) ∧
      child.source ≠ child.target) ∧
    ∀ b, Relation.ReflTransGen (JoinedAtMost child.edges b) child.source child.target ↔
      Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target := by
  obtain ⟨hc, rfl⟩ := (trimConnected_eq_some_iff hin hs).mp h
  have upper (a : α) (es : List (IndexedEdge α)) : ∃ p, ∀ e ∈ es, e.key ≤ p := by
    induction es with
    | nil => exact ⟨a, by simp⟩
    | cons e es ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨max e.key p, by simpa using fun e he ↦ Or.inr (hp e he)⟩
  obtain ⟨p, hp⟩ : ∃ p, ∀ e ∈ g.edges, e.key ≤ p := by
    rcases Relation.ReflTransGen.cases_tail hc with he | ⟨_, _, e, _⟩
    · exact (hne he.symm).elim
    · exact upper e.key g.edges
  have hfilter : g.edges.filter (fun e ↦ decide (e.key ≤ p)) = g.edges :=
    List.filter_eq_self.mpr fun e he ↦ decide_eq_true (hp e he)
  have := keepComponent_reachable_iff g p hin hs
    (Relation.ReflTransGen.mono (fun u v ⟨e, he, hinc⟩ ↦ ⟨e, he, hp e he, hinc⟩) _ _ hc)
  dsimp only at this
  rw [hfilter] at this
  exact ⟨⟨this.1.1, this.1.2.1, this.1.2.2.1, this.1.2.2.2 hne⟩, this.2⟩

/-- If the source and all edge endpoints are in range, the source differs from the target and
trimming succeeds, the trimmed graph has at most twice as many vertices as edges. -/
private theorem trimConnected_vertices_le {α : Type*} (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (hne : g.source ≠ g.target)
    {child : SearchState α} (h : trimConnected g = some child) :
    child.vertexCount ≤ 2 * child.edges.length := by
  obtain ⟨hconn, rfl⟩ := (trimConnected_eq_some_iff hin hs).mp h
  suffices hsub : List.range (keepComponent g g.edges _).vertexCount ⊆
      (keepComponent g g.edges _).edges.flatMap fun e ↦ [e.left, e.right] by
    simpa [Nat.mul_comm] using List.nodup_range.length_le_of_subset hsub
  intro i hi
  have hspec := compact_spec (forest (adjacency g.vertexCount g.edges)).label
    ((forest (adjacency g.vertexCount g.edges)).label.getD g.source 0)
  obtain ⟨hlsize, -, -, -, hreach⟩ := forest_adjacency_labels hin
  unfold keepComponent at hi ⊢
  generalize compact _ _ = st at hspec hi ⊢
  obtain ⟨v, hv⟩ := hspec.onto i (List.mem_range.mp hi)
  have hcv := (hreach g.source v hs).mp ((hspec.mem v).mp ⟨i, hv⟩).2.symm
  obtain ⟨u, hcu, e, he, hinc⟩ : ∃ u, ConnectedByEdges g.edges g.source u ∧
      ∃ e ∈ g.edges, incident e u v := by
    rcases Relation.ReflTransGen.cases_tail hcv with rfl | h
    · rcases Relation.ReflTransGen.cases_head hconn with h | ⟨u, ⟨e, he, hinc⟩, -⟩
      · exact (hne h).elim
      · exact ⟨u, .single ⟨e, he, hinc⟩, e, he, incident_symm hinc⟩
    · exact h
  obtain ⟨j, hj⟩ := (hspec.mem u).mpr ⟨hlsize.symm ▸ incident_left_lt (hin e he) hinc,
    ((hreach _ u hs).mpr hcu).symm⟩
  rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact List.mem_flatMap.mpr ⟨⟨j, i, e.key⟩, List.mem_filterMap.mpr ⟨e, he, by rw [hj, hv]⟩,
      by simp⟩
  · exact List.mem_flatMap.mpr ⟨⟨i, j, e.key⟩, List.mem_filterMap.mpr ⟨e, he, by rw [hj, hv]⟩,
      by simp⟩

private theorem trimConnected_keys_sublist {α : Type*} {g child : SearchState α}
    (h : trimConnected g = some child) :
    List.Sublist (child.edges.map IndexedEdge.key) (g.edges.map IndexedEdge.key) := by
  unfold trimConnected at h
  dsimp only at h
  split at h <;> cases h
  exact keepComponent_keys_sublist _ _ _

private def scanCharge (adj : Array (List Nat)) (u : Nat) : Nat :=
  1 + (adj.getD u []).length

private def worklistCharge (adj : Array (List Nat)) (todo : List Nat) : Nat :=
  (todo.map (scanCharge adj)).sum

private theorem label_getD_set! (l : Array Nat) (i x d : Nat) (w : Nat) :
    (l.set! i x).getD w d = if i = w ∧ i < l.size then x else l.getD w d := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  grind

private def unlabeledCharge (adj : Array (List Nat)) (labels : Array Nat) : Nat :=
  ((Finset.range labels.size).filter (fun v ↦ labels.getD v 0 = 0)).sum (scanCharge adj)

private theorem unlabeledCharge_set (adj : Array (List Nat)) {l : Array Nat} {v c : Nat}
    (hv : v < l.size) (h0 : l.getD v 0 = 0) (hc : c ≠ 0) :
    unlabeledCharge adj (l.set! v c) + scanCharge adj v = unlabeledCharge adj l := by
  have hset : ((Finset.range (l.set! v c).size).filter fun w ↦ (l.set! v c).getD w 0 = 0) =
      ((Finset.range l.size).filter fun w ↦ l.getD w 0 = 0).erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, label_getD_set!,
      Array.size_set!]
    grind
  unfold unlabeledCharge
  rw [hset, Finset.sum_erase_add _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, h0⟩)]

private theorem unlabeledCharge_replicate (adj : Array (List Nat)) (n : Nat) :
    unlabeledCharge adj (Array.replicate n 0) = (Finset.range n).sum (scanCharge adj) := by
  unfold unlabeledCharge
  rw [Array.size_replicate]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨And.left, fun hv ↦ ⟨hv, ?_⟩⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hv,
    Option.getD_some]

private theorem discover_charge (adj : Array (List Nat)) {u c : Nat} (hc : c ≠ 0)
    (todo ns : List Nat) (f : Forest) (hns : ∀ v ∈ ns, v < f.label.size) :
    let q := ns.foldl (discover c u) (todo, f)
    worklistCharge adj q.1 + unlabeledCharge adj q.2.label =
      worklistCharge adj todo + unlabeledCharge adj f.label := by
  induction ns generalizing todo f with
  | nil => rfl
  | cons v vs ih =>
    dsimp only [List.foldl_cons]
    by_cases h0 : f.label.getD v 0 = 0
    · have hpay := unlabeledCharge_set adj (hns v List.mem_cons_self) h0 hc
      rw [discover_zero h0]
      refine (ih _ _ (by simp_all)).trans ?_
      simp only [worklistCharge, List.map_cons, List.sum_cons]
      omega
    · rw [discover_ne_zero h0]
      exact ih _ _ fun w hw ↦ hns w (List.mem_cons_of_mem _ hw)

/-- The component exploration, counting each worklist pop and each inspected adjacency entry. -/
private def exploreCounted (adj : Array (List Nat)) (c : Nat) :
    Nat → List Nat → Forest → Forest × Nat
  | 0, _, f => (f, 0)
  | _ + 1, [], f => (f, 0)
  | fuel + 1, u :: todo, f =>
    let (todo', f') := (adj.getD u []).foldl (discover c u) (todo, f)
    let rest := exploreCounted adj c fuel todo' f'
    (rest.1, scanCharge adj u + rest.2)

private theorem exploreCounted_ret (adj : Array (List Nat)) (c fuel : Nat)
    (todo : List Nat) (f : Forest) :
    (exploreCounted adj c fuel todo f).1 = explore adj c fuel todo f := by
  induction fuel generalizing todo f with
  | zero => rfl
  | succ fuel ih => cases todo <;> simp [exploreCounted, explore, ih]

/-- Pushing an unlabelled vertex transfers its charge from the reserve to the worklist;
consuming a worklist entry pays for its pop and all of its incident scans. -/
private theorem exploreCounted_charge (adj : Array (List Nat)) {c : Nat} (hc : c ≠ 0)
    (hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size) (fuel : Nat) (todo : List Nat)
    (f : Forest) (hn : f.label.size = adj.size) :
    let q := exploreCounted adj c fuel todo f
    q.1.label.size = adj.size ∧ q.2 + unlabeledCharge adj q.1.label ≤
      worklistCharge adj todo + unlabeledCharge adj f.label := by
  induction fuel generalizing todo f with
  | zero => simp [exploreCounted, hn]
  | succ fuel ih =>
    cases todo with
    | nil => simp [exploreCounted, worklistCharge, hn]
    | cons u todo =>
      have hns : ∀ v ∈ adj.getD u [], v < f.label.size := fun v hv ↦ hn ▸ hr u v hv
      have hsize := (fold_discover_spec (u := u) hc _ todo f hns).size.trans hn
      have hbal := discover_charge adj hc (u := u) todo _ f hns
      have := ih ((adj.getD u []).foldl (discover c u) (todo, f)).1 _ hsize
      simp only [exploreCounted, worklistCharge, List.map_cons, List.sum_cons] at *
      omega

private def forestCountedStep (adj : Array (List Nat)) (acc : Forest × Nat) (s : Nat) :
    Forest × Nat :=
  let f := acc.1
  if f.label.getD s 0 == 0 then
    let c := f.count + 1
    let q := exploreCounted adj c adj.size [s] { f with label := f.label.set! s c, count := c }
    (q.1, acc.2 + 1 + q.2)
  else (f, acc.2 + 1)

private def forestCounted (adj : Array (List Nat)) : Forest × Nat :=
  (List.range' 0 adj.size).foldl (forestCountedStep adj)
    (⟨Array.replicate adj.size 0, Array.replicate adj.size adj.size, 0⟩, 0)

private theorem forestCountedStep_ret (adj : Array (List Nat)) (acc : Forest × Nat) (u : Nat) :
    (forestCountedStep adj acc u).1 = forestStep adj acc.1 u := by
  unfold forestCountedStep forestStep
  dsimp only
  split <;> simp only [exploreCounted_ret]

private theorem forestCounted_ret (adj : Array (List Nat)) :
    (forestCounted adj).1 = forest adj := by
  rw [forest_eq_foldl]
  unfold forestCounted
  generalize List.range' 0 adj.size = xs
  suffices h : ∀ (xs : List Nat) (r : Forest × Nat),
      (xs.foldl (forestCountedStep adj) r).1 = xs.foldl (forestStep adj) r.1 from h _ _
  intro xs r
  induction xs generalizing r with
  | nil => rfl
  | cons u xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, forestCountedStep_ret]

private theorem forestCountedStep_charge (adj : Array (List Nat))
    (hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size) (acc : Forest × Nat) (s : Nat)
    (hn : acc.1.label.size = adj.size) (hs : s < adj.size) :
    let q := forestCountedStep adj acc s
    q.1.label.size = adj.size ∧ q.2 + unlabeledCharge adj q.1.label ≤
      acc.2 + 1 + unlabeledCharge adj acc.1.label := by
  unfold forestCountedStep
  dsimp only
  split
  · rename_i hu
    have hc : acc.1.count + 1 ≠ 0 := Nat.succ_ne_zero _
    have hpay := unlabeledCharge_set adj (hn ▸ hs) (beq_iff_eq.mp hu) hc
    have h := exploreCounted_charge adj hc hr adj.size [s]
      { acc.1 with label := acc.1.label.set! s (acc.1.count + 1), count := acc.1.count + 1 }
      (by simpa using hn)
    simp only [worklistCharge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    refine ⟨h.1, ?_⟩
    dsimp only
    omega
  · exact ⟨hn, le_rfl⟩

private theorem forestCounted_fold_charge (adj : Array (List Nat))
    (hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size) (xs : List Nat) (r : Forest × Nat)
    (hn : r.1.label.size = adj.size) (hx : ∀ s ∈ xs, s < adj.size) :
    let q := xs.foldl (forestCountedStep adj) r
    q.2 + unlabeledCharge adj q.1.label ≤ r.2 + xs.length + unlabeledCharge adj r.1.label := by
  induction xs generalizing r with
  | nil => simp
  | cons u us ih =>
    have h := forestCountedStep_charge adj hr r u hn (hx u List.mem_cons_self)
    have := ih _ h.1 fun s hs ↦ hx s (List.mem_cons_of_mem _ hs)
    simp only [List.foldl_cons, List.length_cons] at *
    omega

/-- The scan charges of the vertices `0, …, n - 1` sum to `n` plus the total length of their
adjacency lists. -/
private theorem sum_scanCharge (adj : Array (List Nat)) (n : Nat) :
    (Finset.range n).sum (scanCharge adj) =
      n + (Finset.range n).sum (fun u ↦ (adj.getD u []).length) := by
  unfold scanCharge
  simp [Finset.sum_add_distrib]

/-- The counted forest uses at most two events per vertex plus one per adjacency entry. -/
private theorem forestCounted_work_le (adj : Array (List Nat))
    (hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size) :
    (forestCounted adj).2 ≤ 2 * adj.size +
      (Finset.range adj.size).sum (fun u ↦ (adj.getD u []).length) := by
  have h := forestCounted_fold_charge adj hr (List.range' 0 adj.size)
    ⟨⟨Array.replicate adj.size 0, Array.replicate adj.size adj.size, 0⟩, 0⟩ (by simp) (by simp)
  simp only [unlabeledCharge_replicate, sum_scanCharge, List.length_range'] at h
  unfold forestCounted
  omega

private def adjacencyEntries (adj : Array (List Nat)) : Nat :=
  (Finset.range adj.size).sum (fun u ↦ (adj.getD u []).length)

private theorem adjacencyEntries_modify (adj : Array (List Nat)) (i a : Nat)
    (hi : i < adj.size) :
    adjacencyEntries (adj.modify i (a :: ·)) = adjacencyEntries adj + 1 := by
  unfold adjacencyEntries
  have expand (u : Nat) : ((adj.modify i (a :: ·)).getD u []).length =
      (adj.getD u []).length + if i = u then 1 else 0 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases h : i = u
    · subst u
      simp [hi]
    · simp [h]
  simp only [Array.size_modify, expand, Finset.sum_add_distrib]
  simp [hi]

private theorem addToAdjacency_entries {α : Type*} (adj : Array (List Nat))
    (e : IndexedEdge α) (h : e.left < adj.size ∧ e.right < adj.size) :
    adjacencyEntries (addToAdjacency adj e) = adjacencyEntries adj + 2 := by
  unfold addToAdjacency
  rw [adjacencyEntries_modify _ _ _ (by simpa using h.2), adjacencyEntries_modify _ _ _ h.1]

private theorem adjacency_entries {α : Type*} (n : Nat) (edges : List (IndexedEdge α))
    (h : ∀ e ∈ edges, e.left < n ∧ e.right < n) :
    adjacencyEntries (adjacency n edges) = 2 * edges.length := by
  have key (edges : List (IndexedEdge α)) (adj : Array (List Nat))
      (h : ∀ e ∈ edges, e.left < adj.size ∧ e.right < adj.size) :
      adjacencyEntries (edges.foldl addToAdjacency adj) =
        adjacencyEntries adj + 2 * edges.length := by
    induction edges generalizing adj with
    | nil => simp
    | cons e es ih =>
      rw [List.foldl_cons, ih _ (by simp_all [addToAdjacency]),
        addToAdjacency_entries _ _ (h _ List.mem_cons_self), List.length_cons]
      omega
  rw [adjacency, key _ _ (by simpa using h)]
  simp +contextual [adjacencyEntries, Array.getElem?_replicate]

private theorem forestCounted_edge_work_le {α : Type*} (n : Nat) (edges : List (IndexedEdge α))
    (hin : ∀ e ∈ edges, e.left < n ∧ e.right < n) :
    (forestCounted (adjacency n edges)).2 ≤ 2 * n + 2 * edges.length := by
  have h := forestCounted_work_le (adjacency n edges) fun u v hv ↦ by
    obtain ⟨e, he, hinc⟩ := incident_of_mem_adjacency edges hv
    exact (adjacency_size n edges).symm ▸ incident_right_lt (hin e he) hinc
  change _ ≤ 2 * (adjacency n edges).size + adjacencyEntries (adjacency n edges) at h
  rwa [adjacency_size, adjacency_entries _ _ hin] at h

private def foldCharged {α β : Type*} (step : β → α → β × Nat)
    (xs : List α) (start : β × Nat) : β × Nat :=
  xs.foldl (fun acc x ↦ let next := step acc.1 x; (next.1, acc.2 + next.2)) start

private theorem foldCharged_ret {α β : Type*} (step : β → α → β × Nat)
    (xs : List α) (start : β × Nat) :
    (foldCharged step xs start).1 = xs.foldl (fun st x ↦ (step st x).1) start.1 := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem foldCharged_work_le {α β : Type*} (step : β → α → β × Nat)
    (xs : List α) (start : β × Nat) (k : Nat) (h : ∀ st x, (step st x).2 ≤ k) :
    (foldCharged step xs start).2 ≤ start.2 + k * xs.length := by
  induction xs generalizing start with
  | nil => simp [foldCharged]
  | cons x xs ih =>
    have := ih ((step start.1 x).1, start.2 + (step start.1 x).2)
    have := h start.1 x
    simp only [foldCharged, List.foldl_cons, List.length_cons, Nat.mul_add] at *
    omega

/-- Initializing an adjacency slot costs one unit; processing an edge costs two insertions. -/
private def adjacencyCounted {α : Type*} (n : Nat) (edges : List (IndexedEdge α)) :
    Array (List Nat) × Nat :=
  foldCharged (fun adj e ↦ (addToAdjacency adj e, 2)) edges (Array.replicate n [], n)

private theorem adjacencyCounted_ret {α : Type*} (n : Nat) (edges : List (IndexedEdge α)) :
    (adjacencyCounted n edges).1 = adjacency n edges :=
  foldCharged_ret ..

private theorem adjacencyCounted_work_le {α : Type*} (n : Nat) (edges : List (IndexedEdge α)) :
    (adjacencyCounted n edges).2 ≤ n + 2 * edges.length :=
  foldCharged_work_le _ _ _ 2 (fun _ _ ↦ le_rfl)

private def compactCountedStep (labels : Array Nat) (c : Nat) (st : Nat × Array (Option Nat))
    (v : Nat) : (Nat × Array (Option Nat)) × Nat :=
  if labels.getD v 0 == c then ((st.1 + 1, st.2.set! v (some st.1)), 2) else (st, 1)

/-- One charge per initialized slot, inspected label, and successful remapping write. -/
private def compactCounted (labels : Array Nat) (c : Nat) : (Nat × Array (Option Nat)) × Nat :=
  foldCharged (compactCountedStep labels c) (List.range' 0 labels.size)
    ((0, Array.replicate labels.size none), labels.size)

private theorem compactCounted_ret (labels : Array Nat) (c : Nat) :
    (compactCounted labels c).1 = compact labels c := by
  rw [compact_eq_foldl, compactCounted, foldCharged_ret]
  congr 1
  funext st v
  unfold compactCountedStep compactStep
  split <;> rfl

private theorem compactCounted_work_le (labels : Array Nat) (c : Nat) :
    (compactCounted labels c).2 ≤ 3 * labels.size := by
  have h := foldCharged_work_le (compactCountedStep labels c) (List.range' 0 labels.size)
    ((0, Array.replicate labels.size none), labels.size) 2
      (fun st v ↦ by unfold compactCountedStep; split <;> dsimp only <;> omega)
  rw [List.length_range'] at h
  change (compactCounted labels c).2 ≤ _ at h
  omega

/-- Filter and map, charging one visit per input and one cons per emitted edge. -/
private def filterMapCounted {α β : Type*} (f : α → Option β) : List α → List β × Nat
  | [] => ([], 0)
  | e :: es =>
    let tail := filterMapCounted f es
    match f e with
    | none => (tail.1, 1 + tail.2)
    | some out => (out :: tail.1, 2 + tail.2)

private theorem filterMapCounted_ret {α β : Type*} (f : α → Option β) (xs : List α) :
    (filterMapCounted f xs).1 = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp only [filterMapCounted, List.filterMap_cons, h, ih]

private theorem filterMapCounted_work_le {α β : Type*} (f : α → Option β) (xs : List α) :
    (filterMapCounted f xs).2 ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [filterMapCounted]
  | cons x xs ih =>
    rw [filterMapCounted, List.length_cons]
    split <;> dsimp only <;> omega

private def keepComponentCounted {α : Type*} (g : SearchState α) (low : List (IndexedEdge α))
    (labels : Array Nat) : SearchState α × Nat :=
  let ((n, remap), spent) := compactCounted labels (labels.getD g.source 0)
  let (edges, scans) := filterMapCounted (fun e ↦
    match remap.getD e.left none, remap.getD e.right none with
    | some u, some v => some (IndexedEdge.mk u v e.key)
    | _, _ => none) low
  (⟨n, edges, (remap.getD g.source none).getD n, (remap.getD g.target none).getD n⟩,
    spent + scans)

private theorem keepComponentCounted_ret {α : Type*} (g : SearchState α)
    (low : List (IndexedEdge α)) (labels : Array Nat) :
    (keepComponentCounted g low labels).1 = keepComponent g low labels := by
  simp only [keepComponentCounted, keepComponent, filterMapCounted_ret, compactCounted_ret]
  rfl

private theorem keepComponentCounted_work_le {α : Type*} (g : SearchState α)
    (low : List (IndexedEdge α)) (labels : Array Nat) :
    (keepComponentCounted g low labels).2 ≤ 3 * labels.size + 2 * low.length :=
  Nat.add_le_add (compactCounted_work_le _ _) (filterMapCounted_work_le _ _)

private def contractComponentsCounted {α : Type*} (g : SearchState α) (high : List (IndexedEdge α))
    (f : Forest) : SearchState α × Nat :=
  let component := fun u ↦ f.label.getD u 0 - 1
  let (edges, spent) := filterMapCounted (fun e ↦
    let u := component e.left
    let v := component e.right
    if u == v then none else some (IndexedEdge.mk u v e.key)) high
  (⟨f.count, edges, component g.source, component g.target⟩, spent)

private theorem contractComponentsCounted_ret {α : Type*} (g : SearchState α)
    (high : List (IndexedEdge α)) (f : Forest) :
    (contractComponentsCounted g high f).1 = contractComponents g high f := by
  simp only [contractComponentsCounted, contractComponents, filterMapCounted_ret]

private theorem contractComponentsCounted_work_le {α : Type*} (g : SearchState α)
    (high : List (IndexedEdge α)) (f : Forest) :
    (contractComponentsCounted g high f).2 ≤ 2 * high.length :=
  filterMapCounted_work_le _ _

private def reduceRoundCounted {α : Type*} (g : SearchState α) (low high : List (IndexedEdge α)) :
    TimeM Nat (SearchState α) :=
  let (adj, build) := adjacencyCounted g.vertexCount low
  let (f, traverse) := forestCounted adj
  let (child, rename) := if f.label.getD g.source 0 == f.label.getD g.target 0 then
    keepComponentCounted g low f.label else contractComponentsCounted g high f
  ⟨child, build + traverse + 1 + rename⟩

private theorem reduceRoundCounted_ret {α : Type*} (g : SearchState α)
    (low high : List (IndexedEdge α)) :
    (reduceRoundCounted g low high).ret = reduceRound g low high := by
  unfold reduceRoundCounted reduceRound
  dsimp only
  rw [adjacencyCounted_ret, forestCounted_ret]
  split
  · exact keepComponentCounted_ret ..
  · exact contractComponentsCounted_ret ..

private theorem reduceRoundCounted_work_le {α : Type*} (g : SearchState α)
    (low high : List (IndexedEdge α))
    (h : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount) :
    (reduceRoundCounted g low high).time ≤
      6 * g.vertexCount + 6 * low.length + 2 * high.length + 1 := by
  have hb := adjacencyCounted_work_le g.vertexCount low
  have hf := forestCounted_edge_work_le g.vertexCount low h
  have hs := (forest_adjacency_labels h).1
  unfold reduceRoundCounted
  dsimp only
  rw [adjacencyCounted_ret, forestCounted_ret]
  split
  · have := keepComponentCounted_work_le g low (forest (adjacency g.vertexCount low)).label
    omega
  · have := contractComponentsCounted_work_le g high (forest (adjacency g.vertexCount low))
    omega

private def trimConnectedCounted {α : Type*} (g : SearchState α) :
    TimeM Nat (Option (SearchState α)) :=
  let (adj, build) := adjacencyCounted g.vertexCount g.edges
  let (f, traverse) := forestCounted adj
  if f.label.getD g.source 0 == f.label.getD g.target 0 then
    let (child, rename) := keepComponentCounted g g.edges f.label
    ⟨some child, build + traverse + 1 + rename⟩
  else ⟨none, build + traverse + 1⟩

private theorem trimConnectedCounted_ret {α : Type*} (g : SearchState α) :
    (trimConnectedCounted g).ret = trimConnected g := by
  unfold trimConnectedCounted trimConnected
  dsimp only
  rw [adjacencyCounted_ret, forestCounted_ret]
  split <;> simp only [keepComponentCounted_ret]

private theorem trimConnectedCounted_work_le {α : Type*} (g : SearchState α)
    (h : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount) :
    (trimConnectedCounted g).time ≤ 6 * g.vertexCount + 6 * g.edges.length + 1 := by
  have hb := adjacencyCounted_work_le g.vertexCount g.edges
  have hf := forestCounted_edge_work_le g.vertexCount g.edges h
  have hs := (forest_adjacency_labels h).1
  have hk := keepComponentCounted_work_le g g.edges
    (forest (adjacency g.vertexCount g.edges)).label
  unfold trimConnectedCounted
  dsimp only
  rw [adjacencyCounted_ret, forestCounted_ret]
  split <;> dsimp only <;> omega

private theorem compact_count_le_size (labels : Array Nat) (c : Nat) :
    (compact labels c).1 ≤ labels.size := by
  rw [compact_eq_foldl]
  have bound (xs : List Nat) (st : Nat × Array (Option Nat)) :
      (xs.foldl (compactStep labels c) st).1 ≤ st.1 + xs.length := by
    induction xs generalizing st with
    | nil => simp
    | cons u us ih =>
      have := ih (compactStep labels c st u)
      grind [compactStep]
  simpa using bound (List.range' 0 labels.size) (0, Array.replicate labels.size none)

private theorem reduceRound_vertices_le {α : Type*} (g : SearchState α)
    (low high : List (IndexedEdge α))
    (hin : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount) :
    (reduceRound g low high).vertexCount ≤ g.vertexCount := by
  have h := forest_adjacency_labels hin
  unfold reduceRound
  dsimp only
  split
  · exact (compact_count_le_size _ _).trans h.1.le
  · exact h.2.2.2.1

-- The map to keys, the rank length, and the two lengths in the shrink guard inspect at most
-- four copies of the round’s edge count: the reducer and trim only remove edges.
private def selectEdgeKey {α : Type*} [LinearOrder α] (keys : List α) : TimeM Nat (Option α) :=
  let selection := TimeM.medianOfMediansEvents keys ((keys.length - 1) / 2)
  ⟨selection.ret, selection.time + 4 * keys.length⟩

/-- The trimmed search, charging selection events and the executed graph loops. -/
private def searchMeasured {α : Type*} [LinearOrder α] : Nat → SearchState α → TimeM Nat (Option α)
  | 0, _ => pure none
  | fuel + 1, g =>
    match g.edges with
    | [] => pure none
    | [e] => pure (
      if (e.left == g.source && e.right == g.target) ||
          (e.right == g.source && e.left == g.target) then some e.key else none)
    | e₁ :: e₂ :: rest => do
      let keys := (e₁ :: e₂ :: rest).map IndexedEdge.key
      let median ← selectEdgeKey keys
      match median with
      | none => return none
      | some pivot =>
        let low ← filterComparisons (fun e ↦ decide (e.key ≤ pivot)) g.edges
        let high ← filterComparisons (fun e ↦ decide (pivot < e.key)) g.edges
        let raw ← reduceRoundCounted g low high
        match ← trimConnectedCounted raw with
        | none => return none
        | some child =>
          if 3 * child.edges.length ≤ 2 * g.edges.length then searchMeasured fuel child
          else pure none

/-- Consider two states over the same linear order. In each, the source and target are distinct,
all edge endpoints and both query vertices are in range, and the edge keys are distinct. If the
source and target are joined at exactly the same thresholds in both states, `search` returns the
same optional key for any common fuel greater than both edge counts. -/
private theorem search_ret_congr {α : Type*} [LinearOrder α] {fuel : Nat} {g g' : SearchState α}
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) (hne : g.source ≠ g.target)
    (hd : (g.edges.map IndexedEdge.key).Nodup) (hf : g.edges.length < fuel)
    (hin' : ∀ e ∈ g'.edges, e.left < g'.vertexCount ∧ e.right < g'.vertexCount)
    (hs' : g'.source < g'.vertexCount) (ht' : g'.target < g'.vertexCount)
    (hne' : g'.source ≠ g'.target)
    (hd' : (g'.edges.map IndexedEdge.key).Nodup) (hf' : g'.edges.length < fuel)
    (h : ∀ b, Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target ↔
      Relation.ReflTransGen (JoinedAtMost g'.edges b) g'.source g'.target) :
    (search fuel g).ret = (search fuel g').ret := by
  have hg := search_sound fuel g hin hs ht hne
  have hg' := search_sound fuel g' hin' hs' ht' hne'
  have cg := search_complete fuel g hin hs ht hne hd hf
  have cg' := search_complete fuel g' hin' hs' ht' hne' hd' hf'
  simp only [h] at hg cg
  cases hx : (search fuel g).ret with
  | none =>
    refine (Option.eq_none_iff_forall_ne_some.mpr fun y hy ↦ ?_).symm
    simpa [hx] using cg y (hg' y hy).1
  | some x =>
    obtain ⟨y, hy⟩ := cg' x (hg x hx).1
    rw [hy, le_antisymm ((hg x hx).2 y (hg' y hy).1) ((hg' y hy).2 x (hg x hx).1)]

/-- Suppose the source and target are distinct, both they and all edge endpoints are in range,
and the linearly ordered edge keys are distinct. With `n` vertices, `m` edges and fuel greater
than `m`, the measured search returns the same optional key as `search` and charges at most
`12 * n + 13800 * m` events. -/
private theorem searchMeasured_spec {α : Type*} [LinearOrder α] (fuel : Nat) (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) (hne : g.source ≠ g.target)
    (hd : (g.edges.map IndexedEdge.key).Nodup) (hf : g.edges.length < fuel) :
    (searchMeasured fuel g).ret = (search fuel g).ret ∧
      (searchMeasured fuel g).time ≤ 12 * g.vertexCount + 13800 * g.edges.length := by
  induction fuel generalizing g with
  | zero => omega
  | succ fuel ih =>
    rcases he : g.edges with _ | ⟨e, _ | ⟨e₂, rest⟩⟩
    · simp [searchMeasured, search, he]
    · simp [searchMeasured, search, he]
    have hm : 2 ≤ g.edges.length := by simp [he]
    obtain ⟨p, hp⟩ := TimeM.medianOfMedians_exists (g.edges.map IndexedEdge.key)
      ((g.edges.length - 1) / 2) (by rw [List.length_map]; omega)
    obtain ⟨hshrink, hdr⟩ := reduceRound_shrinks g hm hd p hp
    obtain ⟨⟨hrs, hrt, hre, hrne⟩, -⟩ := reduceRound_reachable_iff g p hin hs ht
    have hlow : ∀ e ∈ g.edges.filter (fun e ↦ decide (e.key ≤ p)),
        e.left < g.vertexCount ∧ e.right < g.vertexCount :=
      fun e h ↦ hin e (List.mem_filter.mp h).1
    have hl := List.length_filter_le (fun e ↦ decide (e.key ≤ p)) g.edges
    have hh := List.length_filter_le (fun e ↦ decide (p < e.key)) g.edges
    have hmedian := TimeM.medianOfMediansEvents_time (g.edges.map IndexedEdge.key)
      ((g.edges.length - 1) / 2)
    have hvertices := reduceRound_vertices_le g _ (g.edges.filter fun e ↦ decide (p < e.key)) hlow
    have hreduce := reduceRoundCounted_work_le g _ (g.edges.filter fun e ↦ decide (p < e.key)) hlow
    simp only [searchMeasured, search, he, TimeM.ret_bind, TimeM.time_bind, selectEdgeKey,
      TimeM.medianOfMediansEvents_ret]
    simp only [← he, List.length_map, hp, filterComparisons, TimeM.ret_bind, TimeM.time_bind,
      reduceRoundCounted_ret, trimConnectedCounted_ret] at hmedian ⊢
    generalize reduceRound g _ _ = raw at *
    have htrimWork := trimConnectedCounted_work_le raw hre
    rw [ite_eq_left hshrink]
    cases htrim : trimConnected raw with
    | none =>
      refine ⟨(Option.eq_none_iff_forall_ne_some.mpr fun x hx ↦ ?_).symm, ?_⟩
      · have := (search_sound fuel raw hre hrs hrt (hrne hne) x hx).1
        have hconn : ConnectedByEdges raw.edges raw.source raw.target :=
          Relation.ReflTransGen.mono (fun _ _ ⟨e, he, _, hinc⟩ ↦ ⟨e, he, hinc⟩) _ _ this
        simp [(trimConnected_eq_some_iff hre hrs).mpr ⟨hconn, rfl⟩] at htrim
      · simp only [TimeM.time_pure]
        omega
    | some child =>
      obtain ⟨⟨hcs, hct, hce, hcne⟩, hreach⟩ := trimConnected_spec raw hre hrs (hrne hne) htrim
      have hk := trimConnected_keys_sublist htrim
      have hlen := hk.length_le
      have hnchild := trimConnected_vertices_le raw hre hrs (hrne hne) htrim
      simp only [List.length_map] at hlen
      obtain ⟨hret, htime⟩ := ih child hce hcs hct hcne (hdr.sublist hk) (by omega)
      dsimp only
      rw [ite_eq_left (by omega)]
      refine ⟨hret.trans (search_ret_congr hce hcs hct hcne (hdr.sublist hk) (by omega)
        hre hrs hrt (hrne hne) hdr (by omega) hreach), ?_⟩
      omega

private def recoverCounted (parents : Array Nat) (source : Nat) :
    Nat → Nat → List Nat → Option (List Nat) × Nat
  | 0, _, _ => (none, 0)
  | fuel + 1, v, path =>
    if v == source then (some (v :: path), 1)
    else
      let u := parents.getD v parents.size
      if u < parents.size then
        let rest := recoverCounted parents source fuel u (v :: path)
        (rest.1, rest.2 + 1)
      else (none, 1)

private theorem recoverCounted_spec (parents : Array Nat) (source fuel v : Nat)
    (xs : List Nat) : (recoverCounted parents source fuel v xs).1 =
      recover parents source fuel v xs ∧ (recoverCounted parents source fuel v xs).2 ≤ fuel := by
  induction fuel generalizing v xs with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ fuel ih =>
    simp only [recoverCounted, recover]
    split
    · exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
    · split
      · exact ⟨(ih _ _).1, Nat.succ_le_succ (ih _ _).2⟩
      · exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _)⟩

private def pathAtCutoffMeasured {α : Type*} (g : SearchState α) (low : List (IndexedEdge α)) :
    TimeM Nat (Option (List Nat)) :=
  let n := g.vertexCount
  let (adj, build) := adjacencyCounted n low
  let f : Forest := ⟨(Array.replicate n 0).set! g.source 1, Array.replicate n n, 1⟩
  let (f, exploreCost) := exploreCounted adj 1 n [g.source] f
  let (path, follow) := recoverCounted f.parent g.source n g.target []
  ⟨path, build + (2 * n + 1) + exploreCost + follow⟩

private theorem pathAtCutoffMeasured_ret {α : Type*} (g : SearchState α)
    (low : List (IndexedEdge α)) :
    (pathAtCutoffMeasured g low).ret = pathAtCutoff g low := by
  unfold pathAtCutoffMeasured pathAtCutoff
  dsimp only
  rw [adjacencyCounted_ret, (recoverCounted_spec ..).1, exploreCounted_ret]

private theorem pathAtCutoffMeasured_work_le {α : Type*} (g : SearchState α)
    (low : List (IndexedEdge α))
    (hin : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) :
    (pathAtCutoffMeasured g low).time ≤ 5 * g.vertexCount + 4 * low.length + 1 := by
  have hsize := adjacency_size g.vertexCount low
  have hexplore := exploreCounted_charge (adjacency g.vertexCount low) one_ne_zero
    (fun u v h ↦ by
      obtain ⟨e, he, hi⟩ := incident_of_mem_adjacency low h
      exact hsize.symm ▸ incident_right_lt (hin e he) hi) g.vertexCount [g.source]
    ⟨(Array.replicate g.vertexCount 0).set! g.source 1,
      Array.replicate g.vertexCount g.vertexCount, 1⟩ (by simp [hsize])
  have hpay := unlabeledCharge_set (adjacency g.vertexCount low) (c := 1)
    (l := Array.replicate g.vertexCount 0) (by simpa using hs)
    (by simp [Array.getD_eq_getD_getElem?, hs]) one_ne_zero
  have hall := adjacency_entries g.vertexCount low hin
  rw [adjacencyEntries, hsize] at hall
  rw [unlabeledCharge_replicate, sum_scanCharge, hall] at hpay
  simp only [worklistCharge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hexplore
  have hbuild := adjacencyCounted_work_le g.vertexCount low
  have hfollow (parents : Array Nat) :=
    (recoverCounted_spec parents g.source g.vertexCount g.target []).2
  unfold pathAtCutoffMeasured
  dsimp only
  rw [adjacencyCounted_ret]
  have := hfollow (exploreCounted (adjacency g.vertexCount low) 1 g.vertexCount [g.source]
    ⟨(Array.replicate g.vertexCount 0).set! g.source 1,
      Array.replicate g.vertexCount g.vertexCount, 1⟩).1.parent
  omega

private def anyCounted {α : Type*} (p : α → Bool) : List α → TimeM Nat Bool
  | [] => pure false
  | a :: as =>
    if p a then ⟨true, 1⟩
    else
      let r := anyCounted p as
      ⟨r.ret, 1 + r.time⟩

private theorem anyCounted_spec {α : Type*} (p : α → Bool) (xs : List α) :
    (anyCounted p xs).ret = xs.any p ∧ (anyCounted p xs).time ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons a as ih =>
    cases hp : p a <;> simp [anyCounted, hp, ih.1]
    omega

private def invalidEndpoint {α : Type*} (g : SearchState α) (e : IndexedEdge α) : Bool :=
  decide (g.vertexCount ≤ e.left) || decide (g.vertexCount ≤ e.right)

private def bottleneckPathMeasured {α : Type*} [LinearOrder α] (g : SearchState α) :
    TimeM Nat (Option (α × List Nat)) :=
  if g.source == g.target || g.source ≥ g.vertexCount || g.target ≥ g.vertexCount then pure none
  else
    let bad := anyCounted (invalidEndpoint g) g.edges
    if bad.ret then ⟨none, bad.time⟩
    else
      let m := g.edges.length
      let cutoff := searchMeasured (m + 1) g
      match cutoff.ret with
      | none => ⟨none, bad.time + m + cutoff.time⟩
      | some x =>
        let low := filterComparisons (fun e ↦ decide (e.key ≤ x)) g.edges
        let path := pathAtCutoffMeasured g low.ret
        ⟨path.ret.map (fun p ↦ (x, p)), bad.time + m + cutoff.time + low.time + path.time⟩

private theorem bottleneckPathMeasured_spec {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) (hne : g.source ≠ g.target)
    (hd : (g.edges.map IndexedEdge.key).Nodup) :
    (bottleneckPathMeasured g).ret = (bottleneckPathCounted g).ret ∧
      (bottleneckPathMeasured g).time ≤ 17 * g.vertexCount + 13807 * g.edges.length + 1 := by
  have hany := anyCounted_spec (invalidEndpoint g) g.edges
  have hbad : g.edges.any (invalidEndpoint g) = false := by
    simp only [List.any_eq_false, invalidEndpoint, Bool.or_eq_true, decide_eq_true_eq]
    exact fun e he ↦ by have := hin e he; omega
  have hguard : (g.source == g.target || g.source ≥ g.vertexCount || g.target ≥ g.vertexCount) =
      false := by simp [hne, not_le_of_gt hs, not_le_of_gt ht]
  obtain ⟨hret, hwork⟩ :=
    searchMeasured_spec (g.edges.length + 1) g hin hs ht hne hd (Nat.lt_succ_self _)
  have hold : (bottleneckPathCounted g).ret = match (search (g.edges.length + 1) g).ret with
      | none => none
      | some x => (pathAtCutoff g (g.edges.filter fun e ↦ decide (e.key ≤ x))).map (x, ·) := by
    unfold bottleneckPathCounted
    rw [hguard, Bool.false_or, show (g.edges.any fun e ↦ e.left ≥ g.vertexCount ||
      e.right ≥ g.vertexCount) = false from hbad]
    simp only [Bool.false_eq_true, ite_false, TimeM.ret_bind]
    cases (search (g.edges.length + 1) g).ret with
    | none => rfl
    | some x =>
      simp only [TimeM.ret_bind, filterComparisons, TimeM.ret_pure]
      cases pathAtCutoff g _ <;> rfl
  rw [hold]
  simp only [bottleneckPathMeasured, hguard, hany.1, hbad, Bool.false_eq_true, ite_false, hret]
  cases (search (g.edges.length + 1) g).ret with
  | none => exact ⟨rfl, by dsimp only; omega⟩
  | some x =>
    have hl := List.length_filter_le (fun e ↦ decide (e.key ≤ x)) g.edges
    have hpath := pathAtCutoffMeasured_work_le g (g.edges.filter fun e ↦ decide (e.key ≤ x))
      (fun e h ↦ hin e (List.mem_filter.mp h).1) hs
    simp only [pathAtCutoffMeasured_ret, filterComparisons, true_and]
    omega

/-- Give each occurrence its original position and charge one construction per edge. -/
private def indexedEdgesMeasured {α : Type*} (i : Nat) :
    List (IndexedEdge α) → List (IndexedEdge (α ×ₗ Nat)) × Nat
  | [] => ([], 0)
  | e :: es =>
    let tail := indexedEdgesMeasured (i + 1) es
    (⟨e.left, e.right, toLex (e.key, i)⟩ :: tail.1, tail.2 + 1)

private theorem indexedEdgesMeasured_spec {α : Type*} (i : Nat) (xs : List (IndexedEdge α)) :
    (indexedEdgesMeasured i xs).1 = indexedEdges xs i ∧
      (indexedEdgesMeasured i xs).2 = xs.length := by
  induction xs generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    have := ih (i + 1)
    simp_all [indexedEdgesMeasured, indexedEdges]

private theorem indexedEdges_valid {α : Type*} {g : SearchState α}
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount) :
    ∀ e ∈ indexedEdges g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount := by
  intro e he
  obtain ⟨orig, horig, _, hl, hr, _⟩ := mem_indexedEdges he
  exact hl ▸ hr ▸ hin orig horig

/-- Deterministic selection by lower-median deletion and contraction. On in-range inputs,
return an optimal source-to-target path and its bottleneck, or no path if disconnected.
For a coincident pair the path is a singleton with bottleneck `⊥`. The cost counts the
selector's structural events (including lexicographic key comparisons), edge-list passes,
adjacency and remapping slot initializations, adjacency operations, worklist steps and path
recovery. It charges the label and parent slots for the final path traversal, but not their
initialization in the component forests of the recursive rounds. It does not measure elapsed
time or heap allocations. -/
def bottleneckPathLinear {α : Type*} [LinearOrder α] (g : SearchState α) :
    TimeM Nat (Option (WithBot α × List Nat)) :=
  if g.source = g.target then
    if g.source < g.vertexCount then ⟨some (⊥, [g.source]), 1⟩ else pure none
  else
    let (edges, indexCost) := indexedEdgesMeasured 0 g.edges
    let r := bottleneckPathMeasured ⟨g.vertexCount, edges, g.source, g.target⟩
    ⟨r.ret.map (fun (key, path) ↦ (((ofLex key).1 : WithBot α), path)), indexCost + r.time⟩

/- The measured and reference routines return the same result on well-formed inputs. -/
theorem bottleneckPathLinear_ret {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) :
    (bottleneckPathLinear g).ret = bottleneckPathRefined g := by
  by_cases h : g.source = g.target
  · simp only [bottleneckPathLinear, bottleneckPathRefined, ite_eq_left h, ite_eq_left hs]
  · rw [bottleneckPathRefined_eq g h]
    simp only [bottleneckPathLinear, ite_eq_right h, (indexedEdgesMeasured_spec 0 g.edges).1]
    rw [(bottleneckPathMeasured_spec ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩
      (indexedEdges_valid hin) hs ht h (indexedEdges_keys_nodup g.edges 0)).1]
    rfl

/-- If the endpoints and all listed edges are in range, the search charges at most
`17 * n + 13808 * m + 1` events for `n` vertices and `m` input edges, including the initial
indexing and the final path traversal. The event model is that of `bottleneckPathLinear`. -/
theorem bottleneckPathLinear_work_le {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) :
    (bottleneckPathLinear g).time ≤ 17 * g.vertexCount + 13808 * g.edges.length + 1 := by
  unfold bottleneckPathLinear
  split
  · dsimp only
    omega
  · rename_i h
    have hp := (bottleneckPathMeasured_spec
      ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩ (indexedEdges_valid hin) hs ht h
      (indexedEdges_keys_nodup g.edges 0)).2
    have hm : (indexedEdges g.edges).length = g.edges.length := by simp [indexedEdges]
    simp only [hm, indexedEdgesMeasured_spec] at hp ⊢
    omega

end Cslib.Algorithms.Lean.BottleneckSearch
