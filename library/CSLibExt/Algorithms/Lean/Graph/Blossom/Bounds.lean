/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Defs
import CSLibExt.Algorithms.Lean.Graph.Blossom.Flip
import Mathlib.Tactic.Linarith

/-!
# Size bounds for Edmonds' blossom algorithm

Iteration counts and size bounds on every intermediate state of the loops (`Nat.iterate`) and of
the folds with a growing accumulator in `Blossom.Defs`, for all inputs: no hypothesis says that
the edge list is well formed or that a list is a matching. Together they bound every list length
in every state of `matchingAlgo (n, E, K)` by a fixed polynomial in $|E|$. Inside
`maxMatching n' E'`, where $n' \le 2 |E|$ is the number of vertices after renumbering, vertices
are below $n'$, positions are at most $n' + 1$ and the status is at most $2$; in `vertexList` and
`relabel` the numbers are entries of $E$ or positions at most $2 |E|$.

For a fold `l.foldl f init` whose body and initial value do not depend on `l` (as in
`dropTouch`, `extendTo`, `eraseLoops`, `contract`, `partnerOf`, `entryOf` and `vertexList`), the
accumulator after the first $k$ steps is the same function applied to `l.take k`, so a bound for
all lists bounds every accumulator. The remaining folds get explicit statements for their
prefixes.

The algorithm follows [J. Edmonds, *Paths, trees, and flowers*][edmonds1965paths].

## Main statements

* `bfs_eq_iterate`, `improve_eq_iterate`, `finishImprove_eq_iterate`, `maxMatching_eq_iterate`:
  the iteration counts of the four loops.
* `bfs_iterate_bound`: the search table after $k$ rounds.
* `descend_iterate_bound`, `ascend_iterate_bound`, `improve_bound`: the shrinking and expansion
  phases of one augmentation.
* `outer_iterate_bound`: the outer loop.
* `maxMatching_states_bound`, `matchingAlgo_bound`: polynomial bounds on all states, also for
  the renumbered edge list.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

/-! ### Bounded vertex and edge lists -/

/-- **Edge list with endpoints below a bound.** A list $l$ of pairs of natural numbers has its
endpoints below $b$ when $u < b$ and $v < b$ for every pair $(u, v)$ in $l$. -/
def EdgesLt (b : ℕ) (l : List (ℕ × ℕ)) : Prop := ∀ e ∈ l, e.1 < b ∧ e.2 < b

/-- **Vertex list below a bound.** A list $l$ of natural numbers has its entries below $b$ when
$x < b$ for every entry $x$ of $l$. -/
def VertsLt (b : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x < b

-- An edge list all of whose edges lie in a bounded list is bounded.
private theorem EdgesLt.of_mem {b : ℕ} {l l' : List (ℕ × ℕ)} (h : EdgesLt b l)
    (hs : ∀ e ∈ l', e ∈ l) : EdgesLt b l' := fun e he => h e (hs e he)

-- A vertex list all of whose entries lie in a bounded list is bounded.
private theorem VertsLt.of_mem {b : ℕ} {l l' : List ℕ} (h : VertsLt b l)
    (hs : ∀ x ∈ l', x ∈ l) : VertsLt b l' := fun x hx => h x (hs x hx)

/-! ### Lists -/

-- An entry read with `getD` is an entry of the list or the default.
theorem getD_mem_or {α : Type*} (l : List α) (i : ℕ) (d : α) :
    l.getD i d ∈ l ∨ l.getD i d = d := by
  by_cases h : i < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; exact List.getD_eq_default _ _ (by omega)

-- The other endpoint is an endpoint.
private theorem other_eq_or (x : ℕ) (e : ℕ × ℕ) : other x e = e.1 ∨ other x e = e.2 := by
  unfold other; split <;> simp

-- Dropping does not lengthen a list.
private theorem length_drop_le' {α : Type*} (i : ℕ) (l : List α) :
    (l.drop i).length ≤ l.length := by
  simp

/-! ### Basic operations -/

-- The first position is at most the length, and so is every accumulator of its fold.
theorem idxOf_bound (l : List ℕ) (y : ℕ) :
    idxOf l y ≤ l.length ∧
      ∀ k, ((List.range l.length).take k).foldl
        (fun r i => if decide (r = l.length) && decide (l.getD i 0 = y) then i else r)
        l.length ≤ l.length := by
  refine ⟨idxOf_le l y, fun k => ?_⟩
  refine List.foldlRecOn (motive := (· ≤ l.length)) _ _ (Nat.le_refl _)
    (fun r hr i hi => ?_)
  have hi' := List.mem_range.1 (List.mem_of_mem_take hi)
  split
  · exact hi'.le
  · exact hr

-- `dropTouch x M` is a sublist of `M`; its accumulator after `k` steps is
-- `dropTouch x (M.take k)`.
theorem dropTouch_bound (x : ℕ) (M : List (ℕ × ℕ)) :
    (dropTouch x M).Sublist M ∧ (dropTouch x M).length ≤ M.length := by
  rw [dropTouch_eq]
  exact ⟨List.filter_sublist, List.length_filter_le _ _⟩

/-! ### Search -/

-- The result of `extendTo` is empty or `x` followed by an entry of the table.
theorem extendTo_cases (E M : List (ℕ × ℕ)) (W : List (List ℕ)) (x : ℕ) (odd : Bool) :
    extendTo E M W x odd = [] ∨ ∃ w, (w ∈ W ∨ w = []) ∧ extendTo E M W x odd = x :: w := by
  unfold extendTo
  refine List.foldlRecOn (motive := fun acc => acc = [] ∨ ∃ w, (w ∈ W ∨ w = []) ∧ acc = x :: w)
    _ _ (Or.inl rfl) (fun acc h e _ => ?_)
  split_ifs <;> first | exact Or.inr ⟨_, getD_mem_or _ _ _, rfl⟩ | exact h

-- One extension adds one vertex below `b` to a walk of the table.
private theorem extendTo_bound {E M : List (ℕ × ℕ)} {W : List (List ℕ)} {x : ℕ} {odd : Bool}
    {L b : ℕ} (hW : ∀ w ∈ W, w.length ≤ L ∧ VertsLt b w) (hx : x < b) :
    (extendTo E M W x odd).length ≤ L + 1 ∧ VertsLt b (extendTo E M W x odd) := by
  rcases extendTo_cases E M W x odd with h | ⟨w, hw, h⟩
  · rw [h]; exact ⟨Nat.zero_le _, fun _ hy => absurd hy List.not_mem_nil⟩
  · rw [h]
    have hw' : w.length ≤ L ∧ VertsLt b w := by
      rcases hw with hw | rfl
      · exact hW w hw
      · exact ⟨Nat.zero_le _, fun _ hy => absurd hy List.not_mem_nil⟩
    refine ⟨by simpa using hw'.1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hw'.2 y hy

-- The initial table: `2n` walks of at most one vertex below `n`.
private theorem bfsInit_bound (n : ℕ) (M : List (ℕ × ℕ)) :
    (bfsInit n M).length = 2 * n ∧ ∀ w ∈ bfsInit n M, w.length ≤ 1 ∧ VertsLt n w := by
  refine ⟨by simp [bfsInit], fun w hw => ?_⟩
  simp only [bfsInit, List.mem_map, List.mem_range] at hw
  obtain ⟨s, hs, rfl⟩ := hw
  split
  · refine ⟨by simp, fun y hy => ?_⟩
    rw [List.mem_singleton] at hy
    omega
  · exact ⟨Nat.zero_le _, fun _ hy => absurd hy List.not_mem_nil⟩

-- One round lengthens the walks of the table by at most one vertex below `n`.
private theorem bfsStep_bound {n : ℕ} {E M : List (ℕ × ℕ)} {W : List (List ℕ)} {L : ℕ}
    (hW : ∀ w ∈ W, w.length ≤ L ∧ VertsLt n w) :
    (bfsStep n E M W).length = 2 * n ∧ ∀ w ∈ bfsStep n E M W, w.length ≤ L + 1 ∧ VertsLt n w := by
  refine ⟨by simp [bfsStep], fun w hw => ?_⟩
  simp only [bfsStep, List.mem_map, List.mem_range] at hw
  obtain ⟨s, hs, rfl⟩ := hw
  split
  · exact extendTo_bound hW (by omega)
  · rcases getD_mem_or W s [] with h | h
    · exact ⟨(hW _ h).1.trans (Nat.le_succ _), (hW _ h).2⟩
    · rw [h]; exact ⟨Nat.zero_le _, fun _ hy => absurd hy List.not_mem_nil⟩

/-- **Size of the search table.** For a vertex count $n$, an edge list $E$ and a matching $M$
(arbitrary lists of pairs), after $k$ rounds of the alternating breadth-first search the table of
walks has $2n$ entries, one for each pair of a vertex below $n$ and a parity, and each entry is a
list of at most $k + 1$ vertices, all below $n$. -/
theorem bfs_iterate_bound (n : ℕ) (E M : List (ℕ × ℕ)) (k : ℕ) :
    ((bfsStep n E M)^[k] (bfsInit n M)).length = 2 * n ∧
      ∀ w ∈ (bfsStep n E M)^[k] (bfsInit n M), w.length ≤ k + 1 ∧ VertsLt n w := by
  induction k with
  | zero => exact bfsInit_bound n M
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact bfsStep_bound ih.2

-- The final table of the search.
private theorem bfs_bound (n : ℕ) (E M : List (ℕ × ℕ)) :
    (bfs n E M).length = 2 * n ∧ ∀ w ∈ bfs n E M, w.length ≤ n + 1 ∧ VertsLt n w :=
  bfs_iterate_bound n E M n

-- The picked walk is a walk of the table or empty.
private theorem pickWalk_bound {n : ℕ} {M : List (ℕ × ℕ)} {W : List (List ℕ)} {L b : ℕ}
    (hW : ∀ w ∈ W, w.length ≤ L ∧ VertsLt b w) :
    (pickWalk n M W).length ≤ L ∧ VertsLt b (pickWalk n M W) := by
  unfold pickWalk
  refine List.foldlRecOn (motive := fun acc : List ℕ => acc.length ≤ L ∧ VertsLt b acc) _ _
    ⟨Nat.zero_le _, fun _ hy => absurd hy List.not_mem_nil⟩ (fun acc h x _ => ?_)
  split
  · rcases getD_mem_or W (2 * x + 1) [] with h' | h'
    · exact hW _ h'
    · rw [h']; exact ⟨Nat.zero_le _, fun _ hy => absurd hy List.not_mem_nil⟩
  · exact h

-- The found walk has at most `n + 1` vertices below `n`.
private theorem findWalk_bound (n : ℕ) (E M : List (ℕ × ℕ)) :
    (findWalk n E M).length ≤ n + 1 ∧ VertsLt n (findWalk n E M) :=
  pickWalk_bound (bfs_bound n E M).2

/-! ### Loop erasure -/

-- One erasure step adds at most one vertex and keeps the position within the walk.
private theorem eraseStep_bound (st : List ℕ × ℕ × Bool) (y : ℕ) (h : st.2.1 ≤ st.1.length) :
    (eraseStep st y).1.length ≤ st.1.length + 1 ∧
      (∀ x ∈ (eraseStep st y).1, x = y ∨ x ∈ st.1) ∧
      (eraseStep st y).2.1 ≤ (eraseStep st y).1.length := by
  unfold eraseStep
  split
  · exact ⟨Nat.le_succ _, fun x hx => Or.inr hx, h⟩
  · split
    · refine ⟨by simp, fun x hx => List.mem_cons.1 hx, Nat.zero_le _⟩
    · split
      · exact ⟨(length_drop_le' _ _).trans (Nat.le_succ _),
          fun x hx => Or.inr (List.mem_of_mem_drop hx), Nat.zero_le _⟩
      · exact ⟨Nat.le_succ _, fun x hx => Or.inr hx, (idxOf_bound _ _).1⟩

-- Folding `eraseStep` from any state.
private theorem foldl_eraseStep_bound :
    ∀ (w : List ℕ) (st : List ℕ × ℕ × Bool), st.2.1 ≤ st.1.length →
      (w.foldl eraseStep st).1.length ≤ st.1.length + w.length ∧
        (∀ x ∈ (w.foldl eraseStep st).1, x ∈ w ∨ x ∈ st.1) ∧
        (w.foldl eraseStep st).2.1 ≤ (w.foldl eraseStep st).1.length
  | [], st, h => ⟨by simp, fun x hx => Or.inr hx, h⟩
  | y :: w, st, h => by
      obtain ⟨h1, h2, h3⟩ := eraseStep_bound st y h
      obtain ⟨g1, g2, g3⟩ := foldl_eraseStep_bound w (eraseStep st y) h3
      rw [List.foldl_cons]
      refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_, g3⟩
      rcases g2 x hx with hx | hx
      · exact Or.inl (List.mem_cons_of_mem _ hx)
      · rcases h2 x hx with rfl | hx
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hx

-- Every state `eraseLoops (w.take k)` of loop erasure keeps a walk of at most `|w|` vertices of
-- `w` and a position within it.
theorem eraseLoops_bound (w : List ℕ) (k : ℕ) :
    (eraseLoops (w.take k)).1.length ≤ w.length ∧
      (∀ x ∈ (eraseLoops (w.take k)).1, x ∈ w) ∧
      (eraseLoops (w.take k)).2.1 ≤ (eraseLoops (w.take k)).1.length := by
  obtain ⟨h1, h2, h3⟩ := foldl_eraseStep_bound (w.take k) ([], 0, false) le_rfl
  refine ⟨?_, fun x hx => ?_, h3⟩
  · have := List.length_take_le' k w
    simp only [List.length_nil, Nat.zero_add] at h1
    exact h1.trans this
  · rcases h2 x hx with hx | hx
    · exact List.mem_of_mem_take hx
    · exact absurd hx List.not_mem_nil

/-! ### Flipping, shrinking and expanding -/

-- `flipPath P M` has at most `|M| + |P| / 2` edges, each in `M` or with both ends in `P`, and
-- every accumulator of its fold is a sublist of `M`.
theorem flipPath_bound (P : List ℕ) (M : List (ℕ × ℕ)) :
    (flipPath P M).length ≤ M.length + P.length / 2 ∧
      (∀ e ∈ flipPath P M, e ∈ M ∨ (e.1 ∈ P ∧ e.2 ∈ P)) ∧
      ∀ k, ((M.take k).foldl
        (fun acc e => if memV P e.1 || memV P e.2 then acc else acc ++ [e]) []).Sublist M := by
  refine ⟨?_, fun e he => ?_, fun k => ?_⟩
  · rw [flipPath_eq, List.length_append, length_pairsOf]
    have := List.length_filter_le (fun e : ℕ × ℕ => !(memV P e.1 || memV P e.2)) M
    omega
  · rcases mem_flipPath.1 he with ⟨he, -⟩ | he
    · exact Or.inl he
    · exact Or.inr (mem_of_mem_pairsOf he)
  · have h : (M.take k).foldl
        (fun acc e => if memV P e.1 || memV P e.2 then acc else acc ++ [e]) [] ++ pairsOf P =
        (M.take k).filter (fun e => !(memV P e.1 || memV P e.2)) ++ pairsOf P :=
      flipPath_eq P (M.take k)
    rw [List.append_cancel_right h]
    exact List.filter_sublist.trans (List.take_sublist k M)

-- A flip keeps a vertex bound.
private theorem edgesLt_flipPath {b : ℕ} {P : List ℕ} {M : List (ℕ × ℕ)} (hM : EdgesLt b M)
    (hP : VertsLt b P) : EdgesLt b (flipPath P M) := fun e he => by
  rcases (flipPath_bound P M).2.1 e he with he | ⟨h1, h2⟩
  · exact hM e he
  · exact ⟨hP _ h1, hP _ h2⟩

-- Renaming into a cycle gives the vertex itself or an entry of the cycle.
private theorem contractV_bound (C : List ℕ) (v : ℕ) :
    (contractV C v = v ∨ contractV C v ∈ C) ∧ ∀ b, v < b → VertsLt b C → contractV C v < b := by
  have h : contractV C v = v ∨ contractV C v ∈ C := by
    unfold contractV
    split
    · rename_i h
      have hv : v ∈ C := memV_eq_true.1 h
      have hpos := List.length_pos_of_mem hv
      rw [List.getD_eq_getElem _ _ hpos]
      exact Or.inr (List.getElem_mem hpos)
    · exact Or.inl rfl
  refine ⟨h, fun b hv hC => ?_⟩
  rcases h with h | h
  · rw [h]; exact hv
  · exact hC _ h

-- `contract C E` has at most `|E|` edges, each a renamed edge of `E`, and keeps vertex bounds;
-- its accumulator after `k` steps is `contract C (E.take k)`.
theorem contract_bound (C : List ℕ) (E : List (ℕ × ℕ)) :
    (contract C E).length ≤ E.length ∧
      (∀ e ∈ contract C E, ∃ f ∈ E, e = (contractV C f.1, contractV C f.2)) ∧
      ∀ b, EdgesLt b E → VertsLt b C → EdgesLt b (contract C E) := by
  have hmem : ∀ e ∈ contract C E, ∃ f ∈ E, e = (contractV C f.1, contractV C f.2) := by
    intro e he
    obtain ⟨f, hf, -, rfl⟩ := mem_contract.1 he
    exact ⟨f, hf, rfl⟩
  refine ⟨?_, hmem, fun b hE hC e he => ?_⟩
  · rw [contract_eq, List.length_map]; exact List.length_filter_le _ _
  · obtain ⟨f, hf, rfl⟩ := hmem e he
    have hv : ∀ v, v < b → contractV C v < b := fun v hv => (contractV_bound C v).2 b hv hC
    exact ⟨hv _ (hE f hf).1, hv _ (hE f hf).2⟩

-- `partnerOf x N` is `x` or an endpoint of an edge of `N`, hence keeps vertex bounds; its
-- accumulator after `k` steps is `partnerOf x (N.take k)`.
theorem partnerOf_bound (x : ℕ) (N : List (ℕ × ℕ)) :
    (partnerOf x N = x ∨ ∃ e ∈ N, partnerOf x N = e.1 ∨ partnerOf x N = e.2) ∧
      ∀ b, x < b → EdgesLt b N → partnerOf x N < b := by
  have h : partnerOf x N = x ∨ ∃ e ∈ N, partnerOf x N = e.1 ∨ partnerOf x N = e.2 := by
    unfold partnerOf
    refine List.foldlRecOn (motive := fun r => r = x ∨ ∃ e ∈ N, r = e.1 ∨ r = e.2) _ _
      (Or.inl rfl) (fun r h e he => ?_)
    split
    · exact Or.inr ⟨e, he, other_eq_or x e⟩
    · exact h
  refine ⟨h, fun b hx hN => ?_⟩
  rcases h with h | ⟨e, he, h | h⟩ <;> rw [h]
  · exact hx
  · exact (hN e he).1
  · exact (hN e he).2

-- `entryOf E C y` is `y` or an entry of `C`, hence keeps vertex bounds; its accumulator after
-- `k` steps is `entryOf (E.take k) C y`.
theorem entryOf_bound (E : List (ℕ × ℕ)) (C : List ℕ) (y : ℕ) :
    (entryOf E C y = y ∨ entryOf E C y ∈ C) ∧ ∀ b, y < b → VertsLt b C → entryOf E C y < b := by
  have h : entryOf E C y = y ∨ entryOf E C y ∈ C := by
    unfold entryOf
    refine List.foldlRecOn (motive := fun r => r = y ∨ r ∈ C) _ _ (Or.inl rfl)
      (fun r h e _ => ?_)
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact Or.inr (memV_eq_true.1 hc.2)
    · exact h
  refine ⟨h, fun b hy hC => ?_⟩
  rcases h with h | h
  · rw [h]; exact hy
  · exact hC _ h

-- A rotation of a cycle is a rearrangement of it.
private theorem rotateTo_bound (C : List ℕ) (j : ℕ) :
    (rotateTo C j).length = C.length ∧ ∀ x ∈ rotateTo C j, x ∈ C := by
  refine ⟨by simp only [rotateTo, List.length_append, List.length_drop, List.length_take]; omega,
    fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_of_mem_drop hx
  · exact List.mem_of_mem_take hx

-- An expansion adds at most `1 + |C| / 2` edges, each `(u, y)` or with both ends in `C`.
private theorem expandWith_bound (C : List ℕ) (N : List (ℕ × ℕ)) (y u : ℕ) :
    (expandWith C N y u).length ≤ N.length + 1 + C.length / 2 ∧
      ∀ e ∈ expandWith C N y u,
        e ∈ N ∨ (e = (u, y) ∧ y ≠ C.getD 0 0) ∨ (e.1 ∈ C ∧ e.2 ∈ C) := by
  have hrot := rotateTo_bound C (if decide (y = C.getD 0 0) then 0 else idxOf C u)
  have hd := dropTouch_bound (C.getD 0 0) N
  refine ⟨?_, fun e he => ?_⟩
  · unfold expandWith
    rw [List.length_append, List.length_append, length_pairsOf, List.length_drop, hrot.1]
    have h1 := hd.2
    have h2 : (if decide (y = C.getD 0 0) then ([] : List (ℕ × ℕ)) else [(u, y)]).length ≤ 1 := by
      split <;> simp
    omega
  · unfold expandWith at he
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact Or.inl (hd.1.subset he)
      · split at he
        · exact absurd he List.not_mem_nil
        · rename_i hy
          rw [List.mem_singleton] at he
          exact Or.inr (Or.inl ⟨he, by simpa using hy⟩)
    · obtain ⟨h1, h2⟩ := mem_of_mem_pairsOf he
      exact Or.inr (Or.inr ⟨hrot.2 _ (List.mem_of_mem_drop h1),
        hrot.2 _ (List.mem_of_mem_drop h2)⟩)

-- An expansion keeps vertex bounds.
private theorem expand_bound (E : List (ℕ × ℕ)) (C : List ℕ) (N : List (ℕ × ℕ)) :
    (expand E C N).length ≤ N.length + 1 + C.length / 2 ∧
      ∀ b, EdgesLt b N → VertsLt b C → EdgesLt b (expand E C N) := by
  refine ⟨(expandWith_bound _ _ _ _).1, fun b hN hC e he => ?_⟩
  rcases (expandWith_bound _ _ _ _).2 e he with he | ⟨rfl, hy⟩ | ⟨h1, h2⟩
  · exact hN e he
  · have hyb : partnerOf (C.getD 0 0) N < b := by
      rcases (partnerOf_bound (C.getD 0 0) N).1 with h | ⟨f, hf, h⟩
      · exact absurd h hy
      · rcases h with h | h <;> rw [h]
        · exact (hN f hf).1
        · exact (hN f hf).2
    exact ⟨(entryOf_bound E C _).2 b hyb hC, hyb⟩
  · exact ⟨hC _ h1, hC _ h2⟩

/-! ### One augmentation -/

/-- **Size bounds on a state of the shrinking phase.** A state $(E, M, S, z)$ of the shrinking
phase of one augmentation (the current edge list $E$, the current matching $M$, the stack $S$ of
pairs of an edge list and a cycle, and the status $z$) satisfies the bounds $(n, m, a, s)$ when
$E$ has at most $m$ edges and $M$ at most $a$ edges, all with both endpoints below $n$; $S$ has at
most $s$ entries, each an edge list of at most $m$ edges with endpoints below $n$ together with a
cycle of at most $n + 1$ vertices below $n$; and $z \le 2$. -/
def DescendBound (n m a s : ℕ) (st : DescendState) : Prop :=
  st.1.length ≤ m ∧ EdgesLt n st.1 ∧ st.2.1.length ≤ a ∧ EdgesLt n st.2.1 ∧
    st.2.2.1.length ≤ s ∧
    (∀ p ∈ st.2.2.1, p.1.length ≤ m ∧ EdgesLt n p.1 ∧ p.2.length ≤ n + 1 ∧ VertsLt n p.2) ∧
    st.2.2.2 ≤ 2

-- Bounds on a shrinking state are monotone in the matching and stack bounds.
private theorem DescendBound.mono {n m a a' s s' : ℕ} {st : DescendState}
    (h : DescendBound n m a s st) (ha : a ≤ a') (hs : s ≤ s') : DescendBound n m a' s' st :=
  ⟨h.1, h.2.1, h.2.2.1.trans ha, h.2.2.2.1, h.2.2.2.2.1.trans hs, h.2.2.2.2.2⟩

-- Building the bounds of a shrinking state from its components.
private theorem DescendBound.mk' {n m a s : ℕ} {E M : List (ℕ × ℕ)}
    {S : List (List (ℕ × ℕ) × List ℕ)} {z : ℕ} (h1 : E.length ≤ m) (h2 : EdgesLt n E)
    (h3 : M.length ≤ a) (h4 : EdgesLt n M) (h5 : S.length ≤ s)
    (h6 : ∀ p ∈ S, p.1.length ≤ m ∧ EdgesLt n p.1 ∧ p.2.length ≤ n + 1 ∧ VertsLt n p.2)
    (h7 : z ≤ 2) : DescendBound n m a s (E, M, S, z) :=
  ⟨h1, h2, h3, h4, h5, h6, h7⟩

-- One shrinking step adds at most `n + 1` edges to the matching and one entry to the stack.
private theorem descendStep_bound {n m a s : ℕ} {st : DescendState} (h : DescendBound n m a s st) :
    DescendBound n m (a + (n + 1)) (s + 1) (descendStep n st) := by
  obtain ⟨E, M, S, z⟩ := st
  obtain ⟨hE1, hE2, hM1, hM2, hS1, hS2, hz⟩ :
      E.length ≤ m ∧ EdgesLt n E ∧ M.length ≤ a ∧ EdgesLt n M ∧ S.length ≤ s ∧
        (∀ p ∈ S, p.1.length ≤ m ∧ EdgesLt n p.1 ∧ p.2.length ≤ n + 1 ∧ VertsLt n p.2) ∧
        z ≤ 2 := h
  unfold descendStep
  dsimp only
  split
  · obtain ⟨hw1, hw2⟩ := findWalk_bound n E M
    generalize findWalk n E M = w at hw1 hw2
    unfold onWalk
    split
    · exact DescendBound.mk' hE1 hE2 (by omega) hM2 (by omega) hS2 (by omega)
    · obtain ⟨hr1, hr2, hr3⟩ := eraseLoops_bound w w.length
      rw [List.take_length] at hr1 hr2 hr3
      generalize eraseLoops w = r at hr1 hr2 hr3
      obtain ⟨acc, d, stop⟩ := r
      dsimp only at hr1 hr2 hr3
      have hacc : VertsLt n acc := VertsLt.of_mem hw2 hr2
      have hal : acc.length ≤ n + 1 := hr1.trans hw1
      unfold onErased
      dsimp only
      split
      · -- a flower: flip the stem and shrink the cycle
        unfold shrinkFlower
        dsimp only
        have hC : VertsLt n (acc.take (d + 1)).reverse :=
          VertsLt.of_mem hacc (fun x hx => List.mem_of_mem_take (List.mem_reverse.1 hx))
        have hCl : (acc.take (d + 1)).reverse.length ≤ n + 1 := by
          rw [List.length_reverse]; exact (List.length_take_le' _ _).trans hal
        have hP : VertsLt n (acc.drop d).reverse :=
          VertsLt.of_mem hacc (fun x hx => List.mem_of_mem_drop (List.mem_reverse.1 hx))
        have hPl : (acc.drop d).reverse.length ≤ n + 1 := by
          rw [List.length_reverse]; exact (length_drop_le' _ _).trans hal
        have hF := (flipPath_bound (acc.drop d).reverse M).1
        have hCE := contract_bound (acc.take (d + 1)).reverse E
        have hCM := contract_bound (acc.take (d + 1)).reverse (flipPath (acc.drop d).reverse M)
        have hPl2 : (acc.drop d).reverse.length / 2 ≤ n + 1 := (Nat.div_le_self _ _).trans hPl
        refine DescendBound.mk' (hCE.1.trans hE1) (hCE.2.2 n hE2 hC) (by omega)
          (hCM.2.2 n (edgesLt_flipPath hM2 hP) hC) (by simp only [List.length_cons]; omega)
          (fun p hp => ?_) (Nat.zero_le _)
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨hE1, hE2, hCl, hC⟩
        · exact hS2 p hp
      · -- an augmenting path: flip it
        have hF := (flipPath_bound acc M).1
        have hal2 : acc.length / 2 ≤ n + 1 := (Nat.div_le_self _ _).trans hal
        exact DescendBound.mk' hE1 hE2 (by omega) (edgesLt_flipPath hM2 hacc) (by omega) hS2
          (by omega)
  · exact DescendBound.mk' hE1 hE2 (by omega) hM2 (by omega) hS2 hz

/-- **Size of the shrinking phase.** Let $E$ and $M$ be lists of pairs with all endpoints below
$n$. After $t$ steps of the shrinking phase of one augmentation, started from the edge list $E$,
the matching $M$, the empty stack and status $0$, the state satisfies the bounds
$(n, |E|, |M| + t (n + 1), t)$ of `DescendBound`: the edge list never grows, the matching gains at
most $n + 1$ edges per step and the stack at most one entry per step. -/
theorem descend_iterate_bound {n : ℕ} {E M : List (ℕ × ℕ)} (hE : EdgesLt n E) (hM : EdgesLt n M)
    (t : ℕ) :
    DescendBound n E.length (M.length + t * (n + 1)) t ((descendStep n)^[t] (E, M, [], 0)) := by
  induction t with
  | zero =>
    exact ⟨le_rfl, hE, by simp, hM, le_rfl, fun _ hp => absurd hp List.not_mem_nil, by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := descendStep_bound ih
    rwa [Nat.add_one_mul, ← Nat.add_assoc]

/-- **Size bounds on a state of the expansion phase.** A state $(N, S)$ of the expansion phase of
one augmentation (the current matching $N$ and the stack $S$ of pairs of an edge list and a
cycle) satisfies the bounds $(n, m, a, s)$ when $N$ has at most $a$ edges, all with both
endpoints below $n$, and $S$ has at most $s$ entries, each an edge list of at most $m$ edges with
endpoints below $n$ together with a cycle of at most $n + 1$ vertices below $n$. -/
def AscendBound (n m a s : ℕ) (st : List (ℕ × ℕ) × List (List (ℕ × ℕ) × List ℕ)) : Prop :=
  st.1.length ≤ a ∧ EdgesLt n st.1 ∧ st.2.length ≤ s ∧
    ∀ p ∈ st.2, p.1.length ≤ m ∧ EdgesLt n p.1 ∧ p.2.length ≤ n + 1 ∧ VertsLt n p.2

-- Building the bounds of an expansion state from its components.
private theorem AscendBound.mk' {n m a s : ℕ} {N : List (ℕ × ℕ)}
    {S : List (List (ℕ × ℕ) × List ℕ)} (h1 : N.length ≤ a) (h2 : EdgesLt n N)
    (h3 : S.length ≤ s)
    (h4 : ∀ p ∈ S, p.1.length ≤ m ∧ EdgesLt n p.1 ∧ p.2.length ≤ n + 1 ∧ VertsLt n p.2) :
    AscendBound n m a s (N, S) :=
  ⟨h1, h2, h3, h4⟩

-- One expansion step adds at most `n + 2` edges to the matching and pops the stack.
private theorem ascendStep_bound {n m a s : ℕ} {st : List (ℕ × ℕ) × List (List (ℕ × ℕ) × List ℕ)}
    (h : AscendBound n m a s st) : AscendBound n m (a + (n + 2)) s (ascendStep st) := by
  obtain ⟨N, S⟩ := st
  obtain ⟨hN1, hN2, hS1, hS2⟩ : N.length ≤ a ∧ EdgesLt n N ∧ S.length ≤ s ∧
      ∀ p ∈ S, p.1.length ≤ m ∧ EdgesLt n p.1 ∧ p.2.length ≤ n + 1 ∧ VertsLt n p.2 := h
  unfold ascendStep
  dsimp only
  split
  · exact AscendBound.mk' (by omega) hN2 hS1 hS2
  · rename_i hne
    have hpos : 0 < S.length := by simp only [decide_eq_true_eq] at hne; omega
    have hp := hS2 (S.getD 0 ([], [])) (by
      rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos)
    have hx := expand_bound (S.getD 0 ([], [])).1 (S.getD 0 ([], [])).2 N
    have hx1 := hx.1
    have hC : (S.getD 0 ([], [])).2.length / 2 ≤ n + 1 := (Nat.div_le_self _ _).trans hp.2.2.1
    exact AscendBound.mk' (by omega) (hx.2 n hN2 hp.2.2.2) (by simp only [List.length_drop]; omega)
      (fun q hq => hS2 q (List.mem_of_mem_drop hq))

/-- **Size of the expansion phase.** If a state of the expansion phase satisfies the bounds
$(n, m, a, s)$ of `AscendBound`, then after $t$ further expansion steps it satisfies the bounds
$(n, m, a + t (n + 2), s)$: each expansion adds at most $n + 2$ edges to the matching and the
stack never grows. -/
theorem ascend_iterate_bound {n m a s : ℕ} {st : List (ℕ × ℕ) × List (List (ℕ × ℕ) × List ℕ)}
    (h : AscendBound n m a s st) (t : ℕ) :
    AscendBound n m (a + t * (n + 2)) s (ascendStep^[t] st) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := ascendStep_bound ih
    rwa [Nat.add_one_mul, ← Nat.add_assoc]

-- Iteration counts of the four loops: the search runs `n` rounds, one augmentation `|E| + 1`
-- shrinking steps and `|E| + 1` expansion steps, and the outer loop `n` augmentations.
theorem bfs_eq_iterate (n : ℕ) (E M : List (ℕ × ℕ)) :
    bfs n E M = (bfsStep n E M)^[n] (bfsInit n M) := rfl

-- One augmentation runs `|E| + 1` shrinking steps.
theorem improve_eq_iterate (n : ℕ) (E M : List (ℕ × ℕ)) :
    improve n E M = finishImprove E M ((descendStep n)^[E.length + 1] (E, M, [], 0)) := rfl

-- The expansion phase runs `|E| + 1` expansion steps.
theorem finishImprove_eq_iterate (E M : List (ℕ × ℕ)) (d : DescendState) :
    finishImprove E M d =
      if decide (d.2.2.2 = 1) then (true, (ascendStep^[E.length + 1] (d.2.1, d.2.2.1)).1)
      else (false, M) := rfl

-- The outer loop runs `n` augmentations from the empty matching.
theorem maxMatching_eq_iterate (n : ℕ) (E : List (ℕ × ℕ)) :
    maxMatching n E = (outerStep n E)^[n] [] := rfl

/-- **Size of one augmentation.** Let $E$ and $M$ be lists of pairs with all endpoints below $n$,
and let $m = |E|$. One augmentation from $M$ runs $m + 1$ shrinking steps and then up to $m + 1$
expansion steps. After $t$ expansion steps, the state satisfies the bounds
$(n, m, |M| + (m + 1)(n + 1) + t (n + 2), m + 1)$ of `AscendBound`, and the matching returned has
at most $|M| + 2 (m + 1)(n + 2)$ edges, all with endpoints below $n$. -/
theorem improve_bound {n : ℕ} {E M : List (ℕ × ℕ)} (hE : EdgesLt n E) (hM : EdgesLt n M) :
    (∀ t, AscendBound n E.length (M.length + (E.length + 1) * (n + 1) + t * (n + 2))
      (E.length + 1)
      (ascendStep^[t] (((descendStep n)^[E.length + 1] (E, M, [], 0)).2.1,
        ((descendStep n)^[E.length + 1] (E, M, [], 0)).2.2.1))) ∧
    (improve n E M).2.length ≤ M.length + 2 * (E.length + 1) * (n + 2) ∧
      EdgesLt n (improve n E M).2 := by
  have hd := descend_iterate_bound hE hM (E.length + 1)
  have ha : ∀ t, AscendBound n E.length (M.length + (E.length + 1) * (n + 1) + t * (n + 2))
      (E.length + 1)
      (ascendStep^[t] (((descendStep n)^[E.length + 1] (E, M, [], 0)).2.1,
        ((descendStep n)^[E.length + 1] (E, M, [], 0)).2.2.1)) := fun t =>
    ascend_iterate_bound ⟨hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1⟩ t
  refine ⟨ha, ?_⟩
  rw [improve_eq_iterate, finishImprove_eq_iterate]
  split
  · have h := ha (E.length + 1)
    refine ⟨h.1.trans ?_, h.2.1⟩
    have : (E.length + 1) * (n + 1) ≤ (E.length + 1) * (n + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · exact ⟨Nat.le_add_right _ _, hM⟩

/-! ### Maximum matching -/

-- One outer round adds at most `2 (|E| + 1)(n + 2)` edges and keeps vertex bounds.
theorem outerStep_bound {n : ℕ} {E M : List (ℕ × ℕ)} (hE : EdgesLt n E) (hM : EdgesLt n M) :
    (outerStep n E M).length ≤ M.length + 2 * (E.length + 1) * (n + 2) ∧
      EdgesLt n (outerStep n E M) := by
  have h := (improve_bound hE hM).2
  unfold outerStep keepBetter
  split
  · exact h
  · exact ⟨by omega, hM⟩

/-- **Size of the outer loop.** Let $E$ be a list of pairs with all endpoints below $n$. After $t$
rounds of the outer loop of the maximum-matching algorithm, started from the empty matching, the
matching has at most $2 t (|E| + 1)(n + 2)$ edges, all with endpoints below $n$. -/
theorem outer_iterate_bound {n : ℕ} {E : List (ℕ × ℕ)} (hE : EdgesLt n E) (t : ℕ) :
    ((outerStep n E)^[t] []).length ≤ t * (2 * (E.length + 1) * (n + 2)) ∧
      EdgesLt n ((outerStep n E)^[t] []) := by
  induction t with
  | zero => exact ⟨by simp, fun _ he => absurd he List.not_mem_nil⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h := outerStep_bound hE ih.2
    refine ⟨h.1.trans ?_, h.2⟩
    have ih1 := ih.1
    generalize 2 * (E.length + 1) * (n + 2) = X at ih1 ⊢
    rw [Nat.add_one_mul]
    omega

-- The matching `maxMatching n E`, after its `n` outer rounds, satisfies the outer-loop bound.
theorem maxMatching_bound {n : ℕ} {E : List (ℕ × ℕ)} (hE : EdgesLt n E) :
    (maxMatching n E).length ≤ n * (2 * (E.length + 1) * (n + 2)) ∧
      EdgesLt n (maxMatching n E) :=
  outer_iterate_bound hE n

/-! ### Renumbering -/

-- Adding a vertex adds at most one entry.
private theorem addV_bound (l : List ℕ) (x : ℕ) :
    (addV l x).length ≤ l.length + 1 ∧ ∀ y, y ∈ addV l x ↔ y ∈ l ∨ y = x := by
  unfold addV
  split
  · rename_i h
    have hx : x ∈ l := memV_eq_true.1 h
    refine ⟨Nat.le_succ _, fun y => ⟨Or.inl, ?_⟩⟩
    rintro (hy | rfl)
    · exact hy
    · exact hx
  · exact ⟨by simp, fun y => by simp⟩

-- Folding the body of `vertexList` from any accumulator.
private theorem foldl_addV_bound :
    ∀ (E : List (ℕ × ℕ)) (acc : List ℕ),
      (E.foldl (fun acc e => addV (addV acc e.1) e.2) acc).length ≤ acc.length + 2 * E.length ∧
        ∀ y, y ∈ E.foldl (fun acc e => addV (addV acc e.1) e.2) acc ↔
          y ∈ acc ∨ ∃ e ∈ E, y = e.1 ∨ y = e.2
  | [], acc => ⟨by simp, fun y => by simp⟩
  | e :: E, acc => by
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := foldl_addV_bound E (addV (addV acc e.1) e.2)
      obtain ⟨a1, a2⟩ := addV_bound acc e.1
      obtain ⟨b1, b2⟩ := addV_bound (addV acc e.1) e.2
      refine ⟨by simp only [List.length_cons]; omega, fun y => ?_⟩
      rw [h2, b2, a2]
      constructor
      · rintro (((hy | hy) | hy) | ⟨f, hf, hy⟩)
        · exact Or.inl hy
        · exact Or.inr ⟨e, List.mem_cons_self, Or.inl hy⟩
        · exact Or.inr ⟨e, List.mem_cons_self, Or.inr hy⟩
        · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hy⟩
      · rintro (hy | ⟨f, hf, hy⟩)
        · exact Or.inl (Or.inl (Or.inl hy))
        · rcases List.mem_cons.1 hf with rfl | hf
          · rcases hy with hy | hy
            · exact Or.inl (Or.inl (Or.inr hy))
            · exact Or.inl (Or.inr hy)
          · exact Or.inr ⟨f, hf, hy⟩

-- `vertexList E` lists the endpoints of `E`, at most `2 |E|` of them, and so does every
-- accumulator `vertexList (E.take k)`.
theorem vertexList_bound (E : List (ℕ × ℕ)) :
    (vertexList E).length ≤ 2 * E.length ∧
      (∀ x, x ∈ vertexList E ↔ ∃ e ∈ E, x = e.1 ∨ x = e.2) ∧
      ∀ k, (vertexList (E.take k)).length ≤ 2 * E.length ∧
        ∀ x ∈ vertexList (E.take k), ∃ e ∈ E, x = e.1 ∨ x = e.2 := by
  have h := fun l : List (ℕ × ℕ) => foldl_addV_bound l []
  refine ⟨?_, fun x => ?_, fun k => ⟨?_, ?_⟩⟩
  · have h1 := (h E).1
    simp only [List.length_nil, Nat.zero_add] at h1
    exact h1
  · have h2 := (h E).2 x
    simp only [List.not_mem_nil, false_or] at h2
    exact h2
  · have := (h (E.take k)).1
    have := List.length_take_le' k E
    simp only [List.length_nil, Nat.zero_add] at *
    unfold vertexList
    omega
  · intro x hx
    have := ((h (E.take k)).2 x).1 hx
    simp only [List.not_mem_nil, false_or] at this
    obtain ⟨e, he, hx⟩ := this
    exact ⟨e, List.mem_of_mem_take he, hx⟩

-- Relabelling keeps the number of edges and gives positions at most `|V|`.
private theorem relabel_bound (V : List ℕ) (E : List (ℕ × ℕ)) :
    (relabel V E).length = E.length ∧ ∀ e ∈ relabel V E, e.1 ≤ V.length ∧ e.2 ≤ V.length := by
  refine ⟨by simp [relabel], fun e he => ?_⟩
  simp only [relabel, List.mem_map] at he
  obtain ⟨f, _, rfl⟩ := he
  exact ⟨(idxOf_bound _ _).1, (idxOf_bound _ _).1⟩

-- The renumbered edge list: at most `2 |E|` vertices, `|E|` edges with endpoints below the
-- number of vertices.
theorem relabel_vertexList_bound (E : List (ℕ × ℕ)) :
    (vertexList E).length ≤ 2 * E.length ∧ (relabel (vertexList E) E).length = E.length ∧
      EdgesLt (vertexList E).length (relabel (vertexList E) E) := by
  refine ⟨(vertexList_bound E).1, (relabel_bound _ _).1, fun e he => ?_⟩
  simp only [relabel, List.mem_map] at he
  obtain ⟨f, hf, rfl⟩ := he
  exact ⟨(idxOf_lt_of_mem (((vertexList_bound E).2.1 _).2 ⟨f, hf, Or.inl rfl⟩)).1,
    (idxOf_lt_of_mem (((vertexList_bound E).2.1 _).2 ⟨f, hf, Or.inr rfl⟩)).1⟩

/-! ### Polynomial bounds on all states -/

/-- **Polynomial bounds on all states of the maximum-matching algorithm.** Let $E$ be a list of
$m$ pairs with all endpoints below $n$, where $n \le 2m$, and let $t \le n$. After $t$ outer
rounds the matching $M_t$ has at most $8 m (m + 1)^2$ edges, all with endpoints below $n$. In the
augmentation from $M_t$, every state reached within $m + 1$ shrinking steps and every state
reached within $m + 1$ expansion steps after them has edge lists of at most $m$ edges, a matching
of at most $12 (m + 1)^3$ edges and a stack of at most $m + 1$ entries, all with vertices below
$n$: the bounds $(n, m, 12 (m + 1)^3, m + 1)$ of `DescendBound` and of `AscendBound`. -/
theorem maxMatching_states_bound {n : ℕ} {E : List (ℕ × ℕ)} (hE : EdgesLt n E)
    (hn : n ≤ 2 * E.length) {t : ℕ} (ht : t ≤ n) :
    ((outerStep n E)^[t] []).length ≤ 8 * E.length * (E.length + 1) ^ 2 ∧
      EdgesLt n ((outerStep n E)^[t] []) ∧
      (∀ u ≤ E.length + 1, DescendBound n E.length (12 * (E.length + 1) ^ 3) (E.length + 1)
        ((descendStep n)^[u] (E, (outerStep n E)^[t] [], [], 0))) ∧
      ∀ u ≤ E.length + 1, AscendBound n E.length (12 * (E.length + 1) ^ 3) (E.length + 1)
        (ascendStep^[u]
          (((descendStep n)^[E.length + 1] (E, (outerStep n E)^[t] [], [], 0)).2.1,
            ((descendStep n)^[E.length + 1] (E, (outerStep n E)^[t] [], [], 0)).2.2.1)) := by
  obtain ⟨hM1, hM2⟩ := outer_iterate_bound hE t
  set m := E.length with hm
  set M := (outerStep n E)^[t] [] with hMdef
  have hML : M.length ≤ 8 * m * (m + 1) ^ 2 := by
    refine hM1.trans ?_
    have h1 : t * (2 * (m + 1) * (n + 2)) ≤ (2 * m) * (2 * (m + 1) * (2 * m + 2)) :=
      Nat.mul_le_mul (ht.trans hn) (Nat.mul_le_mul_left _ (by omega))
    nlinarith
  refine ⟨hML, hM2, fun u hu => ?_, fun u hu => ?_⟩
  · refine (descend_iterate_bound hE hM2 u).mono ?_ hu
    have h1 : u * (n + 1) ≤ (m + 1) * (2 * m + 1) := Nat.mul_le_mul hu (by omega)
    nlinarith
  · have h := ((improve_bound hE hM2).1 u)
    refine ⟨h.1.trans ?_, h.2.1, h.2.2.1, h.2.2.2⟩
    have h1 : u * (n + 2) ≤ (m + 1) * (2 * m + 2) := Nat.mul_le_mul hu (by omega)
    have h2 : (m + 1) * (n + 1) ≤ (m + 1) * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith

/-- **Polynomial bounds on all states of the matching decision procedure.** Let $E$ be a list of
$m$ pairs. Renumber its vertices by their positions in the list $V$ of its endpoints, which gives
$n' = |V|$ vertices and the relabelled list $E'$. Then $n' \le 2m$, and $E'$ has $m$ pairs with
endpoints below $n'$. In the computation of a maximum matching of $E'$, for every outer round
$t \le n'$ the matching has at most $8 m (m + 1)^2$ edges, and every state of the shrinking and
expansion phases of the following augmentation satisfies the bounds
$(n', m, 12 (m + 1)^3, m + 1)$ of `DescendBound` and of `AscendBound`. -/
theorem matchingAlgo_bound (E : List (ℕ × ℕ)) :
    (vertexList E).length ≤ 2 * E.length ∧ (relabel (vertexList E) E).length = E.length ∧
      EdgesLt (vertexList E).length (relabel (vertexList E) E) ∧
      ∀ t ≤ (vertexList E).length,
        ((outerStep (vertexList E).length (relabel (vertexList E) E))^[t] []).length ≤
            8 * E.length * (E.length + 1) ^ 2 ∧
          (∀ u ≤ E.length + 1,
            DescendBound (vertexList E).length E.length (12 * (E.length + 1) ^ 3) (E.length + 1)
              ((descendStep (vertexList E).length)^[u] (relabel (vertexList E) E,
                (outerStep (vertexList E).length (relabel (vertexList E) E))^[t] [], [], 0))) ∧
          ∀ u ≤ E.length + 1,
            AscendBound (vertexList E).length E.length (12 * (E.length + 1) ^ 3) (E.length + 1)
              (ascendStep^[u]
                (((descendStep (vertexList E).length)^[E.length + 1] (relabel (vertexList E) E,
                  (outerStep (vertexList E).length (relabel (vertexList E) E))^[t] [], [],
                    0)).2.1,
                  ((descendStep (vertexList E).length)^[E.length + 1] (relabel (vertexList E) E,
                    (outerStep (vertexList E).length (relabel (vertexList E) E))^[t] [], [],
                      0)).2.2.1)) := by
  obtain ⟨hV, hl, hE'⟩ := relabel_vertexList_bound E
  refine ⟨hV, hl, hE', fun t ht => ?_⟩
  have h := maxMatching_states_bound hE' (by rw [hl]; exact hV) ht
  rw [hl] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

end Cslib.Algorithms.Lean.Blossom
