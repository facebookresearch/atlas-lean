/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LinearArrangement
public import CSLibExt.Algorithms.Lean.Approximation.MaxCut
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.MinMax

/-!
# Minimum linear arrangement by subset dynamic programming

The state of a prefix is its vertex set. Its charge is the number of edges leaving it
in the original graph, including edges to vertices not yet placed. Appending the last
vertex of a prefix therefore adds a charge independent of which last vertex was chosen.
-/

@[expose] public section

namespace SimpleGraph.MinLA

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Edge cut of a layout prefix.** Count every edge with one endpoint in `S` and the
other outside it once, oriented from the inside to the outside for counting purposes.
Both the empty set and the whole vertex set have cut zero.

Source: Bentert, Fomin, Inamdar and Saurabh, [§1, p. 3](https://arxiv.org/pdf/2502.10909v1#page=3),
for the undirected prefix cuts of an optimal linear arrangement. -/
abbrev cutSize (S : Finset V) : ℕ :=
  Cslib.Algorithms.Lean.MaxCut.cutCount G (fun v => decide (v ∈ S))

private lemma cutSize_eq_sum (S : Finset V) :
    cutSize G S = ∑ u, ∑ v, if G.Adj u v ∧ u ∈ S ∧ v ∉ S then 1 else 0 := by
  let A := (univ ×ˢ univ).filter (fun q : V × V => G.Adj q.1 q.2 ∧ q.1 ∈ S ∧ q.2 ∉ S)
  have mem (x y : V) : (x, y) ∈ A ↔ G.Adj x y ∧ x ∈ S ∧ y ∉ S := by simp [A]
  have count : A.card = ∑ u, ∑ v, if G.Adj u v ∧ u ∈ S ∧ v ∉ S then 1 else 0 := by
    unfold A
    rw [Finset.card_filter, Finset.sum_product]
  rw [← count]
  unfold cutSize Cslib.Algorithms.Lean.MaxCut.cutCount
  symm
  apply Finset.card_bij (fun q _ => s(q.1, q.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨adj, hx, hy⟩ := (mem x y).mp h
    simp [adj, hx, hy]
  · rintro ⟨x,y⟩ h ⟨u,v⟩ k eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact ((mem _ _ |>.mp k).2.2 ((mem _ _ |>.mp h).2.1)).elim
  · rintro ⟨x,y⟩ h
    obtain ⟨adj, cut⟩ := mem_filter.mp h
    have a : G.Adj x y := mem_edgeFinset.mp adj
    by_cases hx : x ∈ S
    · have hy : y ∉ S := by intro hy; simp [hx, hy] at cut
      exact ⟨(x,y), (mem _ _).mpr ⟨a,hx,hy⟩, rfl⟩
    · have hy : y ∈ S := by by_contra hy; simp [hx, hy] at cut
      exact ⟨(y,x), (mem _ _).mpr ⟨a.symm,hy,hx⟩, Sym2.eq_swap⟩

/-- **The sum of prefix cuts is the linear arrangement cost.** A vertex order labels
vertices by positions from zero to `n−1`. Each edge contributes one to precisely the cuts
at positions between its earlier endpoint (inclusive) and its later endpoint (exclusive).

Source: Bentert et al., [§1, p. 3](https://arxiv.org/pdf/2502.10909v1#page=3), for the equality
between total stretch and total cut size. -/
theorem linearArrangementCost_eq_prefix_cuts {n : ℕ} (π : V ≃ Fin n) :
    G.linearArrangementCost π =
      ((∑ i ∈ range n, cutSize G (univ.filter (fun v => (π v).val ≤ i))) : ℕ) := by
  let term (u v : V) (i : ℕ) : ℤ := if G.Adj u v ∧ (π u).val ≤ i ∧ i < (π v).val then 1 else 0
  have edgeTerm (u v : V) :
      (if G.Adj u v ∧ π u < π v then |(π u : ℤ) - (π v : ℤ)| else 0) =
        ∑ i ∈ range n, term u v i := by
    have subset : (range n).filter (fun i => (π u).val ≤ i ∧ i < (π v).val) =
        Ico (π u).val (π v).val := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; have := (π v).isLt; omega
    by_cases adj : G.Adj u v
    · simp only [adj, true_and, term, Finset.sum_boole, subset, Nat.card_Ico]
      by_cases lt : π u < π v
      · have hl : (π u).val < (π v).val := lt
        rw [ite_eq_left lt, abs_of_nonpos (by omega)]; omega
      · rw [ite_eq_right lt]; have : ¬ (π u).val < (π v).val := lt; omega
    · simp [term, adj]
  unfold linearArrangementCost
  simp_rw [edgeTerm]
  calc
    _ = ∑ u, ∑ i ∈ range n, ∑ v, term u v i := by
      apply sum_congr rfl; intro u _; rw [sum_comm]
    _ = ∑ i ∈ range n, ∑ u, ∑ v, term u v i := sum_comm
    _ = _ := by simp [cutSize_eq_sum, term]

/-- **Cumulative cut cost of an ordered prefix.** Add the ambient graph cut of each
nonempty initial segment. The list can be partial; vertices outside its support still
contribute to those cuts.

Source: Bentert et al., [§1, p. 3](https://arxiv.org/pdf/2502.10909v1#page=3), for the
prefix-cut objective, restricted here to a partial ordering. -/
def prefixCost (l : List V) : ℕ := ∑ i ∈ range l.length, cutSize G (l.take (i+1)).toFinset

private theorem prefix_snoc (l : List V) (v : V) : prefixCost G (l ++ [v]) =
    prefixCost G l + cutSize G (insert v l.toFinset) := by
  simp only [prefixCost, List.length_append, List.length_singleton, sum_range_succ]
  congr 1
  · apply sum_congr rfl; intro i hi
    rw [List.take_append_of_le_length (by have := mem_range.mp hi; omega)]
  · rw [show l.length + 1 = (l ++ [v]).length by simp, List.take_length]; simp

private theorem prefix_ofFn {n : ℕ} (π : V ≃ Fin n) (i : ℕ) :
    ((List.ofFn π.symm).take (i+1)).toFinset = univ.filter (fun v => (π v).val ≤ i) := by
  ext v; simp only [List.mem_toFinset, mem_filter, mem_univ, true_and]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, val⟩
    simp only [List.length_take, List.length_ofFn] at hj
    simp only [List.getElem_take, List.getElem_ofFn] at val
    subst v; simp; omega
  · intro le
    refine ⟨(π v).val, ?_, ?_⟩
    · simp [List.length_take, List.length_ofFn, (π v).isLt, Nat.lt_succ_of_le le]
    · simp

/-- **List cost agrees with the existing graph objective.** Reading the vertices in
increasing order of their labels yields the sum of all edge lengths of that arrangement.

Source: Bentert et al., [§1, p. 3](https://arxiv.org/pdf/2502.10909v1#page=3), for the two
equivalent objectives. -/
theorem prefixCost_order {n : ℕ} (π : V ≃ Fin n) :
    (prefixCost G (List.ofFn π.symm) : ℤ) = G.linearArrangementCost π := by
  rw [linearArrangementCost_eq_prefix_cuts]; simp [prefixCost, prefix_ofFn]

-- Rows store a cost and an attaining order. The association list is a materialized
-- cardinality layer: predecessor lookups do not recursively recompute subproblems.
/-- **A subset solution row.**
A pair of a natural number and a vertex list. In a valid solution row, the list realizes
the reported cost; the pair type itself does not enforce this invariant.

Source: Ambainis et al., [§3.2, p. 8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
subset dynamic program; this is its representation here. -/
abbrev Row (V : Type*) := ℕ × List V
/-- **A cardinality layer.**
An association list keyed by vertex subsets. Valid layers produced by the dynamic program
store a cost and an attaining order for each covered key.

Source: Ambainis et al., [§3.2, p. 8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
subset dynamic program; this is its representation here. -/
abbrev Table (V : Type*) := List (Finset V × Row V)

/-- **Look up a subset solution.**
Return the first matching row, or $(0,[])$ if the key is absent. This default does not
represent a solution to a missing nonempty subset.

Source: Ambainis et al., [§3.2, p. 8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
subset dynamic program; this is its representation here. -/
def readRow (S : Finset V) : Table V → Row V
  | [] => (0, [])
  | (A, r) :: rs => if A = S then r else readRow S rs

omit [Fintype V] in
private theorem read_mapped {S : Finset V} (sets : List (Finset V)) (f : Finset V → Row V)
    (hs : S ∈ sets) : readRow S (sets.map fun A => (A, f A)) = f S := by
  induction sets with
  | nil => simp at hs
  | cons A rest ih =>
    by_cases eq : A = S
    · subst A; simp [readRow]
    · have : S ∈ rest := (List.mem_cons.mp hs).resolve_left (Ne.symm eq)
      simp [readRow, eq, ih this]

/-- **Enumerate the subset keys.**
Take the support of each sublist of the vertex enumeration.

Source: Ambainis et al., [§3.2, p. 8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
subset dynamic program; this is its representation here. -/
def masks (vertices : List V) : List (Finset V) := vertices.sublists.map List.toFinset

omit [Fintype V] in
private theorem in_masks {vertices : List V} {S : Finset V} (h : S ⊆ vertices.toFinset) :
    S ∈ masks vertices := by
  apply List.mem_map.mpr
  refine ⟨vertices.filter (fun v => decide (v ∈ S)),
    List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
  ext v; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hv => ⟨List.mem_toFinset.mp (h hv), hv⟩⟩


omit [Fintype V] in
/-- **Every vertex subset is enumerated exactly once for a repetition-free input.** The
mask list has length `2^n`, has no duplicates, and its set of entries is the full powerset
of the input vertices. This is a state-count statement, not a bound on lookup time.

Source: Ambainis et al., [§3.2, pp. 7–8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
subset state space. The enumeration invariant is proved here. -/
theorem masks_spec (vertices : List V) (nd : vertices.Nodup) :
    (masks vertices).length = 2 ^ vertices.length ∧ (masks vertices).Nodup ∧
      (masks vertices).toFinset = vertices.toFinset.powerset := by
  have len : (masks vertices).length = 2 ^ vertices.length := by simp [masks]
  have cover : (masks vertices).toFinset = vertices.toFinset.powerset := by
    ext S; simp only [List.mem_toFinset, mem_powerset]
    constructor
    · intro h; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      intro x hx
      exact List.mem_toFinset.mpr ((List.mem_sublists.mp hl).subset (List.mem_toFinset.mp hx))
    · exact in_masks
  refine ⟨len, ?_, cover⟩
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (masks vertices).toFinset.card = (masks vertices).length
  rw [len, cover, card_powerset, List.toFinset_card_of_nodup nd]

/-- **Select the last vertex of a prefix.**
Choose a least-cost predecessor in enumeration order, then append the selected vertex.

Source: Ambainis et al., [§3.2, p. 8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
subset dynamic program; this is its representation here. -/
def step (vertices : List V) (prev : Finset V → Row V) (S : Finset V) : Row V :=
  let candidates := vertices.filter (fun v => decide (v ∈ S))
  match candidates.argmin (fun v => (prev (S.erase v)).1) with
  | none => (0, [])
  | some v => let r := prev (S.erase v); (cutSize G S + r.1, r.2 ++ [v])

private theorem step_last {vertices : List V} {S : Finset V} (incl : S ⊆ vertices.toFinset)
    (hs : S.Nonempty) (prev : Finset V → Row V) :
    ∃ v ∈ S, (∀ a ∈ S, (prev (S.erase v)).1 ≤ (prev (S.erase a)).1) ∧
      step G vertices prev S =
        (cutSize G S + (prev (S.erase v)).1, (prev (S.erase v)).2 ++ [v]) := by
  let candidates := vertices.filter (fun v => decide (v ∈ S))
  have mem (v) : v ∈ candidates ↔ v ∈ S := by
    simp only [candidates, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hv => ⟨List.mem_toFinset.mp (incl hv), hv⟩⟩
  cases eq : candidates.argmin (fun v => (prev (S.erase v)).1) with
  | none =>
    obtain ⟨z,hz⟩ := hs
    have h := (mem z).mpr hz; rw [List.argmin_eq_none.mp eq] at h; simp at h
  | some v =>
    have chosen : v ∈ candidates.argmin (fun v => (prev (S.erase v)).1) := by rw [eq]; rfl
    refine ⟨v, (mem _).mp (List.argmin_mem chosen),
      fun a ha => List.le_of_mem_argmin (f := fun t => (prev (S.erase t)).1)
        ((mem a).mpr ha) chosen, ?_⟩
    unfold step; dsimp only; rw [show (vertices.filter _) = candidates from rfl, eq]

/-- **Materialize the subset table by cardinality.**
Compute the preceding layer once. Rows of the new layer read only that saved table.
The optimality proof uses the subset keys from `masks vertices`; supplying arbitrary
keys can omit predecessors and thus invalidate the reconstructed orders.

Source: Ambainis et al., [§3.2, p. 8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
subset dynamic program; this is its representation here. -/
def layers (vertices : List V) (sets : List (Finset V)) : ℕ → Table V
  | 0 => [(∅, (0, []))]
  | m + 1 =>
    let prev := layers vertices sets m
    (sets.filter (fun S => S.card == m + 1)).map
      (fun S => (S, step G vertices (fun A => readRow A prev) S))

/-- **Subset dynamic program with an attaining order.** Use a vertex enumeration to list
candidate subsets and break ties. The empty row is `(0, [])`. For nonempty `S`, consult
the preceding cardinality layer for each `S.erase v`, append a minimizing `v` to that
row's order and add the ambient cut of `S`. The result is specified for subsets of the
enumeration; extra repeated entries in the enumeration do not affect correctness.

Source: Ambainis et al., [§3.2, pp. 7–8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
classical Bellman recurrence on subsets, including optimal linear arrangement. -/
def solvePrefix (vertices : List V) (S : Finset V) : ℕ × List V :=
  readRow S (layers G vertices (masks vertices) S.card)

private def Optimal (S : Finset V) (r : Row V) : Prop :=
  r.2.Nodup ∧ r.2.toFinset = S ∧ prefixCost G r.2 = r.1 ∧
    ∀ l : List V, l.Nodup → l.toFinset = S → r.1 ≤ prefixCost G l

private theorem step_optimal {vertices : List V} {S : Finset V} (incl : S ⊆ vertices.toFinset)
    (hs : S.Nonempty) (prev : Finset V → Row V)
    (valid : ∀ a ∈ S, Optimal G (S.erase a) (prev (S.erase a))) :
    Optimal G S (step G vertices prev S) := by
  obtain ⟨v, hv, best, rule⟩ := step_last G incl hs prev
  obtain ⟨nd, support, cost, _⟩ := valid v hv
  rw [rule]; unfold Optimal; dsimp only
  have fresh : v ∉ (prev (S.erase v)).2 := by
    intro h; have bad := List.mem_toFinset.mpr h
    rw [support] at bad; exact Finset.notMem_erase _ _ bad
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_append, nd, List.nodup_singleton, List.mem_singleton,
      forall_eq, true_and]
    exact fun a h e => fresh (e ▸ h)
  · simp [support, Finset.insert_erase hv]
  · rw [prefix_snoc, support, Finset.insert_erase hv, cost, Nat.add_comm]
  · intro l nod sup; cases l using List.reverseRecOn with
    | nil => simp only [List.toFinset_nil] at sup; exact (hs.ne_empty sup.symm).elim
    | append_singleton l a =>
      have nl := (List.nodup_append.mp nod).1
      have na : a ∉ l := fun h => (List.nodup_append.mp nod).2.2 _ h _ (by simp) rfl
      have eq : insert a l.toFinset = S := by simpa using sup
      have ha : a ∈ S := eq ▸ Finset.mem_insert_self ..
      have del : l.toFinset = S.erase a := by rw [← eq, Finset.erase_insert (by simpa using na)]
      have lower := (valid a ha).2.2.2 l nl del
      have opt := best a ha; rw [prefix_snoc, eq]; omega

private theorem layer_optimal (vertices : List V) (m : ℕ) (S : Finset V)
    (incl : S ⊆ vertices.toFinset) (sz : S.card = m) :
    Optimal G S (readRow S (layers G vertices (masks vertices) m)) := by
  induction m generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp sz
    simp [layers, readRow, Optimal, prefixCost]
  | succ m ih =>
    have ih' (v) (hv : v ∈ S) := ih (S.erase v) ((Finset.erase_subset ..).trans incl)
      (by rw [Finset.card_erase_of_mem hv, sz]; omega)
    have hs : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [layers, read_mapped _ _ (List.mem_filter.mpr ⟨in_masks incl, by simp [sz]⟩)]
    exact step_optimal G incl hs _ ih'

/-- **Exact optimum at each covered subset, with reconstruction.** Suppose the supplied
vertex list contains every member of $S$. Then the returned list uses each member of $S$
exactly once and has the reported cost, which is least among all orders of $S$.
All cuts are measured in the entire graph, not the subgraph induced by $S$.

Source: Ambainis et al., [§3.2, p. 8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
classical subset recurrence. The reconstruction invariant is proved here. -/
theorem solvePrefix_spec (vertices : List V) (S : Finset V) (incl : S ⊆ vertices.toFinset) :
    let r := solvePrefix G vertices S
    r.2.Nodup ∧ r.2.toFinset = S ∧ prefixCost G r.2 = r.1 ∧
      ∀ l : List V, l.Nodup → l.toFinset = S → r.1 ≤ prefixCost G l :=
  layer_optimal G vertices S.card S incl rfl

/-- **Bellman equation for minimum linear arrangement.** The empty subset costs zero.
For every nonempty covered subset, the returned cost is its cut plus the least predecessor
cost over all possible last vertices. A minimizing predecessor always exists.

Source: Ambainis et al., [§3.2, p. 8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
sum version of the subset recurrence. -/
theorem solvePrefix_bellman (vertices : List V) : (solvePrefix G vertices ∅).1 = 0 ∧
    ∀ S ⊆ vertices.toFinset, S.Nonempty →
      IsLeast {w : ℕ | ∃ v ∈ S, w = cutSize G S + (solvePrefix G vertices (S.erase v)).1}
        (solvePrefix G vertices S).1 := by
  refine ⟨by simp [solvePrefix, layers, readRow], ?_⟩
  intro S incl hs
  obtain ⟨m, sz⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hs)
  let prev := fun A : Finset V => readRow A (layers G vertices (masks vertices) m)
  have pred (v) (hv : v ∈ S) : solvePrefix G vertices (S.erase v) = prev (S.erase v) := by
    simp [solvePrefix, prev, Finset.card_erase_of_mem hv, sz]
  obtain ⟨v, hv, best, act⟩ := step_last G incl hs prev
  have val : solvePrefix G vertices S = step G vertices prev S := by
    unfold solvePrefix
    rw [sz, layers, read_mapped _ _ (List.mem_filter.mpr ⟨in_masks incl, by simp [sz]⟩)]
  rw [val, act]; refine ⟨⟨v, hv, by rw [pred v hv]⟩, ?_⟩
  rintro w ⟨a,ha,rfl⟩; rw [pred a ha]; exact Nat.add_le_add_left (best a ha) _

private theorem complete_order {n : ℕ} (π : V ≃ Fin n) : (List.ofFn π.symm).toFinset = univ := by
  ext v; simp only [List.mem_toFinset, List.mem_ofFn, mem_univ, iff_true]; exact π.symm.surjective v

private theorem order_of_list (l : List V) (nd : l.Nodup) (cover : l.toFinset = univ) :
    ∃ π : V ≃ Fin (Fintype.card V), List.ofFn π.symm = l := by
  have len : l.length = Fintype.card V := by rw [← List.toFinset_card_of_nodup nd, cover, card_univ]
  have bij : Function.Bijective l.get := by
    constructor
    · intro i j eq; exact Fin.ext (nd.getElem_inj_iff.mp eq)
    · intro v
      have hv : v ∈ l := List.mem_toFinset.mp (cover.symm ▸ Finset.mem_univ v)
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hv
      exact ⟨⟨i,hi⟩, he⟩
  let order := (finCongr len.symm).trans (Equiv.ofBijective l.get bij)
  refine ⟨order.symm, ?_⟩
  change List.ofFn (fun i => l.get (Fin.cast len.symm i)) = l
  exact (List.ofFn_congr len l.get).symm.trans (List.ofFn_get l)

/-- **The full subset table solves minimum linear arrangement.** For any enumeration
containing all vertices, the computed full-set row recovers a bijection onto the positions
whose existing `linearArrangementCost` equals the reported number. That number is least
among costs of all bijections, including for the empty graph.

Source: Bentert et al., [§1, p. 3](https://arxiv.org/pdf/2502.10909v1#page=3), for the
objective; Ambainis et al., [§3.2, p. 8](https://arxiv.org/pdf/1807.05209v1#page=8), for the
classical subset recurrence. The returned-list certificate is verified here. -/
theorem minimumLinearArrangement_spec (vertices : List V) (all : vertices.toFinset = univ) :
    let r := solvePrefix G vertices univ
    (∃ π : V ≃ Fin (Fintype.card V), List.ofFn π.symm = r.2 ∧ G.linearArrangementCost π = r.1) ∧
      IsLeast {w : ℤ | ∃ π : V ≃ Fin (Fintype.card V), G.linearArrangementCost π = w}
        (r.1 : ℤ) := by
  let r := solvePrefix G vertices univ
  obtain ⟨nd, full, cost, lower⟩ := solvePrefix_spec G vertices univ (by rw [all])
  obtain ⟨π, order⟩ := order_of_list r.2 nd full
  have val : G.linearArrangementCost π = r.1 := by rw [← prefixCost_order, order, cost]
  refine ⟨⟨π, order, val⟩, ⟨⟨π,val⟩, ?_⟩⟩
  rintro w ⟨σ,rfl⟩
  rw [← prefixCost_order]; exact_mod_cast (lower (List.ofFn σ.symm)
    (List.nodup_ofFn.mpr σ.symm.injective) (complete_order σ))

end SimpleGraph.MinLA
