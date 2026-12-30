/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ExactVertexRanking.Components
public import Mathlib.Data.List.Sublists
import Mathlib.Data.List.MinMax
import Batteries.Data.Vector.Lemmas
import Mathlib.Data.Finset.Sort

/-!
# Exact vertex ranking by cardinality layers

Index a row by its subset of original vertex labels. For a disconnected set, combine a
component with its complement, reusing the palette. On a nonempty connected set try each
possible uniquely largest vertex; use a new rank above the optimum for its deletion. Values
and actual vertex assignments are retained together. This gives an algorithm for arbitrary
finite simple graphs, not a test for a particular supplied ranking.
-/

public section

namespace Cslib.Algorithms.Lean.ExactVertexRanking

open Finset SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.VertexRanking

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private abbrev Answer (n : ℕ) := ℕ × (Fin n → ℕ)
private abbrev Rows (n : ℕ) := List (Finset (Fin n) × Answer n)
private def blank : Answer n := (0,fun _ => 0)
private def get (rows : Rows n) (S : Finset (Fin n)) := (rows.lookup S).getD blank

private def liftAt (prev : Rows n) (S : Finset (Fin n)) (r : Fin n) : Answer n :=
  let z := get prev (S.erase r)
  (z.1 + 1,Function.update z.2 r z.1)

private def step (rows : Rows n) (S : Finset (Fin n)) : Answer n :=
  if h : S.Nonempty then
    let C := component G S (S.min' h)
    if C = S then
      (((S.sort (· ≤ ·)).map (liftAt rows S)).minOn? Prod.fst).getD blank
    else
      let l := get rows C; let r := get rows (S \ C)
      (max l.1 r.1,fun x => if x ∈ C then l.2 x else r.2 x)
  else blank

private def sets (n : ℕ) := (List.finRange n).sublists.map List.toFinset
private lemma contains (S : Finset (Fin n)) : S ∈ sets n := by
  let l := (List.finRange n).filter (fun x => decide (x ∈ S))
  exact List.mem_map.mpr ⟨l,List.mem_sublists.mpr (List.filter_sublist ..),by ext x; simp [l]⟩

private def layers : ℕ → Rows n
  | 0 => (sets n).map fun S => (S,blank)
  | k+1 =>
    let prev := layers k
    (sets n).map fun S => (S,if S.card = k + 1 then step G prev S else get prev S)

private lemma lookup_rows (ss : List (Finset (Fin n))) (f : Finset (Fin n) → Answer n)
    {S} (m : S ∈ ss) : get (ss.map (fun A => (A,f A))) S = f S := by
  induction ss with
  | nil => simp at m
  | cons A ss ih =>
    by_cases e : S = A
    · subst S; simp [get]
    · have miss : (S == A) = false := beq_eq_false_iff_ne.mpr e
      simpa [get,List.lookup,miss] using ih ((List.mem_cons.mp m).resolve_left e)

private def Best (S : Finset (Fin n)) (z : Answer n) :=
  (∀ x ∈ S, z.2 x < z.1) ∧ RanksOn G S z.2 ∧
    ∀ (k : ℕ) (c : Fin n → ℕ), (∀ x ∈ S, c x < k) → RanksOn G S c → z.1 ≤ k

omit [DecidableRel G.Adj] in
private theorem connected_step {S : Finset (Fin n)} (non : S.Nonempty) (conn : Joined G S)
    (prev : Rows n) (before : ∀ A ⊂ S, Best G A (get prev A)) :
    let cand := (S.sort (· ≤ ·)).map (liftAt prev S)
    Best G S ((cand.minOn? Prod.fst).getD blank) := by
  let cand := (S.sort (· ≤ ·)).map (liftAt prev S)
  have choice {v} (hv : v ∈ S) : liftAt prev S v ∈ cand :=
    List.mem_map.mpr ⟨v,by simpa using hv,rfl⟩
  have nonempty : cand ≠ [] := List.ne_nil_of_mem (choice non.choose_spec)
  change Best G S ((cand.minOn? Prod.fst).getD blank)
  rw [List.minOn?_eq_some_minOn nonempty]; change Best G S (cand.minOn Prod.fst nonempty)
  have origin := List.minOn_mem (f := Prod.fst) (xs := cand) (h := nonempty)
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp origin; have m : v ∈ S := by simpa using hv
  have bv := before _ (erase_ssubset m)
  have bounded : ∀ x ∈ S, (liftAt prev S v).2 x < (liftAt prev S v).1 := by
    intro x hx; by_cases e : x = v
    · simp [liftAt,e]
    · have b := bv.1 x (mem_erase.mpr ⟨e,hx⟩)
      simpa [liftAt,Function.update_of_ne e] using Nat.lt_succ_of_lt b
  refine ⟨eq ▸ bounded,eq ▸ raise_root G v bv.2.1 bv.1,?_⟩
  intro k c small ok; obtain ⟨t,ht,lower⟩ := highest G ok conn non
  have sub := before _ (erase_ssubset ht)
  have bound := sub.2.2 (c t) c lower (ok.restrict G (erase_subset ..))
  have lt := small t ht
  have che := List.apply_minOn_le_of_mem (f := Prod.fst) (choice ht)
  exact che.trans (show (liftAt prev S t).1 ≤ k by change (get prev (S.erase t)).1 + 1 ≤ k; omega)

private theorem step_best {S : Finset (Fin n)} (non : S.Nonempty) (prev : Rows n)
    (before : ∀ A ⊂ S, Best G A (get prev A)) : Best G S (step G prev S) := by
  let s := S.min' non; let C := component G S s
  obtain ⟨has,sub,conn,closed⟩ := component_spec G S s (min'_mem _ _)
  rw [step,dite_eq_left non]; by_cases eq : C = S
  · rw [ite_eq_left eq]; exact connected_step G non (eq ▸ conn) prev before
  · rw [ite_eq_right eq]; let R := S \ C
    have bL := before C (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    have bR := before R (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e =>
      (mem_sdiff.mp (show s ∈ R from e ▸ min'_mem _ non)).2 has⟩)
    let z : Answer n := (max (get prev C).1 (get prev R).1,
      fun x => if x ∈ C then (get prev C).2 x else (get prev R).2 x)
    change Best G S z; refine ⟨?_,combine_parts G closed bL.2.1 bR.2.1,?_⟩
    · intro x hx; by_cases h : x ∈ C
      · simpa [z,h] using (lt_of_lt_of_le (bL.1 x h) (le_max_left _ (get prev R).1))
      · simpa [z,h] using (lt_of_lt_of_le (bR.1 x (mem_sdiff.mpr ⟨hx,h⟩))
          (le_max_right (get prev C).1 _))
    · intro k c small ok; exact max_le (bL.2.2 k c (fun x m => small x (sub m))
        (ok.restrict G sub)) (bR.2.2 k c (fun x m => small x (mem_sdiff.mp m).1)
        (ok.restrict G sdiff_subset))

private theorem layers_best (k : ℕ) (S : Finset (Fin n)) (le : S.card ≤ k) :
    Best G S (get (layers G k) S) := by
  induction k generalizing S with
  | zero =>
    have empty := card_eq_zero.mp (by omega : S.card = 0); subst S
    simp only [layers,lookup_rows _ _ (contains ∅)]
    refine ⟨by simp,?_,fun k _ _ _ => Nat.zero_le k⟩; intro x y p _ ins
    exact False.elim (notMem_empty _ (ins x p.start_mem_support))
  | succ k ih =>
    simp only [layers,lookup_rows _ _ (contains S)]; split
    next eq => exact step_best G (card_pos.mp (by omega)) _ fun A ss => ih A (by
      have := card_lt_card ss; omega)
    next diff => exact ih S (by omega)

/-- **Optimal ranking of an induced subproblem.** Fill the subset table through the
size of the requested set. Return its minimum palette size and the ranks on original
vertex labels. Only values on the requested set are meaningful.

Source: the vertex-ranking objective of Karpas et al.,
[§1](https://arxiv.org/pdf/1609.06111v1#page=1). The component and deletion DP is proved here. -/
def ranking (S : Finset (Fin n)) : ℕ × Vector ℕ n :=
  let z := get (layers G S.card) S
  (z.1,Vector.ofFn z.2)

/-- **All induced-subproblem answers are sharp.** The returned labels on the subset
are below the reported height and satisfy the simple-path ranking condition. Every
ranking of the subset with colors below $k$ certifies that the computed height is at most $k$.

Source: Karpas et al., [§1, p. 1](https://arxiv.org/pdf/1609.06111v1#page=1), for minimizing
the number of ranks. Correctness of the subset recurrence is proved here. -/
theorem ranking_spec (S : Finset (Fin n)) :
    let z := ranking G S
    (∀ x ∈ S, z.2[x] < z.1) ∧ RanksOn G S (fun x => z.2[x]) ∧
      ∀ k c', (∀ x ∈ S, c' x < k) → RanksOn G S c' → z.1 ≤ k := by
  simpa [ranking,Best] using layers_best G S.card S le_rfl


/-- **Deletion recurrence for a connected nonempty set.** Its height is one plus the
least height attained by deleting a single vertex. One such vertex can take the unique
highest rank; no other choice gives a smaller height.

Source: derived here from the path ranking definition of Karpas et al.,
[§1](https://arxiv.org/pdf/1609.06111v1#page=1). -/
theorem connected_recurrence (S : Finset (Fin n)) (non : S.Nonempty) (conn : Joined G S) :
    ∃ r ∈ S, (ranking G S).1 = (ranking G (S.erase r)).1 + 1 ∧
      ∀ v ∈ S, (ranking G S).1 ≤ (ranking G (S.erase v)).1 + 1 := by
  obtain ⟨small,ok,best⟩ := ranking_spec G S
  have ub (v : Fin n) : (ranking G S).1 ≤ (ranking G (S.erase v)).1 + 1 := by
    let z := ranking G (S.erase v); let c (x : Fin n) := z.2[x]
    obtain ⟨bound,valid,_⟩ := ranking_spec G (S.erase v)
    apply best (z.1 + 1) (Function.update c v z.1) _ (raise_root G v valid bound)
    intro x m; by_cases e : x = v
    · simp [e]
    · have lt := bound x (mem_erase.mpr ⟨e,m⟩)
      simpa only [Function.update_of_ne e] using Nat.lt_succ_of_lt lt
  obtain ⟨r,m,lower⟩ := highest G ok conn non
  have lb := (ranking_spec G (S.erase r)).2.2 _ _ lower (ok.restrict G (erase_subset ..))
  have lt := small r m; exact ⟨r,m,le_antisymm (ub r) (by omega),fun v _ => ub v⟩

/-- **Separated parts take the maximum rather than the sum.** A subset closed under
adjacency within a subproblem can reuse all of the colors of its complement. This also
covers an empty part and unions of more than one connected component.

Source: deduced here from Karpas et al., [§1](https://arxiv.org/pdf/1609.06111v1#page=1),
for rankings on all simple paths. -/
theorem separated_recurrence (S C : Finset (Fin n)) (sub : C ⊆ S)
    (closed : ∀ x ∈ C, ∀ y ∈ S, G.Adj x y → y ∈ C) :
    (ranking G S).1 = max (ranking G C).1 (ranking G (S \ C)).1 := by
  obtain ⟨small,ok,least⟩ := ranking_spec G S
  obtain ⟨l,vl,bl⟩ := ranking_spec G C; obtain ⟨r,vr,br⟩ := ranking_spec G (S \ C)
  apply le_antisymm
  · apply least _ _ _ (combine_parts G closed vl vr)
    intro x m; by_cases e : x ∈ C
    · simpa only [ite_eq_left e] using (l x e).trans_le (le_max_left _ _)
    · simpa only [ite_eq_right e] using (r x (mem_sdiff.mpr ⟨m,e⟩)).trans_le (le_max_right _ _)
  · exact max_le (bl _ _ (fun x m => small x (sub m)) (ok.restrict G sub))
      (br _ _ (fun x m => small x (mem_sdiff.mp m).1) (ok.restrict G sdiff_subset))

/-- **Exact tree-depth and a ranking attaining it.** For a finite graph on the given
labels, return the minimum number of ordered ranks needed and one assignment. The empty
graph on zero vertices has height zero. Disconnected components may reuse colors.

Source: Karpas et al., [§1](https://arxiv.org/pdf/1609.06111v1#page=1), for the vertex
ranking number; this program computes it by subset dynamic programming. -/
@[expose] def solve : ℕ × Vector ℕ n := ranking G univ

/-- **Sharp threshold for the original vertex-ranking predicate.** With $k$ ordered
colors, there is a ranking on every simple path exactly when $k$ is at least the
computed height. No bound on path length other than simplicity is imposed.

Source: Karpas et al., [§1](https://arxiv.org/pdf/1609.06111v1#page=1), for the all-path
criterion, not its bounded-length relaxation. -/
theorem threshold (k : ℕ) : (∃ c : Fin n → Fin k, IsVertexRanking G c) ↔ (solve G).1 ≤ k := by
  obtain ⟨small,ok,least⟩ := ranking_spec G univ
  constructor
  · rintro ⟨c,h⟩; exact least k (fun v => (c v).val) (fun x _ => (c x).isLt)
      (fun {x y} p path _ ne eq => h p path ne (Fin.ext eq))
  · intro h
    let c (v : Fin n) : Fin k := ⟨(solve G).2[v],(small v (mem_univ _)).trans_le h⟩
    refine ⟨c,?_⟩; intro x y p path ne eq
    exact ok p path (fun _ _ => mem_univ _) ne (congrArg Fin.val eq)

/-- **Ranking carried by the computed vector.** Packaging each computed label in the
reported finite palette gives an actual ranking of the input graph, not just its minimum
height.

Source: the optimum ranking objective in Karpas et al.,
[§1](https://arxiv.org/pdf/1609.06111v1#page=1); reconstruction is provided here. -/
theorem solve_spec : ∃ c : Fin n → Fin (solve G).1,
    (∀ x, (c x).val = (solve G).2[x]) ∧ IsVertexRanking G c := by
  obtain ⟨small,ok,_⟩ := ranking_spec G univ
  let c (v : Fin n) : Fin (solve G).1 := ⟨(solve G).2[v],small v (mem_univ _)⟩
  refine ⟨c,fun _ => rfl,?_⟩; intro x y p path ne eq
  exact ok p path (fun _ _ => mem_univ _) ne (congrArg Fin.val eq)

open MetaMathlibExt.Complexity.NPComplete.GraphColoring

/-- **Decision for a vertex-ranking instance.** Apply the graph solver to the instance's
own graph. Its vertex-ranking feasibility predicate holds exactly when the instance's
number of colors meets the computed optimum. No change of graph representation is needed.

Source: Karpas et al., [§1](https://arxiv.org/pdf/1609.06111v1#page=1), for the ranking
number. The discrete decision threshold is proved here. -/
theorem instance_threshold (i : GraphColoringInstance) [DecidableRel (Graph i).Adj] :
    VertexRankingFeasible i ↔ (solve (Graph i)).1 ≤ i.2.2 := threshold _ _

end Cslib.Algorithms.Lean.ExactVertexRanking
