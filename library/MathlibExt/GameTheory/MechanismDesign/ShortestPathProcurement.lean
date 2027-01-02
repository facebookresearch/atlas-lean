/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Critical payments for shortest-path procurement

The alternatives are the edge sets of all simple paths between two fixed vertices. Charges
are transfers *to* procured edges. Each edge has a distinct owner who controls just that edge
and has utility equal to its transfer minus its true cost if selected, zero otherwise. There is
no distribution of costs. Distinguish total payments from the cost of the selected path and
from the cost of a
replacement path. An indispensable edge has no finite critical report without an extra cap.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (truthfulness and a linear payment-to-cost example). The finite graph model, tie and indispensability qualifications and quantitative payment certificates are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PathProcurement

open Finset SimpleGraph Function

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Feasible routes for single-path procurement.**
For a finite undirected graph and two fixed vertices, collect the edge sets of all simple
paths from the first vertex to the second. An edge can be paid only once on such a path.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (purchase of a minimum-cost path). The finite simple-graph and edge-set formulation used below is defined here and its properties are proved here. -/
noncomputable def routes (G : SimpleGraph V) (s t : V) : Finset (Finset (Sym2 V)) := by
  classical
  letI := Fintype.ofFinite (G.Path s t)
  exact univ.image (fun p : G.Path s t => p.val.edges.toFinset)

private lemma mem_routes (G : SimpleGraph V) (s t : V) (B : Finset (Sym2 V)) :
    B ∈ routes G s t ↔ ∃ p : G.Path s t, p.val.edges.toFinset = B := by classical simp [routes]

variable {E : Type*} [DecidableEq E]

private abbrev cost (c : E → ℝ) (B : Finset E) := ∑ a ∈ B, c a

/-- **A cheapest route at the submitted reports.**
Given a finite nonempty family of routes, a route is cheapest if it belongs to that family
and its reported cost is minimal. Any minimizer may be selected when several reports tie.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (choose a cheapest path). The set-valued minimizer condition and tie-independent incentive result are proved here. -/
def Cheapest (F : Finset (Finset E)) (c : E → ℝ) (W : Finset E) : Prop :=
  W ∈ F ∧ ∀ B ∈ F, ∑ a ∈ W, c a ≤ ∑ a ∈ B, c a

/-- **Finite replacement cost after deleting a link.**
Return the minimum reported cost over feasible routes avoiding a specified edge, or no
value if none avoids it. This quantity depends on the rivals' reports alone.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (critical winning bids). The optional deletion cost, including the case of a unique indispensable link, is defined and its role is proved here. -/
noncomputable def replacement (F : Finset (Finset E)) (c : E → ℝ) (e : E) : Option ℝ :=
  let D := F.filter (fun B => e ∉ B)
  if h : D.Nonempty then some ((D.image (fun B => ∑ a ∈ B, c a)).min' (h.image _)) else none

/-- **Critical transfer to a procured link.**
Given a family of routes, real reports $c$, a selected route $W$ and a link $e$: if $e\notin W$
the transfer is `some 0`. If $e\in W$ it is `some` $(d-\sum_{a\in W,\,a\ne e}c_a)$, where $d$ is
the minimum reported cost of a route of the family avoiding $e$, and `none` if no route avoids
$e$. Reports are arbitrary real numbers, so a finite transfer can be negative: positive values
are paid to the link's owner and negative values are paid by it. This is a signed model, not
one of nonnegative monetary bids.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (pay the critical bid). The finite externality formula, strict threshold implications and missing-alternative convention are proved here. -/
noncomputable def transfer (F : Finset (Finset E)) (c : E → ℝ) (W : Finset E) (e : E) : Option ℝ :=
  if e ∈ W then (replacement F c e).map (fun d => d - ∑ a ∈ W.erase e, c a) else some 0

private lemma repl_iff (F : Finset (Finset E)) (c : E → ℝ) (e : E) (d : ℝ) :
    replacement F c e = some d ↔ IsLeast {z | ∃ A ∈ F, e ∉ A ∧ z = cost c A} d := by
  classical
  let D := F.filter fun A => e ∉ A
  let S := D.image (cost c)
  have mem (z : ℝ) : z ∈ S ↔ ∃ A ∈ F, e ∉ A ∧ z = cost c A := by
    simp [S, D, and_assoc, eq_comm]
  by_cases h : D.Nonempty
  · have m := S.min'_mem (h.image _)
    have least : IsLeast {z | ∃ A ∈ F, e ∉ A ∧ z = cost c A} (S.min' (h.image _)) :=
      ⟨(mem _).mp m, fun _ hh => S.min'_le _ ((mem _).mpr hh)⟩
    change (if h : D.Nonempty then some (S.min' (h.image _)) else none) = some d ↔ _
    rw [dite_eq_left h, Option.some.injEq]; exact ⟨fun eq => eq ▸ least, fun hd => least.unique hd⟩
  · change (if h : D.Nonempty then some (S.min' (h.image _)) else none) = some d ↔ _
    rw [dite_eq_right h]; constructor
    · simp
    · rintro ⟨⟨A, ha, no, _⟩, _⟩; exact (h ⟨A, mem_filter.mpr ⟨ha, no⟩⟩).elim

private lemma omit_cost (c : E → ℝ) (e : E) (x : ℝ) (B : Finset E) :
    cost (update c e x) (B.erase e) = cost c (B.erase e) :=
  sum_congr rfl (fun _ ha => update_of_ne (ne_of_mem_erase ha) _ _)

private lemma upcost (c : E → ℝ) (e : E) (x : ℝ) (B : Finset E) :
    cost (update c e x) B = (if e ∈ B then x else 0) + cost c (B.erase e) := by
  by_cases h : e ∈ B
  · rw [ite_eq_left h, ← omit_cost c e x]; have z := sum_erase_add B (update c e x) h
    simpa [add_comm] using z.symm
  · rw [ite_eq_right h, zero_add, ← omit_cost c e x, erase_eq_of_notMem h]

private lemma immutable (F : Finset (Finset E)) (c : E → ℝ) (e : E) (x d : ℝ)
    (hd : replacement F c e = some d) : replacement F (update c e x) e = some d := by
  rw [repl_iff] at *; obtain ⟨⟨B, hb, no, eq⟩, ge⟩ := hd
  have same (A : Finset E) (na : e ∉ A) : cost (update c e x) A = cost c A := by
    simp only [upcost, ite_eq_right na, zero_add, erase_eq_of_notMem na]
  refine ⟨⟨B, hb, no, eq.trans (same B no).symm⟩, ?_⟩
  rintro _ ⟨A, ha, na, rfl⟩; rw [same A na]; exact ge ⟨A, ha, na, rfl⟩

/-- **Unilateral procurement truthfulness with the fixed-cost utility identity.**
Each owner controls a single distinct link. Replace one link's report by any number and
recompute the cheapest route. If a finite
replacement route exists, the owner's true utility is its deletion cost minus the selected
route's total cost evaluated at the owner's true cost and the rivals' original reports.
Thus truthful reporting weakly dominates every deviation and is individually rational. The
minimizers before and after the change may resolve ties differently.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (truthfulness question). The equality for an actual replacement report, real-valued costs and arbitrary minimizing ties with a finite replacement are proved here. -/
theorem truthful (F : Finset (Finset E)) (c : E → ℝ) (e : E) (x d : ℝ)
    (hd : replacement F c e = some d) (W U : Finset E) (hw : Cheapest F c W)
    (hu : Cheapest F (update c e x) U) :
    ∃ p r : ℝ, transfer F c W e = some p ∧ transfer F (update c e x) U e = some r ∧
      let u := p - (if e ∈ W then c e else 0)
      let v := r - (if e ∈ U then c e else 0)
      u = d - ∑ a ∈ W, c a ∧ v = d - ∑ a ∈ U, c a ∧ 0 ≤ u ∧ v ≤ u := by
  have val (b : E → ℝ) (A : Finset E) (opt : Cheapest F b A) (del : replacement F b e = some d)
      (same : ∀ a, a ≠ e → b a = c a) : ∃ p : ℝ, transfer F b A e = some p ∧
        p - (if e ∈ A then c e else 0) = d - cost c A := by
    by_cases he : e ∈ A
    · refine ⟨d - cost b (A.erase e), ?_, ?_⟩
      · simp only [transfer, ite_eq_left he, del, Option.map_some]
      · have eq : cost b (A.erase e) = cost c (A.erase e) :=
          sum_congr rfl (fun a ha => same a (ne_of_mem_erase ha))
        rw [ite_eq_left he]; unfold cost at *; linarith [sum_erase_add A c he]
    · refine ⟨0, by simp [transfer, he], ?_⟩
      have hmin := (repl_iff _ _ _ _).mp del
      have hle := hmin.2 ⟨A, opt.1, he, rfl⟩
      obtain ⟨B, hb, _, eq⟩ := hmin.1
      have hc : cost b A = cost c A := sum_congr rfl (fun a ha => same a (fun t => he (t ▸ ha)))
      rw [ite_eq_right he, sub_zero]; linarith [opt.2 B hb]
  obtain ⟨p, hp, eq⟩ := val c W hw hd (fun _ _ => rfl)
  obtain ⟨r, hr, eq'⟩ := val _ U hu (immutable F c e x d hd) (fun a h => update_of_ne h x c)
  obtain ⟨B, hB, _, same⟩ := ((repl_iff _ _ _ _).mp hd).1
  exact ⟨p, r, hp, hr, eq, eq', eq ▸ sub_nonneg.mpr (same ▸ hw.2 B hB), by linarith [hw.2 U hu.1]⟩

/-- **The supremal winning cost and the tie at the cutoff.**
Fix the rivals' numerical reports. Suppose routes both avoiding and using edge $e$ exist.
Write $d$ for the minimum cost without it and $k$ for the least rival cost of a route using
it. Below $d-k$ every cheapest route uses the edge; above $d-k$ none does. At equality both
a winning and a losing minimizing path exist, and any chosen winner receives $d-k$. Thus the
cutoff is an attained maximum for possible selection, but not necessarily for a particular
deterministic tie rule that rejects the edge at equality. Reports here can be real numbers.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (critical report). The strict selection implications and the exact two-sided tie and payment certificates are proved here. -/
theorem cutoff (F : Finset (Finset E)) (c : E → ℝ) (e : E) {d k : ℝ}
    (hd : replacement F c e = some d)
    (hk : IsLeast {r : ℝ | ∃ A ∈ F, e ∈ A ∧ r = ∑ a ∈ A.erase e, c a} k) :
    (∀ (x : ℝ) W, Cheapest F (update c e x) W → (x < d - k → e ∈ W) ∧
      (d - k < x → e ∉ W) ∧ (e ∈ W → transfer F (update c e x) W e = some (d - k))) ∧
      ∃ U W, Cheapest F (update c e (d - k)) U ∧ e ∉ U ∧
        Cheapest F (update c e (d - k)) W ∧ e ∈ W := by
  have D := (repl_iff _ _ _ _).mp hd
  obtain ⟨U, hu, eu, du⟩ := D.1; obtain ⟨B, hb, eb, kb⟩ := hk.1
  change k = cost c (B.erase e) at kb
  have yes (x) : cost (update c e x) B = x + k := by rw [upcost, ite_eq_left eb, kb]
  have no (x) : cost (update c e x) U = d := by
    rw [upcost, ite_eq_right eu, erase_eq_of_notMem eu, zero_add, du]
  constructor
  · intro x W opt; have ltB := opt.2 B hb; have ltU := opt.2 U hu
    change cost _ _ ≤ cost _ _ at ltB ltU; rw [yes] at ltB; rw [no] at ltU
    by_cases win : e ∈ W
    · have le := hk.2 ⟨W, opt.1, win, rfl⟩; change k ≤ cost c (W.erase e) at le
      rw [upcost, ite_eq_left win] at ltB ltU
      refine ⟨fun _ => win, fun h => by linarith, fun _ => ?_⟩
      change (if e ∈ W then (replacement F _ e).map (fun z => z - cost _ (W.erase e))
        else some 0) = _
      rw [ite_eq_left win, immutable _ _ _ _ _ hd, Option.map_some, omit_cost]; congr 1; linarith
    · have le := D.2 ⟨W, opt.1, win, rfl⟩
      rw [upcost, ite_eq_right win, erase_eq_of_notMem win, zero_add] at ltB
      exact ⟨fun h => by linarith, fun _ => win, fun h => (win h).elim⟩
  · have lower (A : Finset E) (ha : A ∈ F) : d ≤ cost (update c e (d - k)) A := by
      rw [upcost]; split_ifs with h
      · linarith [show k ≤ cost c (A.erase e) from hk.2 ⟨A, ha, h, rfl⟩]
      · rw [zero_add, erase_eq_of_notMem h]; exact D.2 ⟨A, ha, h, rfl⟩
    refine ⟨U, B, ⟨hu, fun A ha => (no _).le.trans (lower A ha)⟩, eu, ⟨hb, ?_⟩, eb⟩
    intro A ha; change cost _ _ ≤ cost _ _; rw [yes, sub_add_cancel]; exact lower A ha

/-- **Critical report for any deterministic tie rule.**
Suppose a finite route family has both a route avoiding the bidder and a route containing it.
Let $d$ be the deletion cost and $k$ the lowest other-edge cost on a containing route. For
any rule selecting a cheapest route after each real report, the supremum of winning reports
is $d-k$. It is an attained maximum exactly when that rule selects the bidder at equality.
No monotone tie priority or best-case tie selection is assumed.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (description using a maximum winning bid). The supremum and exact attainment proviso for a specified selector on real reports are proved here. -/
theorem winning_supremum (F : Finset (Finset E)) (c : E → ℝ) (e : E) {d k : ℝ}
    (hd : replacement F c e = some d)
    (hk : IsLeast {r : ℝ | ∃ A ∈ F, e ∈ A ∧ r = ∑ a ∈ A.erase e, c a} k)
    (choose : ℝ → Finset E) (h : ∀ x, Cheapest F (update c e x) (choose x)) :
    IsLUB {x | e ∈ choose x} (d - k) ∧
      (IsGreatest {x | e ∈ choose x} (d - k) ↔ e ∈ choose (d - k)) := by
  have rule := (cutoff F c e hd hk).1
  have bound {x} (win : e ∈ choose x) : x ≤ d - k :=
    le_of_not_gt (fun lt => (rule x _ (h x)).2.1 lt win)
  refine ⟨⟨fun _ win => bound win, ?_⟩, ⟨And.left, fun win => ⟨win, fun _ hx => bound hx⟩⟩⟩
  intro p ub; by_contra! lo; obtain ⟨x, hpx, hx⟩ := exists_between lo
  exact hpx.not_ge (ub (show x ∈ {y | e ∈ choose y} from (rule x _ (h x)).1 hx))

/-- **Indispensable edges have no finite maximum winning report.**
Let a nonempty finite family of routes all contain the link $e$, and fix real reports $c$.
Then no route avoids $e$, so `replacement` returns `none`; and for every real $x$ there are a
report $y>x$ for $e$ and a cheapest route $W$ at the reports $c$ with $e$'s report replaced by
$y$ such that $e\in W$ and the transfer to $e$ is `none`. In particular the reports at which
$e$ is procured are unbounded above, so there is no largest one.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (maximum winning report rule). The no-replacement qualification and explicit impossibility of a finite maximum are proved here. -/
theorem indispensable (F : Finset (Finset E)) (ne : F.Nonempty) (c : E → ℝ) (e : E)
    (forced : ∀ B ∈ F, e ∈ B) : replacement F c e = none ∧
      ∀ x : ℝ, ∃ y > x, ∃ W, Cheapest F (update c e y) W ∧ e ∈ W ∧
        transfer F (update c e y) W e = none := by
  have zero (b : E → ℝ) : replacement F b e = none := by
    have no : ¬(F.filter fun A => e ∉ A).Nonempty := by
      rintro ⟨A, h⟩; exact (mem_filter.mp h).2 (forced A (mem_filter.mp h).1)
    exact dite_eq_right no
  refine ⟨zero c, fun x => ?_⟩
  obtain ⟨W, hw, least⟩ := F.exists_min_image (cost (update c e (x + 1))) ne
  have ew := forced W hw
  exact ⟨x + 1, by linarith, W, ⟨hw, least⟩, ew, by simp [transfer, ew, zero]⟩

/-- **The replacement benchmark is an attained distance in the edge-deleted graph.**
For fixed terminals in a finite undirected graph, deleting $e$ leaves precisely the simple
routes that did not use $e$. A finite replacement cost exists iff the terminals are still
connected to one another, irrespective of connectivity elsewhere. Any such cost is the
minimum over the actual surviving routes, including a zero-cost empty path for equal terminals.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (procurement of a path between two specified nodes). The deletion, terminal-reachability and attainment certificates are proved here. -/
theorem replacement_distance (G : SimpleGraph V) (s t : V) (e : Sym2 V) (c : Sym2 V → ℝ) :
    let H := G.deleteEdges {e}
    routes H s t = (routes G s t).filter (fun B => e ∉ B) ∧
    ((∃ d, replacement (routes G s t) c e = some d) ↔ H.Reachable s t) ∧
    ∀ d, replacement (routes G s t) c e = some d ↔
      IsLeast {z : ℝ | ∃ A ∈ routes H s t, z = ∑ y ∈ A, c y} d := by
  intro H
  have eq : routes H s t = (routes G s t).filter (fun B => e ∉ B) := by
    ext B; rw [mem_filter]; constructor
    · intro h; obtain ⟨p, rfl⟩ := (mem_routes _ _ _ _).mp h
      have sub : H ≤ G := deleteEdges_le _
      refine ⟨(mem_routes _ _ _ _).mpr ⟨⟨p.val.mapLe sub, p.property.mapLe sub⟩, ?_⟩, ?_⟩
      · simp [Walk.mapLe, Walk.edges_map, Hom.coe_ofLE]
      · intro use; have m := p.val.edges_subset_edgeSet (List.mem_toFinset.mp use)
        change e ∈ (G.deleteEdges {e}).edgeSet at m; rw [edgeSet_deleteEdges] at m; exact m.2 rfl
    · rintro ⟨hg, no⟩; obtain ⟨p, rfl⟩ := (mem_routes _ _ _ _).mp hg
      have legal (y) (hy : y ∈ p.val.edges) : y ∈ H.edgeSet := by
        rw [show H = G.deleteEdges {e} from rfl, edgeSet_deleteEdges]
        refine ⟨p.val.edges_subset_edgeSet hy, fun ht => ?_⟩
        exact no (List.mem_toFinset.mpr ((show y = e from ht) ▸ hy))
      apply (mem_routes _ _ _ _).mpr
      exact ⟨⟨p.val.transfer H legal, (Walk.isPath_transfer legal).mpr p.property⟩,
        congrArg List.toFinset (p.val.edges_transfer legal)⟩
  have spec (d : ℝ) : replacement (routes G s t) c e = some d ↔
      IsLeast {z : ℝ | ∃ A ∈ routes H s t, z = cost c A} d := by
    rw [repl_iff, eq]; simp [and_assoc]
  refine ⟨eq, ⟨?_, ?_⟩, spec⟩
  · rintro ⟨d, hd⟩; obtain ⟨A, ha, _⟩ := ((spec d).mp hd).1
    obtain ⟨p, _⟩ := (mem_routes _ _ _ _).mp ha; exact p.val.reachable
  · intro reach; obtain ⟨p, hp⟩ := reach.exists_isPath
    have ne : (routes H s t).Nonempty := ⟨_, (mem_routes _ _ _ _).mpr ⟨⟨p, hp⟩, rfl⟩⟩
    obtain ⟨A, ha, least⟩ := (routes H s t).exists_min_image (cost c) ne
    refine ⟨_, (spec _).mpr ⟨⟨A, ha, rfl⟩, ?_⟩⟩; rintro _ ⟨B, hb, rfl⟩; exact least B hb

/-- **Truthfulness for an actual path purchase between connected terminals.**
Each owner controls a single distinct link. Assume the terminals are still connected after
deletion of a specified link. Fix that owner's true cost and the rival reports, choose any
minimizing simple route, then replace
only its report and choose a new minimizing route. Both critical transfers are finite. The
original utility is nonnegative and cannot rise under the replacement, even when the two
selections use different priorities among tied paths. No deletion need preserve global
connectivity: it suffices that a route between these terminals survives.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (truthfulness of the shortest-path auction). The replaceability condition for unbounded reports, finite transfers and full comparison across tied graph routes are proved here. -/
theorem path_incentives (G : SimpleGraph V) (s t : V) (e : Sym2 V)
    (alternative : (G.deleteEdges {e}).Reachable s t) (c : Sym2 V → ℝ) (x : ℝ)
    (W U : Finset (Sym2 V)) (hw : Cheapest (routes G s t) c W)
    (hu : Cheapest (routes G s t) (update c e x) U) :
    ∃ p r : ℝ, transfer (routes G s t) c W e = some p ∧
      transfer (routes G s t) (update c e x) U e = some r ∧
      0 ≤ p - (if e ∈ W then c e else 0) ∧
      r - (if e ∈ U then c e else 0) ≤ p - (if e ∈ W then c e else 0) := by
  obtain ⟨d, hd⟩ := (replacement_distance G s t e c).2.1.mpr alternative
  obtain ⟨p, r, old, new, _, _, nn, le⟩ := truthful _ c e x d hd _ _ hw hu
  exact ⟨p, r, old, new, nn, le⟩

private lemma path_len {n : ℕ} {a b : Fin n} (p : (pathGraph n).Walk a b) :
    a.val ≤ b.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih => have step := pathGraph_adj.mp h; simp only [Walk.length_cons]; omega

/-- **All routes in a chain closed by a single shortcut.**
Join the two endpoints of a path graph with $m\ge2$ links by one extra undirected edge. There
are exactly two possible edge sets of simple routes between the endpoints: the singleton
shortcut or all $m$ chain edges. The resulting graph has $m+1$ links. Vertices and routes
are ordinary graph vertices and simple paths, not an assumed menu of alternatives.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 asks for a network family with large payments. The chain-plus-shortcut family and classification of all paths are constructed and proved here. -/
theorem chain_routes (n : ℕ) : let G := pathGraph (n + 3)
    let s := Fin.last (n + 2); let t : Fin (n + 3) := 0
    let e := s(s, t); let H := G ⊔ edge s t
    routes H s t = {G.edgeFinset, {e}} ∧ e ∉ G.edgeFinset ∧ G.edgeFinset.card = n + 2 ∧
      H.edgeSet.ncard = n + 3 := by
  intro G s t e H
  have diff : s ≠ t := Fin.ne_of_gt Fin.last_pos
  have absent : e ∉ G.edgeFinset := by
    rw [mem_edgeFinset]; change ¬(pathGraph (n + 3)).Adj (Fin.last (n + 2)) 0
    rw [pathGraph_adj]; simp
  have card := (isTree_pathGraph_add_one (n + 2)).card_edgeFinset
  change G.edgeFinset.card + 1 = _ at card; rw [Fintype.card_fin] at card
  have size : G.edgeFinset.card = n + 2 := by omega
  have cardH : H.edgeSet.ncard = n + 3 := by
    have ee : (edge s t).edgeSet = {e} := by
      ext x; simp only [edgeSet_edge, Set.mem_sdiff, Set.mem_singleton_iff, e]
      exact ⟨And.left, fun eq => ⟨eq, eq ▸ (by simpa using diff)⟩⟩
    change (G ⊔ edge s t).edgeSet.ncard = _; rw [edgeSet_sup, ee, Set.union_singleton]
    have out : e ∉ G.edgeSet := by simpa only [mem_edgeFinset] using absent
    rw [Set.ncard_insert_of_notMem out, ← coe_edgeFinset, Set.ncard_coe_finset, size]
  have classify (p : G.Path s t) : p.val.edges.toFinset = G.edgeFinset := by
    apply eq_of_subset_of_card_le (fun _ ha =>
      mem_edgeFinset.mpr (p.val.edges_subset_edgeSet (List.mem_toFinset.mp ha)))
    rw [List.toFinset_card_of_nodup p.property.isTrail.edges_nodup, p.val.length_edges, size]
    simpa only [s, t, Fin.val_last, Fin.val_zero, zero_add] using path_len p.val
  obtain ⟨w, hw⟩ := (connected_pathGraph_add_one (n + 2)).exists_isPath s t
  let wd : H.Walk s t := w.mapLe (show G ≤ H from le_sup_left)
  have ed : wd.edges = w.edges := by simp [wd, Walk.mapLe, Walk.edges_map, Hom.coe_ofLE]
  have wc : G.edgeFinset ∈ routes H s t := (mem_routes _ _ _ _).mpr
    ⟨⟨wd, hw.mapLe _⟩, by rw [ed]; exact classify ⟨w, hw⟩⟩
  have adj : H.Adj s t := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, diff⟩)
  have sc : {e} ∈ routes H s t :=
    (mem_routes _ _ _ _).mpr ⟨Path.singleton adj, by simp [Path.singleton, e]⟩
  refine ⟨?_, absent, size, cardH⟩; ext B; rw [mem_insert, mem_singleton]; constructor
  · intro mem; obtain ⟨p, rfl⟩ := (mem_routes _ _ _ _).mp mem
    by_cases use : e ∈ p.val.edges
    · right; have single := p.val.length_edges.trans (p.property.length_eq_one_of_mem_edges use)
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp single
      have eq : e = y := by simpa [hy] using use
      simp [hy, eq]
    · left; have legal (y) (hy : y ∈ p.val.edges) : y ∈ G.edgeSet := by
        have h := p.val.edges_subset_edgeSet hy
        change y ∈ (G ⊔ edge s t).edgeSet at h; rw [edgeSet_sup, Set.mem_union] at h
        rcases h with h | h
        · exact h
        · rw [edgeSet_edge] at h; exact (use ((show y = e from h.1) ▸ hy)).elim
      let pp : G.Path s t := ⟨p.val.transfer G legal, (Walk.isPath_transfer legal).mpr p.property⟩
      have c := classify pp; simpa [pp, Walk.edges_transfer] using c
  · rintro (rfl | rfl); exacts [wc, sc]

/-- **Replacement premiums add across the selected path.**
At a minimum-cost route $W$ of cost $L$, fix for each winning edge its finite deletion
cost $d_e$. Its transfer is its own report plus $d_e-L$. The sum over all winners is exactly
$L+\sum_{e\in W}(d_e-L)$, not the cost of a single replacement route. In particular, the
same backup can contribute a separate premium for each selected link it bypasses.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (large total transfer relative to actual path cost). The finite replacement-premium identity and its use in the graph family are proved here. -/
theorem payment_premiums (F : Finset (Finset E)) (c : E → ℝ) (W : Finset E) (d : E → ℝ)
    (opt : Cheapest F c W) (hd : ∀ e ∈ W, replacement F c e = some (d e)) :
    let L := ∑ e ∈ W, c e
    (∀ e ∈ W, L ≤ d e ∧ transfer F c W e = some (c e + (d e - L))) ∧
    (∑ e ∈ W, (transfer F c W e).getD 0) = L + ∑ e ∈ W, (d e - L) := by
  intro L; have single (e) (he : e ∈ W) : transfer F c W e = some (c e + (d e - L)) := by
    rw [transfer, ite_eq_left he, hd e he, Option.map_some]; congr 1
    dsimp only [L]; linarith [sum_erase_add W c he]
  refine ⟨fun e he => ⟨?_, single e he⟩, ?_⟩
  · obtain ⟨B, hb, _, eq⟩ := ((repl_iff _ _ _ _).mp (hd e he)).1
    exact (opt.2 B hb).trans_eq eq.symm
  · rw [← sum_add_distrib]; apply sum_congr rfl; intro e he; rw [single e he]; rfl

/-- **A bound from one edge-disjoint backup, with repeated externalities.**
If a cheapest route $W$ costs $L$ and an edge-disjoint feasible backup costs $D$, every
winning link has a finite critical payment and the total paid is at most
$L+|W|(D-L)$. This compares payments to a backup chosen once, without requiring that backup
to be the cheapest possible replacement for every edge. The chain family attains the bound.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 (payment-to-cost question). This separate upper bound using a disjoint backup and the attaining example are proved here. -/
theorem disjoint_backup (F : Finset (Finset E)) (c : E → ℝ) {W B : Finset E}
    (opt : Cheapest F c W) (backup : B ∈ F) (sep : Disjoint W B) :
    let L := ∑ a ∈ W, c a; let D := ∑ a ∈ B, c a
    (∀ e ∈ W, ∃ z, transfer F c W e = some z ∧ c e ≤ z ∧ z ≤ c e + (D - L)) ∧
      (∑ e ∈ W, (transfer F c W e).getD 0) ≤ L + W.card * (D - L) := by
  intro L D
  have individual (e) (he : e ∈ W) : ∃ z, transfer F c W e = some z ∧ c e ≤ z ∧
      z ≤ c e + (D - L) := by
    have no := Finset.disjoint_left.mp sep he
    have m : (F.filter fun A => e ∉ A).Nonempty := ⟨B, mem_filter.mpr ⟨backup, no⟩⟩
    obtain ⟨A, ha, best⟩ := (F.filter fun A => e ∉ A).exists_min_image (cost c) m
    have hd : replacement F c e = some (cost c A) := by
      apply (repl_iff ..).mpr
      refine ⟨⟨A, (mem_filter.mp ha).1, (mem_filter.mp ha).2, rfl⟩, ?_⟩
      rintro _ ⟨U, hu, eu, rfl⟩; exact best _ (mem_filter.mpr ⟨hu, eu⟩)
    have base : L ≤ cost c A := opt.2 _ (mem_filter.mp ha).1
    have backupLe : cost c A ≤ D := best _ (mem_filter.mpr ⟨backup, no⟩)
    refine ⟨c e + (cost c A - L), ?_, by linarith, by linarith⟩
    rw [transfer, ite_eq_left he, hd, Option.map_some]; congr 1
    change cost c A - cost c (W.erase e) = _; dsimp only [L, cost]; linarith [sum_erase_add W c he]
  refine ⟨individual, ?_⟩
  calc (∑ e ∈ W, (transfer F c W e).getD 0) ≤ ∑ e ∈ W, (c e + (D - L)) := by
          apply sum_le_sum; intro e he; obtain ⟨z, hz, _, le⟩ := individual e he
          simpa only [hz, Option.getD_some] using le
       _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]

private lemma parallel {S : Finset E} {z : E} (absent : z ∉ S) (D : ℝ) (gt : (S.card : ℝ) < D) :
    let F := ({S, {z}} : Finset (Finset E))
    let c := fun a : E => if a = z then D else (1 : ℝ)
    (∀ A, Cheapest F c A ↔ A = S) ∧ cost c S = S.card ∧
      (∀ e ∈ S, replacement F c e = some D ∧ transfer F c S e = some (D - S.card + 1)) ∧
      transfer F c S z = some 0 ∧
      (∑ e ∈ S, (transfer F c S e).getD 0) = S.card * (D - S.card + 1) := by
  intro F c
  have one (e) (he : e ∈ S) : c e = 1 := by
    change (if e = z then D else 1) = 1
    rw [ite_eq_right (show e ≠ z from fun eq => absent (eq ▸ he))]
  have total : cost c S = S.card := by
    calc cost c S = ∑ _e ∈ S, (1 : ℝ) := sum_congr rfl one
         _ = _ := by simp
  have direct : cost c {z} = D := by simp [cost, c]
  have opts (A) : Cheapest F c A ↔ A = S := by
    constructor
    · intro opt; have mem : A = S ∨ A = {z} := by simpa [F] using opt.1
      rcases mem with eq | rfl
      · exact eq
      · have le := opt.2 S (by simp [F]); exact (gt.not_ge (total ▸ direct ▸ le)).elim
    · intro eq; subst A; refine ⟨by simp [F], ?_⟩; intro B hb
      rcases (show B = S ∨ B = {z} by simpa [F] using hb) with rfl | rfl
      · rfl
      · exact total.le.trans (gt.le.trans direct.ge)
  have del (e) (he : e ∈ S) : replacement F c e = some D := by
    apply (repl_iff _ _ _ _).mpr
    have neq : e ≠ z := fun eq => absent (eq ▸ he)
    refine ⟨⟨{z}, by simp [F], by simpa using neq, direct.symm⟩, ?_⟩
    rintro _ ⟨A, ha, na, rfl⟩; rcases (show A = S ∨ A = {z} by simpa [F] using ha) with rfl | rfl
    · exact (na he).elim
    · exact direct.ge
  have pay (e) (he : e ∈ S) : transfer F c S e = some (D - S.card + 1) := by
    have eq := ((payment_premiums F c S (fun _ => D) ((opts S).mpr rfl) del).1 e he).2
    exact eq.trans (congrArg some (by change c e + (D - cost c S) = _; rw [total, one e he]; ring))
  refine ⟨opts, total, fun e he => ⟨del e he, pay e he⟩, by simp [transfer, absent], ?_⟩
  calc (∑ e ∈ S, (transfer F c S e).getD 0) = ∑ _e ∈ S, (D - S.card + 1) :=
          sum_congr rfl (fun e he => by rw [pay e he]; rfl)
       _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Linear overpayment on a graph with just one alternative route.**
Close a chain of $m\ge2$ unit-cost links by one shortcut of cost $D>m$. Exactly the chain is
cheapest. Deleting any one of its links leaves a cheapest alternative of cost $D$, so each
winner receives $D-m+1$ and the unused shortcut receives zero. Total payment is
$m(D-m+1)$. In particular for $D=2m$ it is exactly the number of edges $m+1$ times the
actual shortest-path cost $m$. All original and replacement optima are attained.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 asks for a linear-factor family in the number of links. The graph, exact costs, all individual payments and exact factor are constructed and proved here. -/
theorem linear_overpayment (n : ℕ) (D : ℝ) (gt : (n : ℝ) + 2 < D) :
    let G := pathGraph (n + 3); let s := Fin.last (n + 2); let t : Fin (n + 3) := 0
    let z := s(s, t); let H := G ⊔ edge s t; let F := routes H s t; let S := G.edgeFinset
    let c := fun a => if a = z then D else (1 : ℝ)
    let L := ∑ e ∈ S, c e; let paid := ∑ e ∈ S, (transfer F c S e).getD 0
    H.edgeSet.ncard = n + 3 ∧ (∀ A, Cheapest F c A ↔ A = S) ∧ L = n + 2 ∧
      (∀ a ∈ S, replacement F c a = some D ∧ transfer F c S a = some (D - L + 1)) ∧
      transfer F c S z = some 0 ∧ paid = L * (D - L + 1) ∧
      (D = 2 * L → paid = H.edgeSet.ncard * L) := by
  intro G s t z H F S c L paid
  obtain ⟨fam, out, sz, count⟩ := chain_routes n
  change F = {S, {z}} at fam; change z ∉ S at out; change S.card = n + 2 at sz
  change H.edgeSet.ncard = n + 3 at count
  have cast : (S.card : ℝ) = n + 2 := by exact_mod_cast sz
  have spec := parallel out D (cast ▸ gt)
  rw [← fam] at spec
  change (∀ A, Cheapest F c A ↔ A = S) ∧ L = S.card ∧ _ at spec
  obtain ⟨unique, costS, individual, zero, sum⟩ := spec
  have total : paid = L * (D - L + 1) := by rw [costS]; exact sum
  refine ⟨count, unique, costS.trans cast, ?_, zero, total, ?_⟩
  · intro a ha; rw [costS]; exact individual a ha
  · intro twice; rw [total, twice, count, costS, sz]; push_cast; ring

/-- **No ratio bound depending only on the number of links.**
Even on a three-link triangle, with strictly positive reports and a unique cheapest route of
cost two, total critical payments can exceed any prescribed multiple of that cost. Hence the
linear family is a lower bound and does not assert a matching uniform upper bound in the
number of links when the backup's cost is unrestricted.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285 asks for a linear lower-bound example. This stronger fixed-triangle, arbitrary-ratio boundary is proved here. -/
theorem triangle_unbounded (K : ℝ) : let G := pathGraph 3
    let s := Fin.last 2; let t : Fin 3 := 0; let H := G ⊔ edge s t
    ∃ c : Sym2 (Fin 3) → ℝ, (∀ e, 0 < c e) ∧ H.edgeSet.ncard = 3 ∧
      (∀ W, Cheapest (routes H s t) c W ↔ W = G.edgeFinset) ∧ (∑ a ∈ G.edgeFinset, c a) = 2 ∧
      K * (∑ a ∈ G.edgeFinset, c a) <
        ∑ a ∈ G.edgeFinset, (transfer (routes H s t) c G.edgeFinset a).getD 0 := by
  intro G s t H; let D := max K 0 + 3
  have pos : 2 < D := by dsimp [D]; linarith [le_max_right K 0]
  have big : K + 1 < D := by dsimp [D]; linarith [le_max_left K 0]
  have h := linear_overpayment 0 D (by simpa using pos)
  let c := fun a => if a = s(s, t) then D else (1 : ℝ)
  have L : (∑ a ∈ G.edgeFinset, c a) = 2 := by simpa only [Nat.cast_zero, zero_add] using h.2.2.1
  refine ⟨c, fun e => ?_, h.1, h.2.1, L, ?_⟩
  · dsimp [c]; split_ifs <;> linarith
  · have eq : (∑ a ∈ G.edgeFinset, (transfer (routes H s t) c G.edgeFinset a).getD 0) =
        (∑ a ∈ G.edgeFinset, c a) * (D - (∑ a ∈ G.edgeFinset, c a) + 1) := h.2.2.2.2.2.1
    rw [eq, L]; linarith

end MathlibExt.GameTheory.PathProcurement
