/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph

/-!
# Checking an optimum and representing tied optimal layouts

A label on a boundary is an integer lower bound on the cost to reach it, or `none` for
unreached. From a finite source each legal edge must lead to a finite bound no larger
than the source bound plus the line charge. A feasible layout attaining the bound at
the end certifies optimality. With the solver's distances, retaining just tight edges
represents every optimal layout, not only one predecessor choice.
-/

public section
namespace Cslib.Algorithms.Lean.Paragraph
open BellmanFord DAGShortestPaths
variable {α : Type*}

private def locallyOK {n : ℕ} (label : Fin n → Option ℤ) (e : Edge n) : Bool :=
  match label e.source,label e.target with
  | none,_ => true | some _,none => false | some a,some b => decide (b ≤ a+e.weight)

/-- **Check a proposed lower-bound certificate.** Verify zero at the initial boundary
and one inequality on every legal line. A source marked `none` imposes no outgoing
condition, but it is impossible to move from a finite source to `none` on a legal line.
This can validate an external certificate without running shortest-path relaxation.

Source: the Bellman edge inequalities specialized to the break graph; proved here. -/
def checkBounds (r : Style) (xs : List (Word α)) (label : Fin (xs.length + 1) → Option ℤ) :=
  label 0 == some 0 && (edges r xs).all (locallyOK label)

private def tight {n : ℕ} (d : Fin n → Option ℤ) (e : Edge n) : Bool :=
  match d e.source,d e.target with
  | some x,some y => decide (y = x+e.weight)
  | _,_ => false

private theorem path_bounds {n : ℕ} {E : List (Edge n)} {p : List (Edge n)} {s t : Fin n}
    (d : Fin n → Option ℤ) (ok : ∀ e ∈ E, locallyOK d e = true) (hp : IsWeightedPath E s t p)
    {a : ℤ} (start : d s = some a) : ∃ b, d t = some b ∧ b ≤ a+pathWeight p ∧
      (b = a+pathWeight p ↔ ∀ e ∈ p, tight d e = true) := by
  induction p generalizing s a with
  | nil => obtain rfl := hp.2.2; exact ⟨a,start,by simp [pathWeight],by simp [pathWeight]⟩
  | cons e p ih =>
    have atS := hp.2.2.1; have head := ok e (hp.1 e (.head _)); rw [locallyOK,atS,start] at head
    cases middle : d e.target with
    | none => simp [middle] at head
    | some m =>
      have le : m ≤ a+e.weight := by simpa [middle] using head
      obtain ⟨b,dst,tail,all⟩ := ih (isWeightedPath_tail hp) middle
      have headEq : tight d e = true ↔ m = a+e.weight := by simp [tight,atS,start,middle]
      refine ⟨b,dst,by change b ≤ a+(e.weight+pathWeight p); omega,?_⟩
      change b = a+(e.weight+pathWeight p) ↔ _; rw [List.forall_mem_cons,headEq,← all]; omega

/-- **A lower bound for every literal layout, including with negative charges.** If
the final boundary is marked unreachable by a passing certificate, no layout exists.
A finite final bound equal to the submitted layout's actual demerit proves that layout
is optimal independently of any specific predecessor trace.

Source: pathwise summation of the checked line inequalities proved here. -/
theorem bounds_sound {r : Style} {xs : List (Word α)} {d} (ok : checkBounds r xs d = true)
    {cuts v} (layout : Layout r xs cuts v) : ∃ b, d (Fin.last xs.length) = some b ∧ b ≤ v := by
  obtain ⟨start,edgesOK⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,path,bill,_⟩ := (layout_iff_path ..).mp layout
  obtain ⟨b,final,le,_⟩ := path_bounds d (List.all_eq_true.mp edgesOK) path (beq_iff_eq.mp start)
  exact ⟨b,final,by simpa [bill] using le⟩

/-- **The actual prefix bounds computed by the topological pass.** These use ordinary
line penalties until the paragraph's actual final boundary; a prefix ending strictly
before that boundary is not mispriced as a free last line.

Source: the existing integer DAG distance pass applied to the paragraph model here. -/
@[expose] def prefixBounds (r : Style) (xs : List (Word α)) : Fin (xs.length + 1) → Option ℤ :=
  (run (edges r xs) 0 (List.finRange _) (order_valid r xs)).ret.distance.get

/-- **The distances produced by the solver pass the local certificate.** Each finite
prefix is attained, so appending any legal edge yields a competitor at its target. This
also checks propagation across edges of negative weight.

Source: derived here from `DAGShortestPaths.run_distance_realized` and `run_distance_minimal`. -/
theorem prefixBounds_check (r : Style) (xs : List (Word α)) :
    checkBounds r xs (prefixBounds r xs) = true := by
  let E := edges r xs; let order := List.finRange (xs.length + 1); let ok := order_valid r xs
  let d := prefixBounds r xs
  have zero : d 0 = some 0 := run_source_distance E 0 order ok
  refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr zero,List.all_eq_true.mpr ?_⟩
  intro e mem; change locallyOK d e = true; cases first : d e.source with
  | none => simp [locallyOK,first]
  | some a =>
    obtain ⟨p,h,cost⟩ := run_distance_realized E 0 order ok e.source a first
    have extended := isWeightedPath_append_edge h mem rfl rfl
    cases last : d e.target with
    | none =>
      have no := (run_distance_eq_none_iff E 0 order ok e.target).mp last
      exact (no (reachable_iff_exists_isWeightedPath.mpr ⟨_,extended⟩)).elim
    | some b =>
      have lo := run_distance_minimal E 0 order ok e.target b last _ extended
      simpa [locallyOK,first,last,pathWeight_append_edge,cost] using lo

/-- **Legal edges tight at their two prefix values.** Source-to-final paths in this
subgraph give all cheapest layouts; an isolated tight edge need not itself extend to a
complete optimal layout.

Source: tight-edge construction and paragraph interpretation proved here. -/
def optimalEdges (r : Style) (xs : List (Word α)) :=
  let d := prefixBounds r xs; (edges r xs).filter (tight d)

/-- **All ties, represented without enumerating all partitions.** For any returned
minimum value, an arbitrary cut list achieves it exactly when it is the target sequence
of a source-to-final path using only tight break edges. This need not be the cut list
the optimizer happened to return.

Source: proved here by equality in the pathwise certificate. -/
theorem all_optimal {r : Style} {xs : List (Word α)} {v chosen}
    (ret : solve r xs = some (v, chosen))
    (cuts : List ℕ) : Layout r xs cuts v ↔
      ∃ p, IsWeightedPath (optimalEdges r xs) 0 (Fin.last xs.length) p ∧
      p.map (fun e => e.target.val) = cuts := by
  let E := edges r xs; let d := prefixBounds r xs
  obtain ⟨p₀,runOk,eq⟩ := Option.map_eq_some_iff.mp ret
  obtain ⟨_,endVal,_,_⟩ := run_pathTo?_spec E 0 (List.finRange _) (order_valid r xs) _ p₀ runOk
  have endEq : d (Fin.last xs.length) = some v := endVal.trans (congrArg some (Prod.mk.inj eq).1)
  obtain ⟨zero,checks⟩ := Bool.and_eq_true_iff.mp (prefixBounds_check r xs)
  have chain {p} (valid : IsWeightedPath E 0 (Fin.last xs.length) p) :
      pathWeight p = v ↔ ∀ e ∈ p, tight d e = true := by
    obtain ⟨b,eq,_,all⟩ := path_bounds d (List.all_eq_true.mp checks) valid (beq_iff_eq.mp zero)
    rw [endEq,Option.some.injEq] at eq; subst b; rw [zero_add] at all
    exact eq_comm.trans all
  rw [layout_iff_path]; constructor
  · rintro ⟨p,valid,cost,map⟩
    exact ⟨p,⟨fun e m => List.mem_filter.mpr ⟨valid.1 e m,(chain valid).mp cost e m⟩,valid.2⟩,map⟩
  · rintro ⟨p,h,map⟩; have valid : IsWeightedPath E 0 (Fin.last xs.length) p :=
      ⟨fun e m => (List.mem_filter.mp (h.1 e m)).1,h.2⟩
    exact ⟨p,valid,(chain valid).mpr (fun e m => (List.mem_filter.mp (h.1 e m)).2),map⟩

end Cslib.Algorithms.Lean.Paragraph
