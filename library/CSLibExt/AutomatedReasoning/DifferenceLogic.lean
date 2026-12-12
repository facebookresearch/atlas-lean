/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Correctness
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Costs
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Difference logic and negative cycles

A conjunction of difference constraints $x - y \le c$ over $\mathbb{Q}$ or $\mathbb{Z}$ is
satisfiable exactly when its constraint graph has no cycle of negative weight. A solution bounds
the weight of every cycle from below by $0$ by telescoping. Conversely, Bellman-Ford run from an
added vertex with a $0$-edge to every vertex finds no reachable negative cycle, and the negatives
of its distances solve the integer constraints; rational constraints reduce to integer ones by
clearing denominators.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.DifferenceLogicWanted

open Cslib.Algorithms.Lean.BellmanFord

/-- **Rational-weighted paths.** Let `atoms` be a list of rational difference
atoms on the variables `Fin n`, each atom `a = (x, y, c)` standing for
`x - y ≤ c`. A list `p` of such atoms is a rational-weighted path in `atoms`
from `s` to `t` when every entry of `p` belongs to `atoms`, consecutive entries
match head-to-tail, and either `p` is empty and `s = t`, or the first entry
starts at `s` and the last entry ends at `t`. This mirrors
`Cslib.Algorithms.Lean.BellmanFord.IsWeightedPath` for integer-weighted
edges. -/
def IsRatPath {n : Nat} (atoms : List (Fin n × Fin n × ℚ)) (s t : Fin n)
    (p : List (Fin n × Fin n × ℚ)) : Prop :=
  (∀ a ∈ p, a ∈ atoms) ∧
    p.IsChain (fun l r => l.2.1 = r.1) ∧
    match p with
    | [] => s = t
    | first :: rest =>
        first.1 = s ∧ (first :: rest).getLast?.map (fun a => a.2.1) = some t

/-- **Weight of a rational-weighted path.** The weight of a list of rational
difference atoms is the sum of its bounds, an atom occurring several times
being counted each time. This mirrors
`Cslib.Algorithms.Lean.BellmanFord.pathWeight` for integer-weighted edges. -/
def ratPathWeight {n : Nat} (p : List (Fin n × Fin n × ℚ)) : ℚ :=
  (p.map (fun a => a.2.2)).sum

/-- **Clearing denominators.** For a positive common denominator `d`, the
scaled version of a rational difference atom `(x, y, c)` is the
integer-weighted edge from `x` to `y` of weight `(c * d).num`. -/
def scaleRatAtom {n : Nat} (d : Nat) (a : Fin n × Fin n × ℚ) : Edge n :=
  ⟨a.1, a.2.1, (a.2.2 * (d : ℚ)).num⟩

/-- **Integer edge list from rational atoms.** Scaling every atom of `atoms`
by the positive common denominator `d` gives the integer-weighted edge list
on which Bellman-Ford runs. -/
def scaleRatoms {n : Nat} (d : Nat)
    (atoms : List (Fin n × Fin n × ℚ)) : List (Edge n) :=
  atoms.map (scaleRatAtom d)

/-! ### Paths over an arbitrary type of labelled edges -/

/-- Paths along a list of edges with source and target maps `src` and `tgt`; both
`IsRatPath` and `IsWeightedPath` are instances. -/
private def GPath {α V : Type} (src tgt : α → V) (L : List α) (s t : V) (p : List α) : Prop :=
  (∀ a ∈ p, a ∈ L) ∧
    p.IsChain (fun l r => tgt l = src r) ∧
    match p with
    | [] => s = t
    | first :: rest => src first = s ∧ (first :: rest).getLast?.map tgt = some t

private theorem isRatPath_iff {n : Nat} (atoms : List (Fin n × Fin n × ℚ)) (s t : Fin n)
    (p : List (Fin n × Fin n × ℚ)) :
    IsRatPath atoms s t p ↔ GPath (fun a => a.1) (fun a => a.2.1) atoms s t p := by
  cases p <;> rfl

private theorem isWeightedPath_iff {n : Nat} (edges : List (Edge n)) (s t : Fin n)
    (p : List (Edge n)) :
    IsWeightedPath edges s t p ↔ GPath Edge.source Edge.target edges s t p := by
  cases p <;> rfl

section GPath

variable {α β V W : Type} {src tgt : α → V} {L : List α}

private theorem gPath_nil {s t : V} : GPath src tgt L s t [] ↔ s = t := by
  simp [GPath]

private theorem gPath_cons {s t : V} {a : α} {p : List α} :
    GPath src tgt L s t (a :: p) ↔ a ∈ L ∧ src a = s ∧ GPath src tgt L (tgt a) t p := by
  cases p with
  | nil => simp [GPath]
  | cons b p =>
      simp only [GPath, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons,
        List.getLast?_cons_cons]
      tauto

private theorem gPath_append {s m t : V} {p q : List α}
    (hp : GPath src tgt L s m p) (hq : GPath src tgt L m t q) :
    GPath src tgt L s t (p ++ q) := by
  induction p generalizing s with
  | nil => rw [gPath_nil] at hp; subst hp; simpa using hq
  | cons a p ih =>
      rw [gPath_cons] at hp
      rw [List.cons_append, gPath_cons]
      exact ⟨hp.1, hp.2.1, ih hp.2.2⟩

/-- Potentials telescope along a path. -/
private theorem gPath_telescope {R : Type} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] (v : V → R) (w : α → R)
    (hv : ∀ a ∈ L, v (src a) - v (tgt a) ≤ w a) :
    ∀ {s t : V} {p : List α}, GPath src tgt L s t p → v s - v t ≤ (p.map w).sum := by
  intro s t p hp
  induction p generalizing s with
  | nil => rw [gPath_nil] at hp; simp [hp]
  | cons a p ih =>
      rw [gPath_cons] at hp
      obtain ⟨ha, hs, hp⟩ := hp
      subst hs
      have h1 := hv a ha
      have h2 := ih hp
      calc v (src a) - v t = (v (src a) - v (tgt a)) + (v (tgt a) - v t) := by abel
        _ ≤ w a + (p.map w).sum := add_le_add h1 h2
        _ = ((a :: p).map w).sum := by simp

/-- Mapping a path along a map of edges compatible with a map of vertices. -/
private theorem gPath_map {src' tgt' : β → W} {L' : List β} (f : α → β) (g : V → W)
    (hsrc : ∀ a, src' (f a) = g (src a)) (htgt : ∀ a, tgt' (f a) = g (tgt a))
    (hmem : ∀ a ∈ L, f a ∈ L') :
    ∀ {s t : V} {p : List α}, GPath src tgt L s t p →
      GPath src' tgt' L' (g s) (g t) (p.map f) := by
  intro s t p hp
  induction p generalizing s with
  | nil => rw [gPath_nil] at hp; subst hp; simp [gPath_nil]
  | cons a p ih =>
      rw [gPath_cons] at hp
      obtain ⟨ha, hs, hp⟩ := hp
      rw [List.map_cons, gPath_cons]
      exact ⟨hmem a ha, by rw [hsrc, hs], by rw [htgt]; exact ih hp⟩

/-- Lifting a path in a mapped edge list along an injective map of vertices. -/
private theorem gPath_lift {src' tgt' : β → W} (f : α → β) (g : V → W) (hg : g.Injective)
    (hsrc : ∀ a, src' (f a) = g (src a)) (htgt : ∀ a, tgt' (f a) = g (tgt a)) :
    ∀ {s t : V} {p : List β}, GPath src' tgt' (L.map f) (g s) (g t) p →
      ∃ q, GPath src tgt L s t q ∧ q.map f = p := by
  intro s t p hp
  induction p generalizing s with
  | nil =>
      rw [gPath_nil] at hp
      exact ⟨[], gPath_nil.mpr (hg hp), rfl⟩
  | cons b p ih =>
      rw [gPath_cons] at hp
      obtain ⟨hb, hs, hp⟩ := hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      rw [htgt] at hp
      obtain ⟨q, hq, rfl⟩ := ih hp
      refine ⟨a :: q, gPath_cons.mpr ⟨ha, hg (by rw [← hsrc, hs]), hq⟩, rfl⟩

/-- A nonempty path ends at the target of one of the edges of the list. -/
private theorem gPath_end_mem {s t : V} {p : List α} (hp : GPath src tgt L s t p)
    (hne : p ≠ []) : ∃ a ∈ L, tgt a = t := by
  induction p generalizing s with
  | nil => exact absurd rfl hne
  | cons a p ih =>
      rw [gPath_cons] at hp
      obtain ⟨ha, -, hp⟩ := hp
      cases p with
      | nil => exact ⟨a, ha, gPath_nil.mp hp⟩
      | cons b p => exact ih hp (List.cons_ne_nil b p)

end GPath

/-! ### Integer constraints and Bellman-Ford on the extended graph -/

/-- The input edges lifted to the extended vertex set. -/
private def liftEdge {n : Nat} (e : Edge n) : Edge (n + 1) :=
  ⟨Fin.castSucc e.source, Fin.castSucc e.target, e.weight⟩

/-- The extended edge list: the lifted input edges and one `0`-edge from the new vertex to
every vertex. -/
private def extEdges {n : Nat} (iatoms : List (Edge n)) : List (Edge (n + 1)) :=
  (iatoms.map fun e =>
    (⟨Fin.castSucc e.source, Fin.castSucc e.target, e.weight⟩ : Edge (n + 1))) ++
    ((List.finRange n).map fun v => (⟨Fin.last n, Fin.castSucc v, 0⟩ : Edge (n + 1)))

private theorem liftEdge_mem_extEdges {n : Nat} {iatoms : List (Edge n)} {e : Edge n}
    (he : e ∈ iatoms) : liftEdge e ∈ extEdges iatoms :=
  List.mem_append_left _ (List.mem_map_of_mem he)

private theorem zeroEdge_mem_extEdges {n : Nat} (iatoms : List (Edge n)) (v : Fin n) :
    (⟨Fin.last n, Fin.castSucc v, 0⟩ : Edge (n + 1)) ∈ extEdges iatoms :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange v))

private theorem extEdges_target_ne_last {n : Nat} {iatoms : List (Edge n)} {e : Edge (n + 1)}
    (he : e ∈ extEdges iatoms) : e.target ≠ Fin.last n := by
  simp only [extEdges, List.mem_append, List.mem_map, List.mem_finRange, true_and] at he
  rcases he with ⟨e', -, rfl⟩ | ⟨v, rfl⟩ <;> exact Fin.castSucc_ne_last _

private theorem pathWeight_map_liftEdge {n : Nat} (p : List (Edge n)) :
    pathWeight (p.map liftEdge) = pathWeight p := by
  simp [pathWeight, liftEdge, Function.comp_def]

/-- A path in the extended graph that avoids starting at the new vertex uses only lifted
edges. -/
private theorem extPath_lifted {n : Nat} {iatoms : List (Edge n)} :
    ∀ {s t : Fin (n + 1)} {p : List (Edge (n + 1))}, s ≠ Fin.last n →
      GPath Edge.source Edge.target (extEdges iatoms) s t p →
      GPath Edge.source Edge.target (iatoms.map liftEdge) s t p := by
  intro s t p hs hp
  induction p generalizing s with
  | nil => exact gPath_nil.mpr (gPath_nil.mp hp)
  | cons a p ih =>
      rw [gPath_cons] at hp ⊢
      obtain ⟨ha, has, hp⟩ := hp
      refine ⟨?_, has, ih (extEdges_target_ne_last ha) hp⟩
      simp only [extEdges, List.mem_append] at ha
      rcases ha with ha | ha
      · exact ha
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
        exact absurd has.symm hs

/-- A reachable negative cycle of the extended graph gives a negative cycle of the input. -/
private theorem negCycle_of_reachable {n : Nat} {iatoms : List (Edge n)}
    (h : HasReachableNegativeCycle (extEdges iatoms) (Fin.last n)) :
    ∃ (base : Fin n) (cyc : List (Edge n)),
      IsWeightedPath iatoms base base cyc ∧ cyc ≠ [] ∧ pathWeight cyc < 0 := by
  obtain ⟨w⟩ := h
  have hcyc := (isWeightedPath_iff _ _ _ _).mp w.cycle_valid
  obtain ⟨a, ha, hab⟩ := gPath_end_mem hcyc w.cycle_nonempty
  have hb : w.base ≠ Fin.last n := hab ▸ extEdges_target_ne_last ha
  obtain ⟨b, hb'⟩ := Fin.exists_castSucc_eq.mpr hb
  have hlift := extPath_lifted hb hcyc
  rw [← hb'] at hlift
  obtain ⟨q, hq, hqc⟩ := gPath_lift (L := iatoms) liftEdge Fin.castSucc
    (Fin.castSucc_injective n) (fun _ => rfl) (fun _ => rfl) hlift
  refine ⟨b, q, (isWeightedPath_iff _ _ _ _).mpr hq, ?_, ?_⟩
  · rintro rfl
    exact w.cycle_nonempty hqc.symm
  · rw [← pathWeight_map_liftEdge, hqc]
    exact w.cycle_negative

/-- Bellman-Ford distances on the extended graph satisfy the triangle inequality along every
edge whose source has a finite distance. -/
private theorem distance_triangle {m : Nat} {edges : List (Edge m)} {source : Fin m}
    {result : Distances m}
    (hRun : (bellmanFord edges source).ret = Result.distances result) {e : Edge m}
    (he : e ∈ edges) {ds : Int} (hds : result.distance.get e.source = some ds) :
    ∃ dt, result.distance.get e.target = some dt ∧ dt ≤ ds + e.weight := by
  obtain ⟨P, hP, hPw⟩ := bellmanFord_distance_realized hRun hds
  have hPe := isWeightedPath_append_edge hP he rfl rfl
  have hreach : (toDirectedAdjacency edges).Reachable source e.target :=
    reachable_iff_exists_isWeightedPath.mpr ⟨_, hPe⟩
  obtain ⟨dt, hdt⟩ := Option.ne_none_iff_exists'.mp
    (fun hnone => (bellmanFord_distance_eq_none_iff hRun).mp hnone hreach)
  refine ⟨dt, hdt, ?_⟩
  have := bellmanFord_distance_minimal hRun hdt hPe
  rwa [pathWeight_append_edge, hPw] at this

/-- Every vertex of the input has a finite distance from the new vertex. -/
private theorem distance_finite {n : Nat} {iatoms : List (Edge n)} {result : Distances (n + 1)}
    (hRun : (bellmanFord (extEdges iatoms) (Fin.last n)).ret = Result.distances result)
    (v : Fin n) : ∃ d, result.distance.get (Fin.castSucc v) = some d := by
  have hpath : IsWeightedPath (extEdges iatoms) (Fin.last n) (Fin.castSucc v)
      [⟨Fin.last n, Fin.castSucc v, 0⟩] :=
    (isWeightedPath_iff _ _ _ _).mpr
      (gPath_cons.mpr ⟨zeroEdge_mem_extEdges iatoms v, rfl, gPath_nil.mpr rfl⟩)
  have hreach : (toDirectedAdjacency (extEdges iatoms)).Reachable (Fin.last n)
      (Fin.castSucc v) := reachable_iff_exists_isWeightedPath.mpr ⟨_, hpath⟩
  exact Option.ne_none_iff_exists'.mp
    (fun hnone => (bellmanFord_distance_eq_none_iff hRun).mp hnone hreach)

/-- Without a negative cycle in the input, Bellman-Ford on the extended graph returns distances,
and their negatives are a solution of the integer constraints. -/
private theorem int_solution_of_no_negCycle {n : Nat} {iatoms : List (Edge n)}
    (h : ¬ ∃ (base : Fin n) (cyc : List (Edge n)),
      IsWeightedPath iatoms base base cyc ∧ cyc ≠ [] ∧ pathWeight cyc < 0) :
    ∃ v : Fin n → Int, ∀ e ∈ iatoms, v e.source - v e.target ≤ e.weight := by
  obtain ⟨result, hRun⟩ :=
    (bellmanFord_returns_distances_iff (extEdges iatoms) (Fin.last n)).mpr
      (fun hr => h (negCycle_of_reachable hr))
  refine ⟨fun x => -(result.distance.get (Fin.castSucc x)).getD 0, ?_⟩
  intro e he
  obtain ⟨ds, hds⟩ := distance_finite hRun e.source
  obtain ⟨dt, hdt, hle⟩ := distance_triangle hRun (liftEdge_mem_extEdges he) hds
  change result.distance.get (Fin.castSucc e.target) = some dt at hdt
  simp only [hds, hdt, Option.getD_some]
  change dt ≤ ds + e.weight at hle
  omega

/-- A negative cycle of the input lifts to a negative cycle reachable from the new vertex. -/
private theorem reachable_of_negCycle {n : Nat} {iatoms : List (Edge n)}
    (h : ∃ (base : Fin n) (cyc : List (Edge n)),
      IsWeightedPath iatoms base base cyc ∧ cyc ≠ [] ∧ pathWeight cyc < 0) :
    HasReachableNegativeCycle (extEdges iatoms) (Fin.last n) := by
  obtain ⟨base, cyc, hcyc, -, hneg⟩ := h
  by_contra hnr
  obtain ⟨result, hRun⟩ :=
    (bellmanFord_returns_distances_iff (extEdges iatoms) (Fin.last n)).mpr hnr
  obtain ⟨D, hD⟩ := distance_finite hRun base
  obtain ⟨P, hP, hPw⟩ := bellmanFord_distance_realized hRun hD
  have hlift : GPath Edge.source Edge.target (extEdges iatoms) (Fin.castSucc base)
      (Fin.castSucc base) (cyc.map liftEdge) :=
    gPath_map liftEdge Fin.castSucc (fun _ => rfl) (fun _ => rfl)
      (fun _ he => liftEdge_mem_extEdges he) ((isWeightedPath_iff _ _ _ _).mp hcyc)
  have hall : IsWeightedPath (extEdges iatoms) (Fin.last n) (Fin.castSucc base)
      (P ++ cyc.map liftEdge) :=
    (isWeightedPath_iff _ _ _ _).mpr (gPath_append ((isWeightedPath_iff _ _ _ _).mp hP) hlift)
  have hmin := bellmanFord_distance_minimal hRun hD hall
  have hw : pathWeight (P ++ cyc.map liftEdge) = pathWeight P + pathWeight cyc := by
    rw [← pathWeight_map_liftEdge cyc]
    simp [pathWeight, List.map_append, List.sum_append]
  rw [hw, hPw] at hmin
  omega

/-! ### Clearing denominators -/

private theorem num_cast_of_eq_intCast {q : ℚ} {k : Int} (h : q = (k : ℚ)) :
    ((q.num : Int) : ℚ) = q := by
  subst h
  simp

private theorem pathWeight_scale {n : Nat} (d : Nat) (cyc : List (Fin n × Fin n × ℚ))
    (hint : ∀ a ∈ cyc, ∃ k : Int, a.2.2 * (d : ℚ) = (k : ℚ)) :
    ((pathWeight (cyc.map (scaleRatAtom d)) : Int) : ℚ) = (d : ℚ) * ratPathWeight cyc := by
  induction cyc with
  | nil => simp [pathWeight, ratPathWeight]
  | cons a cyc ih =>
      have ha : ∃ k : Int, a.2.2 * (d : ℚ) = (k : ℚ) := hint a (List.mem_cons_self ..)
      obtain ⟨k, hk⟩ := ha
      have ih' := ih (fun b hb => hint b (List.mem_cons_of_mem _ hb))
      simp only [pathWeight, ratPathWeight, List.map_cons, List.sum_cons, Int.cast_add] at ih' ⊢
      rw [ih', show (scaleRatAtom d a).weight = (a.2.2 * (d : ℚ)).num from rfl,
        num_cast_of_eq_intCast hk]
      ring

private theorem isRatPath_scale {n : Nat} (d : Nat) {qatoms : List (Fin n × Fin n × ℚ)}
    {base : Fin n} {cyc : List (Fin n × Fin n × ℚ)} (h : IsRatPath qatoms base base cyc) :
    IsWeightedPath (scaleRatoms d qatoms) base base (cyc.map (scaleRatAtom d)) :=
  (isWeightedPath_iff _ _ _ _).mpr
    (gPath_map (src := fun a => a.1) (tgt := fun a => a.2.1) (src' := Edge.source)
      (tgt' := Edge.target) (scaleRatAtom d) id (fun _ => rfl) (fun _ => rfl)
      (fun _ ha => List.mem_map_of_mem ha) ((isRatPath_iff _ _ _ _).mp h))

/-- The product of the denominators clears every bound. -/
private theorem common_denominator {n : Nat} (qatoms : List (Fin n × Fin n × ℚ)) :
    0 < (qatoms.map fun a => a.2.2.den).prod ∧
      ∀ a ∈ qatoms, ∃ k : Int,
        a.2.2 * (((qatoms.map fun a => a.2.2.den).prod : Nat) : ℚ) = (k : ℚ) := by
  constructor
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨a, -, ha⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    exact a.2.2.den_ne_zero ha
  · intro a ha
    obtain ⟨m, hm⟩ : a.2.2.den ∣ (qatoms.map fun a => a.2.2.den).prod :=
      List.dvd_prod (List.mem_map_of_mem ha)
    refine ⟨a.2.2.num * m, ?_⟩
    rw [hm, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    ring

/-- **Difference logic and negative cycles.** Let `F` be a conjunction of
difference atoms `x - y ≤ c`, with rational bounds (valuations over `ℚ`) or
with integer bounds (valuations over `ℤ`); a variable `x₀` fixed to `0` may be
used to express bounds `x ≤ c` as `x - x₀ ≤ c`. Let `G` be the weighted
directed graph whose vertices are the variables of `F`, with an edge from `x`
to `y` of weight `c` for each atom `x - y ≤ c`. Then `F` is unsatisfiable if
and only if `G` has a cycle of negative total weight. For rational bounds,
multiplying all of them by a common positive denominator gives integer
weights and preserves the sign of every cycle weight. A negative cycle can
then be detected with the Bellman-Ford algorithm, run from an added vertex
with an edge of weight `0` to every vertex, which makes
`(|V| + 1) * (|E| + |V|)` relaxation checks on the extended graph.

Variables are modelled by `Fin n`, so finiteness is built in; parts 1–3
quantify over a vertex of `Fin n` (the anchor `x₀` or a cycle's base), so they
are vacuous for `n = 0`; the Bellman-Ford part is not. Fixing the anchor `x₀`
to `0` is without loss of
generality by translation invariance of difference constraints. The
Bellman-Ford detection and counting conclusions are the instances of
`Cslib.Algorithms.Lean.BellmanFord.bellmanFord_returns_negativeCycle_iff` and
`Cslib.Algorithms.Lean.BellmanFord.bellmanFord_relaxationChecks_eq_mul` at the
extended graph. The extended edge list is fixed to be exactly the lifted
input edges followed by one `0`-edge per vertex, so membership plus a length
equation (which duplicate input edges would defeat) is not used.

Source: U. Waldmann, _Automated Reasoning II_, lecture notes, Max Planck
Institute for Informatics, summer semester 2024,
`https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf`,
Section 1.8, difference logic and the negative-cycle criterion with the
Bellman-Ford bound, pp. 20–21. -/
public theorem difference_logic_negative_cycle :
  ∀ (n : Nat),
    ((∀ (qatoms : List (Fin n × Fin n × ℚ)) (x₀ : Fin n),
      ((∃ v : Fin n → ℚ,
        v x₀ = 0 ∧ ∀ a ∈ qatoms, v a.1 - v a.2.1 ≤ a.2.2) ↔
        ¬ ∃ (base : Fin n) (cyc : List (Fin n × Fin n × ℚ)),
          IsRatPath qatoms base base cyc ∧ cyc ≠ [] ∧
            ratPathWeight cyc < 0)) ∧
    (∀ (iatoms : List (Edge n)) (x₀ : Fin n),
      ((∃ v : Fin n → Int,
        v x₀ = 0 ∧
          ∀ e ∈ iatoms, v e.source - v e.target ≤ e.weight) ↔
        ¬ ∃ (base : Fin n) (cyc : List (Edge n)),
          IsWeightedPath iatoms base base cyc ∧ cyc ≠ [] ∧
            pathWeight cyc < 0)) ∧
    (∀ (qatoms : List (Fin n × Fin n × ℚ)) (d : Nat),
      0 < d → (∀ a ∈ qatoms, ∃ k : Int, a.2.2 * (d : ℚ) = (k : ℚ)) →
      ((∀ (base : Fin n) (cyc : List (Fin n × Fin n × ℚ)),
        IsRatPath qatoms base base cyc →
        IsWeightedPath (scaleRatoms d qatoms) base base
          (cyc.map (scaleRatAtom d))) ∧
      (∀ (base : Fin n) (cyc : List (Fin n × Fin n × ℚ)),
        IsRatPath qatoms base base cyc →
        ((pathWeight (cyc.map (scaleRatAtom d)) : ℚ) =
          (d : ℚ) * ratPathWeight cyc))))) ∧
    (∀ (iatoms : List (Edge n)) (ext : List (Edge (n + 1))),
      ext = (iatoms.map fun e =>
        (⟨Fin.castSucc e.source, Fin.castSucc e.target,
          e.weight⟩ : Edge (n + 1))) ++
        ((List.finRange n).map fun v =>
          (⟨Fin.last n, Fin.castSucc v, 0⟩ : Edge (n + 1))) →
      (((∃ w, (bellmanFord ext (Fin.last n)).ret =
          Result.negativeCycle w) ↔
        ∃ (base : Fin n) (cyc : List (Edge n)),
          IsWeightedPath iatoms base base cyc ∧ cyc ≠ [] ∧
            pathWeight cyc < 0) ∧
      (bellmanFord ext (Fin.last n)).time.relaxationChecks =
        (n + 1) * (iatoms.length + n))) := by
  intro n
  -- The integer criterion.
  have intCrit : ∀ (iatoms : List (Edge n)) (x₀ : Fin n),
      ((∃ v : Fin n → Int, v x₀ = 0 ∧ ∀ e ∈ iatoms, v e.source - v e.target ≤ e.weight) ↔
        ¬ ∃ (base : Fin n) (cyc : List (Edge n)),
          IsWeightedPath iatoms base base cyc ∧ cyc ≠ [] ∧ pathWeight cyc < 0) := by
    intro iatoms x₀
    constructor
    · rintro ⟨v, -, hv⟩ ⟨base, cyc, hcyc, -, hneg⟩
      have := gPath_telescope v Edge.weight hv ((isWeightedPath_iff _ _ _ _).mp hcyc)
      simp only [sub_self] at this
      exact absurd hneg (not_lt.mpr this)
    · intro h
      obtain ⟨v, hv⟩ := int_solution_of_no_negCycle h
      refine ⟨fun x => v x - v x₀, sub_self _, fun e he => ?_⟩
      have := hv e he
      simp only
      omega
  refine ⟨⟨fun qatoms x₀ => ?_, intCrit, fun qatoms d _ hint => ⟨fun base cyc h =>
    isRatPath_scale d h, fun base cyc h => pathWeight_scale d cyc
      (fun a ha => hint a (((isRatPath_iff _ _ _ _).mp h).1 a ha))⟩⟩, ?_⟩
  · -- The rational criterion, by clearing denominators.
    constructor
    · rintro ⟨v, -, hv⟩ ⟨base, cyc, hcyc, -, hneg⟩
      have := gPath_telescope v (fun a => a.2.2) hv ((isRatPath_iff _ _ _ _).mp hcyc)
      simp only [sub_self] at this
      exact absurd hneg (not_lt.mpr this)
    · intro h
      obtain ⟨hdpos, hint⟩ := common_denominator qatoms
      set d := (qatoms.map fun a => a.2.2.den).prod with hd
      have hnoint : ¬ ∃ (base : Fin n) (cyc : List (Edge n)),
          IsWeightedPath (scaleRatoms d qatoms) base base cyc ∧ cyc ≠ [] ∧
            pathWeight cyc < 0 := by
        rintro ⟨base, cyc, hcyc, hne, hneg⟩
        obtain ⟨q, hq, rfl⟩ := gPath_lift (L := qatoms) (src := fun a => a.1)
          (tgt := fun a => a.2.1) (src' := Edge.source) (tgt' := Edge.target) (scaleRatAtom d) id
          Function.injective_id (fun _ => rfl) (fun _ => rfl)
          ((isWeightedPath_iff _ _ _ _).mp hcyc)
        refine h ⟨base, q, (isRatPath_iff _ _ _ _).mpr hq, ?_, ?_⟩
        · rintro rfl
          exact hne rfl
        · have hw := pathWeight_scale d q (fun a ha => hint a (hq.1 a ha))
          have hneg' : ((pathWeight (q.map (scaleRatAtom d)) : Int) : ℚ) < 0 := by
            exact_mod_cast hneg
          have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
          rw [hw] at hneg'
          by_contra hge
          exact absurd hneg' (not_lt.mpr (mul_nonneg hdq.le (not_lt.mp hge)))
      obtain ⟨v, hv0, hv⟩ := (intCrit (scaleRatoms d qatoms) x₀).mpr hnoint
      have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
      refine ⟨fun x => (v x : ℚ) / d, by simp [hv0], fun a ha => ?_⟩
      have h1 := hv (scaleRatAtom d a) (List.mem_map_of_mem ha)
      obtain ⟨k, hk⟩ := hint a ha
      change v a.1 - v a.2.1 ≤ (a.2.2 * (d : ℚ)).num at h1
      have h2 : ((v a.1 : ℚ) - (v a.2.1 : ℚ)) ≤ a.2.2 * (d : ℚ) := by
        rw [← num_cast_of_eq_intCast hk]
        exact_mod_cast h1
      simp only
      rw [← sub_div, div_le_iff₀ hdq]
      exact h2
  · -- Bellman-Ford on the extended graph.
    intro iatoms ext hext
    have hext' : ext = extEdges iatoms := hext
    subst hext'
    refine ⟨⟨fun ⟨w, _⟩ => negCycle_of_reachable ⟨w⟩, fun h =>
      (bellmanFord_returns_negativeCycle_iff _ _).mpr (reachable_of_negCycle h)⟩, ?_⟩
    rw [bellmanFord_relaxationChecks_eq_mul]
    simp [extEdges]

end Cslib.DifferenceLogicWanted
