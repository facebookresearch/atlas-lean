/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UetUctSchedulingDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to UET-UCT scheduling

The SAT-to-clique reduction gives a graph and a threshold `k`. In the complement graph,
an independent set of size `k` exists exactly when the constructed schedule meets deadline 11.
A chain of eleven jobs fixes the clock. Each vertex job must start at time 2 or 3, and filler
jobs force at least `k` vertex jobs into the later slot. For each edge, three parallel paths
from each endpoint force a processor conflict if both endpoints start late.

The encoding emits each group of precedence arcs in polynomial time. Malformed inputs are
rejected, so the reduction preserves the decision on every bit string.

## Main result

* `MetaMathlibExt.Complexity.NPComplete.UetUctScheduling.satDec_polyManyOneRed_uetUctScheduling`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UetUctScheduling

open BitstringEncoding
open Cslib.Complexity.Karp

private abbrev Jobs (n e k : ℕ) :=
  Fin 11 ⊕ (Fin n ⊕ ((Fin e × Fin 9) ⊕ Fin (9 * e + k)))

private def clock {n e k : ℕ} (t : Fin 11) : Jobs n e k := .inl t
private def vertex {n e k : ℕ} (u : Fin n) : Jobs n e k := .inr (.inl u)
private def localJob {n e k : ℕ} (j : Fin e) (a : Fin 9) : Jobs n e k :=
  .inr (.inr (.inl (j, a)))
private def filler {n e k : ℕ} (i : Fin (9 * e + k)) : Jobs n e k := .inr (.inr (.inr i))

private def instanceSize (n e k : ℕ) := 11 + (n + (e * 9 + (9 * e + k)))

private def jobEquiv (n e k : ℕ) : Jobs n e k ≃ Fin (instanceSize n e k) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

private def jobNumber {n e k : ℕ} (j : Jobs n e k) : ℕ := jobEquiv n e k j

@[simp] private theorem number_clock {n e k : ℕ} (t : Fin 11) :
    jobNumber (clock (n := n) (e := e) (k := k) t) = t := by
  rfl

@[simp] private theorem number_vertex {n e k : ℕ} (u : Fin n) :
    jobNumber (vertex (e := e) (k := k) u) = 11 + u := by
  rfl

@[simp] private theorem number_local {n e k : ℕ} (j : Fin e) (a : Fin 9) :
    jobNumber (localJob (n := n) (k := k) j a) = 11 + n + 9 * j + a := by
  change 11 + (n + (finProdFinEquiv (j, a)).val) = _
  rw [finProdFinEquiv_apply_val]
  change 11 + (n + (a.val + 9 * j.val)) = _
  omega

@[simp] private theorem number_filler {n e k : ℕ} (i : Fin (9 * e + k)) :
    jobNumber (filler (n := n) i) = 11 + n + 9 * e + i := by
  change 11 + (n + (e * 9 + i.val)) = _
  omega

private def clockArcs : List (ℕ × ℕ) := (List.range 10).map fun t => (t, t + 1)

private def vertexArcs (u : ℕ) : List (ℕ × ℕ) := [(0, 11 + u), (11 + u, 5)]

private def windowArcs (lo hi j : ℕ) : List (ℕ × ℕ) := [(lo, j), (j, hi)]

private def edgeBlock {α : Type} (c : Fin 11 → α) (a : Fin 9 → α) (u v : α) :
    List (α × α) :=
  [(u, a 0), (u, a 1), (u, a 2), (a 0, a 6), (a 1, a 6), (a 2, a 6),
    (v, a 3), (v, a 4), (v, a 5), (a 3, a 7), (a 4, a 7), (a 5, a 7),
    (a 6, c 9), (a 7, c 9), (c 6, a 8), (a 8, c 10), (a 6, a 8), (a 7, a 8)]

private def edgeArcs (n j : ℕ) (edge : ℕ × ℕ) : List (ℕ × ℕ) :=
  edgeBlock Fin.val (fun a => 11 + n + 9 * j + a.val) (11 + edge.1) (11 + edge.2)

private def paddingArcs (n e i : ℕ) : List (ℕ × ℕ) :=
  windowArcs 0 4 (11 + n + 9 * e + i)

private abbrev schedulingInstance (k n : ℕ) (es : List (ℕ × ℕ)) : UetUctSchedulingInstance :=
  let e := es.length
  (1 + n + 9 * e, List.replicate (instanceSize n e k) 1,
    clockArcs ++ (List.range n).flatMap vertexArcs ++
      (List.range e).flatMap (fun j => edgeArcs n j (es.getD j (0, 0))) ++
      (List.range (9 * e + k)).flatMap (paddingArcs n e), 11)

private def taskIndex {n e k : ℕ} (j : Jobs n e k) :
    Fin (List.replicate (instanceSize n e k) (1 : ℕ)).length :=
  ⟨jobNumber j, by simpa only [List.length_replicate, jobNumber] using (jobEquiv n e k j).isLt⟩

private theorem taskIndex_injective {n e k : ℕ} :
    Function.Injective (@taskIndex n e k) :=
  fun _ _ h => by
    have he := congrArg Fin.val h
    exact (jobEquiv n e k).injective (Fin.ext he)

private theorem taskIndex_surjective {n e k : ℕ} :
    Function.Surjective (@taskIndex n e k) := by
  intro j
  let u : Fin (instanceSize n e k) := ⟨j, by simpa using j.isLt⟩
  obtain ⟨v, hv⟩ := (jobEquiv n e k).surjective u
  have he := congrArg Fin.val hv
  exact ⟨v, Fin.ext he⟩

private def BoundedEdges (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n

private def leftEnd {n : ℕ} {es : List (ℕ × ℕ)} (hb : BoundedEdges n es) (j : Fin es.length) :
    Fin n :=
  ⟨es[j].1, (hb _ (List.getElem_mem j.isLt)).1⟩

private def rightEnd {n : ℕ} {es : List (ℕ × ℕ)} (hb : BoundedEdges n es) (j : Fin es.length) :
    Fin n :=
  ⟨es[j].2, (hb _ (List.getElem_mem j.isLt)).2⟩

private def jobArcs {n : ℕ} {es : List (ℕ × ℕ)} (k : ℕ) (hb : BoundedEdges n es) :
    List (Jobs n es.length k × Jobs n es.length k) :=
  (List.finRange 10).map (fun t => (clock t.castSucc, clock t.succ)) ++
  (List.finRange n).flatMap (fun u => [(clock 0, vertex u), (vertex u, clock 5)]) ++
  (List.finRange es.length).flatMap (fun j =>
    edgeBlock clock (localJob j) (vertex (leftEnd hb j)) (vertex (rightEnd hb j))) ++
  (List.finRange (9 * es.length + k)).flatMap (fun i => [(clock 0, filler i), (filler i, clock 4)])

private theorem map_finRange_flatMap {α : Type} (n : ℕ) (f : Fin n → List α)
    (g : ℕ → List α) (h : ∀ i, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  simp only [funext h, ← List.flatMap_map, List.map_coe_finRange_eq_range]

private theorem arcs_eq {k n : ℕ} {es : List (ℕ × ℕ)} (hb : BoundedEdges n es) :
    (jobArcs k hb).map (Prod.map (@jobNumber n es.length k) (@jobNumber n es.length k)) =
      (schedulingInstance k n es).2.2.1 := by
  have hclock : ((List.finRange 10).map (fun (t : Fin 10) =>
      ((clock t.castSucc, clock t.succ) : Jobs n es.length k × Jobs n es.length k))).map
        (Prod.map (@jobNumber n es.length k) (@jobNumber n es.length k)) = clockArcs := by
    simp only [clockArcs, ← List.map_coe_finRange_eq_range, List.map_map, Function.comp_def,
      Prod.map_apply, number_clock, Fin.val_castSucc, Fin.val_succ]
  have hv : (List.finRange n).flatMap (fun u =>
      [(clock (k := k) (e := es.length) 0, vertex u), (vertex u, clock 5)].map
        (Prod.map (@jobNumber n es.length k) (@jobNumber n es.length k))) =
      (List.range n).flatMap vertexArcs := by
    apply map_finRange_flatMap
    intro i
    simp [vertexArcs]
  have he : (List.finRange es.length).flatMap (fun j =>
      (edgeBlock (clock (k := k)) (localJob j) (vertex (leftEnd hb j))
        (vertex (rightEnd hb j))).map
          (Prod.map (@jobNumber n es.length k) (@jobNumber n es.length k))) =
      (List.range es.length).flatMap (fun j => edgeArcs n j (es.getD j (0, 0))) := by
    apply map_finRange_flatMap
    intro j
    simp [edgeBlock, edgeArcs, leftEnd, rightEnd]
  have hf : (List.finRange (9 * es.length + k)).flatMap (fun i =>
      [(clock (n := n) (e := es.length) (k := k) 0, filler i), (filler i, clock 4)].map
        (Prod.map (@jobNumber n es.length k) (@jobNumber n es.length k))) =
      (List.range (9 * es.length + k)).flatMap (paddingArcs n es.length) := by
    apply map_finRange_flatMap
    intro i
    simp [paddingArcs, windowArcs]
  simp only [jobArcs, List.map_append, List.map_flatMap, hclock, hv, he, hf]

private abbrev Machines (n e : ℕ) := Option (Fin n ⊕ (Fin e × Fin 9))

private noncomputable def machineEquiv (n e : ℕ) : Machines n e ≃ Fin (1 + n + 9 * e) :=
  Fintype.equivOfCardEq
    (by simp [Machines, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])

private structure Schedule {n : ℕ} {es : List (ℕ × ℕ)} (k : ℕ) (hb : BoundedEdges n es) where
  time : Jobs n es.length k → ℕ
  machine : Jobs n es.length k → Machines n es.length
  unique : ∀ a b, time a = time b → machine a = machine b → a = b
  precedes : ∀ a b, (a, b) ∈ jobArcs k hb →
    time a + (if machine a = machine b then 1 else 2) ≤ time b
  deadline : ∀ a, time a < 11

private theorem arc_iff {k n : ℕ} {es : List (ℕ × ℕ)} (hb : BoundedEdges n es)
    (a b : Jobs n es.length k) :
    Arc (schedulingInstance k n es) (taskIndex a) (taskIndex b) ↔ (a, b) ∈ jobArcs k hb := by
  change (jobNumber a, jobNumber b) ∈ (schedulingInstance k n es).2.2.1 ↔ _
  rw [← arcs_eq hb]
  constructor
  · intro h
    obtain ⟨⟨c, d⟩, hcd, he⟩ := List.mem_map.mp h
    have h₁ : c = a := (jobEquiv _ _ _).injective (Fin.ext (congrArg Prod.fst he))
    have h₂ : d = b := (jobEquiv _ _ _).injective (Fin.ext (congrArg Prod.snd he))
    simpa only [h₁, h₂] using hcd
  · exact List.mem_map_of_mem

private theorem schedule_iff {k n : ℕ} {es : List (ℕ × ℕ)} (hb : BoundedEdges n es) :
    UetUctSchedulingFeasible (schedulingInstance k n es) ↔ Nonempty (Schedule k hb) := by
  let eq := machineEquiv n es.length
  constructor
  · rintro ⟨S, P, hd, hnear, hfar, ht⟩
    refine ⟨⟨S ∘ taskIndex, eq.symm ∘ P ∘ taskIndex, ?_, ?_, ?_⟩⟩
    · intro a b hS hP
      by_contra hn
      exact hd _ _ (fun he => hn (taskIndex_injective he)) (eq.symm.injective hP) hS
    · intro a b h
      have he := (arc_iff hb a b).mpr h
      by_cases hp : P (taskIndex a) = P (taskIndex b)
      · have hp' : (eq.symm ∘ P ∘ taskIndex) a = (eq.symm ∘ P ∘ taskIndex) b :=
          congrArg eq.symm hp
        rw [ite_eq_left hp']
        exact hnear _ _ he hp
      · have hp' : (eq.symm ∘ P ∘ taskIndex) a ≠ (eq.symm ∘ P ∘ taskIndex) b :=
          fun h => hp (eq.symm.injective h)
        rw [ite_eq_right hp']
        exact hfar _ _ he hp
    · intro a
      exact ht (taskIndex a)
  · rintro ⟨sc⟩
    let e := Equiv.ofBijective (@taskIndex n es.length k)
      ⟨taskIndex_injective, taskIndex_surjective⟩
    refine ⟨sc.time ∘ e.symm, eq ∘ sc.machine ∘ e.symm, ?_, ?_, ?_, ?_⟩
    · intro a b hn hp hs
      exact hn (e.symm.injective (sc.unique _ _ hs (eq.injective hp)))
    · intro a b hab hp
      have hArc : Arc (schedulingInstance k n es) (taskIndex (e.symm a))
          (taskIndex (e.symm b)) := by
        change Arc (schedulingInstance k n es) (e (e.symm a)) (e (e.symm b))
        rwa [e.apply_symm_apply, e.apply_symm_apply]
      have h := sc.precedes _ _ ((arc_iff hb _ _).mp hArc)
      have hm : sc.machine (e.symm a) = sc.machine (e.symm b) := eq.injective hp
      rw [ite_eq_left hm] at h
      exact h
    · intro a b hab hp
      have hArc : Arc (schedulingInstance k n es) (taskIndex (e.symm a))
          (taskIndex (e.symm b)) := by
        change Arc (schedulingInstance k n es) (e (e.symm a)) (e (e.symm b))
        rwa [e.apply_symm_apply, e.apply_symm_apply]
      have h := sc.precedes _ _ ((arc_iff hb _ _).mp hArc)
      have hd : sc.machine (e.symm a) ≠ sc.machine (e.symm b) :=
        fun he => hp (congrArg eq he)
      rw [ite_eq_right hd] at h
      exact h
    · intro j
      exact sc.deadline (e.symm j)

private theorem wellFormed_of_schedule {k n : ℕ} {es : List (ℕ × ℕ)} {hb : BoundedEdges n es}
    (sc : Schedule k hb) : WellFormed (schedulingInstance k n es) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp
  · intro p hp
    change p ∈ (schedulingInstance k n es).2.2.1 at hp
    rw [← arcs_eq hb] at hp
    obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨(taskIndex a).isLt, (taskIndex b).isLt⟩
  · intro j hj
    obtain ⟨S, P, _, hs, hd, _⟩ := (schedule_iff hb).mpr ⟨sc⟩
    have strict {a b} (h : Arc (schedulingInstance k n es) a b) : S a < S b := by
      by_cases hp : P a = P b
      · exact hs _ _ h hp
      · have := hd _ _ h hp
        omega
    have path {a b} (h : Relation.TransGen (Arc (schedulingInstance k n es)) a b) :
        S a < S b := by
      induction h with
      | single h => exact strict h
      | tail _ h ih => exact ih.trans (strict h)
    exact (Nat.lt_irrefl _) (path hj)

private theorem Schedule.strict {k n : ℕ} {es : List (ℕ × ℕ)} {hb : BoundedEdges n es}
    (sc : Schedule k hb) {a b} (h : (a, b) ∈ jobArcs k hb) : sc.time a + 1 ≤ sc.time b := by
  have := sc.precedes _ _ h
  split at this <;> omega

private theorem Schedule.far {k n : ℕ} {es : List (ℕ × ℕ)} {hb : BoundedEdges n es}
    (sc : Schedule k hb) {a b} (h : (a, b) ∈ jobArcs k hb)
    (hp : sc.machine a ≠ sc.machine b) : sc.time a + 2 ≤ sc.time b := by
  simpa only [hp, ite_false] using sc.precedes _ _ h

-- With only three slots of separation, a relay job must be adjacent to one endpoint.
-- Each endpoint can share its machine with at most one such relay job.
private theorem Schedule.relay {k n : ℕ} {es : List (ℕ × ℕ)} {hb : BoundedEdges n es}
    (sc : Schedule k hb) {a b x y z : Jobs n es.length k}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (a, x) ∈ jobArcs k hb ∧ (x, b) ∈ jobArcs k hb)
    (hy : (a, y) ∈ jobArcs k hb ∧ (y, b) ∈ jobArcs k hb)
    (hz : (a, z) ∈ jobArcs k hb ∧ (z, b) ∈ jobArcs k hb) :
    sc.time a + 4 ≤ sc.time b := by
  by_contra! h
  have splitRelay {r} (hr : (a, r) ∈ jobArcs k hb ∧ (r, b) ∈ jobArcs k hb) :
      (sc.time r = sc.time a + 1 ∧ sc.machine r = sc.machine a) ∨
      (sc.time r + 1 = sc.time b ∧ sc.machine r = sc.machine b) := by
    have h₁ := sc.strict hr.1
    have h₂ := sc.strict hr.2
    by_cases he : sc.time r = sc.time a + 1
    · exact Or.inl ⟨he, by
        by_contra hp
        have := sc.far hr.1 (Ne.symm hp)
        omega⟩
    · exact Or.inr ⟨by omega, by
        by_contra hp
        have := sc.far hr.2 hp
        omega⟩
  rcases splitRelay hx with hx' | hx' <;> rcases splitRelay hy with hy' | hy' <;>
    rcases splitRelay hz with hz' | hz' <;>
    first
    | exact hxy (sc.unique x y (by omega) (hx'.2.trans hy'.2.symm))
    | exact hxz (sc.unique x z (by omega) (hx'.2.trans hz'.2.symm))
    | exact hyz (sc.unique y z (by omega) (hy'.2.trans hz'.2.symm))

private theorem Schedule.clock_fixed {k n : ℕ} {es : List (ℕ × ℕ)} {hb : BoundedEdges n es}
    (sc : Schedule k hb) (t : Fin 11) :
    sc.time (clock t) = t.val ∧ sc.machine (clock t) = sc.machine (clock 0) := by
  have hArc (i : Fin 10) : (clock i.castSucc, clock i.succ) ∈ jobArcs k hb := by
    simp only [jobArcs, List.append_assoc, List.mem_append, List.mem_map]
    exact Or.inl ⟨i, List.mem_finRange _, rfl⟩
  have hStep (i : Fin 10) : sc.time (clock i.castSucc) + 1 ≤ sc.time (clock i.succ) :=
    sc.strict (hArc i)
  have lower (i : Fin 11) : i.val ≤ sc.time (clock i) := by
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih => exact (Nat.succ_le_succ ih).trans (hStep i)
  have upper (i : Fin 11) : sc.time (clock i) ≤ i.val := by
    induction i using Fin.reverseInduction with
    | last => exact Nat.le_of_lt_succ (sc.deadline _)
    | cast i ih => exact Nat.le_of_succ_le_succ ((hStep i).trans ih)
  have hTime (i : Fin 11) := Nat.le_antisymm (upper i) (lower i)
  have hMach (i : Fin 10) : sc.machine (clock i.succ) = sc.machine (clock i.castSucc) := by
    by_contra he
    have h := sc.far (hArc i) (Ne.symm he)
    rw [hTime, hTime] at h
    change i.val + 2 ≤ i.val + 1 at h
    omega
  refine ⟨hTime t, ?_⟩
  have hm (i : Fin 11) : sc.machine (clock i) = sc.machine (clock 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hMach i).trans ih
  exact hm t

private theorem Schedule.other_machine {k n : ℕ} {es : List (ℕ × ℕ)} {hb : BoundedEdges n es}
    (sc : Schedule k hb) {a : Jobs n es.length k} (ha : ∀ t, a ≠ clock t) (i : Fin 11) :
    sc.machine a ≠ sc.machine (clock i) := by
  intro h
  let t : Fin 11 := ⟨sc.time a, sc.deadline a⟩
  exact ha t (sc.unique _ _ (sc.clock_fixed t).1.symm
    (h.trans ((sc.clock_fixed i).2.trans (sc.clock_fixed t).2.symm)))

private theorem Schedule.late_budget {k n : ℕ} {es : List (ℕ × ℕ)} {hb : BoundedEdges n es}
    (sc : Schedule k hb) :
    ∃ s : Finset (Fin n), s.card = k ∧
      ∀ j : Fin es.length, ¬(leftEnd hb j ∈ s ∧ rightEnd hb j ∈ s) := by
  let late : Finset (Fin n) := Finset.univ.filter (fun u => sc.time (vertex u) = 3)
  have hv (u : Fin n) : 2 ≤ sc.time (vertex u) ∧ sc.time (vertex u) ≤ 3 := by
    have hm := sc.other_machine (a := vertex u) (by intro t; simp [vertex, clock])
    have h₀ := sc.far (a := clock 0) (b := vertex u) (by
      simp only [jobArcs, List.append_assoc, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inl ⟨u, List.mem_finRange _, by simp⟩)) (Ne.symm (hm 0))
    have h₁ := sc.far (a := vertex u) (b := clock 5) (by
      simp only [jobArcs, List.append_assoc, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inl ⟨u, List.mem_finRange _, by simp⟩)) (hm 5)
    rw [(sc.clock_fixed 0).1] at h₀
    rw [(sc.clock_fixed 5).1] at h₁
    exact ⟨by simpa using h₀, by change _ + 2 ≤ 5 at h₁; omega⟩
  have hf (i : Fin (9 * es.length + k)) : sc.time (filler i) = 2 := by
    have hm := sc.other_machine (a := filler i) (by intro t; simp [filler, clock])
    have h₀ := sc.far (a := clock 0) (b := filler i) (by
      simp only [jobArcs, List.append_assoc, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inr (Or.inr ⟨i, List.mem_finRange _, by simp⟩))) (Ne.symm (hm 0))
    have h₁ := sc.far (a := filler i) (b := clock 4) (by
      simp only [jobArcs, List.append_assoc, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inr (Or.inr ⟨i, List.mem_finRange _, by simp⟩))) (hm 4)
    rw [(sc.clock_fixed 0).1] at h₀
    rw [(sc.clock_fixed 4).1] at h₁
    change 0 + 2 ≤ _ at h₀
    change _ + 2 ≤ 4 at h₁
    omega
  let jobs : Option (↑(lateᶜ : Finset (Fin n)) ⊕ Fin (9 * es.length + k)) →
      Jobs n es.length k
    | none => clock 2
    | some (.inl u) => vertex u.val
    | some (.inr i) => filler i
  have hj : Function.Injective jobs := by
    rintro (_ | (u | i)) (_ | (v | j)) h <;>
      simp only [jobs, clock, vertex, filler, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq,
        reduceCtorEq] at h ⊢
    · exact Subtype.ext h
    · exact h
  have ht (i : Option (↑(lateᶜ : Finset (Fin n)) ⊕ Fin (9 * es.length + k))) :
      sc.time (jobs i) = 2 := by
    rcases i with _ | (u | j)
    · exact (sc.clock_fixed 2).1
    · have hn : sc.time (vertex u.val) ≠ 3 := by
        simpa only [Finset.mem_compl, late, Finset.mem_filter, Finset.mem_univ, true_and] using
          u.property
      have := hv u.val
      change sc.time (vertex u.val) = 2
      omega
    · exact hf j
  have hm : Function.Injective (sc.machine ∘ jobs) := fun i j h =>
    hj (sc.unique _ _ ((ht i).trans (ht j).symm) h)
  have hcard := Fintype.card_le_of_injective _ hm
  simp only [Machines, Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe] at hcard
  have hc := Finset.card_compl late
  have hl := Finset.card_le_univ late
  simp only [Fintype.card_fin] at hc hl
  obtain ⟨s, hs, hsk⟩ := Finset.exists_subset_card_eq (s := late) (show k ≤ late.card by omega)
  refine ⟨s, hsk, fun j h => ?_⟩
  have hl₀ : sc.time (vertex (leftEnd hb j)) = 3 := by simpa [late] using hs h.1
  have hl₁ : sc.time (vertex (rightEnd hb j)) = 3 := by simpa [late] using hs h.2
  let a := localJob (n := n) (k := k) j
  have block {x y} (he : (x, y) ∈ edgeBlock clock a
      (vertex (leftEnd hb j)) (vertex (rightEnd hb j))) : (x, y) ∈ jobArcs k hb := by
    simp only [jobArcs, List.append_assoc, List.mem_append, List.mem_flatMap]
    exact Or.inr (Or.inr (Or.inl ⟨j, List.mem_finRange _, he⟩))
  have hm (i : Fin 9) (t : Fin 11) := sc.other_machine (a := a i)
    (by intro r; simp [a, localJob, clock]) t
  have h₀ := sc.relay (a := vertex (leftEnd hb j)) (x := a 0) (y := a 1) (z := a 2) (b := a 6)
    (by simp [a, localJob]) (by simp [a, localJob]) (by simp [a, localJob])
    ⟨block (by simp [edgeBlock]), block (by simp [edgeBlock])⟩
    ⟨block (by simp [edgeBlock]), block (by simp [edgeBlock])⟩
    ⟨block (by simp [edgeBlock]), block (by simp [edgeBlock])⟩
  have h₁ := sc.relay (a := vertex (rightEnd hb j)) (x := a 3) (y := a 4) (z := a 5) (b := a 7)
    (by simp [a, localJob]) (by simp [a, localJob]) (by simp [a, localJob])
    ⟨block (by simp [edgeBlock]), block (by simp [edgeBlock])⟩
    ⟨block (by simp [edgeBlock]), block (by simp [edgeBlock])⟩
    ⟨block (by simp [edgeBlock]), block (by simp [edgeBlock])⟩
  have ub₀ := sc.far (b := clock 9) (block (x := a 6) (by simp [edgeBlock])) (hm 6 9)
  have ub₁ := sc.far (b := clock 9) (block (x := a 7) (by simp [edgeBlock])) (hm 7 9)
  have ub₂ := sc.far (b := clock 10) (block (x := a 8) (by simp [edgeBlock])) (hm 8 10)
  have hc₀ : sc.time (clock 9) = 9 := (sc.clock_fixed 9).1
  have hc₁ : sc.time (clock 10) = 10 := (sc.clock_fixed 10).1
  have sh₀ : sc.machine (a 6) = sc.machine (a 8) := by
    by_contra hn
    have := sc.far (block (x := a 6) (y := a 8) (by simp [edgeBlock])) hn
    omega
  have sh₁ : sc.machine (a 7) = sc.machine (a 8) := by
    by_contra hn
    have := sc.far (block (x := a 7) (y := a 8) (by simp [edgeBlock])) hn
    omega
  have he := sc.unique (a 6) (a 7) (by omega) (sh₀.trans sh₁.symm)
  simp [a, localJob] at he

private def relayTime (u v : ℕ) (a : Fin 9) : ℕ :=
  if a.val < 3 then u + 2
  else if a.val < 6 then v + 2
  else if a.val = 6 then u + 4
  else if a.val = 7 then v + 4
  else 8

private def relayMachine (u v : ℕ) (a : Fin 9) : Fin 9 :=
  if a = 8 then
    if u = 3 then 6 else if v = 3 then 7 else 8
  else a

private theorem relayTime_bounds {u v : ℕ} (hu : 2 ≤ u ∧ u ≤ 3) (hv : 2 ≤ v ∧ v ≤ 3)
    (a : Fin 9) : 4 ≤ relayTime u v a ∧ relayTime u v a ≤ 8 := by
  unfold relayTime
  split_ifs <;> omega

private theorem relayTime_last {u v : ℕ} (hu : 2 ≤ u ∧ u ≤ 3) (hv : 2 ≤ v ∧ v ≤ 3)
    {a : Fin 9} (h : relayTime u v a = 8) : a = 8 := by
  apply Fin.ext
  have := a.isLt
  unfold relayTime at h
  split_ifs at h <;> omega

private noncomputable def chosenSchedule {k n : ℕ} {es : List (ℕ × ℕ)} {hb : BoundedEdges n es}
    {s : Finset (Fin n)} (hs : s.card = k)
    (hind : ∀ j : Fin es.length, ¬(leftEnd hb j ∈ s ∧ rightEnd hb j ∈ s)) :
    Schedule k hb := by
  let spare : Fin (9 * es.length + k) ≃ (↑s ⊕ (Fin es.length × Fin 9)) :=
    Fintype.equivOfCardEq (by simp [hs, Nat.mul_comm, Nat.add_comm])
  let tv (u : Fin n) := if u ∈ s then 3 else 2
  let tg j := relayTime (tv (leftEnd hb j)) (tv (rightEnd hb j))
  let pg j := relayMachine (tv (leftEnd hb j)) (tv (rightEnd hb j))
  let pf (i : Fin (9 * es.length + k)) := (spare i).map Subtype.val id
  let T : Jobs n es.length k → ℕ
    | .inl c => c.val
    | .inr (.inl u) => tv u
    | .inr (.inr (.inl (j, a))) => tg j a
    | .inr (.inr (.inr _)) => 2
  let P : Jobs n es.length k → Machines n es.length
    | .inl _ => none
    | .inr (.inl u) => some (.inl u)
    | .inr (.inr (.inl (j, a))) => some (.inr (j, pg j a))
    | .inr (.inr (.inr i)) => some (pf i)
  have hv (u : Fin n) : 2 ≤ tv u ∧ tv u ≤ 3 := by
    dsimp [tv]
    split <;> omega
  have hg (j : Fin es.length) (a : Fin 9) : 4 ≤ tg j a ∧ tg j a ≤ 8 :=
    relayTime_bounds (hv _) (hv _) a
  have hi : Function.Injective pf := by
    intro a b he
    apply spare.injective
    cases ha : spare a <;> cases hb' : spare b <;>
      simp only [pf, ha, hb', Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, id_eq,
        reduceCtorEq] at he ⊢
    · exact Subtype.ext he
    · exact he
  have hpad (i : Fin (9 * es.length + k)) {u : Fin n} (he : pf i = .inl u) : tv u = 3 := by
    cases hh : spare i with
    | inl v =>
      have h' : v.val = u := by
        simpa only [pf, hh, Sum.map_inl, Sum.inl.injEq] using he
      subst u
      simp only [tv, ite_eq_left v.property]
    | inr v => simp [pf, hh] at he
  have hlocal (j : Fin es.length) {a b} (ht : tg j a = tg j b) (hp : pg j a = pg j b) :
      a = b := by
    by_cases ha : a = 8
    · subst a
      have ht' : tg j b = 8 := ht.symm
      exact (relayTime_last (hv _) (hv _) ht').symm
    by_cases hb' : b = 8
    · subst b
      have ht' : tg j a = 8 := ht
      exact relayTime_last (hv _) (hv _) ht'
    simpa [pg, relayMachine, ha, hb'] using hp
  refine ⟨T, P, ?_, ?_, ?_⟩
  · rintro (c | u | (⟨j, a⟩ | i)) (d | v | (⟨l, b⟩ | q)) ht hp
    all_goals simp only [T, P, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] at ht hp ⊢
    · exact Fin.ext ht
    · exact hp
    · have := hpad q hp.symm
      omega
    · obtain ⟨rfl, he⟩ := hp
      exact ⟨rfl, hlocal j ht he⟩
    · have := hg j a
      omega
    · have := hpad i hp
      omega
    · have := hg l b
      omega
    · exact hi hp
  · intro a b h
    simp only [jobArcs, List.append_assoc, List.mem_append, List.mem_map, List.mem_flatMap] at h
    rcases h with ⟨t, _, h⟩ | ⟨u, _, h⟩ | ⟨j, _, h⟩ | ⟨i, _, h⟩
    · cases h
      simp [T, P, clock]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> have := hv u <;>
        simp [T, P, vertex, clock] <;> omega
    · have hleft := hv (leftEnd hb j)
      have hright := hv (rightEnd hb j)
      have hne : ¬(tv (leftEnd hb j) = 3 ∧ tv (rightEnd hb j) = 3) := by
        simpa [tv] using hind j
      have times :
          (tv (leftEnd hb j) = 2 ∧ tv (rightEnd hb j) = 2) ∨
          (tv (leftEnd hb j) = 2 ∧ tv (rightEnd hb j) = 3) ∨
          (tv (leftEnd hb j) = 3 ∧ tv (rightEnd hb j) = 2) := by omega
      simp only [edgeBlock, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases times with ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
        simp [T, P, vertex, localJob, clock, tg, pg, hl, hr, relayTime, relayMachine]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T, P, clock, filler]
  · rintro (c | u | (⟨j, a⟩ | i))
    · exact c.isLt
    · have := hv u
      change tv u < 11
      omega
    · have := hg j a
      change tg j a < 11
      omega
    · change 2 < 11
      decide

private theorem encode_schedulingInstance {k n : ℕ} {es : List (ℕ × ℕ)} (hb : BoundedEdges n es) :
    uetUctSchedulingDec (bitEncode (schedulingInstance k n es)) = true ↔
      ∃ s : Finset (Fin n), s.card = k ∧
        ∀ j : Fin es.length, ¬(leftEnd hb j ∈ s ∧ rightEnd hb j ∈ s) := by
  simp only [uetUctSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [schedule_iff hb]
  constructor
  · rintro ⟨_, ⟨sc⟩⟩
    exact sc.late_budget
  · rintro ⟨s, hs, h⟩
    let sc := chosenSchedule hs h
    exact ⟨wellFormed_of_schedule sc, ⟨sc⟩⟩

/-! ### Polynomial-time emission -/

open ComplexityTheory Computability
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits cliqueToDensest)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

local notation "Bits" => List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyCountBits {field : Bits → Bits} (hf : IsPolyTime field) :
    IsPolyTime fun x => encodeNat (field x).length := by
  have lengthCode : IsPolyTime fun word : Bits => encodeNat word.length := by
    let initial (word : Bits) := Function.update
      (fun i : EmitSS.K => ([] : List (EmitSS.Γ i))) EmitSS.K.A
        (TM2Program.cnt EmitSS.U word.length)
    refine Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
      (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool) _
      (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl ?_
    intro word
    obtain ⟨state, output, run, result, _⟩ :=
      UnaryNat.run_raw word.length [] false (initial word)
        (by simp [initial]) (by simp [initial]) (by simp [initial])
        (by simp [initial]) (by simp [initial])
    exact ⟨state, output, by simpa [initial, TM2Program.cnt, UnaryNat.component] using run,
      by simpa [UnaryNat.component] using result⟩
  exact hf.comp lengthCode

-- The loop consumes a unary cursor from right to left and prepends each emitted block.
-- Removing a cursor bit releases enough padding for the next block in the output frame.
private noncomputable def reserve (p : Polynomial ℕ) (ctx fuel : Bits) : Bits :=
  List.replicate ((Polynomial.C 2 * Polynomial.X * p).eval
    (delimit ctx ++ fuel).length) false

private noncomputable def collecting (p : Polynomial ℕ) (ctx fuel out : Bits) : Bits :=
  delimit fuel ++ (delimit ctx ++ (delimit out ++ reserve p ctx fuel))

private def collectOut (s : Bits) : Bits := firstFrame (afterFrame (afterFrame s))

private noncomputable def collectNext (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let context := firstFrame (afterFrame s)
  let cursor := (firstFrame s).tail
  let block := f context cursor.length
  collecting p context cursor (block ++ collectOut s)

private def boundedStep (advance : Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else
    let next := advance s
    if decide (next.length ≤ s.length) then next else s

private theorem polyCollecting (p : Polynomial ℕ) {ctx fuel out : Bits → Bits}
    (hc : IsPolyTime ctx) (hf : IsPolyTime fuel) (ho : IsPolyTime out) :
    IsPolyTime fun x => collecting p (ctx x) (fuel x) (out x) :=
  polyPack hf (polyPack hc (polyPack ho
    ((polyPack hc hf).comp (polySize (Polynomial.C 2 * Polynomial.X * p)))))

private theorem collect_correct (p : Polynomial ℕ) (f : Bits → ℕ → Bits)
    (hsize : ∀ c u : Bits, (f c u.length).length ≤ p.eval (delimit c ++ u).length)
    (ctx fuel out : Bits) (t : ℕ) (ht : fuel.length ≤ t) :
    collectOut ((boundedStep (collectNext p f))^[t] (collecting p ctx fuel out)) =
      ((List.range fuel.length).flatMap (f ctx)) ++ out := by
  induction fuel generalizing out t with
  | nil =>
    have he : boundedStep (collectNext p f) (collecting p ctx [] out) =
        collecting p ctx [] out := by
      simp [boundedStep, collecting]
    rw [Function.iterate_fixed he]
    simp [collectOut, collecting]
  | cons b fuel ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      have ht' : fuel.length ≤ t := by simpa using ht
      let m := (delimit ctx ++ fuel).length
      have hm : (delimit ctx ++ b :: fuel).length = m + 1 := by
        simp [m, Nat.add_assoc]
      have hmul := Nat.mul_le_mul_left m
        (TM2Composition.eval_mono p (Nat.le_succ m))
      have hpad : m * p.eval m + (f ctx fuel.length).length ≤ (m + 1) * p.eval (m + 1) := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add hmul ((hsize ctx fuel).trans
          (TM2Composition.eval_mono p (Nat.le_succ m)))
      have size (u r : Bits) :
          (collecting p ctx u r).length = (2 * u.length + 1) + (2 * ctx.length + 1) +
            (2 * r.length + 1) +
            2 * ((delimit ctx ++ u).length * p.eval (delimit ctx ++ u).length) := by
        simp only [collecting, reserve, List.length_append, length_delimit, List.length_replicate,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Nat.mul_assoc]
        omega
      have hlen : (collecting p ctx fuel (f ctx fuel.length ++ out)).length ≤
          (collecting p ctx (b :: fuel) out).length := by
        rw [size, size, hm, List.length_append, List.length_cons]
        dsimp only [m] at hpad ⊢
        omega
      have he : collectNext p f (collecting p ctx (b :: fuel) out) =
          collecting p ctx fuel (f ctx fuel.length ++ out) := by
        simp only [collectNext, collectOut, collecting, firstFrame_delimit, afterFrame_delimit,
          List.tail_cons]
      rw [Function.iterate_succ_apply]
      have hstep : boundedStep (collectNext p f) (collecting p ctx (b :: fuel) out) =
          collecting p ctx fuel (f ctx fuel.length ++ out) := by
        unfold boundedStep
        rw [he]
        have hfirst : firstFrame (collecting p ctx (b :: fuel) out) = b :: fuel := by
          simp only [collecting, firstFrame_delimit]
        simp [hfirst, hlen]
      rw [hstep, ih _ _ ht']
      simp [List.range_succ, List.flatMap_append, List.append_assoc]

private theorem polyCollect {f : Bits → ℕ → Bits} {ctx fuel : Bits → Bits}
    (hEmit : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    (hc : IsPolyTime ctx) (hf : IsPolyTime fuel) :
    IsPolyTime fun s => (List.range (fuel s).length).flatMap (f (ctx s)) := by
  obtain ⟨p, hp⟩ := hEmit.length_bound
  have ho : IsPolyTime collectOut :=
    (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hctx := polyAfterFrame.comp polyFirstFrame
  have htail := polyFirstFrame.comp polyTail
  have hblock : IsPolyTime fun s =>
      f (firstFrame (afterFrame s)) (firstFrame s).tail.length := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hctx htail).comp hEmit
  have hn : IsPolyTime (collectNext p f) :=
    polyCollecting p hctx htail (polyAppend hblock ho)
  have check : IsPolyTime fun s => decide ((collectNext p f s).length ≤ s.length) :=
    (polyPair polyId hn).comp polyLengthLe
  have hstep : IsPolyTime (boundedStep (collectNext p f)) := by
    exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId (polyIte check hn polyId)
  have hi := hstep.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, boundedStep, decide_eq_true_eq]
    split_ifs <;> omega)
  have h := ((polyCollecting p hc hf (polyConst [])).comp hi).comp ho
  convert h using 2 with s
  have hs (c u : Bits) : (f c u.length).length ≤ p.eval (delimit c ++ u).length := by
    simpa only [firstFrame_delimit, afterFrame_delimit] using hp (delimit c ++ u)
  have hlen : (fuel s).length ≤
      (bitEncode (collecting p (ctx s) (fuel s) [])).length + 1 := by
    simp only [length_bitEncode_bits, collecting, List.length_append, length_delimit]
    omega
  simpa only [Function.comp_apply, List.append_nil] using
    (collect_correct p f hs (ctx s) (fuel s) [] _ hlen).symm

-- On a unary-prefixed word the same two-state scan can emit either field.
private def unaryField (takeHead : Bool) : Bits → Bits :=
  scan (fun reading b => (reading && b,
    if (if takeHead then reading && b else !reading) then [b] else [])) (fun _ => []) true

private theorem unary_split (k : ℕ) (r : Bits) :
    unaryField true (List.replicate k true ++ false :: r) = List.replicate k true ∧
    unaryField false (List.replicate k true ++ false :: r) = r := by
  have finished (p : Bool) (w : Bits) :
      scan (fun reading b : Bool => (reading && b,
        if (if p then reading && b else !reading) then [b] else []))
        (fun _ => []) false w = (if p then [] else w) := by
    induction w with
    | nil => simp [scan]
    | cons b w ih => cases p <;> simp_all [scan]
  induction k with
  | zero =>
    simpa [unaryField, scan] using And.intro (finished true r) (finished false r)
  | succ k ih =>
    simpa [List.replicate_succ, unaryField, scan] using
      And.intro (congrArg (true :: ·) ih.1) ih.2

private def graphData (x : Bits) : Bits :=
  if (cliqueToDensest x).isEmpty then [] else cliqueToDensest (flipKG x)
private def vertexFuel (x : Bits) : Bits := unaryField true (unaryField false x)
private def edgeField (s : Bits) : Bits := firstFrame (afterFrame s)
private def edgeFuel (x : Bits) : Bits := frameMarks (edgeField (graphData x))
private def multiplyFuel (n : ℕ) : Bits → Bits :=
  scan (fun (_ : Unit) (_ : Bool) => ((), List.replicate n true)) (fun _ => []) ()

private theorem length_multiplyFuel (n : ℕ) (x : Bits) :
    (multiplyFuel n x).length = n * x.length := by
  induction x with
  | nil => simp [multiplyFuel, scan]
  | cons b x ih =>
    simp only [multiplyFuel, scan, List.length_append, List.length_replicate] at ih ⊢
    rw [ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private def fillFuel (x : Bits) : Bits := multiplyFuel 9 (edgeFuel x) ++ unaryField true x

private theorem polyGraphData : IsPolyTime graphData :=
  polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    (isPolyTime_flipKG.comp isPolyTime_cliqueToDensest)

private theorem polyUEdge : IsPolyTime edgeFuel :=
  (polyGraphData.comp (polyAfterFrame.comp polyFirstFrame)).comp
    (polyScan marksStep (fun _ => []) false)

private theorem polyUVertex : IsPolyTime vertexFuel :=
  (polyScan _ _ _ : IsPolyTime (unaryField false)).comp
    (polyScan _ _ _ : IsPolyTime (unaryField true))

private theorem polyUFill : IsPolyTime fillFuel :=
  polyAppend (polyUEdge.comp (polyScan _ _ _)) (polyScan _ _ _)

private def edgePayload (es : Bits) (j : ℕ) : ℕ × ℕ :=
  let p := frameAt (encodeNat j) es
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem edgePayload_encode (es : List (ℕ × ℕ)) (j : ℕ) (hj : j < es.length) :
    edgePayload (bitEncode es) j = es[j] := by
  have h : frameAt (encodeNat j) (bitEncode es) = bitEncode es[j] := by
    change frameAt _ (List.map delimit (es.map bitEncode)).flatten = _
    simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  simp only [edgePayload, h]
  change (decodeNat (firstFrame (delimit (encodeNat es[j].1) ++ encodeNat es[j].2)),
    decodeNat (afterFrame (delimit (encodeNat es[j].1) ++ encodeNat es[j].2))) = _
  simp

private theorem polyAffine {a : Bits → Bits} (ha : IsPolyTime a) (c d : ℕ) :
    IsPolyTime (fun s => encodeNat (c + d * decodeNat (a s))) := by
  simpa only [decode_encodeNat] using
    (polyEncodeAdd (polyConst (encodeNat c)) (polyEncodeMul (polyConst (encodeNat d)) ha))

private theorem polyArc {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => delimit (delimit (a x) ++ b x) :=
  (polyPack ha hb).comp polyDelimit

private theorem encodeArc (u v : ℕ) :
    bitEncode (u, v) = delimit (encodeNat u) ++ encodeNat v := rfl

private def encodeArcGroups (count : ℕ) (arcs : ℕ → List (ℕ × ℕ)) : Bits :=
  (List.range count).flatMap fun j => bitEncode (arcs j)

private def emitVertices (x : Bits) : Bits :=
  encodeArcGroups (vertexFuel x).length vertexArcs

private def edgeGadgetAt (data : Bits) (j : ℕ) : List (ℕ × ℕ) :=
  edgeArcs (decodeNat (firstFrame data)) j (edgePayload (edgeField data) j)

private def emitEdges (x : Bits) : Bits :=
  encodeArcGroups (edgeFuel x).length (edgeGadgetAt (graphData x))

private def emitFill (x : Bits) : Bits :=
  encodeArcGroups (fillFuel x).length (paddingArcs (vertexFuel x).length (edgeFuel x).length)

private theorem polyEmitVertices : IsPolyTime emitVertices := by
  refine polyCollect (f := fun _ j => bitEncode (vertexArcs j))
    (ctx := id) (fuel := vertexFuel) ?_ polyId polyUVertex
  have hj := polyCountBits polyAfterFrame
  have hu := polyAffine hj 11 1
  have he := polyAppend (polyArc (polyConst (encodeNat 0)) hu)
    (polyArc hu (polyConst (encodeNat 5)))
  change IsPolyTime (fun s : Bits => bitEncode (vertexArcs (afterFrame s).length))
  convert he using 2 with s
  simp [vertexArcs, bitEncode_eq_flatMap, encodeArc]

private theorem polyEmitEdges : IsPolyTime emitEdges := by
  refine polyCollect (f := fun d j => bitEncode (edgeGadgetAt d j))
    (ctx := graphData) (fuel := edgeFuel) ?_ polyGraphData polyUEdge
  have hn := polyFirstFrame.comp polyFirstFrame
  have hj := polyCountBits polyAfterFrame
  have hes := polyFirstFrame.comp (polyAfterFrame.comp polyFirstFrame)
  have hp := polyFrameAt hj hes
  have hu := polyAffine (hp.comp polyFirstFrame) 11 1
  have hv := polyAffine (hp.comp polyAfterFrame) 11 1
  have hbase := polyAffine hj 11 9
  have hb := polyEncodeAdd hbase hn
  have ha (a : Fin 9) := polyAffine hb a.val 1
  have hArc :
      ∀ p ∈ edgeBlock
          (fun c : Fin 11 => fun _ : Bits => encodeNat c.val)
          (fun a : Fin 9 => fun s => encodeNat
            (a.val + (11 + 9 * (afterFrame s).length + decodeNat (firstFrame (firstFrame s)))))
          (fun s => encodeNat (11 + (edgePayload (edgeField (firstFrame s))
            (afterFrame s).length).1))
          (fun s => encodeNat (11 + (edgePayload (edgeField (firstFrame s))
            (afterFrame s).length).2)),
        IsPolyTime fun s => delimit (delimit (p.1 s) ++ p.2 s) := by
    have h1 : IsPolyTime fun s => encodeNat (11 +
        (edgePayload (edgeField (firstFrame s)) (afterFrame s).length).1) := by
      simpa [Function.comp_def, edgePayload, edgeField] using hu
    have h2 : IsPolyTime fun s => encodeNat (11 +
        (edgePayload (edgeField (firstFrame s)) (afterFrame s).length).2) := by
      simpa [Function.comp_def, edgePayload, edgeField] using hv
    have h3 (a : Fin 9) : IsPolyTime fun s => encodeNat
        (a.val + (11 + 9 * (afterFrame s).length + decodeNat (firstFrame (firstFrame s)))) := by
      simpa only [Function.comp_def, decode_encodeNat, Nat.one_mul] using ha a
    intro p h
    simp only [edgeBlock, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact polyArc (by first | exact h1 | exact h2 | apply h3 | apply polyConst)
        (by first | apply h3 | apply polyConst)
  have polyList (ps : List ((Bits → Bits) × (Bits → Bits)))
      (h : ∀ p ∈ ps, IsPolyTime fun s => delimit (delimit (p.1 s) ++ p.2 s)) :
      IsPolyTime fun s => ps.flatMap fun p => delimit (delimit (p.1 s) ++ p.2 s) := by
    induction ps with
    | nil => exact polyConst []
    | cons p ps ih =>
      exact polyAppend (h p (by simp)) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
  have he := polyList _ hArc
  change IsPolyTime fun s => bitEncode (edgeArcs (decodeNat (firstFrame (firstFrame s)))
    (afterFrame s).length (edgePayload (edgeField (firstFrame s)) (afterFrame s).length))
  convert he using 2 with s
  simp [bitEncode_eq_flatMap, edgeArcs, edgeBlock, encodeArc,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem polyEmitFill : IsPolyTime emitFill := by
  refine polyCollect (f := fun x j =>
    bitEncode (paddingArcs (vertexFuel x).length (edgeFuel x).length j))
    (ctx := id) (fuel := fillFuel) ?_ polyId polyUFill
  have hn := polyCountBits (polyFirstFrame.comp polyUVertex)
  have he := polyCountBits (polyFirstFrame.comp polyUEdge)
  have hj := polyCountBits polyAfterFrame
  have hb := polyEncodeAdd (polyEncodeAdd (polyAffine hn 11 1) (polyAffine he 0 9)) hj
  have ha := polyAppend (polyArc (polyConst (encodeNat 0)) hb)
    (polyArc hb (polyConst (encodeNat 4)))
  change IsPolyTime fun s : Bits => bitEncode (paddingArcs (vertexFuel (firstFrame s)).length
    (edgeFuel (firstFrame s)).length (afterFrame s).length)
  convert ha using 2 with s
  simp [Function.comp_apply, paddingArcs, windowArcs, bitEncode_eq_flatMap, encodeArc]

private def emitUnits : Bits → Bits :=
  scan (fun (_ : Unit) (_ : Bool) => ((), delimit (encodeNat 1))) (fun _ => []) ()

private theorem emitUnits_eq (x : Bits) : emitUnits x = bitEncode (List.replicate x.length 1) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [emitUnits, scan, List.length_cons, List.replicate_succ] at ih ⊢
    rw [ih]
    rfl

private def unitFuel (x : Bits) : Bits :=
  List.replicate 11 true ++ vertexFuel x ++ multiplyFuel 9 (edgeFuel x) ++ fillFuel x

private def scheduleCode (x : Bits) : Bits :=
  let machines := 1 + (vertexFuel x).length + 9 * (edgeFuel x).length
  let arcs := bitEncode clockArcs ++ emitVertices x ++ emitEdges x ++ emitFill x
  delimit (encodeNat machines) ++
    (delimit (emitUnits (unitFuel x)) ++ (delimit arcs ++ encodeNat 11))

private def reduce (x : Bits) : Bits := if (graphData x).isEmpty then [] else scheduleCode x

private theorem polyReduce : IsPolyTime reduce := by
  apply polyIte (polyGraphData.comp polyIsEmpty) (polyConst [])
  have machines : IsPolyTime fun x => encodeNat (1 + (vertexFuel x).length +
      9 * (edgeFuel x).length) := by
    simpa only [Nat.one_mul, Nat.zero_add, decode_encodeNat, Function.comp_def] using
      polyEncodeAdd (polyAffine (polyCountBits polyUVertex) 1 1)
        (polyAffine (polyCountBits polyUEdge) 0 9)
  have units : IsPolyTime unitFuel :=
    polyAppend (polyAppend (polyAppend (polyConst _) polyUVertex)
      (polyUEdge.comp (polyScan _ _ _))) polyUFill
  apply polyPack machines
  apply polyPack (units.comp (polyScan _ _ _ : IsPolyTime emitUnits))
  apply polyPack _ (polyConst (encodeNat 11))
  exact polyAppend (polyAppend (polyAppend (polyConst _) polyEmitVertices) polyEmitEdges)
    polyEmitFill

/-! ### Preservation of the decision -/

private theorem activeEdge {n : ℕ} {bits : Bits} {u v : ℕ} :
    (u, v) ∈ edgesOfBits n bits ↔ ((u, v), true) ∈ (pairs n).zip bits := by
  simp only [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, b⟩, he, hh⟩
    cases b
    · contradiction
    · cases Option.some.inj hh
      exact he
  · exact fun h => ⟨_, h, rfl⟩

private theorem orientedEdge {n : ℕ} {bits : Bits} (h : bits.length = (pairs n).length)
    {u v : ℕ} (hm : (u, v) ∈ edgesOfBits n bits) : u < v ∧ v < n := by
  have hp := List.mem_map_of_mem (f := Prod.fst) (activeEdge.mp hm)
  rw [List.map_fst_zip h.ge] at hp
  exact mem_pairs.mp hp

private theorem activeEdge_iff {n : ℕ} {bits : Bits} (h : bits.length = (pairs n).length)
    {u v : ℕ} (huv : u < v) (hv : v < n) :
    (u, v) ∈ edgesOfBits n bits ↔ adjBits n bits u v = true := by
  constructor
  · intro hm
    have hkeys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip h.ge
    have hn : (((pairs n).zip bits).map Prod.fst).Nodup := by rw [hkeys]; exact pairs_nodup n
    unfold adjBits
    rw [min_eq_left huv.le, max_eq_right huv.le, KGVerify.lookup_of_mem hn (activeEdge.mp hm)]
    rfl
  · intro hb
    have hp : (u, v) ∈ pairs n := mem_pairs.mpr ⟨huv, hv⟩
    let i := (pairs n).idxOf (u, v)
    have hi : i < (pairs n).length := List.idxOf_lt_length_of_mem hp
    have hz : i < ((pairs n).zip bits).length := by simpa [h] using hi
    refine activeEdge.mpr (List.mem_iff_getElem.mpr ⟨i, hz, ?_⟩)
    rw [List.getElem_zip, List.getElem_idxOf]
    rw [adjBits_eq_getElem h huv hv] at hb
    exact Prod.ext rfl hb

private theorem indep_iff_schedule {k n : ℕ} {bits : Bits}
    (h : bits.length = (pairs n).length) :
    indSetDec (encodeKG k n bits) =
      uetUctSchedulingDec (bitEncode (schedulingInstance k n (edgesOfBits n bits))) := by
  let es := edgesOfBits n bits
  have he : BoundedEdges n es := fun ⟨_, _⟩ hm =>
    let hh := orientedEdge h hm
    ⟨hh.1.trans hh.2, hh.2⟩
  rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, encode_schedulingInstance he]
  simp only [h, true_and]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, hs.card_eq, fun j hj => ?_⟩
    have hj' : es[j] ∈ edgesOfBits n bits := List.getElem_mem j.isLt
    have ho := orientedEdge h hj'
    have ha : (toGraph n bits).Adj (leftEnd he j) (rightEnd he j) :=
      ⟨fun hh => ho.1.ne (congrArg Fin.val hh), (activeEdge_iff h ho.1 ho.2).mp hj'⟩
    exact hs.isIndepSet hj.1 hj.2 ha.1 ha
  · rintro ⟨s, hs, hs'⟩
    refine ⟨s, ⟨?_, hs⟩⟩
    have noAdj {u v : Fin n} (hu : u ∈ s) (hv : v ∈ s) (hlt : u.val < v.val) :
        ¬ (toGraph n bits).Adj u v := by
      intro ha
      have hh : (u.val, v.val) ∈ es := (activeEdge_iff h hlt v.isLt).mpr ha.2
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hh
      have hL : leftEnd he ⟨j, hj⟩ = u := Fin.ext (congrArg Prod.fst heq)
      have hR : rightEnd he ⟨j, hj⟩ = v := Fin.ext (congrArg Prod.snd heq)
      exact hs' ⟨j, hj⟩ ⟨by simpa only [hL] using hu, by simpa only [hR] using hv⟩
    intro u hu v hv hne ha
    rcases lt_or_gt_of_ne (fun heq : u.val = v.val => hne (Fin.ext heq)) with hlt | hlt
    · exact noAdj hu hv hlt ha
    · exact noAdj hv hu hlt ha.symm

private theorem data_not_empty (n k : ℕ) (es : List (ℕ × ℕ)) :
    (bitEncode (n, es, k, k.choose 2)).isEmpty = false := by
  have h : (bitEncode (n, es, k, k.choose 2)).length ≠ 0 := by
    change (delimit (encodeNat n) ++ bitEncode (es, k, k.choose 2)).length ≠ 0
    simp [length_delimit]
  exact List.isEmpty_eq_false_iff.mpr (fun he => h (congrArg List.length he))

private theorem show_graphData {n k : ℕ} {bits : Bits}
    (h : bits.length = (pairs n).length) :
    graphData (encodeKG k n bits) = bitEncode (n, edgesOfBits n (bits.map not), k, k.choose 2) := by
  have hl : (bits.map not).length = (pairs n).length := by simpa only [List.length_map] using h
  simp only [graphData, cliqueToDensest, flipKG, decodeKG_encodeKG, h, hl, ite_true, data_not_empty,
    Bool.false_eq_true, ite_false]

private theorem bitEncode_join (a b : List (ℕ × ℕ)) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem bitEncode_groups (m : ℕ) (f : ℕ → List (ℕ × ℕ)) :
    bitEncode ((List.range m).flatMap f) = (List.range m).flatMap (fun j => bitEncode (f j)) := by
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem encodeScheduleFields (i : UetUctSchedulingInstance) :
    bitEncode i = delimit (encodeNat i.1) ++ (delimit (bitEncode i.2.1) ++
      (delimit (bitEncode i.2.2.1) ++ encodeNat i.2.2.2)) := rfl

private theorem reduce_encodeKG {n k : ℕ} {bits : Bits}
    (h : bits.length = (pairs n).length) :
    reduce (encodeKG k n bits) =
      bitEncode (schedulingInstance k n (edgesOfBits n (bits.map not))) := by
  let x := encodeKG k n bits
  let es := edgesOfBits n (bits.map not)
  have hd : graphData x = bitEncode (n, es, k, k.choose 2) := show_graphData h
  have hv : (vertexFuel x).length = n := by
    simp only [x, encodeKG, vertexFuel, (unary_split k _).2, (unary_split n _).1,
      List.length_replicate]
  have hk : (unaryField true x).length = k := by
    simp only [x, encodeKG, (unary_split k _).1, List.length_replicate]
  have hfields : decodeNat (firstFrame (graphData x)) = n ∧
      edgeField (graphData x) = bitEncode es := by
    rw [hd]
    change decodeNat (firstFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)))) = n ∧
      firstFrame (afterFrame (delimit (encodeNat n) ++
        (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)))) = bitEncode es
    simp
  have he : (edgeFuel x).length = es.length := by
    unfold edgeFuel
    rw [hfields.2]
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames]
    simp
  have hf : (fillFuel x).length = 9 * es.length + k := by
    simp only [fillFuel, List.length_append, length_multiplyFuel, he, hk]
  have hu : (unitFuel x).length = instanceSize n es.length k := by
    simp only [unitFuel, List.length_append, List.length_replicate,
      length_multiplyFuel, hv, he, hf, instanceSize]
    omega
  have harp : emitEdges x = bitEncode ((List.range es.length).flatMap
      (fun j => edgeArcs n j (es.getD j (0, 0)))) := by
    rw [bitEncode_groups]
    simp only [emitEdges, encodeArcGroups, edgeGadgetAt, hfields.1, hfields.2, he]
    apply List.flatMap_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [edgePayload_encode _ _ hj', List.getD_eq_getElem _ _ hj']
  have huv : emitVertices x = bitEncode ((List.range n).flatMap vertexArcs) := by
    rw [bitEncode_groups]
    simp only [emitVertices, encodeArcGroups, hv]
  have huf : emitFill x = bitEncode
      ((List.range (9 * es.length + k)).flatMap (paddingArcs n es.length)) := by
    rw [bitEncode_groups]
    simp only [emitFill, encodeArcGroups, hv, he, hf]
  have hArc : bitEncode (schedulingInstance k n es).2.2.1 =
      bitEncode clockArcs ++ emitVertices x ++ emitEdges x ++ emitFill x := by
    change bitEncode (clockArcs ++ (List.range n).flatMap vertexArcs ++
      (List.range es.length).flatMap (fun j => edgeArcs n j (es.getD j (0, 0))) ++
      (List.range (9 * es.length + k)).flatMap (paddingArcs n es.length)) = _
    simp only [bitEncode_join, huv, harp, huf]
  have hne : (graphData x).isEmpty = false := by rw [hd, data_not_empty]
  change reduce x = bitEncode (schedulingInstance k n es)
  rw [encodeScheduleFields, hArc]
  simp only [reduce, scheduleCode, hne, Bool.false_eq_true, ite_false, hv, he, emitUnits_eq, hu]

private theorem reduce_correct (x : Bits) : cliqueDec x = uetUctSchedulingDec (reduce x) := by
  have hno : uetUctSchedulingDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    have hd : graphData x = [] := by simp [graphData, cliqueToDensest, hx]
    rw [cliqueDec, kgDec_of_decodeKG_eq_none hx]
    simpa only [reduce, hd, List.isEmpty_nil, ite_true] using hno.symm
  | some parsed =>
    obtain ⟨k, n, bits⟩ := parsed
    rw [decodeKG_eq_some_iff] at hx
    subst x
    by_cases h : bits.length = (pairs n).length
    · have hl : (bits.map not).length = (pairs n).length := by simpa only [List.length_map] using h
      rw [cliqueDec_eq_indSetDec_flipKG, reduce_encodeKG h]
      simpa only [flipKG, decodeKG_encodeKG] using (indep_iff_schedule (k := k) hl)
    · have hc : cliqueDec (encodeKG k n bits) = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        exact h (kgDec_encodeKG_eq_true.mp hc).1
      have hd : graphData (encodeKG k n bits) = [] := by
        simp [graphData, cliqueToDensest, decodeKG_encodeKG, h]
      simp only [reduce, hd, List.isEmpty_nil, ite_true, hc, hno]

/-- **SAT reduces to UET-UCT SCHEDULING (UNIT COMMUNICATION DELAYS).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Rayward-Smith (1987); Hoogeveen, Lenstra, and Veltman
(1994), Theorem 2. -/
public theorem satDec_polyManyOneRed_uetUctScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec uetUctSchedulingDec := by
  refine ⟨reduce ∘ reduceClique, isPolyTime_reduceClique.comp polyReduce, fun x => ?_⟩
  exact (satDec_eq_cliqueDec_reduceClique x).trans (reduce_correct (reduceClique x))

end MetaMathlibExt.Complexity.NPComplete.UetUctScheduling
