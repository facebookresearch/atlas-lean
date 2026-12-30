/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.CTL.FairLinear.Components
import Mathlib.Tactic.Ring

/-!
# Linear work for fair CTL model checking

Compute the states admitting a fair path once. Every formula node consumes the stored
answers for its children, so even the two ways to violate universal until do not duplicate
any recursive call. Ordinary `sat` occurs only in the semantic identities, not in the
algorithm. Work is charged in the adjacency-list table model of `FairLinear.Views`.
-/

@[expose] public section

namespace Cslib.CTL.Fair.Linear

open Algorithms.Lean

variable {V α : Type} {k : ℕ}

/-- Number of constructor occurrences in the CTL formula, counting repeated subtrees. -/
def nodes : Formula α → ℕ
  | .top | .atom _ => 1
  | .not p | .existsNext p | .existsGlobally p => nodes p + 1
  | .and p q | .existsUntil p q | .forallUntil p q => nodes p + nodes q + 1

variable (g : DirectedAdjacency V) (F : Fin k → V → Bool) (val : V → α → Bool)

/-- CTL truth with valuation `val` and temporal quantifiers ranging over infinite paths
visiting every `F i` infinitely often. Until allows its right operand at position zero.
Universal until holds vacuously where there is no fair path. -/
def fairSat : Formula α → V → Prop
  | .top, _ => True
  | .atom a, s => val s a
  | .not p, s => ¬ fairSat p s
  | .and p q, s => fairSat p s ∧ fairSat q s
  | .existsNext p, s => ExistsNext g.toLTS (fun i => {v | F i v}) {v | fairSat p v} s
  | .existsUntil p q, s => ExistsUntil g.toLTS (fun i => {v | F i v}) {v | fairSat p v}
      {v | fairSat q v} s
  | .existsGlobally p, s => ExistsGlobally g.toLTS (fun i => {v | F i v}) {v | fairSat p v} s
  | .forallUntil p q, s => ∀ ss, ss 0 = s → g.toLTS.OmegaRun ss →
      VisitsInfinitelyOften (fun i => {v | F i v}) ss →
      ∃ t, fairSat q (ss t) ∧ ∀ j < t, fairSat p (ss j)

/-- Valuation for ordinary CTL: `false` denotes `P`, and `true` denotes the members of `Q`
admitting a fair run for `A`, that is, satisfying fair existential globally true. -/
def ordinary (A : Fin k → Set V) (P Q : Set V) (s : V) (i : Bool) : Prop :=
  if i then s ∈ Q ∧ HasFairRun g.toLTS A s else s ∈ P

private theorem allUntilDual (A : Fin k → Set V) (p q : Set V) (s : V) :
    (∀ ss, ss 0 = s → g.toLTS.OmegaRun ss → VisitsInfinitelyOften A ss →
      ∃ t, ss t ∈ q ∧ ∀ i < t, ss i ∈ p) ↔
    ¬(ExistsUntil g.toLTS A qᶜ (qᶜ ∩ pᶜ) s ∨ ExistsGlobally g.toLTS A qᶜ s) := by
  classical
  constructor
  · intro h bad
    rcases bad with ⟨ss, n, hs, hr, hf, ⟨hnq, hnp⟩, he⟩ | ⟨ss, hs, hr, hf, he⟩
    · obtain ⟨j, hj, hp⟩ := h ss hs hr hf
      rcases lt_trichotomy j n with hjn | rfl | hnj
      · exact he j hjn hj
      · exact hnq hj
      · exact hnp (hp n hnj)
    · obtain ⟨j, hj, _⟩ := h ss hs hr hf
      exact he j hj
  · intro h ss hs hr hf
    by_cases hx : ∃ n, ss n ∈ q
    · let n := Nat.find hx
      refine ⟨n, Nat.find_spec hx, fun i hi => ?_⟩
      by_contra hip
      have he : ∀ j < n, ss j ∈ qᶜ := fun _ hj => Nat.find_min hx hj
      exact h (.inl ⟨ss, i, hs, hr, hf, ⟨he i hi, hip⟩, fun j hj => he j (hj.trans hi)⟩)
    · exact (h (.inr ⟨ss, hs, hr, hf, fun j hj => hx ⟨j, hj⟩⟩)).elim

variable [DecidableEq V] [Hashable V]

/-- Evaluate the formula given a table `fair` of states admitting fair runs. Return a
materialized table and work count. Charge eight units per row and setup for a Boolean
pass (including up to two reads, two Boolean operations and a write). Next also pays six
per adjacency entry. Universal until pays for three Boolean passes in addition to its
two searches. Each temporal case charges for combining the results. -/
def evalC (fair : V → Bool) : Formula α → (V → Bool) × ℕ
  | .top => (table g false (fun _ => true), 8 + 8 * g.vertices.length)
  | .atom a => (table g false (fun v => val v a), 8 + 8 * g.vertices.length)
  | .not p =>
    let x := evalC fair p
    (table g false (fun v => !x.1 v), x.2 + 8 + 8 * g.vertices.length)
  | .and p q =>
    let x := evalC fair p
    let y := evalC fair q
    (table g false (fun v => x.1 v && y.1 v), x.2 + y.2 + 8 + 8 * g.vertices.length)
  | .existsNext p =>
    let x := evalC fair p
    (table g false (fun v => (g.adjacency v).any fun w => x.1 w && fair w),
      x.2 + 8 + 8 * g.vertices.length + 6 * g.adjacencyEntryCount)
  | .existsUntil p q =>
    let x := evalC fair p
    let y := evalC fair q
    let d := untilC g fair x.1 y.1
    (d.1, x.2 + y.2 + d.2 + 4)
  | .existsGlobally p =>
    let x := evalC fair p
    let d := globallyC g F x.1
    (d.1, x.2 + d.2 + 4)
  | .forallUntil p q =>
    let x := evalC fair p
    let y := evalC fair q
    let nq := table g false (fun v => !y.1 v)
    let bad := table g false (fun v => nq v && !x.1 v)
    let u := untilC g fair nq bad
    let e := globallyC g F nq
    (table g false (fun v => !(u.1 v || e.1 v)),
      x.2 + y.2 + u.2 + e.2 + 24 + 24 * g.vertices.length)

/-- Compute the fair-state table by fair existential globally true, then evaluate `φ`
once with that table. The result includes both work counts and the initial true table. -/
def checkC (φ : Formula α) : (V → Bool) × ℕ :=
  let fair := globallyC g F (table g false (fun _ => true))
  let out := evalC g F val fair.1 φ
  (out.1, 8 + 8 * g.vertices.length + fair.2 + out.2)

private theorem eval_spec (fair : V → Bool)
    (hf : ∀ s, fair s = true ↔ HasFairRun g.toLTS (fun i => {v | F i v}) s) (φ : Formula α) :
    (∀ s, (evalC g F val fair φ).1 s = true ↔ fairSat g F val φ s) ∧
    (evalC g F val fair φ).2 ≤ 256 * (volume g * max 1 k) * nodes φ := by
  have hv : volume g ≤ volume g * max 1 k := Nat.le_mul_of_pos_right _ (by omega)
  have hn : 1 + g.vertices.length + g.adjacencyEntryCount = volume g := rfl
  induction φ with
  | atom a =>
    simp only [evalC, table_eq, fairSat, nodes, Nat.mul_one, iff_self, implies_true, true_and]
    omega
  | top =>
    simp only [evalC, table_eq, fairSat, nodes, Nat.mul_one, implies_true, true_and]
    omega
  | not p ih =>
    simp only [evalC, nodes, Nat.mul_add, Nat.mul_one]
    refine ⟨?_, by have := ih.2; omega⟩
    simp only [table_eq, fairSat, Bool.not_eq_true', ← Bool.not_eq_true, ih.1, iff_self,
      implies_true]
  | and p q ip iq =>
    simp only [evalC, nodes, Nat.mul_add, Nat.mul_one]
    have hp := ip.2
    have hq := iq.2
    refine ⟨?_, by omega⟩
    simp only [table_eq, fairSat, Bool.and_eq_true, ip.1, iq.1, iff_self, implies_true]
  | existsNext p ih =>
    simp only [evalC, nodes, Nat.mul_add, Nat.mul_one]
    refine ⟨?_, by have := ih.2; omega⟩
    intro s
    simp only [table_eq, List.any_eq_true, Bool.and_eq_true, ih.1, hf, fairSat,
      existsNext_iff, PreExists, Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, h⟩ => ⟨(), t, h⟩, fun ⟨_, t, h⟩ => ⟨t, h⟩⟩
  | existsUntil p q ip iq =>
    obtain ⟨hs, hc⟩ := until_spec g F fair (evalC g F val fair p).1 (evalC g F val fair q).1 hf
    simp only [evalC, nodes, Nat.mul_add, Nat.mul_one]
    have hp := ip.2
    have hq := iq.2
    refine ⟨?_, by omega⟩
    simp only [hs, ip.1, iq.1, fairSat, iff_self, implies_true]
  | existsGlobally p ih =>
    obtain ⟨hs, hc⟩ := globally_spec g F (evalC g F val fair p).1
    rw [Nat.mul_assoc] at hc
    simp only [evalC, nodes, Nat.mul_add, Nat.mul_one]
    refine ⟨?_, by have := ih.2; omega⟩
    simp only [hs, ih.1, fairSat, iff_self, implies_true]
  | forallUntil p q ip iq =>
    let nq := table g false (fun v => !(evalC g F val fair q).1 v)
    let bad := table g false (fun v => nq v && !(evalC g F val fair p).1 v)
    obtain ⟨hu, cu⟩ := until_spec g F fair nq bad hf
    obtain ⟨he, ce⟩ := globally_spec g F nq
    rw [Nat.mul_assoc] at ce
    have hp := ip.2
    have hq := iq.2
    dsimp only [bad, nq] at cu ce hu he
    simp only [evalC, nodes, Nat.mul_add, Nat.mul_one]
    refine ⟨?_, by omega⟩
    intro s
    rw [table_eq, Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, hu, he]
    simp only [table_eq, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ip.1, iq.1,
      fairSat]
    exact (allUntilDual g (fun i => {v | F i v}) {v | fairSat g F val p v}
      {v | fairSat g F val q v} s).symm

private theorem check_spec (φ : Formula α) :
    (∀ s, (checkC g F val φ).1 s = true ↔ fairSat g F val φ s) ∧
    (checkC g F val φ).2 ≤ 1024 * volume g * nodes φ * max 1 k := by
  obtain ⟨hf, hc⟩ := globally_spec g F (fun _ => true)
  have ht : {v : V | true = true} = Set.univ := by ext; simp
  rw [ht] at hf
  obtain ⟨hs, he⟩ := eval_spec g F val _ hf φ
  simp only [checkC, table_eq]
  refine ⟨hs, ?_⟩
  have hφ : 0 < nodes φ := by cases φ <;> simp [nodes]
  have hv : volume g ≤ volume g * max 1 k := Nat.le_mul_of_pos_right _ (by omega)
  have hn : 1 + g.vertices.length ≤ volume g := Nat.le_add_right _ _
  have hm := Nat.le_mul_of_pos_right (volume g * max 1 k) hφ
  rw [show 1024 * volume g * nodes φ * max 1 k =
    1024 * (volume g * max 1 k * nodes φ) by ring]
  rw [Nat.mul_assoc] at hc he
  omega

open scoped Classical in
/-- On a finite graph with decidable equality, hashable vertices and `k` fairness tables,
fair existential globally `P` holds exactly when the subgraph induced by `P` reaches a
strongly connected component with an internal edge and a member of every fairness set.
Fair next `Q` and fair until from `P` to `Q` agree with ordinary `sat` after restricting
`Q` to states admitting a fair run. For any Boolean valuation and CTL formula, `checkC`
returns the fair truth value at every vertex. Its adjacency-list work with unit table
access is at most 1024 times the product of one plus the vertex and adjacency-entry
counts, the formula node count and `max 1 k`. Repeated entries count separately. -/
theorem fairModelChecking_linear {V α : Type} [Fintype V] [DecidableEq V] [Hashable V]
    {k : ℕ} (g : DirectedAdjacency V) (F : Fin k → V → Bool) (val : V → α → Bool)
    (φ : Formula α) :
    let A := fun i => {v | F i v}
    let out := checkC g F val φ
    (∀ (P Q : Set V) (s : V),
      (ExistsGlobally g.toLTS A P s ↔ ReachesAcceptingComponent g.toLTS A P s) ∧
      (ExistsNext g.toLTS A Q s ↔
        s ∈ Cslib.CTL.sat g.toLTS (ordinary g A P Q) (.existsNext (.atom true))) ∧
      (ExistsUntil g.toLTS A P Q s ↔ s ∈ Cslib.CTL.sat g.toLTS (ordinary g A P Q)
        (.existsUntil (.atom false) (.atom true)))) ∧
    (∀ s, out.1 s = true ↔ fairSat g F val φ s) ∧
    out.2 ≤ 1024 * (1 + g.vertices.length + g.adjacencyEntryCount) * nodes φ * max 1 k := by
  refine ⟨fun P Q s => ⟨existsGlobally_iff_reachesAcceptingComponent, ?_, ?_⟩,
    check_spec g F val φ⟩
  · rw [existsNext_iff, Cslib.CTL.mem_sat]
    simp only [PreExists, Satisfies, ordinary, ite_true]
  · rw [existsUntil_iff, Cslib.CTL.mem_sat]
    simp only [Satisfies, ordinary, Bool.false_eq_true, ite_false, ite_true, and_assoc]

end Cslib.CTL.Fair.Linear
