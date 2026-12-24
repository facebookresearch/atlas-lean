/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
import Mathlib.Tactic.DeriveFintype

/-!
# Contact process with vertex updates

A finite SIS contact process on a simple graph with independent resampling of the edges at
one vertex per update. In the adaptive model only vertices with an infected neighbour update.
The non-adaptive model permits every vertex to update. The state records both current infection
and the set of vertices infected at least once. We give the initial law and event rates, verify
the update clock rates and the infection history along the jump chain, and show absorption of
infection-free states in the adaptive model.

The model follows the Models section of the ATLAS page on the phase transition of the contact
process on an infection-adaptive random graph. The results about the transition law and the
history variable are derived here.
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Process.EventJumpHold
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

namespace Domains.Biology.Epidemiology.AdaptiveContactProcess

noncomputable section

variable {n : ℕ}

/-- Parameters on `n` vertices: the degree parameter `β` satisfies `0 < β ≤ n`, the infection
rate `λ` is positive, and the update rate `κ` is nonnegative. Recovery has unit rate. -/
structure Parameters (n : ℕ) where
  beta : ℝ
  lam : ℝ
  kappa : ℝ
  beta_pos : 0 < beta
  beta_le : beta ≤ n
  lam_pos : 0 < lam
  kappa_nonneg : 0 ≤ kappa

/-- The common edge probability `β / n` at initialisation and at a vertex update. -/
def Parameters.edgeProb (p : Parameters n) : unitInterval :=
  ⟨p.beta / n, div_nonneg p.beta_pos.le (Nat.cast_nonneg _),
    (div_le_one (p.beta_pos.trans_le p.beta_le)).2 p.beta_le⟩

/-- A graph on `n` vertices, its infected set and the set ever infected, including those
currently infected. -/
structure State (n : ℕ) where
  graph : SimpleGraph (Fin n)
  infected : Set (Fin n)
  ever : Set (Fin n)
  subset : infected ⊆ ever

instance instFiniteState : Finite (State n) :=
  Finite.of_injective (fun x : State n => (x.graph, x.infected, x.ever)) (by
    rintro ⟨g, i, h, _⟩ ⟨g', i', h', _⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rfl)

instance instMeasurableSpaceState : MeasurableSpace (State n) := ⊤

instance instMeasurableSingletonClassState : MeasurableSingletonClass (State n) :=
  ⟨fun _ => trivial⟩

/-- Initially only `v` is infected and no one else has been infected. Each unordered pair of
vertices is independently adjacent with probability `β / n`. -/
def initial (p : Parameters n) (v : Fin n) : PMF (State n) :=
  letI : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun g => by
    rw [← SimpleGraph.edgeSet_injective.preimage_image ({g} : Set (SimpleGraph (Fin n))),
      Set.image_singleton]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)⟩
  (SimpleGraph.binomialRandom (Fin n) p.edgeProb).toPMF.map fun g => ⟨g, {v}, {v}, le_rfl⟩

/-- Replacing the neighbours of `v` by `s` excludes `v` itself and leaves all other edges alone. -/
def rewire (g : SimpleGraph (Fin n)) (v : Fin n) (s : Set (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := (i = v ∧ j ≠ v ∧ j ∈ s) ∨ (j = v ∧ i ≠ v ∧ i ∈ s) ∨
    (i ≠ v ∧ j ≠ v ∧ g.Adj i j)
  symm := ⟨by
    rintro i j (h | h | ⟨hi, hj, hij⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨hj, hi, hij.symm⟩)⟩
  loopless := ⟨by intro i; by_cases h : i = v <;> simp [h]⟩

/-- Recoveries, directed infection attempts and vertex updates marked by a new neighbour set. -/
inductive Event (n : ℕ) where
  | recover (v : Fin n)
  | infect (u v : Fin n)
  | update (v : Fin n) (s : Set (Fin n))
  deriving Fintype

/-- Recovery removes the current infection only. Infection inserts the target in both sets.
An update changes only edges incident to its vertex. The map also assigns successors to
zero-rate events, which are never sampled. -/
def successor : Event n → State n → State n
  | .recover v, x => ⟨x.graph, x.infected \ {v}, x.ever, fun _ h => x.subset h.1⟩
  | .infect _ v, x => ⟨x.graph, insert v x.infected, insert v x.ever,
      Set.insert_subset_insert x.subset⟩
  | .update v s, x => { x with graph := rewire x.graph v s }

/-- A vertex may update if the model is non-adaptive (`adaptive = false`) or if some
neighbour is infected. The vertex's own infection status is immaterial. -/
def canUpdate (adaptive : Bool) (x : State n) (v : Fin n) : Prop :=
  adaptive = false ∨ ∃ u ∈ x.infected, x.graph.Adj u v

open Classical in
/-- Infected vertices recover at rate one. Each ordered edge from an infected vertex to a
susceptible one transmits at rate `λ`. Attempts on infected targets are omitted. Each eligible
vertex updates at rate `κ`, split over the possible sets of new neighbours by independent
Bernoulli choices with parameter `β / n` for all other vertices. Unchanged redraws count. -/
def rate (p : Parameters n) (adaptive : Bool) : Event n → State n → ℝ
  | .recover v, x => if v ∈ x.infected then 1 else 0
  | .infect u v, x => if u ∈ x.infected ∧ x.graph.Adj u v ∧ v ∉ x.infected then p.lam else 0
  | .update v s, x => if canUpdate adaptive x v then
      p.kappa * (setBernoulli {v}ᶜ p.edgeProb).real {s} else 0

variable (p : Parameters n) (adaptive : Bool)

/-- All marked event rates are nonnegative in both models. -/
theorem rate_nonneg (e : Event n) (x : State n) : 0 ≤ rate p adaptive e x := by
  cases e <;> simp only [rate] <;> split
  all_goals first | exact le_rfl | exact zero_le_one | exact p.lam_pos.le |
    exact mul_nonneg p.kappa_nonneg measureReal_nonneg

open Classical in
/-- Summing over all redraws of a vertex gives rate `κ` if it can update and zero otherwise,
including when `κ = 0` or the graph has just one vertex. -/
theorem sum_update_rate (x : State n) (v : Fin n) :
    ∑ s, rate p adaptive (.update v s) x = if canUpdate adaptive x v then p.kappa else 0 := by
  by_cases h : canUpdate adaptive x v
  · simp only [rate, ite_eq_left h, ← Finset.mul_sum]
    rw [← measureReal_biUnion_finset (by simp) (by simp)]
    have hu : (⋃ s : Set (Fin n), {s}) = Set.univ := by ext; simp
    simp [hu]
  · simp [rate, h]

/-- The next event state has law proportional to event rates, with equal successors grouped.
At zero total rate it is the current state. The associated clock uses `EventJumpHold.holdRate`. -/
def jump : State n → PMF (State n) :=
  jumpPMF (rate p adaptive) successor (rate_nonneg p adaptive)

/-- Recovering at any vertex leaves the set ever infected unchanged. -/
theorem ever_recover (x : State n) (v : Fin n) :
    (successor (.recover v) x).ever = x.ever := by simp [successor]

/-- Every event adds precisely the newly infected vertices to the history. -/
theorem ever_successor (e : Event n) (x : State n) :
    (successor e x).ever = x.ever ∪ (successor e x).infected := by
  cases e with
  | recover v => exact (Set.union_eq_self_of_subset_right (Set.sdiff_subset.trans x.subset)).symm
  | infect u v =>
    change insert v x.ever = x.ever ∪ insert v x.infected
    rw [Set.union_insert, Set.union_eq_self_of_subset_right x.subset]
  | update v s => exact (Set.union_eq_self_of_subset_right x.subset).symm

/-- In the adaptive model the total event rate vanishes exactly when nobody is infected. -/
theorem totalRate_eq_zero_iff (x : State n) :
    totalRate (rate p true) x = 0 ↔ x.infected = ∅ := by
  rw [totalRate, Finset.sum_eq_zero_iff_of_nonneg (fun e _ => rate_nonneg p true e x)]
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    simpa [rate, hv] using h (.recover v) (Finset.mem_univ _)
  · intro h e _
    cases e <;> simp [rate, h, canUpdate]

/-- In the adaptive model a state without infection is absorbing, including its graph and
its infection history. -/
theorem jump_eq_pure_of_infected_eq_empty (x : State n) (h : x.infected = ∅) :
    jump p true x = PMF.pure x :=
  jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ ((totalRate_eq_zero_iff p x).2 h)

/-- At every supported jump in either model the new history is the union of the old history
and the new infected set. This includes the fictitious step at zero total rate. -/
theorem ever_of_mem_support {x y : State n} (h : y ∈ (jump p adaptive x).support) :
    y.ever = x.ever ∪ y.infected := by
  unfold jump jumpPMF at h
  split at h
  · have hy : y = x := by simpa using h
    subst y
    exact (Set.union_eq_self_of_subset_right x.subset).symm
  · obtain ⟨e, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact ever_successor e x

/-- Starting from any state in the initial law with seed `v`, almost surely at every jump
index `k` the history consists exactly of the vertices infected at some index from `0` to `k`. -/
theorem ae_ever_eq (v : Fin n) {x : State n} (hx : x ∈ (initial p v).support) :
    ∀ᵐ ω ∂JumpHold.inputMeasure (jump p adaptive), ∀ k,
      (ctmcJumpChain x ω k).ever = {u | ∃ j ≤ k, u ∈ (ctmcJumpChain x ω j).infected} := by
  have h0 : x.ever = x.infected := by
    unfold initial at hx
    obtain ⟨g, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    rfl
  filter_upwards [JumpHold.ae_step_mem_support (jump p adaptive)] with ω hω
  intro k
  induction k with
  | zero => simp [ctmcJumpChain, h0]
  | succ k ih =>
    rw [ctmcJumpChain, ever_of_mem_support p adaptive (hω k (ctmcJumpChain x ω k)), ih]
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq, Nat.le_succ_iff, or_and_right, exists_or,
      exists_eq_left, ctmcJumpChain]

end

end Domains.Biology.Epidemiology.AdaptiveContactProcess
