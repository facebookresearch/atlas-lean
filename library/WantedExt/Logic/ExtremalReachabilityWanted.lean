/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.MarkovDecisionProcess

/-!
# Extremal reachability probabilities for Markov decision processes

The event of visiting a target is defined and proved measurable on the existing space of
infinite MDP paths. The wanted declaration states the lower and upper probabilities and
four qualitative sets using the path laws of admissible adversaries. Construction of the
laws is not part of this statement task.

## References

* [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker,
  *Automated verification techniques for probabilistic systems* (§4 and §4.1)]
  [forejt2011automated]
-/

@[expose] public section

namespace Cslib.Probabilistic.ExtremalReachabilityWanted

open MarkovDecisionProcessWanted
open MeasureTheory Set
open scoped ENNReal

variable {S A AP : Type*} [Fintype S] [Fintype A] {M : MDP S A AP} {s : S}

/-- **Reachability event.** An infinite path from `s` reaches `T` when its state at some
natural-number time is in `T`. Time zero is allowed.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker,
*Automated verification techniques for probabilistic systems* (§4, reachability event)]
[forejt2011automated]. -/
def reachEvent (M : MDP S A AP) (s : S) (T : Set S) : Set (InfinitePath M s) :=
  { x | ∃ n : ℕ, x.states n ∈ T }

/-- Every finite segment of an infinite path is legal, and advancing through its successor
states ends at the state at the corresponding time. -/
private theorem traceFrom_spec (x : InfinitePath M s) (i n : ℕ) :
    let l := List.ofFn (fun j : Fin n ↦ (x.actions (i + j.val), x.states (i + j.val + 1)))
    Legal M (x.states i) l ∧ l.foldl (fun _ p ↦ p.2) (x.states i) = x.states (i + n) := by
  induction n generalizing i with
  | zero => simp [Legal]
  | succ n ih =>
    have h := ih (i + 1)
    simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero,
      List.foldl_cons, Legal]
    exact ⟨⟨x.step_enabled i, x.step_pos i, by
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.1⟩, by
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.2⟩

/-- The final state of a history defining a cylinder is the state of any path in the cylinder
at the history's length. -/
private theorem last_eq_of_mem_cylinder {ρ : History M} {x : InfinitePath M s}
    (h : x ∈ cylinder s ρ) : ρ.last = x.states ρ.length := by
  have he : x.trace ρ.length = ρ.val := h
  change ρ.val.2.foldl (fun _ p ↦ p.2) ρ.val.1 = x.states ρ.length
  rw [← he]
  simpa only [InfinitePath.trace, Nat.zero_add] using (traceFrom_spec x 0 ρ.length).2

/-- A hit is equivalent to having a finite prefix from the given start that ends in the target.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker,
*Automated verification techniques for probabilistic systems* (§4, union of cylinders)]
[forejt2011automated]. -/
theorem reachEvent_eq_iUnion_cylinder (T : Set S) :
    reachEvent M s T = ⋃ ρ : {ρ : History M // ρ.origin = s ∧ ρ.last ∈ T}, cylinder s ρ.val := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    let ρ : History M := ⟨x.trace n, by
      simpa only [InfinitePath.trace, Nat.zero_add] using (traceFrom_spec x 0 n).1⟩
    have hlen : ρ.length = n := by simp [ρ, History.length, InfinitePath.trace]
    have hρ : x ∈ cylinder s ρ := by
      change x.trace ρ.length = x.trace n
      rw [hlen]
    have hstart : ρ.origin = s := x.starts
    exact Set.mem_iUnion.mpr ⟨⟨ρ, hstart, by rwa [last_eq_of_mem_cylinder hρ, hlen]⟩, hρ⟩
  · intro hx
    obtain ⟨ρ, hρ⟩ := Set.mem_iUnion.mp hx
    exact ⟨ρ.val.length, last_eq_of_mem_cylinder hρ ▸ ρ.property.2⟩

/-- The reachability event is measurable because it is a union of cylinders indexed by the
countable type of finite histories that end in the target set.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker,
*Automated verification techniques for probabilistic systems* (§4, measurability)]
[forejt2011automated]. -/
theorem measurableSet_reachEvent (T : Set S) : MeasurableSet (reachEvent M s T) := by
  rw [reachEvent_eq_iUnion_cylinder]
  exact MeasurableSet.iUnion fun ρ ↦ MeasurableSpace.measurableSet_generateFrom ⟨ρ.val, rfl⟩

/-- There is at least one admissible adversary: at every state an enabled action exists, so
one can choose an enabled action at each history's last state and put all mass on it. Thus the
infimum and supremum in the statement do not range over an empty type.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker,
*Automated verification techniques for probabilistic systems* (§3, Definitions 4 and 7)]
[forejt2011automated]. -/
theorem nonempty_adversary (M : MDP S A AP) : Nonempty (Adversary M) := by
  classical
  let chosen (s : S) : A := Classical.choose (M.no_deadlocks s)
  refine ⟨⟨fun ρ ↦ PMF.pure (chosen ρ.last), ?_⟩⟩
  intro ρ a ha
  by_cases h : a = chosen ρ.last
  · rw [h]
    exact Classical.choose_spec (M.no_deadlocks ρ.last)
  · simp [PMF.pure_apply, h] at ha

/-- The carrier for path laws, bounds, and qualitative state sets. The wanted declaration
specifies the laws and equations that this data must satisfy. -/
structure ExtremalReachabilityData (M : MDP S A AP) where
  /-- One path law for each admissible adversary and chosen starting state, for all targets. -/
  pathLaw : Adversary M → (s : S) → Measure (InfinitePath M s)
  /-- The lower reachability probability from a state to a target. -/
  minProb : S → Set S → ℝ≥0∞
  /-- The upper reachability probability from a state to a target. -/
  maxProb : S → Set S → ℝ≥0∞
  /-- States with lower reachability probability zero. -/
  minZero : Set S → Set S
  /-- States with lower reachability probability one. -/
  minOne : Set S → Set S
  /-- States with upper reachability probability zero. -/
  maxZero : Set S → Set S
  /-- States with upper reachability probability one. -/
  maxOne : Set S → Set S

/-- **Extremal reachability probabilities.** For each starting state `s` and target set `T`,
take the infimum and supremum, respectively, of the probability of `reachEvent M s T` over
all admissible adversaries. The paths use the same adversary-induced probability law for all
choices of target, with the finite-history product probabilities on their cylinders. The four
qualitative sets are the inverse images of zero and one under each extremum. This statement
specifies the data and does not construct the induced laws or assert that an adversary attains
an extremum.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker,
*Automated verification techniques for probabilistic systems* (§4 and §4.1, extremal probabilities
and qualitative sets)][forejt2011automated]. The cylinder laws use the same characterization
as `MarkovDecisionProcessWanted.adversary_induced_chain_exists`. -/
public def_wanted extremal_reachability_probabilities (M : MDP S A AP) :
    {d : ExtremalReachabilityData M //
      (∀ σ s, IsProbabilityMeasure (d.pathLaw σ s)) ∧
      (∀ σ s (ρ : History M), ρ.origin = s →
        d.pathLaw σ s (cylinder s ρ) = ρ.probability σ) ∧
      (∀ s T, d.minProb s T = ⨅ σ : Adversary M, d.pathLaw σ s (reachEvent M s T)) ∧
      (∀ s T, d.maxProb s T = ⨆ σ : Adversary M, d.pathLaw σ s (reachEvent M s T)) ∧
      (∀ T, d.minZero T = {s | d.minProb s T = 0}) ∧
      (∀ T, d.minOne T = {s | d.minProb s T = 1}) ∧
      (∀ T, d.maxZero T = {s | d.maxProb s T = 0}) ∧
      (∀ T, d.maxOne T = {s | d.maxProb s T = 1})}

end Cslib.Probabilistic.ExtremalReachabilityWanted
