/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.AdaptiveQueries
public import MathlibExt.Probability.PercolationLocality.FirstExitProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integration over a finite partition into adaptive exploration states -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality.BondProcedure

open MeasureTheory StatMech Filter
open scoped NNReal

variable {E S : Type*} [Countable E] (P : BondProcedure E S) (a : S)

/-- **State event.** A configuration is in this event when exploration from $a$ has state $s$
after $n$ stages, including any stages after a halt.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def stateEvent (n : ℕ) (s : S) : Set (E → Bool) := {ω | P.run a ω n = s}

/-- **Measurability of the state event.** On a countable set of bonds, each state at a fixed time
is detectable on its own finite window $F$ of inspected bits.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurable_stateEvent (n : ℕ) (s : S) : MeasurableSet (P.stateEvent a n s) :=
  Percolation.measurableSet_of_dependsOn (ih_indicator_dependsOn_of_event (P.fiber_dep a n s))

omit [Countable E] in
/-- **State partition.** At each time $n$ the state events indexed by the finite envelope cover
all configurations, and events for distinct states are disjoint.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem state_partition (n : ℕ) : (⋃ s ∈ P.envelope a n, P.stateEvent a n s) = Set.univ ∧
    (P.envelope a n : Set S).PairwiseDisjoint (P.stateEvent a n) := by
  refine ⟨Set.eq_univ_of_forall (fun ω => Set.mem_iUnion₂.mpr
    ⟨P.run a ω n, P.run_mem a ω n, rfl⟩), ?_⟩
  intro i _ j _ h
  exact Set.disjoint_left.mpr fun ω h₁ h₂ => h (h₁.symm.trans h₂)

/-- **Square integrability at a finite time.** Every real observable of the exploration state at
a fixed time $n$ is square integrable for any probability measure on the countable bond field.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem memLp_state (μ : Measure (E → Bool)) [IsProbabilityMeasure μ] (n : ℕ) (f : S → ℝ) :
    MemLp (fun ω => f (P.run a ω n)) 2 μ := by
  classical
  let C := P.stateEvent a n
  have heq : (fun ω => f (P.run a ω n)) =
      fun ω => ∑ s ∈ P.envelope a n, (C s).indicator (fun _ => f s) ω := by
    funext ω
    rw [Finset.sum_eq_single_of_mem (P.run a ω n) (P.run_mem a ω n) (fun s _ hn => ?_)]
    · exact (Set.indicator_of_mem (show ω ∈ C (P.run a ω n) from rfl)
        (fun _ => f (P.run a ω n))).symm
    · exact Set.indicator_of_notMem (show ω ∉ C s from fun hs => hn hs.symm) (fun _ => f s)
  rw [heq]
  apply memLp_finsetSum
  intro s _
  exact (memLp_const (f s)).indicator (P.measurable_stateEvent a n s).nullMeasurableSet

/-- **Probability of a fresh open query.** The next uninspected bond is open with probability
$p$ on each state event, in the product form valid also for zero-probability states.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem state_open_mass (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) (s : S) {e : E}
    (hq : P.query s = some e) : let μ := bernoulliProductMeasure (E := E) p hp
    μ.real (P.stateEvent a n s ∩ {ω | ω e = true}) = μ.real (P.stateEvent a n s) * p := by
  classical
  have hd : Disjoint (P.seen s) {e} := Finset.disjoint_singleton_right.mpr (P.fresh s e hq)
  have dep : StatMech.DependsOn {ω : E → Bool | ω e = true} (({e} : Finset E) : Set E) :=
    fun ω η ha => (congrArg (· = true) (ha e (Finset.mem_singleton_self e))).symm.to_iff
  exact (Percolation.indep_cylinder_inf p hp _ _ _ _ hd (ih_indicator_dependsOn_of_event
    (P.fiber_dep a n s)) (ih_indicator_dependsOn_of_event dep)).trans
    (congrArg (_ * ·) (open_coordinate_prob p hp e))

end MathlibExt.Probability.PercolationLocality.BondProcedure
