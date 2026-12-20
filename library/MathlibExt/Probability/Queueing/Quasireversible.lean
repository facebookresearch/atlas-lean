/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation

/-! # Quasireversibility of a Markovian queue

A queue is observed through its state and the times of transitions marked as arrivals
or departures of each class. The marks are supplied with the process, not inferred from
changes in queue length. In particular, the state may include continuous service variables.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory.Queueing

/-- **Quasireversible Markovian queue.** On a probability space with law $P$, let $X$ be the
queue state in a general measurable space, indexed by real time. Its coordinates are measurable,
its path law is invariant under time shifts, and the conditional probability of each later state
event given the state history through $t$ agrees almost surely with that given $X(t)$ alone.
For each of the countably many classes $c$, the arrival and departure marks are random counting
measures $A_c,D_c$ on the real line, almost surely taking natural values on compact intervals.

Quasireversibility requires, at every real $t$, independence of $X(t)$ from the whole family of
arrival measures restricted to $(t,∞)$ and, separately, from the whole family of departure
measures restricted to $(-∞,t)$. Neither observation includes an event at $t$. No Poisson law
is imposed on the streams.

Source: ATLAS, *Quasireversible Markovian queue*, definition, items 1 and 2. -/
def IsQuasireversibleQueue {Ω S C : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    (X : ℝ → Ω → S) (A D : C → Ω → Measure ℝ) (P : Measure Ω) : Prop :=
  let isStream := fun N : Ω → Measure ℝ ↦
    Measurable N ∧ ∀ᵐ ω ∂P, ∀ a b : ℝ, ∃ n : ℕ, N ω (Icc a b) = n
  IsProbabilityMeasure P ∧ Countable C ∧
    (∀ c, isStream (A c) ∧ isStream (D c)) ∧
    (∀ t, Measurable (X t)) ∧
    (∀ h : ℝ, P.map (fun ω t ↦ X (t + h) ω) = P.map (fun ω t ↦ X t ω)) ∧
    (∀ t u : ℝ, t < u → ∀ B : Set S, MeasurableSet B →
      P⟦X u ⁻¹' B | ⨆ s ≤ t, mS.comap (X s)⟧ =ᵐ[P] P⟦X u ⁻¹' B | mS.comap (X t)⟧) ∧
    ∀ t : ℝ, IndepFun (X t) (fun ω c ↦ (A c ω).restrict (Ioi t)) P ∧
      IndepFun (X t) (fun ω c ↦ (D c ω).restrict (Iio t)) P

end ProbabilityTheory.Queueing
