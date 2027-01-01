/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WantedExt.Probability

structure PriorityQueueInput (r : ℕ) where
  initial : Fin r → List ℝ≥0
  arrival : Fin r → ℕ → ℝ≥0∞
  service : Fin r → ℕ → ℝ≥0

structure PriorityQueueTrajectory (r : ℕ) where
  entry : Fin r × ℕ → ℝ≥0∞
  departure : Fin r × ℕ → ℝ≥0∞

def priorityQueueRelease {r : ℕ} (q : PriorityQueueInput r) (j : Fin r × ℕ) : ℝ≥0∞ :=
  if j.2 < (q.initial j.1).length then 0
  else q.arrival j.1 (j.2 - (q.initial j.1).length)

def priorityQueueRequirement {r : ℕ} (q : PriorityQueueInput r) (j : Fin r × ℕ) : ℝ≥0 :=
  if j.2 < (q.initial j.1).length then (q.initial j.1).getD j.2 0
  else q.service j.1 (j.2 - (q.initial j.1).length)

def priorityQueueReady {r : ℕ} (q : PriorityQueueInput r)
    (d : Fin r × ℕ → ℝ≥0∞) (j : Fin r × ℕ) (t : ℝ≥0∞) : Prop :=
  priorityQueueRelease q j ≤ t ∧
    (∀ (k : Fin r) (n : ℕ), k < j.1 → priorityQueueRelease q (k, n) ≤ t → d (k, n) ≤ t) ∧
    (∀ n < j.2, d (j.1, n) ≤ t)

noncomputable def priorityQueueWork {r : ℕ} (q : PriorityQueueInput r)
    (d : Fin r × ℕ → ℝ≥0∞) (j : Fin r × ℕ) (t : ℝ) : ℝ≥0∞ :=
  volume {s : ℝ | 0 ≤ s ∧ s ≤ t ∧
    priorityQueueReady q d j (ENNReal.ofReal s) ∧ ENNReal.ofReal s < d j}

def IsPriorityQueueTrajectory {r : ℕ} (q : PriorityQueueInput r)
    (Q : PriorityQueueTrajectory r) : Prop :=
  ∀ j, Q.entry j = sInf {t : ℝ≥0∞ | t < ⊤ ∧ priorityQueueReady q Q.departure j t} ∧
    (priorityQueueRequirement q j = 0 → Q.departure j = Q.entry j) ∧
    (priorityQueueRequirement q j ≠ 0 →
      Q.departure j = sInf {t : ℝ≥0∞ | t < ⊤ ∧
        (priorityQueueRequirement q j : ℝ≥0∞) ≤ priorityQueueWork q Q.departure j t.toReal})

/-- **Why lower-priority customers are invisible.** In a single-server preemptive-resume
priority M/G/1 queue, deleting the streams below class `i` preserves both the first service
entry time and the departure time of every tagged class-`i` arrival, almost surely on the
coupled probability space. The retained streams, service requirements, and ordered initial
lists of remaining requirements coincide. Initial lists in the other classes may differ.

Classes are represented by `Fin r`, with class `k` on the page represented by `k - 1`.
Initial lists are finite; arrival sequences are nondecreasing and locally finite, and `⊤`
denotes an absent arrival or an event that never occurs. The count excludes initial customers.
Service requirements are finite and nonnegative; no stability or eventual completion is assumed.

`IsPriorityQueueTrajectory` specifies service at unit rate through the Lebesgue measure of
the times when a released, unfinished customer has no unfinished higher-priority customer
and no unfinished predecessor in its class. Entry is the infimum of finite ready times;
departure is the infimum of finite times when the accumulated service reaches the requirement.
An empty set of such times has infimum `⊤`. A zero requirement enters and departs together
when first ready. Initial customers precede new arrivals; tied arrivals within a class use
their sequence order. At a shared event time, completed customers have departed and arrivals
are available, with higher classes taking precedence. These conventions retain accumulated
work across preemptions and impose no switching delay.

Source: I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf),
March 26, 2015, chapter 9, p. 89 and §9.2, p. 92. -/
theorem_wanted lowerPriority_invisible {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (r : ℕ) (i : Fin r)
    (q q' : Ω → PriorityQueueInput r) (Q Q' : Ω → PriorityQueueTrajectory r)
    (N : Fin r → ℝ≥0 → Ω → ℕ) (rate : Fin r → ℝ≥0) (law : Fin r → Measure ℝ≥0)
    (hPoisson : ∀ k, IsPoissonProcess (N k) (rate k) P)
    (hStreams : iIndepFun (fun k ω t => N k t ω) P)
    (hServices : iIndepFun (fun j : Fin r × ℕ => fun ω => (q ω).service j.1 j.2) P)
    (hServiceArrival : IndepFun (fun ω => (q ω).service) (fun ω => (q ω).arrival) P)
    (hServiceLaw : ∀ k n, HasLaw (fun ω => (q ω).service k n) (law k) P)
    (hPaths : ∀ᵐ ω ∂P,
      (∀ k, Monotone ((q ω).arrival k)) ∧
      (∀ (k : Fin r) (t : ℝ≥0), {n : ℕ | (q ω).arrival k n ≤ (t : ℝ≥0∞)}.Finite) ∧
      (∀ (k : Fin r) (t : ℝ≥0),
        N k t ω = {n : ℕ | (q ω).arrival k n ≤ (t : ℝ≥0∞)}.ncard) ∧
      (∀ k, k ≤ i → (q' ω).initial k = (q ω).initial k ∧
        (q' ω).arrival k = (q ω).arrival k ∧ (q' ω).service k = (q ω).service k) ∧
      (∀ k, i < k → ∀ n, (q' ω).arrival k n = ⊤) ∧
      IsPriorityQueueTrajectory (q ω) (Q ω) ∧ IsPriorityQueueTrajectory (q' ω) (Q' ω)) :
    ∀ᵐ ω ∂P, ∀ n,
      let j : Fin r × ℕ := (i, ((q ω).initial i).length + n)
      (Q ω).entry j = (Q' ω).entry j ∧ (Q ω).departure j = (Q' ω).departure j

end WantedExt.Probability
