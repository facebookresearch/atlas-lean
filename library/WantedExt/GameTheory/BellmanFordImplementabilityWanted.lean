/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Correctness
public import MathlibExt.GameTheory.MechanismDesign.CyclicImplementability
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Rat.Cast.Defs

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.SocialChoiceMonotonicity

open scoped BigOperators
open Taxation

def reportGain {ι A : Type*} [DecidableEq ι] {V : ι → Set (A → ℝ)}
    (f : (∀ i, V i) → A) (i : ι) (others : ∀ j, V j) (a b : V i) : ℝ :=
  b.val (f (Function.update others i b)) - b.val (f (Function.update others i a))

def reportConstraintEdges {m : ℕ} (gain : Fin m → Fin m → ℤ) :
    List (Cslib.Algorithms.Lean.BellmanFord.Edge (m + 1)) :=
  (List.finRange m).flatMap (fun j =>
    ((List.finRange m).filter fun k => j ≠ k).map fun k =>
      { source := j.castSucc, target := k.castSucc, weight := gain j k }) ++
    (List.finRange m).map fun j =>
      { source := Fin.last m, target := j.castSucc, weight := 0 }

def reportTest {m : ℕ}
    (edges : List (Cslib.Algorithms.Lean.BellmanFord.Edge (m + 1))) : Bool :=
  match (Cslib.Algorithms.Lean.BellmanFord.bellmanFord edges (Fin.last m)).ret with
  | .distances _ => true
  | .negativeCycle _ => false

/-- **Deciding finite-report implementability with Bellman–Ford.** Let `ι` and `A` be
the agent and alternative types, with decidable equality on `ι`, let `V i` be each
agent's domain of real-valued valuations, and let `f : (∀ i, V i) → A` be the
social choice rule. Fix an agent `i` and a full report profile `others`. Enumerate
the agent's entire admissible valuation domain without repetition by `Fin m`,
with `m ≥ 1`. The `i`-th component of `others` is overwritten and ignored.
For reports `a`, `b`, the gain is
`b.val (f (Function.update others i b)) - b.val (f (Function.update others i a))`.
The constraint edge from `j` to `k` uses the destination valuation's gain; there are
no self-edges, and the added source has one zero-weight edge to each report.
Report `j` is vertex `j.castSucc`, and the source is `Fin.last m`.
`reportConstraintEdges` lists report edges in increasing source and then target
order, followed by the source edges in increasing report order.
The input list may have any order, expressed by permutation of this exact edge list.

For integer gains take `D = 1`. More generally, if a positive integer `D` scales the
gains to integers, Bellman–Ford succeeds exactly when every closed report sequence
has nonnegative gain; sequences have `n` steps, include the repeated endpoint,
and may repeat reports, for every natural number `n`. Its report distances are finite,
integral, nonpositive, and
satisfy all difference constraints, including the diagonal ones. Dividing by `D`
gives truthful payments, and adding any common real constant preserves truthfulness.
Failure supplies a reachable cycle consisting only of reports,
with negative total gain, and excludes all real payments for the slice and hence
any dominant-strategy implementation of the full rule.

Rational gains on a finite slice have such a common denominator, preserving
nonnegative and negative sums along every finite report sequence, whether or not
it is closed. No explicit lower bound on `m` is needed here: the full profile supplies
`others i`, so `reports.symm (others i)` belongs to `Fin m` and `m > 0`.
With finite enumerations of agents and full profiles, both duplicate-free and complete,
with a full report enumeration
for each agent, positive scales for each agent and profile, matching integer gains,
and edge lists permuting their exact constraint graphs, the Boolean conjunction
of the slice tests decides cyclic monotonicity and implementability. On success, the returned
distances, divided by their slice
scales, supply implementing payments. Empty report domains are allowed in the global
clause.
`reportTest` runs Bellman–Ford from the added source on its supplied edge list
and returns `true` for distances and `false` for a negative cycle.

Sources: Cormen, Leiserson, Rivest, and Stein, *Introduction to Algorithms*, 3rd ed.
(2009), §24.4, Theorem 24.9; Ashlagi, Braverman, Hassidim, and Monderer,
*Monotonicity and implementability*, Econometrica 78(5) (2010), §2, p. 1752,
equation (1) and Theorem 1; Rochet, *A necessary and sufficient condition for
rationalizability in a quasi-linear context*, J. Math. Econ. 16(2) (1987), 191–200. -/
theorem_wanted bellmanFord_decides_implementability {ι A : Type*} [DecidableEq ι]
    (V : ι → Set (A → ℝ)) (f : (∀ i, V i) → A) :
    let implementable := ∃ p : (∀ i, V i) → ι → ℝ,
      IsDominantStrategyIncentiveCompatible (quasilinearUtility (fun _ r => r.val))
        (fun b => (f b, p b))
    (∀ (i : ι) (others : ∀ j, V j) (m : ℕ) (_hm : 1 ≤ m)
        (reports : Fin m ≃ V i) (D : ℕ) (_hD : 0 < D)
        (gain : Fin m → Fin m → ℤ)
        (_hgain : ∀ j k, (gain j k : ℝ) =
          (D : ℝ) * reportGain f i others (reports j) (reports k))
        (edges : List (Cslib.Algorithms.Lean.BellmanFord.Edge (m + 1)))
        (_hedges : edges.Perm (reportConstraintEdges gain)),
      let cyclic := ∀ (n : ℕ) (c : Fin (n + 1) → Fin m),
        c (Fin.last n) = c 0 → 0 ≤ ∑ t : Fin n, gain (c t.castSucc) (c t.succ)
      let truthful := fun q : Fin m → ℝ => ∀ j k : Fin m,
        (reports k).val (f (Function.update others i (reports j))) - q j ≤
          (reports k).val (f (Function.update others i (reports k))) - q k
      let run := (Cslib.Algorithms.Lean.BellmanFord.bellmanFord edges (Fin.last m)).ret
      (∀ edge ∈ edges, edge.target ≠ Fin.last m) ∧
      ((∃ result : Cslib.Algorithms.Lean.BellmanFord.Distances (m + 1),
          run = .distances result) ↔ cyclic) ∧
      (∀ result : Cslib.Algorithms.Lean.BellmanFord.Distances (m + 1),
        run = .distances result → ∃ d : Fin m → ℤ,
          (∀ j, result.distance.get j.castSucc = some (d j) ∧ d j ≤ 0) ∧
          (∀ j k, d k ≤ d j + gain j k) ∧
          (∀ C : ℝ, truthful (fun j => (d j : ℝ) / (D : ℝ) + C))) ∧
      ((∃ witness : Cslib.Algorithms.Lean.BellmanFord.ReachableNegativeCycle
          edges (Fin.last m), run = .negativeCycle witness) ↔ ¬cyclic) ∧
      (∀ witness : Cslib.Algorithms.Lean.BellmanFord.ReachableNegativeCycle
          edges (Fin.last m),
        run = .negativeCycle witness →
          (∀ edge ∈ witness.cycle, edge.source.val < m ∧ edge.target.val < m) ∧
          (∃ (n : ℕ) (_hn : 0 < n) (c : Fin (n + 1) → Fin m),
            c (Fin.last n) = c 0 ∧ witness.base = (c 0).castSucc ∧
            witness.cycle = List.ofFn (fun t : Fin n =>
              { source := (c t.castSucc).castSucc,
                target := (c t.succ).castSucc, weight := gain (c t.castSucc) (c t.succ) }) ∧
            (∑ t : Fin n, gain (c t.castSucc) (c t.succ)) < 0) ∧
          (¬∃ q : Fin m → ℝ, truthful q) ∧ ¬implementable)) ∧
    (∀ (i : ι) (others : ∀ j, V j) (m : ℕ) (reports : Fin m ≃ V i)
        (rationalGain : Fin m → Fin m → ℚ)
        (_hrational : ∀ j k, (rationalGain j k : ℝ) =
          reportGain f i others (reports j) (reports k)),
      ∃ (D : ℕ) (_hD : 0 < D) (gain : Fin m → Fin m → ℤ),
        (∀ j k, (gain j k : ℝ) = (D : ℝ) *
          reportGain f i others (reports j) (reports k)) ∧
        (∀ (n : ℕ) (c : Fin (n + 1) → Fin m),
          (0 ≤ ∑ t : Fin n, gain (c t.castSucc) (c t.succ) ↔
            0 ≤ ∑ t : Fin n, reportGain f i others
              (reports (c t.castSucc)) (reports (c t.succ))) ∧
          ((∑ t : Fin n, gain (c t.castSucc) (c t.succ)) < 0 ↔
            (∑ t : Fin n, reportGain f i others
              (reports (c t.castSucc)) (reports (c t.succ))) < 0))) ∧
    (∀ (agents : List ι) (_hagents : agents.Nodup)
        (_hagents_complete : ∀ i, i ∈ agents)
        (profiles : List (∀ i, V i)) (_hprofiles : profiles.Nodup)
        (_hprofiles_complete : ∀ b, b ∈ profiles)
        (m : ι → ℕ) (reports : ∀ i, Fin (m i) ≃ V i)
        (D : ι → (∀ j, V j) → ℕ) (_hD : ∀ i b, 0 < D i b)
        (gain : ∀ i, (∀ j, V j) → Fin (m i) → Fin (m i) → ℤ)
        (_hgain : ∀ i b j k, (gain i b j k : ℝ) =
          (D i b : ℝ) * reportGain f i b (reports i j) (reports i k))
        (edges : ∀ i, (∀ j, V j) →
          List (Cslib.Algorithms.Lean.BellmanFord.Edge (m i + 1)))
        (_hedges : ∀ i b, (edges i b).Perm (reportConstraintEdges (gain i b))),
      let accepted := agents.all fun i => profiles.all fun b => reportTest (edges i b)
      (accepted = true ↔ IsCyclicallyMonotone f) ∧
      (accepted = true ↔ implementable) ∧
      (accepted = true →
        ∃ tables : ∀ i, (∀ j, V j) →
            Cslib.Algorithms.Lean.BellmanFord.Distances (m i + 1),
          (∀ i b, (Cslib.Algorithms.Lean.BellmanFord.bellmanFord
            (edges i b) (Fin.last (m i))).ret = .distances (tables i b)) ∧
          (∀ i b (j : Fin (m i)), (tables i b).distance.get j.castSucc ≠ none) ∧
          IsDominantStrategyIncentiveCompatible (quasilinearUtility (fun _ r => r.val))
            (fun b => (f b, fun i =>
              (((tables i b).distance.get ((reports i).symm (b i)).castSucc).getD 0 : ℝ) /
                (D i b : ℝ)))))

end MathlibExt.GameTheory.MechanismDesign.SocialChoiceMonotonicity
