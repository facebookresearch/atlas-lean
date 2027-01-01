/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-! # Finite closed balls in locally finite graphs -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- **Finite closed walk ball.** In a locally finite graph, this is the set of vertices reachable
from the centre by a walk of length at most the given radius $r$.

Source: Local definition for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def closedWalkBall (o : V) : ℕ → Finset V
  | 0 => {o}
  | n + 1 => closedWalkBall o n ∪ (closedWalkBall o n).biUnion (fun x => G.neighborFinset x)

variable {G} in
/-- **Membership by a short walk.** A vertex belongs to the finite closed walk ball if and only
if it admits a walk to the centre of length at most the radius $r$.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem mem_closedWalkBall {o y : V} {n : ℕ} :
    y ∈ closedWalkBall G o n ↔ ∃ w : G.Walk y o, w.length ≤ n := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro hy
      have hyo : y = o := Finset.mem_singleton.mp hy
      subst y; exact ⟨.nil, Nat.zero_le _⟩
    · rintro ⟨w, h⟩
      cases w with
      | nil => exact Finset.mem_singleton_self _
      | cons _ _ => simp at h
  | succ n ih =>
    rw [closedWalkBall, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨x, hx, hxy⟩)
      · obtain ⟨w, hw⟩ := ih.mp h
        exact ⟨w, hw.trans (Nat.le_succ _)⟩
      · obtain ⟨w, hw⟩ := ih.mp hx
        exact ⟨w.cons ((G.mem_neighborFinset _ _).mp hxy).symm, by simpa using hw⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => exact Or.inl (ih.mpr ⟨.nil, Nat.zero_le _⟩)
      | cons h p =>
        exact Or.inr ⟨_, ih.mpr ⟨p, by simpa using hw⟩, (G.mem_neighborFinset _ _).mpr h.symm⟩

/-- **Closed walk balls in connected graphs.** In a connected locally finite graph the closed
walk ball is the closed ball $\{v:d(o,v)\le r\}$ for the natural-number-valued graph distance.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem coe_closedWalkBall (hc : G.Connected) (o : V) (n : ℕ) :
    (closedWalkBall G o n : Set V) = {y | G.dist o y ≤ n} := by
  ext y
  rw [Finset.mem_coe, mem_closedWalkBall, Set.mem_ofPred_eq, G.dist_comm (u := o) (v := y)]
  constructor
  · rintro ⟨w, hw⟩; exact (G.dist_le w).trans hw
  · intro h
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist y o
    exact ⟨w, hw.trans_le h⟩

attribute [inherit_doc closedWalkBall] closedWalkBall.eq_1 closedWalkBall.eq_2

end MathlibExt.Probability.PercolationLocality
