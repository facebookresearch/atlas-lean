/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.WalkProfile
public import MathlibExt.GraphTheory.RamseyInducedSizes.InnerConstants
public import MathlibExt.GraphTheory.RamseyInducedSizes.HalfJoint
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Graph quantities for the inner half sample

Balance errors, candidate collisions and oversized steps are expressed in terms of the induced
subgraphs at the states of the walk. The shift between candidate labels and augmented edge
counts is the same for all candidates at one state.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Sampled reservoir degree from `x`, as a sum of nonnegative vertex weights. -/
@[expose] public def multiDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Finset (Fin n)) (v : Fin n) : ℝ := (x.filter (G.Adj v)).card

/-- Adding all the multiplicities on the sample gives the edge total from the petal into it. -/
public theorem sum_multiDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x D : Finset (Fin n)) : ∑ v ∈ D, multiDegree G x v = entries G.Adj x D := by
  dsimp only [multiDegree]
  rw [← Nat.cast_sum, entries_swap G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) x D, entries_eq_sum]

namespace InnerFrame

variable {n : ℕ} (F : InnerFrame n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Candidate labels after deleting `D`, measured relative to the induced base count. -/
@[expose] public noncomputable def label (D : Finset (Fin n)) (i : ℕ) (x : Finset (Fin n)) : ℤ :=
  petalOffset G F.W F.U (F.V i) x - (entries G.Adj x D : ℤ)

/-- Full induced count before the last petal is added. -/
@[expose] public noncomputable def height (D : Finset (Fin n)) (i : ℕ) : ℝ := edgesIn G (F.base D i)

/-- A valid candidate label is the exact edge increment from adding that petal to the base. -/
public theorem augmented_eq {D : Finset (Fin n)} (hD : D ⊆ F.U) {i : ℕ} (hi : i ≤ F.s)
    {x : Finset (Fin n)} (hx : x ∈ F.Y) :
    (edgesIn G (F.base D i ∪ x) : ℤ) = (edgesIn G (F.base D i) : ℤ) + F.label G D i x := by
  have hout := (F.union_outside (F.chosen_sub hi)).symm
  have he := petal_after_deletion G x F.W F.U (F.V i) D hD F.reservoir_disjoint
    (hout.mono_left subset_union_left) (hout.mono_left subset_union_right)
  rw [edgesIn_union G _ _ (F.candidate_fresh D hi hx),
    entries_swap G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) (F.base D i) x]
  change (entries G.Adj x (F.base D i) : ℤ) = _ at he
  dsimp only [label, petalOffset]
  push_cast
  linarith only [he]

/-- For one successful half sample: endpoint gain, bounds on the numbers of failed balance
and collision indices, control of individual errors for half the candidates, and a bound on
the total mass of oversized positive jumps. The same `D` is used in all five predicates. -/
@[expose] public noncomputable def HalfGood {k : ℕ} {δ g : ℝ} (c : InnerConstants k δ g)
    (m : ℕ) (μ : ℝ) (D : Finset (Fin n)) : Prop :=
  let z := Real.sqrt m
  let I := range (F.s + 1)
  let p := F.height G D
  let fail₁ i := c.B₁ * m < |(entries G.Adj (F.V i) D : ℝ) - F.s * μ|
  let fail₂ i := c.H * (10 / Real.sqrt (c.v * m / (8 * k)) * (F.Y.card : ℝ) ^ 2) <
    ((offCollisions F.Y (F.label G D i)).card : ℝ)
  let fail₃ x := c.B₂ * z < |(entries G.Adj x D : ℝ) - μ|
  4 * c.u * F.s * z ≤ p F.s - p 0 ∧
    ((I.filter fail₁).card : ℝ) ≤ c.h * I.card ∧ ((I.filter fail₂).card : ℝ) ≤ c.h * I.card ∧
    ((F.Y.filter fail₃).card : ℝ) ≤ (1 / 2) * F.Y.card ∧
    (∑ i ∈ range F.s, if c.Q * z < p (i + 1) - p i then p (i + 1) - p i else 0) ≤ c.u * F.s * z

/-- Swap statistics for a given path are affine in the deleted vertices. -/
public theorem height_step {D : Finset (Fin n)} (hD : D ⊆ F.U) {i : ℕ} (hi : i < F.s) :
    F.height G D (i + 1) - F.height G D i = switchOffset G F.W F.U (F.C i)
      (F.path.enter i) (F.path.leave i) +
        ∑ v ∈ D, -(petalWeight G (F.path.enter i) (F.path.leave i) v : ℝ) := by
  obtain ⟨hW,hU,hx,hy,h1,h2⟩ := F.step_geometry hi
  have h := congrArg (Int.cast : ℤ → ℝ) (swap_edge_difference G F.W F.U (F.C i) (F.path.enter i)
    (F.path.leave i) D hD F.reservoir_disjoint hW hU hx hy)
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum] at h
  dsimp only [height, base, switchOffset]
  rw [h2,h1, ← union_assoc (F.W ∪ (F.U \ D)), ← union_assoc (F.W ∪ (F.U \ D)), sum_neg_distrib,
    Int.cast_sub]
  exact h

end InnerFrame

end MathlibExt.GraphTheory.RamseyInducedSizes
