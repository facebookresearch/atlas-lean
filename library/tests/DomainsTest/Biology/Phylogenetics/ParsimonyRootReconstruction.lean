/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ParsimonyRootReconstruction

/-! # Tests for root reconstruction by parsimony

The two children of the root form a cutset, and the left child alone does not. On that cutset the
reconstruction accuracy is $1/2 + (\theta_0 + \theta_1)/4$, and on the cutset of the left child
and the two grandchildren below the right child it is computed for constant weights. The constant
weights $7/8$ satisfy the hypotheses of Theorem 1 of the source. -/

namespace DomainsTest.Biology.Phylogenetics.ParsimonyRootReconstruction

open Domains.Biology.Phylogenetics.ParsimonyRootReconstruction
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.FelsensteinZone (twoState)
open Cslib.Bioinformatics.Phylogenetics.Parsimony

/-- The two children of the root form a cutset. -/
example : IsCutset {[false], [true]} := by
  refine ⟨fun p => ⟨[p 0], ?_, by simp⟩, fun π' hsub hcov => ?_⟩
  · cases p 0 <;> simp
  have key : ∀ b : Bool, [b] ∈ π' := by
    intro b
    obtain ⟨y, hy, hyp⟩ := hcov fun _ => b
    have hy2 := hsub hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
    rcases hy2 with rfl | rfl <;> simp at hyp <;> simp [hyp] at hy ⊢ <;> exact hy
  refine Finset.Subset.antisymm hsub fun x hx => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact key false
  · exact key true

/-- The left child of the root alone is not a cutset. -/
example : ¬ IsCutset {[false]} := by
  intro h
  obtain ⟨x, hx, hxp⟩ := h.1 fun _ => true
  rw [Finset.mem_singleton] at hx
  subst hx
  simp at hxp

/-- For every real $\theta$, `twoState ((1 - θ) / 2)` takes the value $(1 - \theta)/2$ from state
$0$ to state $1$ and the value $(1 + \theta)/2$ from state $1$ to state $1$. -/
example (θ : ℝ) : twoState ((1 - θ) / 2) false true = (1 - θ) / 2 ∧
    twoState ((1 - θ) / 2) true true = (1 + θ) / 2 :=
  ⟨by simp [twoState], twoState_one_sub_div_two_self θ true⟩

/-- For all real weights $\theta$, the reconstruction accuracy on the cutset of the two children of
the root is $1/2 + (\theta_0 + \theta_1)/4$. -/
example (θ : List Bool → ℝ) :
    reconstructionAccuracy θ {[false], [true]} = 1 / 2 + (θ [false] + θ [true]) / 4 := by
  have hsup : ({[false], [true]} : Finset (List Bool)).sup List.length = 1 := by
    decide
  have htree : cutsetTree θ {[false], [true]} 1 [] =
      .node (twoState ((1 - θ [false]) / 2)) (.leaf [false]) (twoState ((1 - θ [true]) / 2))
        (.leaf [true]) := by
    simp [cutsetTree]
  have hps : ({[false], [true]} : Finset (List Bool)).powerset =
      {∅, {[false]}, {[true]}, {[false], [true]}} := by
    decide
  simp only [reconstructionAccuracy, hsup, htree, ← prune_eq_bruteLik, hps, Fintype.sum_bool]
  simp +decide only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton]
  simp +decide [prune, fitch, twoState]
  ring_nf

/-- For every real $\theta$, with constant weights $\theta$ and $q = (1 + \theta)/2$, the
reconstruction accuracy on the cutset of the left child of the root and the two children of the
right child is
$q(q^3 + (1 - q)^3) + 2q^2(1 - q) + \frac12\big((q^3 + (1 - q)^3)(1 - q) + q^2(1 - q)\big)$. -/
example (θ : ℝ) :
    reconstructionAccuracy (fun _ => θ) {[false], [true, false], [true, true]} =
      let q := (1 + θ) / 2
      q * (q ^ 3 + (1 - q) ^ 3) + 2 * q ^ 2 * (1 - q) +
        ((q ^ 3 + (1 - q) ^ 3) * (1 - q) + q ^ 2 * (1 - q)) / 2 := by
  have hsup :
      ({[false], [true, false], [true, true]} : Finset (List Bool)).sup List.length = 2 := by
    decide
  have htree : cutsetTree (fun _ => θ) {[false], [true, false], [true, true]} 2 [] =
      .node (twoState ((1 - θ) / 2)) (.leaf [false]) (twoState ((1 - θ) / 2))
        (.node (twoState ((1 - θ) / 2)) (.leaf [true, false]) (twoState ((1 - θ) / 2))
          (.leaf [true, true])) := by
    simp [cutsetTree]
  have hps : ({[false], [true, false], [true, true]} : Finset (List Bool)).powerset =
      {∅, {[false]}, {[true, false]}, {[true, true]}, {[false], [true, false]},
        {[false], [true, true]}, {[true, false], [true, true]},
        {[false], [true, false], [true, true]}} := by
    decide
  simp only [reconstructionAccuracy, hsup, htree, ← prune_eq_bruteLik, hps, Fintype.sum_bool]
  simp +decide only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton]
  simp +decide [prune, fitch, twoState]
  ring_nf

/-- The constant weights $7/8$ have a positive infimum and satisfy condition (1) of Theorem 1 of
the source. -/
example : 0 < (⨅ z : {z : List Bool // z ≠ []}, (fun _ : List Bool => (7 / 8 : ℝ)) z) ∧
    3 / 2 < sSup {κ : ℝ | 0 < κ ∧ 0 < ⨅ π : {π : Finset (List Bool) // IsCutset π},
      ∑ x ∈ π.1, ∏ i ∈ Finset.range x.length,
        κ⁻¹ * (fun _ : List Bool => (7 / 8 : ℝ)) (x.take (i + 1))} :=
  branching_hypotheses_of_le (θ := fun _ => 7 / 8) (p := 1 / 16)
    (fun _ _ => ⟨by norm_num, by norm_num⟩)
    (fun _ _ => by norm_num) (by norm_num)

end DomainsTest.Biology.Phylogenetics.ParsimonyRootReconstruction
