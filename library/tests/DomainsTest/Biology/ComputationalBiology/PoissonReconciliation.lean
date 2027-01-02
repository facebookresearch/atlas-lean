/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.PoissonReconciliation

/-! # Tests for Poisson maximum likelihood reconciliation -/

noncomputable section

namespace DomainsTest.Biology.ComputationalBiology.PoissonReconciliation

open Domains.Biology.ComputationalBiology.PoissonReconciliation
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted (RootedBinTree)
open MathlibExt.Probability.PoissonWeakConvergence
open scoped NNReal

private def singleton : RootedBinTree Unit where
  parent := fun _ => none
  root := ()
  parent_root := rfl
  parent_isSome := by simp
  reach_root := fun _ => ⟨0, rfl⟩
  binary := by simp

private theorem singleton_leaf : singleton.IsLeaf () := by
  simp [RootedBinTree.IsLeaf, RootedBinTree.children, singleton]

variable {G : Type*} [Fintype G] (T : RootedBinTree G)

-- All the gene leaves can have the same species label.
private def oneSpecies : Instance G Unit where
  gene := T
  species := singleton
  label := fun _ => ()
  leaf := fun _ _ => singleton_leaf
  lca := fun _ => ()
  isLCA := ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ => ⟨0, rfl⟩, fun _ _ => ⟨0, rfl⟩⟩⟩

private def allDup : Reconciliation (oneSpecies T) where
  place := fun _ => ()
  valid := ⟨fun _ _ => rfl, fun _ _ _ => ⟨0, rfl⟩⟩
  speciations := ∅
  eligible := by simp

private theorem noChildren : IsEmpty ((oneSpecies T).species.children ()) := by
  change IsEmpty (singleton.children ())
  rw [show singleton.children () = ∅ from singleton_leaf]
  infer_instance

private theorem dup_count : (allDup T).dup () = leaves T - 1 := by
  have := noChildren T
  have h := (allDup T).total_split ()
  rw [(allDup T).spec_leaf singleton_leaf, Finset.sum_of_isEmpty, add_zero, add_zero] at h
  exact h.symm.trans (allDup T).total_root

-- The leaf rule is an exact traceback for any branch weights, including zero weights.
private theorem leaf_trace (p : Unit → ℕ → ℝ≥0) : Reconstructed p (allDup T) := by
  have := noChildren T
  intro s
  cases s
  rw [table_leaf p (I := oneSpecies T) (s := ()) singleton_leaf, Finset.prod_of_isEmpty,
    mul_one, dup_count]
  exact congrArg (p ()) (allDup T).total_root

example (rate : ℝ≥0) (len : Unit → ℝ≥0) :
    IsGreatest (Set.range (likelihood (I := oneSpecies T) (poisson rate len)))
      (poisson rate len () (leaves T - 1)) := by
  have h := poisson_maximum_likelihood rate len ⟨allDup T, leaf_trace T _⟩
  rw [table_leaf _ (I := oneSpecies T) (s := (oneSpecies T).species.root) singleton_leaf] at h
  exact h

-- With more than one gene leaf a zero duplication rate gives zero likelihood.
example (h : 1 < leaves T) (len : Unit → ℝ≥0) : likelihood (poisson 0 len) (allDup T) = 0 := by
  rw [likelihood, Fintype.prod_unique, show (default : Unit) = () from rfl, dup_count]
  apply NNReal.eq
  simp only [poisson, zero_mul, NNReal.coe_zero]
  exact poissonProbMeasure_zero_real_singleton (r := leaves T - 1) (by omega)

-- The one-gene boundary uses column zero, with Poisson mass one at rate zero.
example (len : Unit → ℝ≥0) : likelihood (poisson 0 len) (allDup singleton) = 1 := by
  have h : leaves singleton = 1 := by
    classical
    rw [leaves, Finset.filter_true_of_mem (p := singleton.IsLeaf) (fun _ _ => singleton_leaf)]
    simp
  rw [likelihood, Fintype.prod_unique, show (default : Unit) = () from rfl, dup_count, h]
  apply NNReal.eq
  change (poissonProbMeasure (0 * len ()) : MeasureTheory.Measure ℝ).real {((0 : ℕ) : ℝ)} = 1
  rw [poissonProbMeasure_real_singleton]
  simp

-- Removing all speciation marks changes no placement or subtree total. In particular an
-- internal vertex may have zero speciations with the same child totals as before.
example {S : Type*} [Fintype S] {I : Instance G S} (R : Reconciliation I) (s : S)
    (hs : ¬ I.species.IsLeaf s) : Acceptable I s (0, fun c => R.total c) := by
  let Q : Reconciliation I := { R with speciations := ∅, eligible := by simp }
  refine ⟨hs, Q, ?_, fun _ => rfl⟩
  simp [Reconciliation.spec, Q]

end DomainsTest.Biology.ComputationalBiology.PoissonReconciliation
