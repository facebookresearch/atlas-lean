/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.DuplicationOptimalReconciliations
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Tests for duplication-optimal reconciliations. On the tree with root `0` and leaves `1` and `2`,
used as both gene tree and species tree, with both gene leaves labelled by the species leaf `1`,
the LCA reconciliation `M` sends every vertex to `1`; the root is a duplication under `M`, the map
`mStar` sends it to the root `0` of the species tree, and `M` and `mStar` are two different
duplication-optimal reconciliations, so the interval of duplication-optimal reconciliations has
more than one element. For any LCA reconciliation, a reconciliation of minimum duplication cost
lies between `M` and `mStar` at every vertex. -/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.DuplicationOptimalReconciliations

open Domains.Biology.ComputationalBiology.DuplicationOptimalReconciliations
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
  (RootedBinTree IsReconciliation IsDup gd IsLCAReconciliation)

/-- The rooted binary tree on `Fin 3` with root `0` and leaves `1` and `2`. -/
def cherry : RootedBinTree (Fin 3) where
  parent := ![none, some 0, some 0]
  root := 0
  parent_root := rfl
  parent_isSome := by decide
  reach_root := by
    intro v
    fin_cases v
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩]
  binary := by
    intro u
    fin_cases u <;>
      simp only [Fin.isValue, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        forall_const] <;> decide

theorem one_mem_children : (1 : Fin 3) ∈ cherry.children 0 := by
  simp only [RootedBinTree.children, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem two_mem_children : (2 : Fin 3) ∈ cherry.children 0 := by
  simp only [RootedBinTree.children, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- The LCA reconciliation of `cherry` with itself when both leaves are labelled `1`. -/
theorem isLCA_const : IsLCAReconciliation cherry cherry (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun _ _ => rfl, fun u hu => ⟨fun _ _ => ⟨0, rfl⟩, fun s hs => ?_⟩⟩
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hu
  exact hs c hc

/-- The root `0` is a duplication under the LCA reconciliation. -/
example : IsDup cherry cherry (fun _ => (1 : Fin 3)) 0 :=
  (isDup_iff one_mem_children two_mem_children (by decide)).2 (Or.inl rfl)

/-- The map `mStar` sends the root to the root `0` of the species tree. -/
theorem mStar_zero : mStar cherry cherry (fun _ => (1 : Fin 3)) 0 = 0 := by
  have hdup : IsDup cherry cherry (fun _ => (1 : Fin 3)) cherry.root :=
    (isDup_iff one_mem_children two_mem_children (by decide)).2 (Or.inl rfl)
  exact (mStar_spec isLCA_const).2.1 hdup

/-- The LCA reconciliation and `mStar` are two different duplication-optimal reconciliations. -/
example :
    (IsReconciliation cherry cherry (fun _ => 1) (fun _ => (1 : Fin 3)) ∧
      ∀ g, IsReconciliation cherry cherry (fun _ => 1) g →
        gd cherry cherry (fun _ => (1 : Fin 3)) ≤ gd cherry cherry g) ∧
    (IsReconciliation cherry cherry (fun _ => 1) (mStar cherry cherry (fun _ => (1 : Fin 3))) ∧
      ∀ g, IsReconciliation cherry cherry (fun _ => 1) g →
        gd cherry cherry (mStar cherry cherry (fun _ => (1 : Fin 3))) ≤ gd cherry cherry g) ∧
    mStar cherry cherry (fun _ => (1 : Fin 3)) ≠ fun _ => 1 := by
  have h := gdOptimal_iff isLCA_const
  have hM := (isReconciliation_lca_and_le isLCA_const).1
  refine ⟨⟨hM, (h.1 _ hM).2 ⟨fun _ => ⟨0, rfl⟩, (isReconciliation_mStar isLCA_const).2.1⟩⟩, h.2.1,
    ?_⟩
  intro heq
  have := congrFun heq 0
  rw [mStar_zero] at this
  exact absurd this (by decide)

/-- A reconciliation of minimum duplication cost lies between the LCA reconciliation and `mStar`
at every vertex. -/
example {G S : Type*} [Fintype G] [Fintype S] (TG : RootedBinTree G) (TS : RootedBinTree S)
    (lab M f : G → S) (hM : IsLCAReconciliation TG TS lab M)
    (hf : IsReconciliation TG TS lab f)
    (hopt : ∀ g, IsReconciliation TG TS lab g → gd TG TS f ≤ gd TG TS g) (u : G) :
    TS.Le (M u) (f u) ∧ TS.Le (f u) (mStar TG TS M u) :=
  ⟨((gdOptimal_iff hM).1 f hf |>.1 hopt).1 u, ((gdOptimal_iff hM).1 f hf |>.1 hopt).2 u⟩

end DomainsTest.Biology.ComputationalBiology.DuplicationOptimalReconciliations
