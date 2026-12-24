/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.DuplicationOptimalInterval
import DomainsTest.Biology.ComputationalBiology.DuplicationOptimalReconciliations

/-! Tests of the two endpoints for repeated labels and of uniqueness at zero cost. -/

namespace DomainsTest.Biology.ComputationalBiology.DuplicationOptimalReconciliations

open Domains.Biology.ComputationalBiology.DuplicationOptimalReconciliations
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
  (RootedBinTree IsReconciliation IsDup dupIndicator gd)
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted renaming
  le_antisymm → treeAntisymm

-- With both genes from species 1, the optimal root can be at that species or at the root.
example : ∃ f g : Fin 3 → Fin 3,
    IsReconciliation cherry cherry (fun _ => 1) f ∧
    IsReconciliation cherry cherry (fun _ => 1) g ∧ f 0 = 1 ∧ g 0 = 0 ∧
    ∀ h, IsReconciliation cherry cherry (fun _ => 1) h →
      gd cherry cherry f ≤ gd cherry cherry h ∧ gd cherry cherry g ≤ gd cherry cherry h := by
  have hleaf : cherry.IsLeaf 1 := by
    simp only [RootedBinTree.IsLeaf, RootedBinTree.children, Finset.filter_eq_empty_iff,
      Finset.mem_univ, forall_const]
    decide
  obtain ⟨M, U, -, hM, hleast, -, -, -, -, -, -, -, hroot, -, -, hint, -, htop, -⟩ :=
    duplicationOptimalInterval cherry cherry (fun _ => 1) (fun _ _ => hleaf)
  have hconst : M.val = fun _ => 1 := by
    have h₁ := (isReconciliation_lca_and_le hM).2 _
      (isReconciliation_lca_and_le isLCA_const).1
    have h₂ := (isReconciliation_lca_and_le isLCA_const).2 _ M.property
    exact funext fun u => treeAntisymm cherry (h₁ u) (h₂ u)
  have hdup : IsDup cherry cherry M.val 0 := by
    rw [hconst]
    exact (isDup_iff one_mem_children two_mem_children (by decide)).mpr (.inl rfl)
  have hzero : U.val 0 = 0 := by
    apply hroot
    change dupIndicator cherry cherry M.val 0 = 1
    simp [dupIndicator, hdup]
  have hmin := (hint M).mpr ⟨hleast.2 (Set.mem_univ M), hleast.2 (Set.mem_univ U)⟩
  exact ⟨M.val, U.val, M.property, U.property, congrFun hconst 0, hzero,
    fun h hh => ⟨hmin ⟨h, hh⟩, htop.1 ⟨h, hh⟩⟩⟩

-- A reconciliation with no duplication is forced at every vertex.
example {G S : Type*} [Fintype G] [Fintype S] (TG : RootedBinTree G) (TS : RootedBinTree S)
    (lab : G → S) (hlab : ∀ x, TG.IsLeaf x → TS.IsLeaf (lab x)) (f g : G → S)
    (hf : IsReconciliation TG TS lab f) (hg : IsReconciliation TG TS lab g)
    (hf₀ : ∀ u, dupIndicator TG TS f u = 0) (hg₀ : ∀ u, dupIndicator TG TS g u = 0) :
    f = g := by
  obtain ⟨_, _, -, -, -, -, -, fixed, -⟩ := duplicationOptimalInterval TG TS lab hlab
  funext u
  exact (fixed ⟨f, hf⟩ u (hf₀ u)).1.trans (fixed ⟨g, hg⟩ u (hg₀ u)).1.symm

end DomainsTest.Biology.ComputationalBiology.DuplicationOptimalReconciliations
