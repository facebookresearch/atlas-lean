/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourCycleScatterAuditMenu
import Mathlib.Tactic

open InformationTheory

-- A path of four labeled scores is enough. Keeping only its two exterior edges is not.
private def path4 (i j : Fin 4) := i.val+1=j.val ∨ j.val+1=i.val
private def halves (i j : Fin 4) := i≠j ∧ i.val/2=j.val/2
private abbrev recovers (E : Fin 4 → Fin 4 → Prop) :=
  let S := fun (x : Fin 4 → ℝ) (T : Finset (Fin 4)) =>
    (∑ i∈T,(x i)^2)-(∑ i∈T,x i)^2/T.card
  let U := (Finset.univ : Finset (Fin 4))
  ∀ x y : Fin 4 → ℝ,(∑ i,x i)=0 → (∑ i,y i)=0 →
    (∀ i,S x (U.erase i)=S y (U.erase i)) →
    (∀ i j,E i j → S x ((U.erase i).erase j)=S y ((U.erase i).erase j)) → x=y ∨ x= -y

example : recovers path4 ∧ ¬recovers halves := by
  constructor
  · apply (four_cycle_scatter_audit_menu (by decide) path4 (fun _ _ h => h.symm) (by
      intro i; dsimp [path4]; omega)).mpr
    unfold path4; decide
  · intro h
    have cross := (four_cycle_scatter_audit_menu (by decide) halves
      (fun _ _ h => ⟨h.1.symm,h.2.symm⟩)
      (fun _ h => h.1 rfl)).mp h 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    exact (by unfold halves; decide : ¬(halves 0 2 ∨ halves 0 3 ∨ halves 1 2 ∨ halves 1 3)) cross
