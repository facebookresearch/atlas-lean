/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RankCutReferenceCoupling
import Mathlib.Tactic

open Finset InformationTheory

-- Charging only equal cutoffs already distinguishes a split reference from full reuse.
example {ι : Type*} [Fintype ι] (p : ι → ℝ) (r s : ι → Fin 3) (pp : ∀ i,0<p i)
    (m : ∀ k,(∑ i,if r i≤k then p i else 0)=∑ i,if s i≤k then p i else 0)
    (i : ι) (diff : r i≠s i) :
    let C := fun (t : ι → Fin 3) (a b : Fin 3) => ∑ j,if (r j≤a ↔ t j≤b) then 0 else p j
    let R := fun t => ∑ a,∑ b,(if a=b then (1:ℝ) else 0)*C t a b
    R r<R s := by
  intro C R
  have z := rank_cut_reference_coupling p r s (fun a b => if a=b then (1:ℝ) else 0) pp
    (by intro a b; split_ifs <;> norm_num) (by simp) m
  exact lt_of_le_of_ne z.2.1 (fun eq => diff (z.2.2.mp eq i))
