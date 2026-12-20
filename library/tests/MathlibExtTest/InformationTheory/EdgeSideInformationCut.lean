/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EdgeSideInformationCut
import Mathlib.Tactic

open Finset InformationTheory

-- A binary label cannot give zero-error recovery of a fair endpoint on a triangle.
example (f : Fin 3 → Bool) : ¬ ∃ g : Fin 3 → Bool → Fin 3,
    (∑ e : Fin 3, (1/3:ℝ)*((if g e (f e)=e then 1 else 0) +
      (if g e (f (e+1))=e+1 then 1 else 0))) / 2 = 1 := by
  have ne : ∀ e : Fin 3, e ≠ e+1 := by decide
  have h := edge_side_information_cut id (fun e : Fin 3 => e+1) ne (fun _ => (1/3:ℝ))
    (by intros; norm_num) (by norm_num [Fin.sum_univ_three]) f
  intro win; have cut := h.2.mp win
  have impossible : ∀ a : Fin 3 → Bool, ∃ e, a e = a (e+1) := by decide
  obtain ⟨e,eq⟩ := impossible f
  exact cut e (by norm_num) eq
