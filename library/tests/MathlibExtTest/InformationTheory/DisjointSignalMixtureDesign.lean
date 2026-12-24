/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DisjointSignalMixtureDesign
import Mathlib.Tactic

open Finset InformationTheory

-- One changed bias contributes four times the Pearson information of the other.
-- Equal prior weights are suboptimal: their divergence is 5/16, not the minimum 1/5.
example : let q : Fin 2 → ℝ := ![3/4,1]
    let R := fun a : Fin 2 → ℝ => (List.ofFn (fun i : Fin 2 => i)).foldr
      (fun i (F : ℝ → ℝ) x => (1/2)*F (x+a i*(q i/(1/2)-1)) +
        (1-1/2)*F (x+a i*((1-q i)/(1-1/2)-1))) (fun x => x^2) 0
    let law := fun a : Fin 2 → ℝ => (∀ i,0≤a i) ∧ (∑ i,a i)=1
    IsLeast {y | ∃ a,law a ∧ R a=y} (1/5) ∧ R (fun _ => 1/2)=5/16 := by
  intro q R law
  have h := disjoint_signal_mixture_design (fun _ => 1/2) q (by intros; norm_num [Set.mem_Ioo])
    (by intro i; fin_cases i <;> norm_num [q])
  have val := (h.2.2 (fun _ => 1/2) ⟨by intros; norm_num,by norm_num [Fin.sum_univ_two]⟩).1
  constructor
  · convert h.2.1 using 1; norm_num [q,Fin.sum_univ_two]
  · convert val using 1; norm_num [q,Fin.sum_univ_two]
