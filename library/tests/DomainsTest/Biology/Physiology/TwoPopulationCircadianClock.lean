/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.TwoPopulationCircadianClock
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.Physiology.TwoPopulationCircadianClock

open Domains.Biology.Physiology.TwoPopulationCircadianClock
open Domains.Biology.Physiology.MacroscopicCircadianClock (lightActivation processedLight)

example (a : Params) (d ψv ψd B : ℝ) : Internal.ventralRate a 1 d ψv ψd B = -a.γ := by
  simp [Internal.ventralRate]

example (a : Params) (v ψv ψd : ℝ) : Internal.dorsalRate a v 1 ψv ψd = -a.γ := by
  simp [Internal.dorsalRate]

example (a : Params) (L n Rv Rd ψv ψd : ℝ → ℝ) (J : Set ℝ) (t : ℝ) (ht : t ∈ J)
    (hz : Rv t = 0 ∨ Rd t = 0) : ¬ IsTwoPopulationClock a L J n Rv Rd ψv ψd := by
  intro h
  obtain ⟨hv, hd⟩ := h.2.1.2.2.1 t ht
  exact hz.elim hv.1.ne' hd.1.ne'

-- With processed light equal to one, only the ventral rates need a light correction.
private def params : Params :=
  ⟨2, 1, 2, 1, 1, 15, -1, 0, 12, 28, 4, 16, 1, 2, 0, 0, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem equilibrium : IsTwoPopulationClock params (fun _ => 1) Set.univ
    (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => zero_le_one, ⟨Set.univ_nonempty, Set.ordConnected_univ, ?_, ?_⟩, ?_⟩
  · intro t _
    norm_num [Set.mem_Ioc]
  · norm_num [params, processedLight, lightActivation, Internal.ventralRate, Internal.dorsalRate,
      intervalIntegrable_const]
  · intro I _ _ _ _ _ h _ _ _ _ _ _
    exact Set.Subset.antisymm (Set.subset_univ I) h

-- Restricting the same equilibrium to a bounded interval loses maximality.
example : ¬ IsTwoPopulationClock params (fun _ => 1) (Set.Icc 0 1)
    (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) := by
  intro h
  have he := h.2.2 Set.univ _ _ _ _ _ (Set.subset_univ _) (Set.eqOn_refl _ _)
    (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) equilibrium.2.1
  have ht : (2 : ℝ) ∈ Set.Icc 0 1 := he ▸ Set.mem_univ 2
  norm_num at ht

end DomainsTest.Biology.Physiology.TwoPopulationCircadianClock
