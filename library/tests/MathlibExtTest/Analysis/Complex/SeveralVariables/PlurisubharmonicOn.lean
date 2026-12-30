/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.PlurisubharmonicOn

/-!
# Tests for plurisubharmonicity on an open set

* The constant function `-∞` is plurisubharmonic on every open set.
* On `ℂ¹`, the function equal to `0` at the origin and to `1` elsewhere is not plurisubharmonic on
  the whole space: it is not upper semicontinuous.
-/

open MathlibExt.Analysis.Complex.SeveralVariables

example {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℂ)) :
    IsPlurisubharmonicOn U (fun _ => ⊥) := by
  refine ⟨fun s => ?_, fun a b => ⟨fun s => ?_, fun c R _ _ g _ _ _ ζ _ => bot_le⟩⟩
  · simpa using U.isOpen
  · simp only [WithBot.bot_lt_coe, Set.ofPred_true, Set.inter_univ]
    exact U.isOpen.preimage (by fun_prop)

example : ¬ IsPlurisubharmonicOn (⊤ : TopologicalSpace.Opens (Fin 1 → ℂ))
    (fun x => if x = 0 then 0 else 1) := by
  rintro ⟨h, -⟩
  have hset : ((⊤ : TopologicalSpace.Opens (Fin 1 → ℂ)) : Set (Fin 1 → ℂ)) ∩
      {x | (if x = 0 then (0 : WithBot ℝ) else 1) < ((1 / 2 : ℝ) : WithBot ℝ)} = {0} := by
    ext x
    by_cases hx : x = 0
    · subst hx
      simp only [TopologicalSpace.Opens.coe_top, Set.univ_inter, Set.mem_ofPred_eq, ite_true,
        Set.mem_singleton_iff, iff_true]
      exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
    · simp only [TopologicalSpace.Opens.coe_top, Set.univ_inter, Set.mem_ofPred_eq, hx, ite_false,
        Set.mem_singleton_iff, iff_false, not_lt]
      exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have := h (1 / 2)
  rw [hset] at this
  exact not_isOpen_singleton _ this
