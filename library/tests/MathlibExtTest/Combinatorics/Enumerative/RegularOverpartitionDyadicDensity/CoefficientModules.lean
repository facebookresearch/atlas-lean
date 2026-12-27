/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.CoefficientModules

open MetaMathlibExt.RegularOverpartitionDyadicDensity UpperHalfPlane PowerSeries

-- Expanding the monomial at width one into a series of width two.
example (O : Subalgebra ℤ ℂ) [Module.Finite ℤ O] :
    ∃ B : Submodule O ℂ, (B.restrictScalars ℤ).FG ∧
      (fun z : ℍ => Function.Periodic.qParam 1 z) ∈ expansionGroup 2 B := by
  obtain ⟨B, hB, h⟩ := common_expansionGroup 2 O
    (fun (_ : Unit) (z : ℍ) => Function.Periodic.qParam 1 z) (by
      intro _
      refine ⟨X, Submodule.span ℤ {(1 : ℂ)}, Submodule.fg_span_singleton _, ?_, ?_⟩
      · intro n
        rw [coeff_X]
        split
        · exact Submodule.subset_span rfl
        · exact Submodule.zero_mem _
      · intro z
        refine (hasSum_ite_eq (1 : ℕ) (Function.Periodic.qParam 1 z)).congr_fun fun n => ?_
        by_cases hn : n = 1 <;> simp [coeff_X, hn])
  exact ⟨B, hB, h ()⟩

-- No member scaled by a sufficiently large power of two can be constant one.
example (O : Subalgebra ℤ ℂ) (B : Submodule O ℂ) (hB : (B.restrictScalars ℤ).FG) :
    ∃ e : ℕ, ∀ m ≥ e, ∀ x ∈ expansionGroup 2 B, ¬∀ z : ℍ, (2 : ℂ) ^ m * x z = 1 := by
  obtain ⟨e, h⟩ := expansionGroup_even 2 B hB
  refine ⟨e, fun m hm x hx he => ?_⟩
  obtain ⟨A, ha, hA⟩ := h m hm
  have h1 := hA 1 x hx (fun z => by
    rw [he]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n => ?_
    by_cases hn : n = 0 <;> simp [coeff_one, hn]) 0
  exact (by decide : ¬(2 : ℤ) ∣ 1) (ha 1 (by simpa using h1))
