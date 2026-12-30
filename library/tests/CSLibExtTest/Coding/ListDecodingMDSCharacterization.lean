/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ListDecodingMDSCharacterization

/-!
# Two small linear codes at the generalized Singleton radius

The binary parity check has minimum weight two. The ternary example distinguishes a bound
on each distance from the strict bound on their sum, at positive integer ball radius one.
-/

namespace ListDecodingMDSTest

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode
open MathlibExt.Combinatorics.Coding.ListDecoding

private def parity : LinearCode (ZMod 2) (Fin 3) :=
  let ev (i : Fin 3) : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  LinearMap.ker (ev 0 + ev 1 + ev 2)

local instance parityMem (w : Fin 3 → ZMod 2) : Decidable (w ∈ parity) :=
  inferInstanceAs (Decidable (w 0 + w 1 + w 2 = 0))

private theorem parity_dim : Module.finrank (ZMod 2) parity = 2 := by
  apply Nat.pow_right_injective (a := 2) (by decide)
  have hcard := card_filter_mem parity
  rw [ZMod.card] at hcard
  exact hcard.symm.trans (by decide)

private theorem parity_check : parity.IsListDecodingMDS 1 ∧ HigherOrderMDS.IsMDS parity ∧
    IsListDecodable (Finset.univ.filter (· ∈ parity)) 0 1 ∧ parity.IsListDecodingMDSUpTo 1 := by
  have hweight : ∀ w : Fin 3 → ZMod 2, w ∈ parity → w ≠ 0 → 2 ≤ hammingNorm w := by decide
  have hld : parity.IsListDecodingMDS 1 := by
    rw [isListDecodingMDS_one_iff_le_minDist, minDist_eq_minWeight, le_minWeight_iff, parity_dim]
    intro w hw hn
    exact_mod_cast hweight w hw hn
  refine ⟨hld, (isListDecodingMDS_one_iff_isMDS (C := parity)).mp hld, ?_, ?_⟩
  · simpa [parity_dim] using hld.isListDecodable
  · intro l hlo hhi
    simpa [le_antisymm hhi hlo] using hld

private def ternaryLine : LinearCode (ZMod 3) (Fin 3) := Submodule.span (ZMod 3) {![1, 1, 0]}

private theorem ternary_check : Module.finrank (ZMod 3) ternaryLine = 1 ∧
    IsListDecodable (Set.toFinite (ternaryLine : Set (Fin 3 → ZMod 3))).toFinset 1 2 ∧
    ¬ ternaryLine.IsListDecodingMDS 2 := by
  obtain ⟨C, hmem, hdim, hball, hfail⟩ := exists_listDecodable_not_isListDecodingMDS
  have heq : C = ternaryLine := by
    ext w
    rw [hmem, ternaryLine, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨h01, h2⟩
      refine ⟨w 0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp_all
    · rintro ⟨a, rfl⟩
      simp
  rw [hdim] at hball
  exact heq ▸ And.intro hdim ⟨hball, hfail⟩

end ListDecodingMDSTest
