/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.KruskalUniqueness
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for Kruskal's uniqueness theorem

The tests exercise exact Kruskal rank both at full row rank and below it, and apply the
theorem to a decomposition obtained by swapping and rescaling both rows.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.KruskalUniqueness

open WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted

/-- The two rows of the `2 × 2` identity matrix. -/
def identityRows : Fin 2 → Fin 2 → ℝ := fun i u => if u = i then 1 else 0

/-- The identity rows have exact Kruskal rank two. -/
theorem identityRows_kruskalRank : IsKruskalRank identityRows 2 := by
  refine ⟨le_rfl, ?_, by omega⟩
  intro s hs
  have hs_univ : s = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using hs
  subst s
  have hrows : (fun i : (Finset.univ : Finset (Fin 2)) => identityRows i.1) =
      fun i => Pi.single i.1 (1 : ℝ) := by
    funext i u
    simp [identityRows, Pi.single_apply]
  rw [hrows]
  exact (Pi.linearIndependent_single_one (Fin 2) ℝ).comp
    (fun i : (Finset.univ : Finset (Fin 2)) => i.1) Subtype.val_injective

/-- Two equal nonzero rows have exact Kruskal rank one. -/
def equalRows : Fin 2 → Fin 1 → ℝ := fun _ _ => 1

/-- The exact-rank definition exercises its dependent-subfamily branch below full row rank. -/
theorem equalRows_kruskalRank_one : IsKruskalRank equalRows 1 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro s hs
    have hs_subsingleton : Subsingleton s :=
      Finset.card_le_one_iff_subsingleton_coe.mp (by omega)
    rw [linearIndependent_subsingleton_index_iff]
    intro i hzero
    have := congrFun hzero 0
    norm_num [equalRows] at this
  · intro _
    refine ⟨Finset.univ, by norm_num, ?_⟩
    intro hli
    let i0 : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ _⟩
    let i1 : (Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ _⟩
    have hindex : i0 = i1 := hli.injective (show equalRows i0 = equalRows i1 by rfl)
    have := congrArg Subtype.val hindex
    norm_num [i0, i1] at this

/-- The equal-row matrix does not have Kruskal rank two. -/
example : ¬ IsKruskalRank equalRows 2 := by
  intro htwo
  obtain ⟨s, hs, hdep⟩ := equalRows_kruskalRank_one.2.2 (by omega)
  exact hdep (htwo.2.1 s (by omega))

/-- The transposition of the two row indices. -/
def swapRow : Fin 2 → Fin 2 := ![1, 0]

/-- Swap the identity rows and multiply both by `c`. -/
def scaledSwap (c : ℝ) : Fin 2 → Fin 2 → ℝ := fun i u => c * identityRows (swapRow i) u

/-- Kruskal's theorem applies to the identity decomposition after a common row swap and rescalings
`2`, `3`, and `1/6`, whose product is one. -/
example :
    ∃ σ : Equiv.Perm (Fin 2), ∃ c₁ c₂ c₃ : Fin 2 → ℝ,
      (∀ i, c₁ i * c₂ i * c₃ i = 1) ∧
        ∀ i, (∀ u, scaledSwap 2 i u = c₁ i * identityRows (σ i) u) ∧
          (∀ v, scaledSwap 3 i v = c₂ i * identityRows (σ i) v) ∧
            ∀ w, scaledSwap (1 / 6) i w = c₃ i * identityRows (σ i) w := by
  apply kruskal_theorem identityRows identityRows identityRows identityRows_kruskalRank
    identityRows_kruskalRank identityRows_kruskalRank (by norm_num) (scaledSwap 2) (scaledSwap 3)
    (scaledSwap (1 / 6))
  intro u v w
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    norm_num [tensorEntry, scaledSwap, swapRow, identityRows, Fin.sum_univ_two]

end MathlibExtTest.LinearAlgebra.KruskalUniqueness
