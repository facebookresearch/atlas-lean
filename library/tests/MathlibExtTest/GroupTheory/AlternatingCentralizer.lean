/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlternatingCentralizer
import Mathlib.Tactic.FinCases

/-!
# Tests for `alternatingCentralizer_eq_intersection_and_card`
-/

namespace MathlibExtTest.GroupTheory.AlternatingCentralizer

open WantedExt.GroupTheory.AlternatingCentralizerWanted

/-- Positive nonzero test (no-odd / splitting case): for the 3-cycle `g = (0 1 2)` in `A₃`,
every commuting permutation in `S₃` is even (`C_{S₃}(g) ≤ A₃`), so `C_{A₃}(g)` maps onto
`C_{S₃}(g)`. -/
theorem alternatingCentralizer_three_cycle :
    let gPerm : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let hg : gPerm ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide
    let g : alternatingGroup (Fin 3) := ⟨gPerm, hg⟩
    let C_S := Subgroup.centralizer ({(g : Equiv.Perm (Fin 3))} : Set (Equiv.Perm (Fin 3)))
    let C_A := Subgroup.centralizer ({g} : Set (alternatingGroup (Fin 3)))
    C_A.map (alternatingGroup (Fin 3)).subtype = C_S := by
  intro gPerm hg g C_S C_A
  have hmain := alternatingCentralizer_eq_intersection_and_card 3 (by decide) g
  refine hmain.2.1 ?_
  intro σ hσ
  rw [Subgroup.mem_centralizer_singleton_iff] at hσ
  rw [Equiv.Perm.mem_alternatingGroup]
  by_contra hne
  have hodd : σ.sign = -1 := (Int.units_eq_one_or σ.sign).resolve_left hne
  have hcomm : gPerm * σ = σ * gPerm := hσ.symm.eq
  have h0 : gPerm (σ 0) = σ (gPerm 0) := congrArg (fun τ : Equiv.Perm (Fin 3) => τ 0) hcomm
  have h1 : gPerm (σ 1) = σ (gPerm 1) := congrArg (fun τ : Equiv.Perm (Fin 3) => τ 1) hcomm
  have hg0 : gPerm 0 = 1 := by decide
  have hg1 : gPerm 1 = 2 := by decide
  have hg2 : gPerm 2 = 0 := by decide
  rw [hg0] at h0; rw [hg1] at h1
  have h3 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by
    have hlt := (σ 0).isLt
    rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1 ∨ (σ 0).val = 2) with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  have hcases : σ = 1 ∨ σ = gPerm ∨ σ = gPerm * gPerm := by
    rcases h3 with hσ0 | hσ0 | hσ0
    · left
      refine Equiv.ext fun i => ?_
      fin_cases i
      · exact hσ0
      · simpa [hσ0, hg0] using h0.symm
      · have hσ1 : σ 1 = 1 := by simpa [hσ0, hg0] using h0.symm
        simpa [hσ1, hg1] using h1.symm
    · right; left
      refine Equiv.ext fun i => ?_
      fin_cases i
      · exact hσ0.trans hg0.symm
      · have hσ1 : σ 1 = 2 := by simpa [hσ0, hg1] using h0.symm
        exact hσ1.trans hg1.symm
      · have hσ1 : σ 1 = 2 := by simpa [hσ0, hg1] using h0.symm
        have hσ2 : σ 2 = 0 := by simpa [hσ1, hg2] using h1.symm
        exact hσ2.trans hg2.symm
    · right; right
      refine Equiv.ext fun i => ?_
      fin_cases i
      · exact hσ0.trans (by decide : (2 : Fin 3) = (gPerm * gPerm) 0)
      · have hσ1 : σ 1 = 0 := by simpa [hσ0, hg2] using h0.symm
        exact hσ1.trans (by decide : (0 : Fin 3) = (gPerm * gPerm) 1)
      · have hσ1 : σ 1 = 0 := by simpa [hσ0, hg2] using h0.symm
        have hσ2 : σ 2 = 1 := by simpa [hσ1, hg0] using h1.symm
        exact hσ2.trans (by decide : (1 : Fin 3) = (gPerm * gPerm) 2)
  rcases hcases with rfl | rfl | rfl
  · simp at hodd
  · rw [Equiv.Perm.mem_alternatingGroup.mp hg] at hodd
    exact absurd hodd (by decide)
  · rw [map_mul, Equiv.Perm.mem_alternatingGroup.mp hg, one_mul] at hodd
    exact absurd hodd (by decide)

/-- Positive nonzero test (odd-commuting case): for the double transposition
`g = (0 1)(2 3)` in `A₄`, the odd transposition `(0 1)` commutes with `g`, so
`2 * ENat.card C_{A₄}(g) = ENat.card C_{S₄}(g)`. -/
theorem alternatingCentralizer_double_transposition :
    let gPerm : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let hg : gPerm ∈ alternatingGroup (Fin 4) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide
    let g : alternatingGroup (Fin 4) := ⟨gPerm, hg⟩
    let C_S := Subgroup.centralizer ({(g : Equiv.Perm (Fin 4))} : Set (Equiv.Perm (Fin 4)))
    let C_A := Subgroup.centralizer ({g} : Set (alternatingGroup (Fin 4)))
    2 * ENat.card C_A = ENat.card C_S := by
  intro gPerm hg g C_S C_A
  have hmain := alternatingCentralizer_eq_intersection_and_card 4 (by decide) g
  refine hmain.2.2 ⟨Equiv.swap 0 1, ?_, Equiv.Perm.sign_swap (by decide)⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  ext i
  fin_cases i <;> decide

/-- Negative boundary test when `C_{Sₙ}(g) ≤ Aₙ` is dropped: for `g = (0 1)(2 3)` in `A₄`,
`C_{A₄}(g)` mapped into `S₄` is strictly smaller than `C_{S₄}(g)` because the odd
transposition `(0 1)` lies in `C_{S₄}(g) \ A₄`. -/
theorem alternatingCentralizer_ne_full_when_odd_commutes :
    let gPerm : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let hg : gPerm ∈ alternatingGroup (Fin 4) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide
    let g : alternatingGroup (Fin 4) := ⟨gPerm, hg⟩
    let C_S := Subgroup.centralizer ({(g : Equiv.Perm (Fin 4))} : Set (Equiv.Perm (Fin 4)))
    let C_A := Subgroup.centralizer ({g} : Set (alternatingGroup (Fin 4)))
    C_A.map (alternatingGroup (Fin 4)).subtype ≠ C_S := by
  intro gPerm hg g C_S C_A heq
  have hmem : Equiv.swap (0 : Fin 4) 1 ∈ C_S := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    ext i
    fin_cases i <;> decide
  rw [← heq] at hmem
  obtain ⟨y, _, hy⟩ := Subgroup.mem_map.mp hmem
  have hsign : (Equiv.swap (0 : Fin 4) 1).sign = 1 := by
    rw [← hy]
    exact Equiv.Perm.mem_alternatingGroup.mp y.property
  rw [Equiv.Perm.sign_swap (by decide)] at hsign
  exact absurd hsign (by decide)

/-- Direct test of the intersection characterization for `g = (0 1)(2 3)` in `A₄`:
`C_{A₄}(g).map subtype = C_{S₄}(g) ⊓ A₄`, containing `(0 2)(1 3)` and excluding `(0 1)`. -/
theorem alternatingCentralizer_intersection_example :
    let gPerm : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let hg : gPerm ∈ alternatingGroup (Fin 4) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide
    let g : alternatingGroup (Fin 4) := ⟨gPerm, hg⟩
    let C_S := Subgroup.centralizer ({(g : Equiv.Perm (Fin 4))} : Set (Equiv.Perm (Fin 4)))
    let C_A := Subgroup.centralizer ({g} : Set (alternatingGroup (Fin 4)))
    C_A.map (alternatingGroup (Fin 4)).subtype = C_S ⊓ alternatingGroup (Fin 4) ∧
      Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 ∈
        C_A.map (alternatingGroup (Fin 4)).subtype ∧
      Equiv.swap (0 : Fin 4) 1 ∉ C_A.map (alternatingGroup (Fin 4)).subtype := by
  intro gPerm hg g C_S C_A
  have hmain := alternatingCentralizer_eq_intersection_and_card 4 (by decide) g
  refine ⟨hmain.1, ?_, ?_⟩
  · rw [hmain.1]
    refine ⟨?_, ?_⟩
    · change Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 ∈ C_S
      rw [Subgroup.mem_centralizer_singleton_iff]
      ext i
      fin_cases i <;> decide
    · change Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 ∈ alternatingGroup (Fin 4)
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide
  · intro hmem
    rw [hmain.1] at hmem
    have hmemA : Equiv.swap (0 : Fin 4) 1 ∈ alternatingGroup (Fin 4) := hmem.2
    have hsign : (Equiv.swap (0 : Fin 4) 1).sign = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp hmemA
    rw [Equiv.Perm.sign_swap (by decide)] at hsign
    exact absurd hsign (by decide)

/-- Minimal-degree test (`n = 2`) for halving and intersection: for `g = 1` in `A₂`, the odd
transposition `(0 1)` commutes with `1`, so `C_{A₂}(1).map subtype = C_{S₂}(1) ⊓ A₂` and
`2 * ENat.card C_{A₂}(1) = ENat.card C_{S₂}(1)`. -/
theorem alternatingCentralizer_halving_two :
    let g : alternatingGroup (Fin 2) := 1
    let C_S := Subgroup.centralizer ({(g : Equiv.Perm (Fin 2))} : Set (Equiv.Perm (Fin 2)))
    let C_A := Subgroup.centralizer ({g} : Set (alternatingGroup (Fin 2)))
    C_A.map (alternatingGroup (Fin 2)).subtype = C_S ⊓ alternatingGroup (Fin 2) ∧
      2 * ENat.card C_A = ENat.card C_S := by
  intro g C_S C_A
  have hmain := alternatingCentralizer_eq_intersection_and_card 2 le_rfl g
  refine ⟨hmain.1, hmain.2.2 ⟨Equiv.swap 0 1, ?_, Equiv.Perm.sign_swap (by decide)⟩⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  simp [g]

end MathlibExtTest.GroupTheory.AlternatingCentralizer
