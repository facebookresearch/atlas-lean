/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.FourSubspaces
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Tests for stoichiometric four-subspace decomposition and conservation pools

On the rank-one stoichiometric matrix `!![1, 0; 0, 0]` with two metabolites
and two reactions, the steady-state flux subspace and the left nullspace of
conserved-moiety pools are both one-dimensional. The pool `![0, 1]` is
invariant along the trajectory `x t = ![t, 5]` with flux `v t = ![1, 0]` on
`[0, 1]`, and `x t - x 0` lies in the image of the stoichiometric matrix.
A second, non-square instance `!![1, 2, 3; 2, 4, 6]` with two metabolites and
three reactions has rank one, a two-dimensional steady-state flux subspace and
a one-dimensional left nullspace; the pool `![2, -1]` is invariant along
`x t = ![t + 1, 2 * t]` with flux `v t = ![1, 0, 0]` on `[0, 1]`.

Sources: B. Ø. Palsson, _Systems Biology: Constraint-based Reconstruction and
Analysis_, Cambridge University Press (2015), Part III,
https://doi.org/10.1017/cbo9781139854610; R. Heinrich and S. Schuster,
_The Regulation of Cellular Systems_, Springer (1996), Ch. 2, §§2.2–2.3,
https://doi.org/10.1007/978-1-4613-1161-4.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.FourSubspaces

open _root_.Matrix
open MathlibExt.LinearAlgebra.Matrix.FourSubspaces

/-- Test stoichiometric matrix `diag(1, 0)`: two metabolites, two reactions. -/
private def testS : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- A nonzero conserved-moiety pool. -/
private def testC : Fin 2 → ℝ := ![0, 1]

/-- Test concentration trajectory `x t = ![t, 5]`. -/
private def testX : ℝ → Fin 2 → ℝ := fun t => ![t, 5]

/-- Test flux trajectory, constantly `![1, 0]`. -/
private def testV : ℝ → Fin 2 → ℝ := fun _ => ![1, 0]

/-- The test matrix is symmetric. -/
private theorem testS_transpose : testSᵀ = testS := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Multiplying `testS` by `![0, 7]` gives zero. -/
private theorem testS_mulVec_zero : testS *ᵥ ![0, 7] = 0 := by
  ext i
  fin_cases i <;> simp [testS, Matrix.mulVec]

/-- Multiplying `testS` by `![5, 0]` fixes it. -/
private theorem testS_mulVec_fix : testS *ᵥ ![5, 0] = ![5, 0] := by
  ext i
  fin_cases i <;> simp [testS, Matrix.mulVec]

/-- Multiplying `testS` by `testC` gives zero. -/
private theorem testS_mulVec_C : testS *ᵥ testC = 0 := by
  ext i
  fin_cases i <;> simp [testS, testC, Matrix.mulVec]

/-- Every vector in the image of `testS` is a multiple of `![1, 0]`. -/
private theorem testS_mulVec_eq (x : Fin 2 → ℝ) :
    testS *ᵥ x = (x 0) • ![1, 0] := by
  ext i
  fin_cases i
  · change (∑ j, testS 0 j * x j) = ((x 0) • ![1, 0]) 0
    rw [Fin.sum_univ_two]
    simp [testS, Pi.smul_apply]
  · change (∑ j, testS 1 j * x j) = ((x 0) • ![1, 0]) 1
    rw [Fin.sum_univ_two]
    simp [testS, Pi.smul_apply]

/-- Multiplying `testS` by `![1, 0]` fixes it. -/
private theorem testS_mulVec_one : testS *ᵥ ![1, 0] = ![1, 0] := by
  ext i
  fin_cases i <;> simp [testS, Matrix.mulVec]

/-- The image of `testS` is spanned by `![1, 0]`. -/
private theorem testS_range :
    LinearMap.range testS.mulVecLin = Submodule.span ℝ {![1, 0]} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
    rw [← hx, Matrix.mulVecLin_apply, testS_mulVec_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    refine LinearMap.mem_range.mpr ⟨![1, 0], ?_⟩
    rw [Matrix.mulVecLin_apply]
    exact testS_mulVec_one

/-- The test matrix has rank one. -/
private theorem testS_rank : testS.rank = 1 := by
  have hrank : testS.rank = Module.finrank ℝ (LinearMap.range testS.mulVecLin) :=
    (Matrix.finrank_range_mulVecLin testS).symm
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  rw [hrank, testS_range]
  exact finrank_span_singleton hne

/-- `![0, 7]` is a steady-state flux. -/
private theorem test_flux_mem_ker : ![0, 7] ∈ LinearMap.ker testS.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact testS_mulVec_zero

/-- `![5, 0]` lies in the image of `testSᵀ`. -/
private theorem test_flux_mem_range :
    ![5, 0] ∈ LinearMap.range testSᵀ.mulVecLin := by
  refine LinearMap.mem_range.mpr ⟨![5, 0], ?_⟩
  rw [Matrix.mulVecLin_apply, testS_transpose]
  exact testS_mulVec_fix

/-- `![5, 0]` lies in the image of `testS`. -/
private theorem test_conc_mem_range :
    ![5, 0] ∈ LinearMap.range testS.mulVecLin := by
  refine LinearMap.mem_range.mpr ⟨![5, 0], ?_⟩
  rw [Matrix.mulVecLin_apply]
  exact testS_mulVec_fix

/-- `![0, 7]` is a conserved-moiety pool. -/
private theorem test_conc_mem_ker : ![0, 7] ∈ LinearMap.ker testSᵀ.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, testS_transpose]
  exact testS_mulVec_zero

/-- `testC` is a conserved-moiety pool. -/
private theorem testC_mem_ker : testC ∈ LinearMap.ker testSᵀ.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, testS_transpose]
  exact testS_mulVec_C

/-- The first component of the test trajectory has derivative `1`. -/
private theorem testX_deriv_zero (t : ℝ) :
    HasDerivWithinAt (fun s => testX s 0) (1 : ℝ) (Set.Icc 0 1) t := by
  simp only [testX, Matrix.cons_val_zero]
  exact (hasDerivAt_id t).hasDerivWithinAt

/-- The second component of the test trajectory has derivative `0`. -/
private theorem testX_deriv_one (t : ℝ) :
    HasDerivWithinAt (fun s => testX s 1) (0 : ℝ) (Set.Icc 0 1) t := by
  have h : HasDerivWithinAt (fun _ => (5 : ℝ)) (0 : ℝ) (Set.Icc (0 : ℝ) 1) t :=
    (hasDerivAt_const t (5 : ℝ)).hasDerivWithinAt
  simpa [testX] using h

/-- The flux equation holds in component `0`. -/
private theorem testV_zero (t : ℝ) : (testS *ᵥ testV t) 0 = 1 := by
  simp [testS, testV, Matrix.mulVec]

/-- The flux equation holds in component `1`. -/
private theorem testV_one (t : ℝ) : (testS *ᵥ testV t) 1 = 0 := by
  simp [testS, testV, Matrix.mulVec]

/-- The test trajectory solves `ẋ = testS v` componentwise on `[0, 1]`. -/
private theorem testX_hasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
    HasDerivWithinAt (fun s => testX s i) ((testS *ᵥ testV t) i)
      (Set.Icc 0 1) t := by
  intro t _
  rw [Fin.forall_fin_two]
  constructor
  · rw [testV_zero]
    exact testX_deriv_zero t
  · rw [testV_one]
    exact testX_deriv_one t

/-- The four-subspace theorem applied to the test instance. -/
private theorem test_main :
    (Module.finrank ℝ (LinearMap.ker testS.mulVecLin) = 2 - testS.rank ∧
      Module.finrank ℝ (LinearMap.ker testSᵀ.mulVecLin) = 2 - testS.rank) ∧
    (IsCompl (LinearMap.ker testS.mulVecLin)
        (LinearMap.range testSᵀ.mulVecLin) ∧
      (∀ x ∈ LinearMap.ker testS.mulVecLin,
        ∀ y ∈ LinearMap.range testSᵀ.mulVecLin, x ⬝ᵥ y = 0)) ∧
    (IsCompl (LinearMap.range testS.mulVecLin)
        (LinearMap.ker testSᵀ.mulVecLin) ∧
      (∀ u ∈ LinearMap.range testS.mulVecLin,
        ∀ w ∈ LinearMap.ker testSᵀ.mulVecLin, u ⬝ᵥ w = 0)) ∧
    ∀ (c : Fin 2 → ℝ), c ∈ LinearMap.ker testSᵀ.mulVecLin →
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (x : ℝ → Fin 2 → ℝ) (v : ℝ → Fin 2 → ℝ),
          (∀ t ∈ Set.Icc 0 T, ∀ i,
            HasDerivWithinAt (fun s => x s i) ((testS *ᵥ v t) i)
              (Set.Icc 0 T) t) →
          ∀ t ∈ Set.Icc 0 T, c ⬝ᵥ x t = c ⬝ᵥ x 0 ∧
            x t - x 0 ∈ LinearMap.range testS.mulVecLin :=
  stoichiometricFourSubspace_conservationPools 2 2 (by norm_num) (by norm_num)
    testS

/-- The steady-state flux subspace of the test matrix is one-dimensional. -/
example : Module.finrank ℝ (LinearMap.ker testS.mulVecLin) = 1 := by
  obtain ⟨⟨hker, -⟩, -, -, -⟩ := test_main
  rw [hker, testS_rank]

/-- The left nullspace of the test matrix is one-dimensional. -/
example : Module.finrank ℝ (LinearMap.ker testSᵀ.mulVecLin) = 1 := by
  obtain ⟨⟨-, hkerT⟩, -, -, -⟩ := test_main
  rw [hkerT, testS_rank]

/-- Every flux vector decomposes: `![3, 4]` splits over `ker` and `range`. -/
example : ∃ xk ∈ LinearMap.ker testS.mulVecLin,
    ∃ yr ∈ LinearMap.range testSᵀ.mulVecLin, xk + yr = ![3, 4] := by
  obtain ⟨-, ⟨hcompl, -⟩, -, -⟩ := test_main
  have htop : ![3, 4] ∈
      LinearMap.ker testS.mulVecLin ⊔ LinearMap.range testSᵀ.mulVecLin := by
    rw [IsCompl.sup_eq_top hcompl]
    exact Submodule.mem_top
  obtain ⟨xk, hxk, yr, hyr, hxy⟩ := Submodule.mem_sup.mp htop
  exact ⟨xk, hxk, yr, hyr, hxy⟩

/-- A steady-state flux is orthogonal to an image flux. -/
example : ![0, 7] ⬝ᵥ ![5, 0] = (0 : ℝ) := by
  obtain ⟨-, ⟨-, horth⟩, -, -⟩ := test_main
  exact horth _ test_flux_mem_ker _ test_flux_mem_range

/-- Every concentration vector decomposes over `range` and `ker`. -/
example : ∃ u ∈ LinearMap.range testS.mulVecLin,
    ∃ w ∈ LinearMap.ker testSᵀ.mulVecLin, u + w = ![3, 4] := by
  obtain ⟨-, -, ⟨hcompl, -⟩, -⟩ := test_main
  have htop : ![3, 4] ∈
      LinearMap.range testS.mulVecLin ⊔ LinearMap.ker testSᵀ.mulVecLin := by
    rw [IsCompl.sup_eq_top hcompl]
    exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp htop
  exact ⟨u, hu, w, hw, huw⟩

/-- An image vector is orthogonal to a conserved pool. -/
example : ![5, 0] ⬝ᵥ ![0, 7] = (0 : ℝ) := by
  obtain ⟨-, -, ⟨-, horth⟩, -⟩ := test_main
  exact horth _ test_conc_mem_range _ test_conc_mem_ker

/-- The test pool is invariant along the test trajectory. -/
example : ∀ t ∈ Set.Icc (0 : ℝ) 1, testC ⬝ᵥ testX t = testC ⬝ᵥ testX 0 := by
  obtain ⟨-, -, -, hcons⟩ := test_main
  intro t ht
  exact (hcons testC testC_mem_ker 1 (by norm_num) testX testV testX_hasDeriv t
    ht).1

/-- The test trajectory stays in its initial coset of the image. -/
example : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    testX t - testX 0 ∈ LinearMap.range testS.mulVecLin := by
  obtain ⟨-, -, -, hcons⟩ := test_main
  intro t ht
  exact (hcons testC testC_mem_ker 1 (by norm_num) testX testV testX_hasDeriv t
    ht).2

/-- The test pool equals `5` along the whole trajectory. -/
example : ∀ t ∈ Set.Icc (0 : ℝ) 1, testC ⬝ᵥ testX t = 5 := by
  obtain ⟨-, -, -, hcons⟩ := test_main
  intro t ht
  have hinv := (hcons testC testC_mem_ker 1 (by norm_num) testX testV
    testX_hasDeriv t ht).1
  have h0 : testC ⬝ᵥ testX 0 = 5 := by
    simp [testC, testX, dotProduct, Fin.sum_univ_two]
  rw [hinv]
  exact h0

/-- Non-square test stoichiometric matrix: two metabolites, three reactions. -/
private def testS2 : Matrix (Fin 2) (Fin 3) ℝ := !![1, 2, 3; 2, 4, 6]

/-- A nonzero conserved-moiety pool for the non-square instance. -/
private def testC2 : Fin 2 → ℝ := ![2, -1]

/-- Test concentration trajectory `x t = ![t + 1, 2 * t]`. -/
private def testX2 : ℝ → Fin 2 → ℝ := fun t => ![t + 1, 2 * t]

/-- Test flux trajectory, constantly `![1, 0, 0]`. -/
private def testV2 : ℝ → Fin 3 → ℝ := fun _ => ![1, 0, 0]

/-- Every vector in the image of `testS2` is a multiple of `![1, 2]`. -/
private theorem testS2_mulVec_eq (x : Fin 3 → ℝ) :
    testS2 *ᵥ x = (x 0 + 2 * x 1 + 3 * x 2) • ![1, 2] := by
  ext i
  fin_cases i
  · change (∑ j, testS2 0 j * x j) = ((x 0 + 2 * x 1 + 3 * x 2) • ![1, 2]) 0
    rw [Fin.sum_univ_three]
    simp [testS2, Pi.smul_apply]
  · change (∑ j, testS2 1 j * x j) = ((x 0 + 2 * x 1 + 3 * x 2) • ![1, 2]) 1
    rw [Fin.sum_univ_three]
    simp [testS2, Pi.smul_apply]
    ring

/-- Multiplying `testS2` by `![1, 0, 0]` gives `![1, 2]`. -/
private theorem testS2_mulVec_range : testS2 *ᵥ ![1, 0, 0] = ![1, 2] := by
  ext i
  fin_cases i <;>
    norm_num [testS2, Matrix.mulVec, Fin.sum_univ_three]

/-- The image of `testS2` is spanned by `![1, 2]`. -/
private theorem testS2_range :
    LinearMap.range testS2.mulVecLin = Submodule.span ℝ {![1, 2]} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
    rw [← hx, Matrix.mulVecLin_apply, testS2_mulVec_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    refine LinearMap.mem_range.mpr ⟨![1, 0, 0], ?_⟩
    rw [Matrix.mulVecLin_apply]
    exact testS2_mulVec_range

/-- The non-square test matrix has rank one. -/
private theorem testS2_rank : testS2.rank = 1 := by
  have hrank : testS2.rank = Module.finrank ℝ (LinearMap.range testS2.mulVecLin) :=
    (Matrix.finrank_range_mulVecLin testS2).symm
  have hne : (![1, 2] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  rw [hrank, testS2_range]
  exact finrank_span_singleton hne

/-- Multiplying `testS2` by `![2, -1, 0]` gives zero. -/
private theorem testS2_mulVec_ker : testS2 *ᵥ ![2, -1, 0] = 0 := by
  ext i
  fin_cases i <;>
    norm_num [testS2, Matrix.mulVec, Fin.sum_univ_three]

/-- Multiplying `testS2ᵀ` by `testC2` gives zero. -/
private theorem testS2T_mulVec_C : testS2ᵀ *ᵥ testC2 = 0 := by
  ext i
  fin_cases i <;>
    norm_num [testS2, testC2, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two]

/-- Multiplying `testS2ᵀ` by `![1, 0]` gives `![1, 2, 3]`. -/
private theorem testS2T_mulVec_range : testS2ᵀ *ᵥ ![1, 0] = ![1, 2, 3] := by
  ext i
  fin_cases i <;>
    norm_num [testS2, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two]

/-- `![2, -1, 0]` is a steady-state flux of the non-square instance. -/
private theorem test_flux2_mem_ker :
    ![2, -1, 0] ∈ LinearMap.ker testS2.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact testS2_mulVec_ker

/-- `![1, 2, 3]` lies in the image of `testS2ᵀ`. -/
private theorem test_flux2_mem_range :
    ![1, 2, 3] ∈ LinearMap.range testS2ᵀ.mulVecLin := by
  refine LinearMap.mem_range.mpr ⟨![1, 0], ?_⟩
  rw [Matrix.mulVecLin_apply]
  exact testS2T_mulVec_range

/-- `![1, 2]` lies in the image of `testS2`. -/
private theorem test_conc2_mem_range :
    ![1, 2] ∈ LinearMap.range testS2.mulVecLin := by
  refine LinearMap.mem_range.mpr ⟨![1, 0, 0], ?_⟩
  rw [Matrix.mulVecLin_apply]
  exact testS2_mulVec_range

/-- `testC2` is a conserved-moiety pool of the non-square instance. -/
private theorem testC2_mem_ker : testC2 ∈ LinearMap.ker testS2ᵀ.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact testS2T_mulVec_C

/-- The flux equation holds in component `0`. -/
private theorem testV2_zero (t : ℝ) : (testS2 *ᵥ testV2 t) 0 = 1 := by
  simp only [testV2, testS2_mulVec_range, Matrix.cons_val_zero]

/-- The flux equation holds in component `1`. -/
private theorem testV2_one (t : ℝ) : (testS2 *ᵥ testV2 t) 1 = 2 := by
  simp only [testV2, testS2_mulVec_range, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The test trajectory solves `ẋ = testS2 v` componentwise on `[0, 1]`. -/
private theorem testX2_hasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
    HasDerivWithinAt (fun s => testX2 s i) ((testS2 *ᵥ testV2 t) i)
      (Set.Icc 0 1) t := by
  intro t _
  rw [Fin.forall_fin_two]
  constructor
  · rw [testV2_zero]
    have h := HasDerivAt.add_const (1 : ℝ) (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s => testX2 s 0) 1 t := by simpa [testX2] using h
    exact h2.hasDerivWithinAt
  · rw [testV2_one]
    have h := HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s => testX2 s 1) 2 t := by simpa [testX2] using h
    exact h2.hasDerivWithinAt

/-- The four-subspace theorem applied to the non-square test instance. -/
private theorem test_main2 :
    (Module.finrank ℝ (LinearMap.ker testS2.mulVecLin) = 3 - testS2.rank ∧
      Module.finrank ℝ (LinearMap.ker testS2ᵀ.mulVecLin) = 2 - testS2.rank) ∧
    (IsCompl (LinearMap.ker testS2.mulVecLin)
        (LinearMap.range testS2ᵀ.mulVecLin) ∧
      (∀ x ∈ LinearMap.ker testS2.mulVecLin,
        ∀ y ∈ LinearMap.range testS2ᵀ.mulVecLin, x ⬝ᵥ y = 0)) ∧
    (IsCompl (LinearMap.range testS2.mulVecLin)
        (LinearMap.ker testS2ᵀ.mulVecLin) ∧
      (∀ u ∈ LinearMap.range testS2.mulVecLin,
        ∀ w ∈ LinearMap.ker testS2ᵀ.mulVecLin, u ⬝ᵥ w = 0)) ∧
    ∀ (c : Fin 2 → ℝ), c ∈ LinearMap.ker testS2ᵀ.mulVecLin →
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (x : ℝ → Fin 2 → ℝ) (v : ℝ → Fin 3 → ℝ),
          (∀ t ∈ Set.Icc 0 T, ∀ i,
            HasDerivWithinAt (fun s => x s i) ((testS2 *ᵥ v t) i)
              (Set.Icc 0 T) t) →
          ∀ t ∈ Set.Icc 0 T, c ⬝ᵥ x t = c ⬝ᵥ x 0 ∧
            x t - x 0 ∈ LinearMap.range testS2.mulVecLin :=
  stoichiometricFourSubspace_conservationPools 2 3 (by norm_num) (by norm_num)
    testS2

/-- The steady-state flux subspace of the non-square instance is two-dimensional. -/
example : Module.finrank ℝ (LinearMap.ker testS2.mulVecLin) = 2 := by
  obtain ⟨⟨hker, -⟩, -, -, -⟩ := test_main2
  rw [hker, testS2_rank]

/-- The left nullspace of the non-square instance is one-dimensional. -/
example : Module.finrank ℝ (LinearMap.ker testS2ᵀ.mulVecLin) = 1 := by
  obtain ⟨⟨-, hkerT⟩, -, -, -⟩ := test_main2
  rw [hkerT, testS2_rank]

/-- Every flux vector decomposes: `![3, 4, 5]` splits over `ker` and `range`. -/
example : ∃ xk ∈ LinearMap.ker testS2.mulVecLin,
    ∃ yr ∈ LinearMap.range testS2ᵀ.mulVecLin, xk + yr = ![3, 4, 5] := by
  obtain ⟨-, ⟨hcompl, -⟩, -, -⟩ := test_main2
  have htop : ![3, 4, 5] ∈
      LinearMap.ker testS2.mulVecLin ⊔ LinearMap.range testS2ᵀ.mulVecLin := by
    rw [IsCompl.sup_eq_top hcompl]
    exact Submodule.mem_top
  obtain ⟨xk, hxk, yr, hyr, hxy⟩ := Submodule.mem_sup.mp htop
  exact ⟨xk, hxk, yr, hyr, hxy⟩

/-- A steady-state flux is orthogonal to an image flux. -/
example : ![2, -1, 0] ⬝ᵥ ![1, 2, 3] = (0 : ℝ) := by
  obtain ⟨-, ⟨-, horth⟩, -, -⟩ := test_main2
  exact horth _ test_flux2_mem_ker _ test_flux2_mem_range

/-- Every concentration vector decomposes over `range` and `ker`. -/
example : ∃ u ∈ LinearMap.range testS2.mulVecLin,
    ∃ w ∈ LinearMap.ker testS2ᵀ.mulVecLin, u + w = ![3, 4] := by
  obtain ⟨-, -, ⟨hcompl, -⟩, -⟩ := test_main2
  have htop : ![3, 4] ∈
      LinearMap.range testS2.mulVecLin ⊔ LinearMap.ker testS2ᵀ.mulVecLin := by
    rw [IsCompl.sup_eq_top hcompl]
    exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp htop
  exact ⟨u, hu, w, hw, huw⟩

/-- An image vector is orthogonal to a conserved pool. -/
example : ![1, 2] ⬝ᵥ ![2, -1] = (0 : ℝ) := by
  obtain ⟨-, -, ⟨-, horth⟩, -⟩ := test_main2
  exact horth _ test_conc2_mem_range _ testC2_mem_ker

/-- The non-square test pool is invariant along the test trajectory. -/
example : ∀ t ∈ Set.Icc (0 : ℝ) 1, testC2 ⬝ᵥ testX2 t = testC2 ⬝ᵥ testX2 0 := by
  obtain ⟨-, -, -, hcons⟩ := test_main2
  intro t ht
  exact (hcons testC2 testC2_mem_ker 1 (by norm_num) testX2 testV2 testX2_hasDeriv t
    ht).1

/-- The non-square test trajectory stays in its initial coset of the image. -/
example : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    testX2 t - testX2 0 ∈ LinearMap.range testS2.mulVecLin := by
  obtain ⟨-, -, -, hcons⟩ := test_main2
  intro t ht
  exact (hcons testC2 testC2_mem_ker 1 (by norm_num) testX2 testV2 testX2_hasDeriv t
    ht).2

/-- The non-square test pool equals `2` along the whole trajectory. -/
example : ∀ t ∈ Set.Icc (0 : ℝ) 1, testC2 ⬝ᵥ testX2 t = 2 := by
  obtain ⟨-, -, -, hcons⟩ := test_main2
  intro t ht
  have hinv := (hcons testC2 testC2_mem_ker 1 (by norm_num) testX2 testV2
    testX2_hasDeriv t ht).1
  have h0 : testC2 ⬝ᵥ testX2 0 = 2 := by
    simp [testC2, testX2, dotProduct, Fin.sum_univ_two]
  rw [hinv]
  exact h0

end MathlibExtTest.LinearAlgebra.Matrix.FourSubspaces
