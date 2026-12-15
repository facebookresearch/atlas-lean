/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.KhovanovAlgebra

@[expose] public section

namespace KhovanovAlgebraTest

open TensorProduct
open MathlibExt.Topology.Knot.Khovanov
open MathlibExt.Topology.Knot.Khovanov.KhovanovAlgebra

/-- The generator $v_- = X$ of $A_R = R[X]/(X^2)$, the class of $X$. -/
local notation "v₋[" R "]" => AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial R)

/-- The unit $\iota : R \to A_R$. -/
local notation "ι[" R "]" => Algebra.linearMap R (KhovanovAlgebra R)

/-- The multiplication $m : A_R \otimes_R A_R \to A_R$. -/
local notation "m[" R "]" => LinearMap.mul' R (KhovanovAlgebra R)

/-! The multiplication table of `m` over `ℤ`. -/

example : m[ℤ] (1 ⊗ₜ 1) = 1 := by simp
example : m[ℤ] (1 ⊗ₜ v₋[ℤ]) = v₋[ℤ] := by simp
example : m[ℤ] (v₋[ℤ] ⊗ₜ 1) = v₋[ℤ] := by simp
example : m[ℤ] (v₋[ℤ] ⊗ₜ v₋[ℤ]) = 0 := by simp [← sq]

/-! The comultiplication, unit and counit over `ℤ`. -/

example : comul ℤ 1 = 1 ⊗ₜ v₋[ℤ] + v₋[ℤ] ⊗ₜ 1 := by simp
example : comul ℤ (v₋[ℤ]) = v₋[ℤ] ⊗ₜ v₋[ℤ] := by simp
example : ι[ℤ] 1 = 1 := by simp
example : counit ℤ 1 = 0 := by simp
example : counit ℤ (v₋[ℤ]) = 1 := by simp

/-- The comultiplication on a general element `a + b X`. -/
example (a b : ℤ) :
    comul ℤ (a • 1 + b • v₋[ℤ]) = a • (1 ⊗ₜ v₋[ℤ] + v₋[ℤ] ⊗ₜ 1) + b • (v₋[ℤ] ⊗ₜ v₋[ℤ]) := by
  rw [map_add, LinearMap.map_smul, LinearMap.map_smul, comul_one, comul_X]

/-! The algebra is not degenerate: `X ≠ 0`, `X ≠ 1` and `1 ≠ 0` over `ℤ`. -/

example : v₋[ℤ] ≠ 0 := fun h ↦ by simpa [h] using counit_X ℤ
example : v₋[ℤ] ≠ 1 := fun h ↦ by simpa [h] using counit_X ℤ
example : (1 : KhovanovAlgebra ℤ) ≠ 0 := fun h ↦ by simpa [h] using coeff_one_zero ℤ

/-! The quantum grading: `1` in degree `1`, `X` in degree `-1`, nothing in degree `0`. -/

example : (1 : KhovanovAlgebra ℤ) ∈ grading ℤ 1 := by
  simp [grading, Submodule.mem_span_singleton_self]
example : v₋[ℤ] ∈ grading ℤ (-1) := by
  simp [grading, Submodule.mem_span_singleton_self]
example : grading ℤ 0 = ⊥ := by simp [grading]
example : grading ℤ 2 = ⊥ := by simp [grading]

/-! The ground ring sits in degree `0`. -/

example : ZGrading.base ℤ 0 = ⊤ := by simp [ZGrading.base]
example : ZGrading.base ℤ 1 = ⊥ := by simp [ZGrading.base]

/-! The degree shift follows `(M{k})_j = M_{j - k}`: `X` has degree `-1 + 2 = 1` after a shift by
`2`, and `1` has degree `1 + 2 = 3`. -/

example : v₋[ℤ] ∈ ZGrading.shift (grading ℤ) 2 1 := by
  simp [ZGrading.shift, grading, Submodule.mem_span_singleton_self]
example : (1 : KhovanovAlgebra ℤ) ∈ ZGrading.shift (grading ℤ) 2 3 := by
  simp [ZGrading.shift, grading, Submodule.mem_span_singleton_self]
example : ZGrading.shift (grading ℤ) 2 (-1) = ⊥ := by simp [ZGrading.shift, grading]

/-! Degrees of maps point upward: the unit `ι`, which sends `1 ∈ ℤ` (degree `0`) to `1 ∈ A`
(degree `1`), is homogeneous of degree `1` and not of degree `-1`. -/

example : ZGrading.IsHomogeneousOfDegree (ZGrading.base ℤ) (grading ℤ) 1 (ι[ℤ]) := by
  intro j x hx
  by_cases hj : j = 0
  · subst hj
    have hmem : x • (1 : KhovanovAlgebra ℤ) ∈ Submodule.span ℤ {(1 : KhovanovAlgebra ℤ)} :=
      (Submodule.span ℤ {(1 : KhovanovAlgebra ℤ)}).smul_mem x (Submodule.mem_span_singleton_self 1)
    have hux : ι[ℤ] x = x • (1 : KhovanovAlgebra ℤ) := Algebra.algebraMap_eq_smul_one x
    rw [hux]
    simpa [grading] using hmem
  · have hx0 : x = 0 := by simpa [ZGrading.base, hj] using hx
    simp [hx0]

example : ¬ ZGrading.IsHomogeneousOfDegree (ZGrading.base ℤ) (grading ℤ) (-1) (ι[ℤ]) := by
  intro h
  have h1 : ι[ℤ] 1 ∈ grading ℤ (0 + -1) := h 0 1 (by simp [ZGrading.base])
  have h1' : (1 : KhovanovAlgebra ℤ) ∈ Submodule.span ℤ {v₋[ℤ]} := by
    simpa [grading] using h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1'
  have h2 := congrArg (counit ℤ) hc
  rw [LinearMap.map_smul, counit_X, counit_one, smul_eq_mul, mul_one] at h2
  rw [h2, zero_smul] at hc
  simpa [← hc] using coeff_one_zero ℤ

/-! Tensor degrees add: `1 ⊗ X` has degree `1 + (-1) = 0` and `X ⊗ X` has degree `-2`. -/

example : (1 : KhovanovAlgebra ℤ) ⊗ₜ v₋[ℤ] ∈ ZGrading.tensor (grading ℤ) (grading ℤ) 0 := by
  refine Submodule.mem_iSup_of_mem ((1, -1) : ℤ × ℤ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
  exact Submodule.apply_mem_map₂ _ (by simp [grading, Submodule.mem_span_singleton_self])
    (by simp [grading, Submodule.mem_span_singleton_self])

example : v₋[ℤ] ⊗ₜ v₋[ℤ] ∈ ZGrading.tensor (grading ℤ) (grading ℤ) (-2) := by
  refine Submodule.mem_iSup_of_mem ((-1, -1) : ℤ × ℤ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
  exact Submodule.apply_mem_map₂ _ (by simp [grading, Submodule.mem_span_singleton_self])
    (by simp [grading, Submodule.mem_span_singleton_self])

/-! The graded rank records the sign of degrees: `ℤ` shifted by `2` has graded rank `q ^ 2`. -/

example : ZGrading.rank (ZGrading.shift (ZGrading.base ℤ) 2) = LaurentPolynomial.T 2 := by
  rw [ZGrading.rank, finsum_eq_single _ 2]
  · show (Module.finrank ℤ (ZGrading.base ℤ (2 - 2)) : ℤ) • LaurentPolynomial.T 2 = _
    rw [show ZGrading.base ℤ (2 - 2) = ⊤ by simp [ZGrading.base], finrank_top,
      Module.finrank_self]
    simp
  · intro j hj
    have hb : ZGrading.base ℤ (j - 2) = ⊥ := by simp [ZGrading.base, sub_ne_zero.mpr hj]
    show (Module.finrank ℤ (ZGrading.base ℤ (j - 2)) : ℤ) • LaurentPolynomial.T j = 0
    rw [hb, finrank_bot]
    simp

end KhovanovAlgebraTest
