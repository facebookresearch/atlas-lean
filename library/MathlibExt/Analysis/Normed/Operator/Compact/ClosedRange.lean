/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import MathlibExt.Analysis.InnerProductSpace.ClosedRangeAdjoint

/-!
# Closed range of a compact operator

Closed range characterizes finite rank among compact operators between Banach
spaces. In Hilbert spaces the kernel complement singles out a unique preimage
for each point of the range.
-/

@[expose] public section

namespace IsCompactOperator

variable {𝕜 : Type*} [RCLike 𝕜]

section Banach

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E] [CompleteSpace F]
  {T : E →L[𝕜] F}

/-- A compact operator between real or complex Banach spaces has closed range
if and only if its range is finite-dimensional.

Source: H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse
Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 2.1
(not read; unverified).

Source: R. Kress, [*Linear Integral Equations*](https://doi.org/10.1007/978-1-4614-9593-2),
3rd ed., Applied Mathematical Sciences 82, Springer, 2014: Section 15.1
(not read; unverified). -/
theorem isClosed_range_iff_finiteDimensional (hT : IsCompactOperator T) :
    IsClosed (Set.range T) ↔ FiniteDimensional 𝕜 T.range := by
  constructor
  · intro hclosed
    have hc : IsClosed (T.range : Set F) := hclosed
    have : CompleteSpace T.range := hc.completeSpace_coe
    have hcompact : IsCompactOperator T.rangeRestrict :=
      hT.codRestrict (V := T.range) (fun x ↦ ⟨x, rfl⟩) hc
    have hopen := T.rangeRestrict.isOpenMap T.toLinearMap.surjective_rangeRestrict
    obtain ⟨K, hK, hpre⟩ := hcompact
    apply FiniteDimensional.of_isCompactOperator_id
    refine ⟨K, hK, ?_⟩
    simpa only [map_zero, Set.preimage_id] using hopen.nhds_le 0 (U := K) hpre
  · intro hfin
    exact T.range.isClosed_of_finiteDimensional

/-- A compact operator with infinite-dimensional range between real or complex
Banach spaces is not invertible, so the equation is ill-posed in Hadamard's sense. -/
theorem not_isInvertible_of_infiniteDimensional_range (hT : IsCompactOperator T)
    (hinf : ¬ FiniteDimensional 𝕜 T.range) : ¬ T.IsInvertible := by
  intro hinv
  apply hinf
  rw [← hT.isClosed_range_iff_finiteDimensional, Set.range_eq_univ.mpr hinv.surjective]
  exact isClosed_univ

end Banach

open scoped InnerProductSpace

/-- A compact operator between real or complex Hilbert spaces with infinite-dimensional
range has nonclosed range and is not invertible. Its restriction to the orthogonal
complement of the kernel is injective with the same range. The absence of any
anti-Lipschitz constant says that the inverse on that range is unbounded.

Source: H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse
Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 2.1
(not read; unverified).

Source: R. Kress, [*Linear Integral Equations*](https://doi.org/10.1007/978-1-4614-9593-2),
3rd ed., Applied Mathematical Sciences 82, Springer, 2014: Section 15.1
(not read; unverified). -/
theorem illPosed_of_infiniteDimensional_range
    {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {T : H →L[𝕜] Y} (hT : IsCompactOperator T) (hinf : ¬ FiniteDimensional 𝕜 T.range) :
    ¬ IsClosed (Set.range T) ∧
      (¬ ∃ K, AntilipschitzWith K (T.comp T.kerᗮ.subtypeL)) ∧ ¬ T.IsInvertible := by
  have hnc := mt hT.isClosed_range_iff_finiteDimensional.mp hinf
  refine ⟨hnc, ?_, hT.not_isInvertible_of_infiniteDimensional_range hinf⟩
  rw [← ContinuousLinearMap.isClosed_range_iff_antilipschitz_of_injective _
    T.injective_comp_subtypeL_orthogonalComplement_ker,
    T.range_comp_subtypeL_orthogonalComplement_ker]
  exact hnc

end IsCompactOperator
