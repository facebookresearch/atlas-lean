/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import MathlibExt.Analysis.InnerProductSpace.CompactSpectral

/-!
# Unitary operators and orthonormal eigenbases

Over the complex numbers, a finite-dimensional operator is unitary exactly when it acts on an
orthonormal basis by scalars of modulus one.
-/

@[expose] public section

namespace Module.End

open MathlibExt.Analysis.InnerProductSpace.CompactSpectralWanted

/-- **Orthonormal eigenbasis criterion for unitarity.** Let $T$ be an endomorphism of a
finite-dimensional complex inner product space $E$. Then $T$ is unitary if and only if there
are an orthonormal basis $(e_i)$ of $E$ and complex numbers $\mu_i$ with $|\mu_i|=1$ and
$T(e_i)=\mu_i e_i$ for every $i$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §7D, 7.55, p. 262
(https://linear.axler.net/LADR4e.pdf), for a nonzero space (chapter assumptions, p. 227).
The zero-space case with the empty basis is derived here. -/
theorem mem_unitary_iff_exists_orthonormal_eigenbasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : End ℂ E) :
    T ∈ unitary (End ℂ E) ↔
      ∃ (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) (μ : Fin (finrank ℂ E) → ℂ),
        ∀ i, ‖μ i‖ = 1 ∧ T (b i) = μ i • b i := by
  classical
  constructor
  · intro hT
    let _ := FiniteDimensional.completeSpace ℂ E
    let _ := FiniteDimensional.proper ℂ E
    let U := LinearMap.toContinuousLinearMap T
    have hU : U ∈ unitary (E →L[ℂ] E) := by
      constructor
      · ext x; exact DFunLike.congr_fun hT.1 x
      · ext x; exact DFunLike.congr_fun hT.2 x
    obtain ⟨ι, b, μ, -, he⟩ := compactNormal_hilbertBasis U
      (isCompactOperator_of_locallyCompactSpace_dom U) (isStarNormal_of_mem_unitary hU)
    have : Finite ι := b.orthonormal.linearIndependent.finite
    let _ := Fintype.ofFinite ι
    let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b.toOrthonormalBasis.toBasis).symm
    refine ⟨b.toOrthonormalBasis.reindex e, μ ∘ e.symm, fun i ↦ ?_⟩
    have hi := he (e.symm i)
    have hn := U.norm_map_of_mem_unitary hU (b (e.symm i))
    rw [hi, norm_smul, b.orthonormal.norm_eq_one, mul_one] at hn
    simpa [Function.comp_def, U] using And.intro hn hi
  · rintro ⟨b, μ, h⟩
    have him : Orthonormal ℂ (T ∘ b.toBasis) := by
      constructor
      · intro i; simp [b.coe_toBasis, (h i).2, norm_smul, (h i).1]
      · intro i j hij
        simp [b.coe_toBasis, (h i).2, (h j).2, inner_smul_left, inner_smul_right,
          b.orthonormal.inner_eq_zero hij]
    let L := T.isometryOfOrthonormal (v := b.toBasis) b.orthonormal him
    have hL : star T * T = 1 := L.adjoint_comp_self'
    exact ⟨hL, mul_eq_one_comm.mp hL⟩

end Module.End
