/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.PartialTrace
public import PhyslibExt.QuantumInfo.ChannelRepresentations

/-!
# Finite-dimensional Stinespring dilation of a quantum channel

## i. Overview

A quantum channel between finite-dimensional spaces is the partial trace over an environment of
conjugation by an isometry. The isometry is assembled from a Kraus family of the channel.

## ii. Key results

- `PhyslibExt.QuantumInfo.Channels.exists_stinespring_dilation`: the Stinespring dilation.

## iii. Table of contents

- A. The dilation

## iv. References

- As stated on the repository page
  `graph/roadmap/Analysis/operator-algebras/completely-positive-maps-and-kraus-families/`
  `finite-dimensional-stinespring-dilation.md`, which gives no full reference (no DOI or public
  link) for its source and credits J. Watrous, *The Theory of Quantum Information*, Cambridge
  University Press, 2018 (Section 2.2.2, Corollary 2.27, implication 1 ⇒ 5, equation (2.130),
  p. 89) (not read; unverified).
-/

public section

namespace PhyslibExt.QuantumInfo.Channels

open MathlibExt.LinearAlgebra.Matrix.PartialTrace

universe u v

/-! ## A. The dilation -/

/-- **Finite-dimensional Stinespring dilation of a quantum channel.** Let $A$ and $B$ be nonzero
finite-dimensional complex Hilbert spaces, here $\mathbb C^\alpha$ and $\mathbb C^\beta$ for
nonempty finite types $\alpha$ and $\beta$, and let $\Phi : \mathcal L(A) \to \mathcal L(B)$ be a
quantum channel (`CPTPMap`), that is, a completely positive, trace-preserving linear map
(`exists_cptpMap_iff`). There are a nonzero finite-dimensional complex Hilbert space $E$, here
$\mathbb C^\varepsilon$ for a nonempty finite type $\varepsilon$, and a linear isometry
$V : A \to B \otimes E$, a matrix with $V^* V = 1$, such that
$\Phi(X) = \operatorname{Tr}_E(V X V^*)$ for every $X \in \mathcal L(A)$, where $V^*$ is the
adjoint of $V$ and $\operatorname{Tr}_E$ is the partial trace over the environment $E$
(`partialTraceRight`).

This is derived here from the Kraus family of `exists_kraus_of_cptpMap`: the isometry stacks the
Kraus operators, with the environment indexing them.

Source: as stated on the repository page
`graph/roadmap/Analysis/operator-algebras/completely-positive-maps-and-kraus-families/`
`finite-dimensional-stinespring-dilation.md`, which gives no full reference (no DOI or public
link) for its source and credits J. Watrous, *The Theory of Quantum Information*, Cambridge
University Press, 2018 (Section 2.2.2, Corollary 2.27, implication 1 ⇒ 5, equation (2.130),
p. 89) (not read; unverified). -/
theorem exists_stinespring_dilation {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    [DecidableEq α] [Nonempty α] [Nonempty β] (Φ : CPTPMap α β) :
    ∃ (ε : Type (max v u)) (_ : Fintype ε) (_ : Nonempty ε) (V : Matrix (β × ε) α ℂ),
      V.conjTranspose * V = 1 ∧
        ∀ X : Matrix α α ℂ, Φ.map X = partialTraceRight (V * X * V.conjTranspose) := by
  classical
  obtain ⟨K, hK, hsum⟩ := exists_kraus_of_cptpMap Φ
  refine ⟨β × α, inferInstance, inferInstance, Matrix.of fun p a => K p.2 p.1 a, ?_, fun X => ?_⟩
  · rw [← hsum]
    ext a a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · rw [hK]
    ext b b'
    simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.sum_apply, partialTraceRight_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]

end PhyslibExt.QuantumInfo.Channels
