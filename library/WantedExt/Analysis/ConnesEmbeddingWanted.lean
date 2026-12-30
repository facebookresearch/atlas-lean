/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.VonNeumannAlgebra.ConnesEmbedding
import Batteries.Util.ProofWanted

/-!
# The matrix form of the Connes embedding conjecture

The conjecture is equivalent to the approximation of moments of self-adjoint elements, in every
tracial von Neumann algebra on a separable Hilbert space, by moments of matrices.

## References

* N. Ozawa, *About the Connes embedding conjecture: algebraic approaches*,
  Jpn. J. Math. 8 (2013), 147–183, <https://doi.org/10.1007/s11537-013-1280-5>
  (not read; unverified).
-/

public section

namespace MathlibExt.Analysis.VonNeumannAlgebra

/-- **Matrix form of the Connes embedding conjecture.** The Connes embedding conjecture holds if and
only if, for every von Neumann algebra `M` on a separable complex Hilbert space with a faithful
normal tracial state `τ`, the moments of `(M, τ)` are approximated by matrices: for all self-adjoint
`x₁, …, x_m ∈ M`, every `k ∈ ℕ` and every `ε > 0` there are `n ≥ 1` and self-adjoint complex `n × n`
matrices `X₁, …, X_m` with `‖X_i‖ ≤ ‖x_i‖` whose moments of order at most `k` in the normalized
trace `(1/n) Tr` differ from those of `x₁, …, x_m` in `τ` by less than `ε`. The Hilbert spaces are
taken in the universe `Type`.

Source: N. Ozawa, *About the Connes embedding conjecture: algebraic approaches*,
Jpn. J. Math. 8 (2013), 147–183, <https://doi.org/10.1007/s11537-013-1280-5>
(not read; unverified). -/
theorem_wanted connesEmbeddingConjecture_iff_hasMatrixMoments :
    ConnesEmbeddingConjecture ↔
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) (τ : M →ₗ[ℂ] ℂ),
        IsFaithfulNormalTracialState M τ → HasMatrixMoments τ

end MathlibExt.Analysis.VonNeumannAlgebra
