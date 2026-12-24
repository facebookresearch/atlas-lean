/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.StationaryEntropyRate

namespace InformationTheory

open scoped ENNReal

/-- **The three-variable entropy predicate.** Let $Y_1,Y_2,Y_3$ be observations of a common
sample with discrete law $p$. Write $H$ for Shannon entropy in bits, with zero masses
contributing zero. The predicate $\operatorname{TRIPLE}(Y_1,Y_2,Y_3)$ requires all three
marginal entropies to be finite and, for every $1 \le j < k \le 3$,
$H(Y_1,Y_2,Y_3) = H(Y_j,Y_k) = H(Y_j) + H(Y_k)$.

Source: ATLAS roadmap `af_53612db385dcc88a6544b263`, which credits [C. T. Li,
*The undecidability of conditional affine information inequalities and conditional independence
implication with a binary constraint*, IEEE Transactions on Information Theory 68 (2022)
(arXiv:2104.05634v4, §IV-A, equation (1), p. 5)][li2022undecidability] (not read; unverified). -/
@[expose] public def IsEntropyTriple {Ω α β γ : Type*} (p : PMF Ω)
    (Y₁ : Ω → α) (Y₂ : Ω → β) (Y₃ : Ω → γ) : Prop :=
  let H₁ := entropyBits (p.map Y₁)
  let H₂ := entropyBits (p.map Y₂)
  let H₃ := entropyBits (p.map Y₃)
  let H₁₂ := entropyBits (p.map fun ω ↦ (Y₁ ω, Y₂ ω))
  let H₁₃ := entropyBits (p.map fun ω ↦ (Y₁ ω, Y₃ ω))
  let H₂₃ := entropyBits (p.map fun ω ↦ (Y₂ ω, Y₃ ω))
  let H₁₂₃ := entropyBits (p.map fun ω ↦ (Y₁ ω, Y₂ ω, Y₃ ω))
  H₁ ≠ ∞ ∧ H₂ ≠ ∞ ∧ H₃ ≠ ∞ ∧
    H₁₂₃ = H₁₂ ∧ H₁₂ = H₁ + H₂ ∧
    H₁₂₃ = H₁₃ ∧ H₁₃ = H₁ + H₃ ∧
    H₁₂₃ = H₂₃ ∧ H₂₃ = H₂ + H₃

end InformationTheory
