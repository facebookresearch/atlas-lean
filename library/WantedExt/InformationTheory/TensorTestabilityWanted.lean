/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.TensorTestability
public import MathlibExt.Combinatorics.Coding.GoodLTC.Basic

/-!
# Equivalence of agreement testability and robust testability of tensor codes

For binary linear codes of positive relative distance, agreement testability and robust
testability of their tensor code are equivalent up to positive constants that depend only on the
testability constant and the two relative distances.

## References

* [I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, *Locally testable codes with constant
  rate, distance, and locality* (Lemma 2.9, p. 9, and Appendix A, pp. 36-37)][dinur2021ltc].
-/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode

open MathlibExt.Combinatorics.GoodLTC

/-- **Agreement testability and robust testability of tensor codes are equivalent.** Let
$C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes whose
relative distances are at least $\delta_1 > 0$ and $\delta_2 > 0$: every nonzero codeword of
$C_i$ has Hamming weight at least $\delta_i n_i$. Then the two notions are equivalent up to
constants depending on $\kappa$ or $\tau$ and the distances:

* for all $\delta_1, \delta_2, \tau > 0$ there is $\kappa > 0$ such that for all such codes, if
  $C_1 \otimes C_2$ is $\tau$-robustly testable then it is $\kappa$-agreement testable;
* for all $\delta_1, \delta_2, \kappa > 0$ there is $\tau > 0$ such that for all such codes, if
  $C_1 \otimes C_2$ is $\kappa$-agreement testable then it is $\tau$-robustly testable.

Agreement testability is `TensorAgreementTestable` and robust testability is
`TensorRobustlyTestable`, in relative Hamming distance.

Sources: [I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, *Locally testable codes with constant
rate, distance, and locality* (Lemma 2.9, p. 9, proved as Claims A.1 and A.2 in Appendix A, pp.
36-37)][dinur2021ltc]; its refereed version is [I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes,
*Locally testable codes with constant rate, distance, and locality*, STOC 2022 (pp.
357-374)][dinur2022ltc] (not read; unverified). The source states the two directions with explicit
constants and with $\delta_i$ the relative distance of $C_i$ itself.

Source claims: Lemma 2.9 takes $\delta_i = \mathrm{dist}(C_i)$ and gives
$\kappa^{-1} = \frac{1}{2\delta_1 \tau} + \frac{1 + 1/(2\tau)}{\delta_2}$ in the first direction
and $\tau = \frac{\kappa}{2(\kappa + 1)}$, which depends on $\kappa$ only, in the second. The
source calls the equivalence well known and cites Dinur and Harsha (2009) for it (Section 2,
p. 9). -/
theorem_wanted tensorRobustlyTestable_tensorAgreementTestable_equivalent :
    (∀ δ₁ δ₂ τ : ℝ, 0 < δ₁ → 0 < δ₂ → 0 < τ → ∃ κ : ℝ, 0 < κ ∧
      ∀ (n₁ n₂ : ℕ) (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin n₂)),
        RelDistAtLeast C₁ δ₁ → RelDistAtLeast C₂ δ₂ →
          TensorRobustlyTestable C₁ C₂ τ → TensorAgreementTestable C₁ C₂ κ) ∧
    (∀ δ₁ δ₂ κ : ℝ, 0 < δ₁ → 0 < δ₂ → 0 < κ → ∃ τ : ℝ, 0 < τ ∧
      ∀ (n₁ n₂ : ℕ) (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin n₂)),
        RelDistAtLeast C₁ δ₁ → RelDistAtLeast C₂ δ₂ →
          TensorAgreementTestable C₁ C₂ κ → TensorRobustlyTestable C₁ C₂ τ)

end Cslib.CodingTheory.LinearCode

end
