/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.TensorCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming

/-!
# Agreement testability and robust testability of tensor codes

For binary linear codes $C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$,
words of length $n_1 n_2$ are viewed as $n_1 \times n_2$ matrices, functions on
$[n_1] \times [n_2]$. Their tensor code $C_1 \otimes C_2$ (`tensorCode`) consists of the matrices
whose columns lie in $C_1$ and whose rows lie in $C_2$. This module defines three testability
notions for the pair: $\kappa$-agreement testability (`TensorAgreementTestable`),
$\tau$-robust testability (`TensorRobustlyTestable`) and two-sided robustness (`TwoSidedRobust`).

## References

* [I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, *Locally testable codes with constant
  rate, distance, and locality* (Definitions 2.5 and 2.8, pp. 8-9)][dinur2021ltc].
* [I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, *Good quantum LDPC codes with linear time
  decoders* (Section 2.6, pp. 8-9)][dinur2022qldpc].
-/

@[expose] public noncomputable section

namespace Cslib.CodingTheory.LinearCode

open Finset

variable {n₁ n₂ : ℕ}

/-- **Agreement testability of a tensor code.** Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and
$C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes and view words of length $n_1 n_2$ as
$n_1 \times n_2$ matrices, so that $C_1 \otimes C_2$ consists of the matrices whose columns lie in
$C_1$ and whose rows lie in $C_2$. For $\kappa \in \mathbb{R}$, the tensor code $C_1 \otimes C_2$
is $\kappa$-agreement testable if for every matrix $c$ whose columns lie in $C_1$ and every matrix
$r$ whose rows lie in $C_2$ there is $w \in C_1 \otimes C_2$ with
$$\kappa \left( \frac{\#\{j : c_{\cdot j} \ne w_{\cdot j}\}}{n_2}
  + \frac{\#\{i : r_{i \cdot} \ne w_{i \cdot}\}}{n_1} \right) \le \frac{|c - r|}{n_1 n_2},$$
where $|\cdot|$ is Hamming weight. A division by $0$ is read as $0$, so for $n_1 = 0$ or
$n_2 = 0$ every $\kappa$ qualifies.

Sources: [I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, *Locally testable codes with constant
rate, distance, and locality* (Definition 2.8, p. 9)][dinur2021ltc], which takes $\kappa > 0$; its
refereed version is [I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, *Locally testable codes
with constant rate, distance, and locality*, STOC 2022 (pp. 357-374)][dinur2022ltc] (not read;
unverified). [I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, *Good quantum LDPC codes with linear time
decoders* (Section 2.6, Definition 2.9, p. 9)][dinur2022qldpc], with unnormalized counts; its
refereed version is [I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, *Good quantum LDPC codes with
linear time decoders*, STOC 2023 (pp. 905-918)][dinur2023qldpc] (not read; unverified). Arbitrary
real $\kappa$ and the reading of a division by $0$ are this definition's conventions.

Source claims: Definition 2.8 of the first source compares the rows of the column word and the
columns of the row word with $w$; the proof of its Claim A.1 (Appendix A, p. 36) compares the
columns of the column word and the rows of the row word with $w$, as here. -/
def TensorAgreementTestable (C₁ : LinearCode (ZMod 2) (Fin n₁))
    (C₂ : LinearCode (ZMod 2) (Fin n₂)) (κ : ℝ) : Prop :=
  ∀ c ∈ columnCode C₁ (Fin n₂), ∀ r ∈ rowCode (Fin n₁) C₂,
    ∃ w ∈ tensorCode C₁ C₂,
      κ * (((univ.filter fun j : Fin n₂ => (fun i => c (i, j)) ≠ fun i => w (i, j)).card : ℝ) /
            n₂ +
          ((univ.filter fun i : Fin n₁ => (fun j => r (i, j)) ≠ fun j => w (i, j)).card : ℝ) /
            n₁) ≤
        (hammingNorm (c - r) : ℝ) / (n₁ * n₂)

/-- **Robust testability of a tensor code.** Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and
$C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes and view words of length $n_1 n_2$ as
$n_1 \times n_2$ matrices. For $\tau \in \mathbb{R}$, the tensor code $C_1 \otimes C_2$ is
$\tau$-robustly testable if for every $f \in \mathbb{F}_2^{n_1 \times n_2}$,
$$\tfrac12 \bigl( \mathrm{dist}(f, C_1 \otimes \mathbb{F}_2^{n_2})
  + \mathrm{dist}(f, \mathbb{F}_2^{n_1} \otimes C_2) \bigr)
  \ge \tau \cdot \mathrm{dist}(f, C_1 \otimes C_2)$$
in relative Hamming distance: $\mathrm{dist}(f, D)$ is the least Hamming distance from $f$ to a
word of $D$, divided by $n_1 n_2$. Here $C_1 \otimes \mathbb{F}_2^{n_2}$ is the code of matrices
whose columns lie in $C_1$, and $\mathbb{F}_2^{n_1} \otimes C_2$ the code of matrices whose rows
lie in $C_2$. A division by $0$ is read as $0$, so for $n_1 = 0$ or $n_2 = 0$ every $\tau$
qualifies.

Sources: [I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, *Locally testable codes with constant
rate, distance, and locality* (Definition 2.5, p. 8)][dinur2021ltc]; its refereed version is [I.
Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, *Locally testable codes with constant rate,
distance, and locality*, STOC 2022 (pp. 357-374)][dinur2022ltc] (not read; unverified). [E.
Ben-Sasson, M. Sudan, *Robust locally testable codes and products of codes*, Random Structures &
Algorithms 28(4) (pp. 387-402)][bensasson2006robust] (not read; unverified). Arbitrary real $\tau$
and the reading of a division by $0$ are this definition's conventions.

Source claims: the first source defines the robust testability of $C_1 \otimes C_2$ as the least
ratio of the left side to $\mathrm{dist}(f, C_1 \otimes C_2)$ over $f \notin C_1 \otimes C_2$,
and credits the second source with the first study of the robust testability of tensor codes
(Section 2, p. 8). -/
def TensorRobustlyTestable (C₁ : LinearCode (ZMod 2) (Fin n₁))
    (C₂ : LinearCode (ZMod 2) (Fin n₂)) (τ : ℝ) : Prop :=
  ∀ f : Fin n₁ × Fin n₂ → ZMod 2,
    τ * ((⨅ w : tensorCode C₁ C₂, (hammingDist f w : ℝ)) / (n₁ * n₂)) ≤
      ((⨅ a : columnCode C₁ (Fin n₂), (hammingDist f a : ℝ)) / (n₁ * n₂) +
          (⨅ b : rowCode (Fin n₁) C₂, (hammingDist f b : ℝ)) / (n₁ * n₂)) / 2

/-- **Two-sided robust pair of codes.** Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and
$C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes and $\kappa \in \mathbb{R}$. The pair
$(C_1, C_2)$ is two-sided robust with constant $\kappa$ if the tensor code $C_1 \otimes C_2$ is
$\kappa$-agreement testable and, in addition, the tensor product of the duals
$C_1^{\perp} \otimes C_2^{\perp}$ is $\kappa$-agreement testable, as in
`TensorAgreementTestable`.

Sources: [I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, *Good quantum LDPC codes with linear time
decoders* (Section 2.6, Definitions 2.8 and 2.9 and Corollary 2.11, pp. 8-9)][dinur2022qldpc]; its
refereed version is [I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, *Good quantum LDPC codes with
linear time decoders*, STOC 2023 (pp. 905-918)][dinur2023qldpc] (not read; unverified). The name,
the use of agreement testability in the normalization of `TensorAgreementTestable` and the single
constant for both pairs are this definition's conventions.

Source claims: Corollary 2.11 of the source asks for the robustness of both $(C_A, C_B)$ and
$(C_A^{\perp}, C_B^{\perp})$ with one constant, and Section 2.6 says that its robustness and its
agreement testability (Definition 2.9) are the same notion with the same constant. -/
def TwoSidedRobust (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin n₂))
    (κ : ℝ) : Prop :=
  TensorAgreementTestable C₁ C₂ κ ∧ TensorAgreementTestable (dual C₁) (dual C₂) κ

end Cslib.CodingTheory.LinearCode

end
