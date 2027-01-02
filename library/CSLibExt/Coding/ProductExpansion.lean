/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.TensorTestability

/-!
# Product-expansion of a pair of codes

For binary linear codes $C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$,
words of length $n_1 n_2$ are viewed as $n_1 \times n_2$ matrices. A word of the dual tensor code
$C_1 \boxplus C_2$ (`dualTensorCode`) is a sum $a + b$ of a matrix $a$ whose columns lie in $C_1$
and a matrix $b$ whose rows lie in $C_2$. The pair is $\rho$-product-expanding
(`ProductExpanding`) if the sum can always be chosen so that the nonzero columns of $a$ and the
nonzero rows of $b$, each weighted by its length, cost at most $1 / \rho$ times the Hamming weight
of the word (for $\rho > 0$). `TwoSidedProductExpanding` asks this of $(C_1, C_2)$ and of the pair
of dual codes.

* `productExpanding_square_iff`: for codes of equal length $\Delta$, product-expansion with
  constant $\rho$ is robustness of the pair with constant $\rho \Delta$, where columns and rows are
  counted without weights.
* `productExpanding_iff_tensorAgreementTestable`: for all lengths, $\rho$-product-expansion of
  $(C_1, C_2)$ is $\rho$-agreement testability of $C_1 \otimes C_2$. Hence two-sided
  product-expansion is `TwoSidedRobust`, with the same constant
  (`twoSidedProductExpanding_iff_twoSidedRobust`).

## References

* [I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, *Good quantum LDPC codes with linear time
  decoders* (Section 2.6, Definitions 2.7-2.9)][dinur2022qldpc] (not read; unverified).
-/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode

variable {n₁ n₂ : ℕ}

/-- **Product-expansion of a pair of codes.** Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and
$C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes and $\rho \in \mathbb{R}$. View words of length
$n_1 n_2$ as $n_1 \times n_2$ matrices, so that $C_1 \otimes \mathbb{F}_2^{n_2}$ consists of the
matrices whose columns lie in $C_1$, $\mathbb{F}_2^{n_1} \otimes C_2$ of the matrices whose rows lie
in $C_2$, and $C_1 \boxplus C_2 = C_1 \otimes \mathbb{F}_2^{n_2} + \mathbb{F}_2^{n_1} \otimes C_2$.
The pair $(C_1, C_2)$ is $\rho$-product-expanding if every $x \in C_1 \boxplus C_2$ is a sum
$x = a + b$ with $a \in C_1 \otimes \mathbb{F}_2^{n_2}$, $b \in \mathbb{F}_2^{n_1} \otimes C_2$ and
$$\rho \left( n_1\, |a|_{\mathrm{col}} + n_2\, |b|_{\mathrm{row}} \right) \le |x|,$$
where $|a|_{\mathrm{col}}$ is the number of nonzero columns of $a$, $|b|_{\mathrm{row}}$ the number
of nonzero rows of $b$ and $|x|$ the Hamming weight of $x$. Each nonzero column of $a$ is thus
weighted by its length $n_1$, and each nonzero row of $b$ by its length $n_2$. The constant is an
arbitrary real number and the lengths may be $0$; for $\rho \le 0$ every pair qualifies.

Source: for codes of equal length, [I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, *Good quantum LDPC
codes with linear time decoders* (Section 2.6, Definitions 2.7-2.9)][dinur2022qldpc] (not read;
unverified); its refereed version is [I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, *Good quantum
LDPC codes with linear time decoders*, STOC 2023 (pp. 905-918)][dinur2023qldpc] (not read;
unverified). For unequal lengths the weights $n_1$ and $n_2$ are those that make
$\rho$-product-expansion the $\rho$-agreement testability of $C_1 \otimes C_2$
(`productExpanding_iff_tensorAgreementTestable`). Arbitrary real $\rho$ and lengths $0$ are this
definition's conventions. -/
def ProductExpanding (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin n₂))
    (ρ : ℝ) : Prop :=
  ∀ x ∈ dualTensorCode C₁ C₂, ∃ a ∈ columnCode C₁ (Fin n₂), ∃ b ∈ rowCode (Fin n₁) C₂,
    x = a + b ∧
      ρ * (n₁ * hammingNorm (fun j i => a (i, j)) + n₂ * hammingNorm (fun i j => b (i, j))) ≤
        hammingNorm x

/-- **Two-sided product-expansion.** Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and
$C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes and $\rho \in \mathbb{R}$. The pair $(C_1, C_2)$
is two-sided product-expanding with constant $\rho$ if both $(C_1, C_2)$ and the pair of dual codes
$(C_1^{\perp}, C_2^{\perp})$ are $\rho$-product-expanding, as in `ProductExpanding`.

Source: for codes of equal length, [I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, *Good quantum LDPC
codes with linear time decoders* (Section 2.6, Corollary 2.11)][dinur2022qldpc] (not read;
unverified). The single constant $\rho$ for both pairs is this definition's convention: if
$(C_1, C_2)$ and $(C_1^{\perp}, C_2^{\perp})$ are product-expanding with real constants $\rho_1$ and
$\rho_2$, then by `ProductExpanding.mono` both are with constant $\min(\rho_1, \rho_2)$. -/
def TwoSidedProductExpanding (C₁ : LinearCode (ZMod 2) (Fin n₁))
    (C₂ : LinearCode (ZMod 2) (Fin n₂)) (ρ : ℝ) : Prop :=
  ProductExpanding C₁ C₂ ρ ∧ ProductExpanding (dual C₁) (dual C₂) ρ

/-- **Product-expansion with a smaller constant.** Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and
$C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes and $\rho' \le \rho$ real numbers. If
$(C_1, C_2)$ is $\rho$-product-expanding, then it is $\rho'$-product-expanding.

Source: derived here. -/
theorem ProductExpanding.mono {C₁ : LinearCode (ZMod 2) (Fin n₁)}
    {C₂ : LinearCode (ZMod 2) (Fin n₂)} {ρ ρ' : ℝ} (h : ProductExpanding C₁ C₂ ρ) (hρ : ρ' ≤ ρ) :
    ProductExpanding C₁ C₂ ρ' := by
  intro x hx
  obtain ⟨a, ha, b, hb, hab, hle⟩ := h x hx
  exact ⟨a, ha, b, hb, hab, (mul_le_mul_of_nonneg_right hρ (by positivity)).trans hle⟩

/-- **Product-expansion of codes of equal length as robustness.** Let
$C_1, C_2 \subseteq \mathbb{F}_2^{\Delta}$ be linear codes and $\rho \in \mathbb{R}$. The pair
$(C_1, C_2)$ is $\rho$-product-expanding if and only if every word
$x \in C_1 \boxplus C_2$ is a sum $x = a + b$ of a $\Delta \times \Delta$ matrix $a$ whose columns
lie in $C_1$ and a $\Delta \times \Delta$ matrix $b$ whose rows lie in $C_2$ with
$$\rho \Delta \left( |a|_{\mathrm{col}} + |b|_{\mathrm{row}} \right) \le |x|,$$
where $|a|_{\mathrm{col}}$ is the number of nonzero columns of $a$, $|b|_{\mathrm{row}}$ the number
of nonzero rows of $b$ and $|x|$ the Hamming weight of $x$. The right side says that the pair is
$\rho \Delta$-robust.

Source: derived here. The robustness of a pair of codes is that of [I. Dinur, M.-H. Hsieh, T.-C.
Lin, T. Vidick, *Good quantum LDPC codes with linear time decoders* (Section 2.6, Definition
2.8)][dinur2022qldpc] (not read; unverified). -/
theorem productExpanding_square_iff {Δ : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin Δ)) (ρ : ℝ) :
    ProductExpanding C₁ C₂ ρ ↔
      ∀ x ∈ dualTensorCode C₁ C₂, ∃ a ∈ columnCode C₁ (Fin Δ), ∃ b ∈ rowCode (Fin Δ) C₂,
        x = a + b ∧
          ρ * Δ * (hammingNorm (fun j i => a (i, j)) + hammingNorm (fun i j => b (i, j))) ≤
            hammingNorm x := by
  simp only [ProductExpanding, mul_assoc, mul_add]

/-- For $n_1 \times n_2$ matrices $u$ and $v$ over $\mathbb{F}_2$, the number of columns in which
$u$ and $v$ differ is the number of nonzero columns of $u - v$. -/
private theorem card_columns_ne (u v : Fin n₁ × Fin n₂ → ZMod 2) :
    (Finset.univ.filter fun j : Fin n₂ => (fun i => u (i, j)) ≠ fun i => v (i, j)).card =
      hammingNorm fun j i => (u - v) (i, j) :=
  congrArg Finset.card (Finset.filter_congr fun _ _ => sub_ne_zero.symm)

/-- For $n_1 \times n_2$ matrices $u$ and $v$ over $\mathbb{F}_2$, the number of rows in which $u$
and $v$ differ is the number of nonzero rows of $v - u$. -/
private theorem card_rows_ne (u v : Fin n₁ × Fin n₂ → ZMod 2) :
    (Finset.univ.filter fun i : Fin n₁ => (fun j => u (i, j)) ≠ fun j => v (i, j)).card =
      hammingNorm fun i j => (v - u) (i, j) :=
  congrArg Finset.card (Finset.filter_congr fun _ _ => ne_comm.trans sub_ne_zero.symm)

/-- Let $a$ and $b$ be $n_1 \times n_2$ matrices over $\mathbb{F}_2$, $\rho$ a real number and $N$ a
natural number, and let $k$ be the number of nonzero columns of $a$ and $l$ the number of nonzero
rows of $b$. Then $\rho (k / n_2 + l / n_1) \le N / (n_1 n_2)$, the inequality of agreement
testability, holds if and only if $\rho (n_1 k + n_2 l) \le N$, that of product-expansion. The
lengths may be $0$; a division by $0$ is read as $0$. -/
private theorem normalized_le_iff (a b : Fin n₁ × Fin n₂ → ZMod 2) (ρ : ℝ) (N : ℕ) :
    ρ * ((hammingNorm fun j i => a (i, j)) / n₂ + (hammingNorm fun i j => b (i, j)) / n₁) ≤
        N / (n₁ * n₂) ↔
      ρ * (n₁ * hammingNorm (fun j i => a (i, j)) + n₂ * hammingNorm (fun i j => b (i, j))) ≤
        N := by
  rcases n₁.eq_zero_or_pos with rfl | h₁
  · simp [hammingNorm, eq_iff_true_of_subsingleton]
  rcases n₂.eq_zero_or_pos with rfl | h₂
  · simp [hammingNorm, eq_iff_true_of_subsingleton]
  rw [le_div_iff₀ (by positivity)]
  apply iff_of_eq
  congr 1
  field_simp

/-- **Product-expansion as agreement testability.** Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and
$C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes, of arbitrary lengths, and $\rho \in \mathbb{R}$.
The pair $(C_1, C_2)$ is $\rho$-product-expanding if and only if the tensor code $C_1 \otimes C_2$
is $\rho$-agreement testable, as in `TensorAgreementTestable`.

Source: derived here. A matrix $c$ with columns in $C_1$ and a matrix $r$ with rows in $C_2$ give
the word $c - r$ of $C_1 \boxplus C_2$, and the decompositions $c - r = a + b$ correspond to the
words $w = c - a = r + b$ of $C_1 \otimes C_2$. For codes of equal length the equivalence is
credited to [I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, *Good quantum LDPC codes with linear time
decoders* (Section 2.6, Definitions 2.8 and 2.9)][dinur2022qldpc] (not read; unverified). -/
theorem productExpanding_iff_tensorAgreementTestable (C₁ : LinearCode (ZMod 2) (Fin n₁))
    (C₂ : LinearCode (ZMod 2) (Fin n₂)) (ρ : ℝ) :
    ProductExpanding C₁ C₂ ρ ↔ TensorAgreementTestable C₁ C₂ ρ := by
  constructor
  · intro h c hc r hr
    obtain ⟨a, ha, b, hb, hab, hle⟩ :=
      h (c - r) (sub_mem (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hr))
    have hw : c - a = b + r := by
      rw [sub_eq_iff_eq_add, add_right_comm, add_comm b, ← hab, sub_add_cancel]
    refine ⟨c - a, ⟨sub_mem hc ha, hw ▸ add_mem hb hr⟩, ?_⟩
    rw [card_columns_ne, card_rows_ne, normalized_le_iff, sub_sub_cancel, hw, add_sub_cancel_right]
    exact hle
  · intro h x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w, ⟨hwu, hwv⟩, hle⟩ := h u hu (-v) (neg_mem hv)
    rw [card_columns_ne, card_rows_ne, normalized_le_iff, sub_neg_eq_add, sub_neg_eq_add] at hle
    exact ⟨u - w, sub_mem hu hwu, w + v, add_mem hwv hv, by abel, hle⟩

/-- **Two-sided product-expansion as two-sided robustness.** Let
$C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes, of
arbitrary lengths, and $\rho \in \mathbb{R}$. The pair $(C_1, C_2)$ is two-sided product-expanding
with constant $\rho$ if and only if it is two-sided robust with constant $\rho$, as in
`TwoSidedRobust`: both $C_1 \otimes C_2$ and $C_1^{\perp} \otimes C_2^{\perp}$ are
$\rho$-agreement testable.

Source: derived here. -/
theorem twoSidedProductExpanding_iff_twoSidedRobust (C₁ : LinearCode (ZMod 2) (Fin n₁))
    (C₂ : LinearCode (ZMod 2) (Fin n₂)) (ρ : ℝ) :
    TwoSidedProductExpanding C₁ C₂ ρ ↔ TwoSidedRobust C₁ C₂ ρ :=
  and_congr (productExpanding_iff_tensorAgreementTestable C₁ C₂ ρ)
    (productExpanding_iff_tensorAgreementTestable (dual C₁) (dual C₂) ρ)

end Cslib.CodingTheory.LinearCode

end
