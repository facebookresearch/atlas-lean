/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.CompositionShade

namespace MetaMathlibExt

@[expose] public section

/-- **Generating function for the total shade of compositions.** Let $c(n)$ be the total
shade of the compositions of $n$, and let $q$ be a real number with $0 < q < 1/4$. For natural
numbers $i_2, i_3, s_1, s_3$ put
$$A_{i_2, i_3, s_1, s_3} = (s_1 - s_3) \prod_{i_3 < i < i_2} (1 - q^{s_1 - i + 1}) +
\sum_{i_3 < j < i_2} \Big( \prod_{i_3 < i < i_2, i \ne j} (1 - q^{s_1 - i + 1}) \Big)
\frac{j(q - 1) + q^{s_1 + 1 - j} + s_1 - q(1 + s_1)}{1 - q},$$
$$B_{i_2} = 1 + \sum_{m \ge 1} q^{-i_2 m - m(m - 1)/2} (1 - q)^{-m} q^{m(1 + 2 i_2 + m)/2},$$
and for natural numbers $i, j, s$ put
$$E_{i, j, s} = -1 - q^{1 - i - j + s} (-2 + i + j - s) + q^{2 - i - j + s} (-1 + i + j - s).$$
Let
$$D_L(q) = \sum_{i_1 \ge 1} \sum_{s_1 \ge i_1 + 2} \Big( \frac{1}{1 - q} \Big)^{i_1 - 2}
\Big( \prod_{r=1}^{i_1 - 1} (1 - q^{s_1 - r}) \Big) q^{i_1 (i_1 - 1)/2 - i_1 s_1}
\sum_{i_2 = i_1 + 2}^{s_1 + 1} \sum_{s_2 \ge s_1 + 1} \sum_{i_3 = i_1 + 1}^{i_2 - 1}
\sum_{s_3 = i_3}^{s_1 - 1} q^{i_3 s_1 + s_2 + s_3 - (i_3 + i_3^2)/2}
\Big( \frac{1}{1 - q} \Big)^{i_2 - i_3} A_{i_2, i_3, s_1, s_3} B_{i_2},$$
$$D_R(q) = \sum_{i \ge 1} \sum_{s \ge i} \Big( \prod_{r=1}^{i-1} (1 - q^{s - r}) \Big)
\frac{q^s}{(1 - q)^{i-1}} \Big( \binom{s - i + 1}{2} \sum_{m=0}^{s-1} \frac{q^m}{(1 - q)^m}
\prod_{r=1}^{m} (1 - q^{s + 1 - i - r}) +
\frac{1}{(1 - q)^2} \sum_{m=1}^{s-1} \sum_{j=1}^{m} \frac{q^m}{(1 - q)^{m-1}}
\Big( \prod_{1 \le r \le m, r \ne j} (1 - q^{s + 1 - i - r}) \Big) E_{i, j, s} \Big).$$
Then
$$\sum_{n \ge 0} c(n) q^n = D_L(q) + D_R(q).$$

Empty sums are $0$ and empty products are $1$; all exponents are integers and may be
negative. For $0 < q < 1/4$ all these series converge absolutely.

This is Theorem 1 of the paper with two corrected readings. In the paper's display for
$D_L(q)$ the outer double sum over $i_1, s_1$ (and the left-hand side $L(x, q, u)$) is
duplicated, a typesetting slip; reading it once reproduces the printed expansion
$2q^6 + 6q^7 + 24q^8 + \cdots$. In the display for $D_R(q)$ the product in the double sum
over $m, j$ runs over $r \ne j$, as in the paper's display (R) from which it is obtained by
setting $x = 1$; with the product over all $r$ as printed, the coefficient of $q^4$ in
$D_R(q)$ is $14$ instead of the printed $13$, and $D_L + D_R$ no longer matches the total
shade.

Source: Aubrey Blecher, Arnold Knopfmacher and Michael Mays, *Shade in Compositions of
Integers*, Journal of Integer Sequences 27 (2024), Article 24.5.6, Theorem 1
(`jis-2024-24.5.6-thm-1`). -/
public theorem_wanted totalCompositionShade_generatingFunction {q : ℝ} (hq0 : 0 < q)
    (hq : q < 1 / 4) :
    let DL : ℝ :=
      ∑' i₁ : Set.Ici 1, ∑' s₁ : Set.Ici ((i₁ : ℕ) + 2),
        (1 / (1 - q)) ^ (((i₁ : ℕ) : ℤ) - 2) *
          (∏ r ∈ Finset.Icc 1 ((i₁ : ℕ) - 1), (1 - q ^ ((s₁ : ℕ) - r))) *
          q ^ ((((i₁ : ℕ) : ℤ) * ((i₁ : ℕ) - 1)) / 2 - (i₁ : ℕ) * (s₁ : ℕ)) *
        ∑ i₂ ∈ Finset.Icc ((i₁ : ℕ) + 2) ((s₁ : ℕ) + 1), ∑' s₂ : Set.Ici ((s₁ : ℕ) + 1),
          ∑ i₃ ∈ Finset.Icc ((i₁ : ℕ) + 1) (i₂ - 1), ∑ s₃ ∈ Finset.Icc i₃ ((s₁ : ℕ) - 1),
            q ^ ((i₃ : ℤ) * (s₁ : ℕ) + (s₂ : ℕ) + s₃ - ((i₃ : ℤ) + (i₃ : ℤ) ^ 2) / 2) *
              (1 / (1 - q)) ^ (i₂ - i₃) *
              (((s₁ : ℕ) - (s₃ : ℝ)) *
                  ∏ i ∈ Finset.Icc (i₃ + 1) (i₂ - 1), (1 - q ^ ((s₁ : ℕ) - i + 1)) +
                ∑ j ∈ Finset.Icc (i₃ + 1) (i₂ - 1),
                  (∏ i ∈ (Finset.Icc (i₃ + 1) (i₂ - 1)).erase j,
                      (1 - q ^ ((s₁ : ℕ) - i + 1))) *
                    ((j * (q - 1) + q ^ ((s₁ : ℕ) + 1 - j) + (s₁ : ℕ) -
                      q * (1 + (s₁ : ℕ))) / (1 - q))) *
              (1 + ∑' m : Set.Ici 1,
                q ^ (-((i₂ : ℤ) * (m : ℕ)) - (((m : ℕ) : ℤ) * ((m : ℕ) - 1)) / 2) *
                  (1 - q) ^ (-((m : ℕ) : ℤ)) *
                  q ^ ((((m : ℕ) : ℤ) * (1 + 2 * i₂ + (m : ℕ))) / 2))
    let DR : ℝ :=
      ∑' i : Set.Ici 1, ∑' s : Set.Ici (i : ℕ),
        (∏ r ∈ Finset.Icc 1 ((i : ℕ) - 1), (1 - q ^ ((s : ℕ) - r))) *
          (q ^ (s : ℕ) / (1 - q) ^ ((i : ℕ) - 1)) *
          ((((s : ℕ) - (i : ℕ) + 1).choose 2 : ℝ) *
              ∑ m ∈ Finset.range (s : ℕ),
                q ^ m / (1 - q) ^ m *
                  ∏ r ∈ Finset.Icc 1 m, (1 - q ^ (((s : ℕ) : ℤ) + 1 - (i : ℕ) - r)) +
            1 / (1 - q) ^ 2 *
              ∑ m ∈ Finset.Icc 1 ((s : ℕ) - 1), ∑ j ∈ Finset.Icc 1 m,
                q ^ m / (1 - q) ^ (m - 1) *
                  (∏ r ∈ (Finset.Icc 1 m).erase j,
                    (1 - q ^ (((s : ℕ) : ℤ) + 1 - (i : ℕ) - r))) *
                  (-1 - q ^ (1 - ((i : ℕ) : ℤ) - j + (s : ℕ)) *
                      (-2 + (i : ℕ) + j - (s : ℕ) : ℝ) +
                    q ^ (2 - ((i : ℕ) : ℤ) - j + (s : ℕ)) * (-1 + (i : ℕ) + j - (s : ℕ) : ℝ)))
    ∑' n : ℕ, (totalCompositionShade n : ℝ) * q ^ n = DL + DR

end

end MetaMathlibExt
