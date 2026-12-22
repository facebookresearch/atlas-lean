/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.KimuraThreeSTEmbedding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Embeddability and rate identifiability of Kimura 3ST Markov matrices

A Kimura 3ST Markov matrix is the exponential of a rate matrix of its own form exactly when its
eigenvalues $1, x, y, z$ are positive and satisfy $x \ge yz$, $y \ge xz$, $z \ge xy$; when the
eigenvalues are distinct every real logarithm is the principal one, and embeddability and the
rates are decided by the eigenvalues. For the Kimura 2ST and Jukes–Cantor submodels, whose matrices
have repeated eigenvalues, the rates of an embeddable matrix can fail to be identifiable, and a
Kimura 2ST matrix can be embeddable without being K2-embeddable. The volumes of the embeddable
matrices in eigenvalue coordinates are stated too. This module states that target, for the
definitions of `Domains.Biology.Phylogenetics.KimuraThreeST` and
`MathlibExt.LinearAlgebra.GroupBasedModel`.

The first three items are proved: `exists_k3Log_iff`, `isEmbeddable_id_k3Matrix_iff` and
`log_eq_k3Log_of_pairwise_ne` in `Domains.Biology.Phylogenetics.KimuraThreeST`.

## Main results

* `WantedExt.Biology.KimuraThreeSTEmbeddingWanted.k3_embeddability_and_rate_identifiability`: the
  target statement.

## References

* [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov matrices*
  (Lemma 2.4, Theorem 3.3, Lemma 3.4, Corollary 3.5, Example 3.6, Section 3, Theorem 3.9,
  Theorem 4.1 (a)–(e) and Table 1)][rocalacostena2019kimura]
-/

public section

namespace WantedExt.Biology.KimuraThreeSTEmbeddingWanted

open Matrix NormedSpace ProbabilityTheory MeasureTheory
open MathlibExt.LinearAlgebra.GroupBasedModel Domains.Biology.Phylogenetics.KimuraThreeST

/-- **Embeddability and rate identifiability of Kimura 3ST Markov matrices.** Matrices are real
and indexed by the states $\mathbb Z_2 \times \mathbb Z_2$. For real $a, b, c, d$ let
$K(a, b, c, d)$ be the Kimura 3ST matrix (`k3Matrix`): in the state order $(0,0), (0,1), (1,0),
(1,1)$ its rows are $(a,b,c,d)$, $(b,a,d,c)$, $(c,d,a,b)$, $(d,c,b,a)$. It is Markov when
$a, b, c, d \ge 0$ and $a + b + c + d = 1$, and then its eigenvalues are $1$,
$x = a + b - c - d$, $y = a - b + c - d$ and $z = a - b - c + d$. Let $S$ be the Hadamard matrix
(`k3Hadamard`) and $\operatorname{Log} K(a, b, c, d) =
S \operatorname{diag}(0, \log x, \log y, \log z)\, S^{-1}$ (`k3Log`). A rate matrix has
nonnegative off-diagonal entries and rows summing to $0$; a matrix $M$ is *embeddable* if
$M = e^Q$ for a rate matrix $Q$ (`IsMarkovEmbeddable`), and *K3-embeddable*, *K2-embeddable* or
*JC-embeddable* if $Q$ can be taken of the form $K(\alpha, \beta, \gamma, \delta)$, with moreover
$\gamma = \delta$, respectively $\beta = \gamma = \delta$ (`IsEmbeddable` for the labelings `id`,
`k2Label` and `jcLabel`). The rates of an embeddable matrix are *identifiable* if exactly one rate
matrix $Q$ has $e^Q = M$. In eigenvalue coordinates, $M(x, y, z)$ is the matrix
$K(a, b, c, d)$ with $a = (1 + x + y + z)/4$, $b = (1 + x - y - z)/4$, $c = (1 - x + y - z)/4$
and $d = (1 - x - y + z)/4$ (`k3OfEigen`), whose eigenvalues are $1, x, y, z$; the Kimura 2ST
matrices ($c = d$) are those with $y = z$ and the Jukes–Cantor matrices ($b = c = d$) those with
$x = y = z$. Volumes are Lebesgue measures in these coordinates. Then, for every Kimura 3ST
Markov matrix $M = K(a, b, c, d)$:

1. $M$ has a real logarithm of the form $K(\alpha, \beta, \gamma, \delta)$ if and only if
   $x, y, z > 0$, and every such logarithm is $\operatorname{Log} M$.
2. $M$ is K3-embeddable if and only if $x, y, z > 0$, $x \ge yz$, $y \ge xz$ and $z \ge xy$.
3. If $x$, $y$, $z$ are pairwise distinct, every real matrix $Q$ with $e^Q = M$ is
   $\operatorname{Log} M$; $M$ is embeddable if and only if it is K3-embeddable, if and only if
   the conditions of item 2 hold; and then its rates are identifiable.

Moreover:

4. *(Genericity.)* The set of $(x, y, z)$ with $M(x, y, z)$ embeddable but not both
   K3-embeddable and with identifiable rates has volume $0$. Among the Kimura 2ST matrices
   $M(x, y, y)$, the embeddable ones that are not K2-embeddable, and the embeddable ones whose
   rates are not identifiable, both form sets of positive area in $(x, y)$; for instance, for
   $2\pi \le \lambda \le 2\mu$ the matrix $M(e^{-\lambda}, -e^{-\mu}, -e^{-\mu})$ is embeddable,
   is $e^{Q_1} = e^{Q_2}$ for two distinct rate matrices $Q_1$, $Q_2$, and is not K2-embeddable.
   Every embeddable Jukes–Cantor matrix $M(t, t, t)$ is JC-embeddable, while the embeddable ones
   whose rates are not identifiable form a set of positive length in $t$; for instance, for
   $\lambda \ge 4\pi$ the matrix $M(e^{-\lambda}, e^{-\lambda}, e^{-\lambda})$ is
   $e^{Q_1} = e^{Q_2}$ for two distinct rate matrices $Q_1$, $Q_2$.
5. *(Volumes.)* Let $\Delta$ be the set of $(x, y, z)$ for which $M(x, y, z)$ is Markov, and
   $\Delta_\varepsilon$ the set for which it is embeddable. Then $\Delta$ has volume $8/3$; its
   part where $a \ge b$, $a \ge c$ and $a \ge d$ has volume $2/3$; its part where
   $x, y, z > 0$ has volume $1/2$; its part where $a \ge b + c + d$ (diagonally dominant
   matrices) has volume $1/3$; and $\Delta_\varepsilon$ has volume $1/4$, which is $3/32$ of
   the volume of $\Delta$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Lemma 2.4; Theorem 3.3; Lemma 3.4 and Corollary 3.5; Example 3.6 with Equation (5) and
the paragraph on repeated positive eigenvalues, Equation (7); Theorem 3.9; Theorem 4.1 (a)–(e)
and Table 1)][rocalacostena2019kimura]. The source states Theorem 3.9 as a summary of the examples
before it. It also gives an approximate volume of the diagonally dominant embeddable matrices
(Theorem 4.1 (f)), which is not stated here. -/
public theorem_wanted k3_embeddability_and_rate_identifiability :
    (∀ a b c d : ℝ, IsK3Markov a b c d →
      ((∃ α β γ δ : ℝ, exp (k3Matrix α β γ δ) = k3Matrix a b c d) ↔
          0 < a + b - c - d ∧ 0 < a - b + c - d ∧ 0 < a - b - c + d) ∧
        (∀ α β γ δ : ℝ, exp (k3Matrix α β γ δ) = k3Matrix a b c d →
          k3Matrix α β γ δ = k3Log a b c d) ∧
        (IsEmbeddable (id : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) (k3Matrix a b c d) ↔
          0 < a + b - c - d ∧ 0 < a - b + c - d ∧ 0 < a - b - c + d ∧
            (a - b + c - d) * (a - b - c + d) ≤ a + b - c - d ∧
            (a + b - c - d) * (a - b - c + d) ≤ a - b + c - d ∧
            (a + b - c - d) * (a - b + c - d) ≤ a - b - c + d) ∧
        (a + b - c - d ≠ a - b + c - d → a + b - c - d ≠ a - b - c + d →
          a - b + c - d ≠ a - b - c + d →
          (∀ Q : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ, exp Q = k3Matrix a b c d →
              Q = k3Log a b c d) ∧
            (IsMarkovEmbeddable (k3Matrix a b c d) ↔
              IsEmbeddable (id : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) (k3Matrix a b c d)) ∧
            (IsMarkovEmbeddable (k3Matrix a b c d) ↔
              0 < a + b - c - d ∧ 0 < a - b + c - d ∧ 0 < a - b - c + d ∧
                (a - b + c - d) * (a - b - c + d) ≤ a + b - c - d ∧
                (a + b - c - d) * (a - b - c + d) ≤ a - b + c - d ∧
                (a + b - c - d) * (a - b + c - d) ≤ a - b - c + d) ∧
            (IsMarkovEmbeddable (k3Matrix a b c d) →
              ∃! Q : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ,
                IsRateMatrix Q ∧ exp Q = k3Matrix a b c d))) ∧
    volume {p : ℝ × ℝ × ℝ | IsMarkovEmbeddable (k3OfEigen p.1 p.2.1 p.2.2) ∧
      ¬(IsEmbeddable (id : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) (k3OfEigen p.1 p.2.1 p.2.2) ∧
        ∃! Q : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ,
          IsRateMatrix Q ∧ exp Q = k3OfEigen p.1 p.2.1 p.2.2)} = 0 ∧
    0 < volume {p : ℝ × ℝ | IsMarkovEmbeddable (k3OfEigen p.1 p.2 p.2) ∧
      ¬IsEmbeddable k2Label (k3OfEigen p.1 p.2 p.2)} ∧
    0 < volume {p : ℝ × ℝ | IsMarkovEmbeddable (k3OfEigen p.1 p.2 p.2) ∧
      ¬∃! Q : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ,
        IsRateMatrix Q ∧ exp Q = k3OfEigen p.1 p.2 p.2} ∧
    (∀ l m : ℝ, 2 * Real.pi ≤ l → l ≤ 2 * m →
      IsMarkovEmbeddable (k3OfEigen (Real.exp (-l)) (-Real.exp (-m)) (-Real.exp (-m))) ∧
        (∃ Q₁ Q₂ : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ, Q₁ ≠ Q₂ ∧
          IsRateMatrix Q₁ ∧ IsRateMatrix Q₂ ∧
          exp Q₁ = k3OfEigen (Real.exp (-l)) (-Real.exp (-m)) (-Real.exp (-m)) ∧
          exp Q₂ = k3OfEigen (Real.exp (-l)) (-Real.exp (-m)) (-Real.exp (-m))) ∧
        ¬IsEmbeddable k2Label (k3OfEigen (Real.exp (-l)) (-Real.exp (-m)) (-Real.exp (-m)))) ∧
    (∀ t : ℝ, IsMarkovEmbeddable (k3OfEigen t t t) → IsEmbeddable jcLabel (k3OfEigen t t t)) ∧
    0 < volume {t : ℝ | IsMarkovEmbeddable (k3OfEigen t t t) ∧
      ¬∃! Q : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ,
        IsRateMatrix Q ∧ exp Q = k3OfEigen t t t} ∧
    (∀ l : ℝ, 4 * Real.pi ≤ l →
      ∃ Q₁ Q₂ : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ, Q₁ ≠ Q₂ ∧
        IsRateMatrix Q₁ ∧ IsRateMatrix Q₂ ∧
        exp Q₁ = k3OfEigen (Real.exp (-l)) (Real.exp (-l)) (Real.exp (-l)) ∧
        exp Q₂ = k3OfEigen (Real.exp (-l)) (Real.exp (-l)) (Real.exp (-l))) ∧
    volume {p : ℝ × ℝ × ℝ | IsK3Markov ((1 + p.1 + p.2.1 + p.2.2) / 4)
      ((1 + p.1 - p.2.1 - p.2.2) / 4) ((1 - p.1 + p.2.1 - p.2.2) / 4)
      ((1 - p.1 - p.2.1 + p.2.2) / 4)} = 8 / 3 ∧
    volume {p : ℝ × ℝ × ℝ | IsK3Markov ((1 + p.1 + p.2.1 + p.2.2) / 4)
      ((1 + p.1 - p.2.1 - p.2.2) / 4) ((1 - p.1 + p.2.1 - p.2.2) / 4)
      ((1 - p.1 - p.2.1 + p.2.2) / 4) ∧
      (1 + p.1 - p.2.1 - p.2.2) / 4 ≤ (1 + p.1 + p.2.1 + p.2.2) / 4 ∧
      (1 - p.1 + p.2.1 - p.2.2) / 4 ≤ (1 + p.1 + p.2.1 + p.2.2) / 4 ∧
      (1 - p.1 - p.2.1 + p.2.2) / 4 ≤ (1 + p.1 + p.2.1 + p.2.2) / 4} = 2 / 3 ∧
    volume {p : ℝ × ℝ × ℝ | IsK3Markov ((1 + p.1 + p.2.1 + p.2.2) / 4)
      ((1 + p.1 - p.2.1 - p.2.2) / 4) ((1 - p.1 + p.2.1 - p.2.2) / 4)
      ((1 - p.1 - p.2.1 + p.2.2) / 4) ∧ 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} = 1 / 2 ∧
    volume {p : ℝ × ℝ × ℝ | IsK3Markov ((1 + p.1 + p.2.1 + p.2.2) / 4)
      ((1 + p.1 - p.2.1 - p.2.2) / 4) ((1 - p.1 + p.2.1 - p.2.2) / 4)
      ((1 - p.1 - p.2.1 + p.2.2) / 4) ∧
      (1 + p.1 - p.2.1 - p.2.2) / 4 + (1 - p.1 + p.2.1 - p.2.2) / 4 +
        (1 - p.1 - p.2.1 + p.2.2) / 4 ≤ (1 + p.1 + p.2.1 + p.2.2) / 4} = 1 / 3 ∧
    volume {p : ℝ × ℝ × ℝ | IsMarkovEmbeddable (k3OfEigen p.1 p.2.1 p.2.2)} = 1 / 4 ∧
    volume {p : ℝ × ℝ × ℝ | IsMarkovEmbeddable (k3OfEigen p.1 p.2.1 p.2.2)} /
      volume {p : ℝ × ℝ × ℝ | IsK3Markov ((1 + p.1 + p.2.1 + p.2.2) / 4)
        ((1 + p.1 - p.2.1 - p.2.2) / 4) ((1 - p.1 + p.2.1 - p.2.2) / 4)
        ((1 - p.1 - p.2.1 + p.2.2) / 4)} = 3 / 32

end WantedExt.Biology.KimuraThreeSTEmbeddingWanted
