/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The case split of Gaudron and Rémond's bound for the mean of the essential minima

A real-variable inequality, the case split in the proof of Corollaire 4.6 of É. Gaudron and
G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, arXiv:1105.1230v1, p. 13. Put
$M = \max(1, h, \log D)$. From $S \le R \le 11 M$ and the bound $S \le 23 g^{2g+6} x M$ whenever
$g = 1$ or $x \le 1/2141$, the same bound follows for every $x$: when $x \ge 11/(23 g^{2g+6})$ it
follows from $S \le R \le 11 M$, and otherwise $g = 1$ or $x \le 1/2141$. In the paper, $R$ is
the mean of the $\rho(A_\sigma, L_\sigma)^{-2}$, the bound $R \le 11 M$ is the matrix lemma (their
Proposition 3.6), and the conditional bound comes from their key theorem (Théorème 4.5) with the
constant $23$.

* `GaudronRemond.meanEssentialMinima_le_of_matrixLemma_of_keyTheorem`.
-/

@[expose] public section

open Real

namespace GaudronRemond

-- `11 / (23 g^(2g+6)) ≤ 1 / 2141` for `g ≥ 2`, from `23 · 2^10 = 23552 ≥ 23551 = 11 · 2141`.
private lemma eleven_div_le_one_div_2141 {g : ℕ} (hg : 2 ≤ g) :
    11 / (23 * (g : ℝ) ^ (2 * g + 6)) ≤ 1 / 2141 := by
  have h1 : (2 : ℝ) ^ 10 ≤ (g : ℝ) ^ (2 * g + 6) := by
    have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
    calc (2 : ℝ) ^ 10 ≤ 2 ^ (2 * g + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (g : ℝ) ^ (2 * g + 6) := pow_le_pow_left₀ (by norm_num) hg' _
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- **The case split behind the bound for the mean of the essential minima** (Gaudron and
Rémond, proof of Corollaire 4.6). Let $g \ge 1$ be an integer and $S$, $R$, $x$, $h$, $D$ real
numbers, and put $M = \max(1, h, \log D)$. Assume

* $S \le R \le 11 M$, and
* $S \le 23 g^{2g+6} x M$ whenever $g = 1$ or $x \le 1/2141$.

Then

$$S \le 23\, g^{2g+6}\, x \max(1, h, \log D).$$

The case split uses both hypotheses. If $x \ge 11/(23 g^{2g+6})$, the first gives
$S \le 11 M \le 23 g^{2g+6} x M$. Otherwise $g = 1$ or, for $g \ge 2$,
$x < 11/(23 g^{2g+6}) \le 1/2141$, since $23 g^{2g+6} \ge 23 \cdot 2^{10} = 23552
\ge 11 \cdot 2141$, and the second applies; this comparison is tightest at $g = 2$, where
$23 \cdot 2^{10} / 11 \approx 2141.09$. The second hypothesis alone does not give the bound: for
$g = 2$, $x = 1/1024$, $h = 0$, $D = 1$ and $S = 24$ it holds vacuously, while
$23 g^{2g+6} x M = 23$.

**Remark.** In the proof of Gaudron and Rémond's Corollaire 4.6, $(A, L)$ is a polarized abelian
variety of dimension $g$ over a number field $k$; $S$ and $R$ are the means, over the complex
embeddings $\sigma$ of $k$, of the $\delta(A_\sigma, L_\sigma)^{-2}$ and of the
$\rho(A_\sigma, L_\sigma)^{-2}$; $x$ is the minimum of their degree ratios $x(B)$ over the abelian
subvarieties $B \ne A_\sigma$ (§4.2); $h = h(A)$ and $D = \deg_L A$. There $S \le R$ follows from
$\rho(A_\sigma, L_\sigma) \le \delta(A_\sigma, L_\sigma)$, the bound $R \le 11 M$ is the matrix
lemma for polarized abelian varieties (their Proposition 3.6, p. 10), and the conditional bound
comes from their key theorem (Théorème 4.5, p. 13) with the constant $23$, applied to abelian
subvarieties $B[\sigma]$ of $A_\sigma$ with $x(B[\sigma]) = x$.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
arXiv:1105.1230v1, <https://arxiv.org/abs/1105.1230v1>, Proposition 3.6, p. 10, and §4.2,
Théorème 4.5, Corollaire 4.6 and its proof, p. 13. -/
theorem meanEssentialMinima_le_of_matrixLemma_of_keyTheorem (g : ℕ) (hg : 1 ≤ g) (S R x h D : ℝ)
    (hSR : S ≤ R) (hR : R ≤ 11 * max 1 (max h (log D)))
    (hkey : g = 1 ∨ x ≤ 1 / 2141 →
      S ≤ 23 * (g : ℝ) ^ (2 * g + 6) * x * max 1 (max h (log D))) :
    S ≤ 23 * (g : ℝ) ^ (2 * g + 6) * x * max 1 (max h (log D)) := by
  set M : ℝ := max 1 (max h (log D)) with hM_def
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hP : (0 : ℝ) < 23 * (g : ℝ) ^ (2 * g + 6) := by
    have : (0 : ℝ) < g := by exact_mod_cast hg
    positivity
  rcases le_or_gt (11 / (23 * (g : ℝ) ^ (2 * g + 6))) x with hx | hx
  · -- The matrix lemma suffices.
    have h11 : 11 ≤ 23 * (g : ℝ) ^ (2 * g + 6) * x := by
      rwa [div_le_iff₀ hP, mul_comm] at hx
    calc S ≤ R := hSR
      _ ≤ 11 * M := hR
      _ ≤ 23 * (g : ℝ) ^ (2 * g + 6) * x * M := mul_le_mul_of_nonneg_right h11 hM
  · -- The key theorem applies.
    refine hkey ?_
    rcases Nat.lt_or_ge g 2 with h2 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (hx.le.trans (eleven_div_le_one_div_2141 h2))

end GaudronRemond
