/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Field

/-!
# Odds ratios for binary tables

The odds ratio is the ratio of diagonal to off-diagonal products. The interaction-scale
comparisons give conditions under which cellwise reweighting increases or decreases this ratio.
`logLinear_odds_ratio` writes the log odds ratio of a positive table through the interaction terms
of a log-linear decomposition, following K. P. Mainali and E. Slud (PLOS ONE 20(1) (2025),
e0316650, section "The parameter").

The scale comparisons and selection inequalities adapt the upstream formalization of
Zhichao Jiang and Peng Ding's paper *The Directions of Selection Bias* (arXiv:1609.07834v2,
Results 0 and 4), `FormalizedPapers/Probability/JiangDing2017/SelectionBias/Bias.lean`.
The producer of the supplied legacy proof is unverified.
-/

public section

namespace ProbabilityTheory

open scoped BigOperators

/-- The odds ratio of a binary joint table with positive cells, with rows indexing outcomes
and columns indexing exposures, given by `w 1 1 * w 0 0 / (w 1 0 * w 0 1)`. The table can have any positive total mass. The real-valued
formula uses the usual totalized real division, so a zero denominator gives zero. -/
@[expose] noncomputable def oddsRatio (w : Fin 2 → Fin 2 → ℝ) : ℝ :=
  w 1 1 * w 0 0 / (w 1 0 * w 0 1)

/-- The odds ratio of a positive table is positive. -/
theorem oddsRatio_pos (w : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j) :
    0 < oddsRatio w := div_pos (mul_pos (hw 1 1) (hw 0 0)) (mul_pos (hw 1 0) (hw 0 1))

/-- Cellwise multiplication multiplies the two odds ratios. -/
theorem oddsRatio_mul (w s : Fin 2 → Fin 2 → ℝ) :
    oddsRatio (fun i j => w i j * s i j) = oddsRatio w * oddsRatio s := by
  unfold oddsRatio
  ring

/-- Dividing every cell by the same nonzero scalar preserves the odds ratio. -/
theorem oddsRatio_normalize (w : Fin 2 → Fin 2 → ℝ) (c : ℝ) (hc : c ≠ 0) :
    oddsRatio (fun i j => w i j / c) = oddsRatio w := by
  simp only [oddsRatio, div_mul_div_comm]
  exact div_div_div_cancel_right₀ (mul_ne_zero hc hc) _ _

/-- Rescaling the rows and columns by nonzero factors preserves the odds ratio. -/
theorem oddsRatio_row_col_scale (w : Fin 2 → Fin 2 → ℝ) (r c : Fin 2 → ℝ)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0) :
    oddsRatio (fun i j => r i * w i j * c j) = oddsRatio w := by
  let k := r 1 * r 0 * (c 1 * c 0)
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (hr 1) (hr 0)) (mul_ne_zero (hc 1) (hc 0))
  calc
    _ = (k * (w 1 1 * w 0 0)) / (k * (w 1 0 * w 0 1)) := by
      unfold oddsRatio k
      ring
    _ = oddsRatio w := mul_div_mul_left _ _ hk

/-- Transposing the table preserves the odds ratio. -/
theorem oddsRatio_transpose (w : Fin 2 → Fin 2 → ℝ) :
    oddsRatio (fun i j => w j i) = oddsRatio w := by
  simp only [oddsRatio, mul_comm (w 0 1)]

/-- Swapping the two exposure levels takes the reciprocal of the odds ratio. -/
theorem oddsRatio_swap_exposure (w : Fin 2 → Fin 2 → ℝ) :
    oddsRatio (fun i j => w i j.rev) = (oddsRatio w)⁻¹ := by
  change w 1 0 * w 0 1 / (w 1 1 * w 0 0) = (w 1 1 * w 0 0 / (w 1 0 * w 0 1))⁻¹
  rw [inv_div]

/-- Divide every cell by the total weight to normalize a table of positive cells. -/
@[expose] noncomputable def normalizedCells (w : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => w i j / (∑ a, ∑ b, w a b)

private theorem total_pos (w : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j) :
    0 < ∑ i, ∑ j, w i j :=
  Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => hw i j) Finset.univ_nonempty)
    Finset.univ_nonempty

/-- Normalizing a positive table yields positive cells of total mass one. -/
theorem normalizedCells_distribution (w : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j) :
    (∀ i j, 0 < normalizedCells w i j) ∧ (∑ i, ∑ j, normalizedCells w i j) = 1 := by
  refine ⟨fun i j => div_pos (hw i j) (total_pos w hw), ?_⟩
  simp only [normalizedCells, ← Finset.sum_div]
  exact div_self (total_pos w hw).ne'

/-- Normalizing a positive table preserves its odds ratio. -/
theorem oddsRatio_normalizedCells (w : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j) :
    oddsRatio (normalizedCells w) = oddsRatio w :=
  oddsRatio_normalize w _ (total_pos w hw).ne'

/-- If `0 ≤ p00` and the two changes from the baseline have nonnegative product, subadditivity on the
risk-difference scale implies submultiplicativity on the risk-ratio scale. -/
theorem mul_le_mul_of_add_le_add_of_sub_mul_sub_nonneg {p00 p01 p10 p11 : ℝ}
    (hp00 : 0 ≤ p00) (hbase : 0 ≤ (p01 - p00) * (p10 - p00))
    (hadd : p11 + p00 ≤ p10 + p01) :
    p11 * p00 ≤ p10 * p01 := by
  have h := mul_nonneg hp00 (sub_nonneg.mpr hadd)
  nlinarith only [hbase, h]

/-- If `0 ≤ p00` and the two changes from the baseline have nonpositive product, superadditivity on the
risk-difference scale implies supermultiplicativity on the risk-ratio scale. -/
theorem mul_le_mul_of_add_le_add_of_sub_mul_sub_nonpos {p00 p01 p10 p11 : ℝ}
    (hp00 : 0 ≤ p00) (hbase : (p01 - p00) * (p10 - p00) ≤ 0)
    (hadd : p10 + p01 ≤ p11 + p00) :
    p10 * p01 ≤ p11 * p00 := by
  have h := mul_nonneg hp00 (sub_nonneg.mpr hadd)
  nlinarith only [hbase, h]

/-- If `p00 < 1`, `0 ≤ p11`, and the two changes from the baseline have nonnegative product, the cross-multiplied
submultiplicative odds-scale comparison implies the corresponding risk-scale comparison. -/
theorem mul_le_mul_of_odds_le_of_sub_mul_sub_nonneg {p00 p01 p10 p11 : ℝ}
    (hp00 : p00 < 1) (hp11 : 0 ≤ p11) (hbase : 0 ≤ (p01 - p00) * (p10 - p00))
    (hodds : p11 * (1 - p10) * p00 * (1 - p01) ≤
      p01 * (1 - p00) * p10 * (1 - p11)) :
    p11 * p00 ≤ p10 * p01 := by
  have hbase' := mul_nonneg hp11 hbase
  have h : (p11 * p00) * (1 - p00) ≤ (p10 * p01) * (1 - p00) := by
    nlinarith only [hbase', hodds]
  exact le_of_mul_le_mul_right h (sub_pos.mpr hp00)

/-- If `p00 < 1`, `0 ≤ p11`, and the two changes from the baseline have nonpositive product, the cross-multiplied
supermultiplicative odds-scale comparison implies the corresponding risk-scale comparison. -/
theorem mul_le_mul_of_odds_le_of_sub_mul_sub_nonpos {p00 p01 p10 p11 : ℝ}
    (hp00 : p00 < 1) (hp11 : 0 ≤ p11) (hbase : (p01 - p00) * (p10 - p00) ≤ 0)
    (hodds : p01 * (1 - p00) * p10 * (1 - p11) ≤
      p11 * (1 - p10) * p00 * (1 - p01)) :
    p10 * p01 ≤ p11 * p00 := by
  have hbase' := mul_nonpos_of_nonneg_of_nonpos hp11 hbase
  have h : (p10 * p01) * (1 - p00) ≤ (p11 * p00) * (1 - p00) := by
    nlinarith only [hbase', hodds]
  exact le_of_mul_le_mul_right h (sub_pos.mpr hp00)

/-- Cellwise selection with a submultiplicative risk interaction weakly decreases
the odds ratio, for positive original cells and a positive off-diagonal selection product. The scale comparison lemmas can supply the risk interaction inequality. -/
theorem selected_oddsRatio_le (w s : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j)
    (hs : 0 < s 1 0 * s 0 1) (h : s 1 1 * s 0 0 ≤ s 1 0 * s 0 1) :
    oddsRatio (fun i j => w i j * s i j) ≤ oddsRatio w := by
  rw [oddsRatio_mul]
  exact mul_le_of_le_one_right (oddsRatio_pos w hw).le ((div_le_one hs).2 h)

/-- Cellwise selection with a supermultiplicative risk interaction weakly increases
the odds ratio, for positive original cells and a positive off-diagonal selection product. -/
theorem le_selected_oddsRatio (w s : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j)
    (hs : 0 < s 1 0 * s 0 1) (h : s 1 0 * s 0 1 ≤ s 1 1 * s 0 0) :
    oddsRatio w ≤ oddsRatio (fun i j => w i j * s i j) := by
  rw [oddsRatio_mul]
  exact le_mul_of_one_le_right (oddsRatio_pos w hw).le ((one_le_div hs).2 h)

/-- Normalized cellwise selection with a submultiplicative risk interaction weakly decreases
the odds ratio, with all cells of both tables positive. -/
theorem normalized_selected_oddsRatio_le (w s : Fin 2 → Fin 2 → ℝ)
    (hw : ∀ i j, 0 < w i j) (hs : ∀ i j, 0 < s i j)
    (h : s 1 1 * s 0 0 ≤ s 1 0 * s 0 1) :
    oddsRatio (normalizedCells (fun i j => w i j * s i j)) ≤ oddsRatio (normalizedCells w) := by
  rw [oddsRatio_normalizedCells _ (fun i j => mul_pos (hw i j) (hs i j)),
    oddsRatio_normalizedCells w hw]
  exact selected_oddsRatio_le w s hw (mul_pos (hs 1 0) (hs 0 1)) h

/-- Normalized cellwise selection with a supermultiplicative risk interaction weakly increases
the odds ratio, with all cells of both tables positive. -/
theorem le_normalized_selected_oddsRatio (w s : Fin 2 → Fin 2 → ℝ)
    (hw : ∀ i j, 0 < w i j) (hs : ∀ i j, 0 < s i j)
    (h : s 1 0 * s 0 1 ≤ s 1 1 * s 0 0) :
    oddsRatio (normalizedCells w) ≤ oddsRatio (normalizedCells (fun i j => w i j * s i j)) := by
  rw [oddsRatio_normalizedCells w hw,
    oddsRatio_normalizedCells _ (fun i j => mul_pos (hw i j) (hs i j))]
  exact le_selected_oddsRatio w s hw (mul_pos (hs 1 0) (hs 0 1)) h

/-! ### The log-linear parameters of a 2 × 2 table -/

open Real in
/-- **The log odds ratio and the interaction term of a log-linear model.** Let $0 < p_1, p_2 < 1$,
$\alpha = \log\frac{p_1(1-p_2)}{p_2(1-p_1)}$ and $s_1, s_2 > 0$. Then:

- the $2 \times 2$ table with rows $(s_1 p_1, s_1(1 - p_1))$ and $(s_2 p_2, s_2(1 - p_2))$ has log
  odds ratio $\alpha$;
- for every $2 \times 2$ table $(\mu_{ij})_{i,j \in \{1,2\}}$ of positive reals and all reals
  $\lambda$, $\lambda^A_i$, $\lambda^B_j$, $\lambda^{AB}_{ij}$ with
  $\log\mu_{ij} = \lambda + \lambda^A_i + \lambda^B_j + \lambda^{AB}_{ij}$ for all $i, j$, the log
  odds ratio $\log\frac{\mu_{11}\mu_{22}}{\mu_{12}\mu_{21}}$ is
  $\lambda^{AB}_{11} + \lambda^{AB}_{22} - \lambda^{AB}_{12} - \lambda^{AB}_{21}$;
- under the sum-to-zero constraints, $\sum_j \lambda^{AB}_{ij} = 0$ for each $i$ and
  $\sum_i \lambda^{AB}_{ij} = 0$ for each $j$, $\lambda^{AB}_{11}$ is a quarter of the log odds
  ratio;
- under the indicator coding, $\lambda^{AB}_{ij} = 0$ unless $i = j = 1$, $\lambda^{AB}_{11}$ is the
  log odds ratio.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "The parameter", which relates the log odds ratio (1) to the
row-column interaction parameter of log-linear models on a $2 \times 2$ table; the identities and
their proofs are derived here.

Source: A. Agresti, *Categorical Data Analysis*, 2nd ed., Wiley (2002), Section 8.1
(not read; unverified). -/
theorem logLinear_odds_ratio {p₁ p₂ s₁ s₂ : ℝ} (h₁ : 0 < p₁) (h₁' : p₁ < 1) (h₂ : 0 < p₂)
    (h₂' : p₂ < 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    log (oddsRatio ![![s₁ * p₁, s₁ * (1 - p₁)], ![s₂ * p₂, s₂ * (1 - p₂)]]) =
      log (p₁ * (1 - p₂) / (p₂ * (1 - p₁))) ∧
    ∀ (μ : Fin 2 → Fin 2 → ℝ), (∀ i j, 0 < μ i j) → ∀ (lam : ℝ) (a b : Fin 2 → ℝ)
      (c : Fin 2 → Fin 2 → ℝ), (∀ i j, log (μ i j) = lam + a i + b j + c i j) →
      log (oddsRatio μ) = c 0 0 + c 1 1 - c 0 1 - c 1 0 ∧
      ((∀ i, ∑ j, c i j = 0) → (∀ j, ∑ i, c i j = 0) → c 0 0 = log (oddsRatio μ) / 4) ∧
      ((∀ i j, (i ≠ 0 ∨ j ≠ 0) → c i j = 0) → c 0 0 = log (oddsRatio μ)) := by
  have hq₁ : 0 < 1 - p₁ := by linarith
  have hq₂ : 0 < 1 - p₂ := by linarith
  refine ⟨?_, fun μ hμ lam a b c h => ?_⟩
  · congr 1
    simp only [oddsRatio, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  have hor : oddsRatio μ = μ 0 0 * μ 1 1 / (μ 0 1 * μ 1 0) := by
    unfold oddsRatio; ring
  have hlog : log (oddsRatio μ) = c 0 0 + c 1 1 - c 0 1 - c 1 0 := by
    rw [hor, log_div (mul_pos (hμ 0 0) (hμ 1 1)).ne' (mul_pos (hμ 0 1) (hμ 1 0)).ne',
      log_mul (hμ 0 0).ne' (hμ 1 1).ne', log_mul (hμ 0 1).ne' (hμ 1 0).ne', h, h, h, h]
    ring
  refine ⟨hlog, fun hr hc => ?_, fun hi => ?_⟩
  · have r0 := hr 0
    have r1 := hr 1
    have c0 := hc 0
    simp only [Fin.sum_univ_two] at r0 r1 c0
    rw [hlog]
    linarith
  · rw [hlog, hi 1 1 (Or.inl (by decide)), hi 0 1 (Or.inr (by decide)),
      hi 1 0 (Or.inl (by decide))]
    ring

end ProbabilityTheory

namespace PMF

/-- The odds ratio of the real masses of a binary joint distribution equals the ratio
of the two conditional odds of second-coordinate value `1` versus `0`, given the first
coordinate. For positive masses, the common conditioning mass cancels in each row. -/
theorem oddsRatio_eq (p : PMF (Fin 2 × Fin 2)) :
    ProbabilityTheory.oddsRatio (fun i j => (p (i, j)).toReal) =
      ((p (1, 1)).toReal / (p (1, 0)).toReal) /
        ((p (0, 1)).toReal / (p (0, 0)).toReal) := by
  simp only [ProbabilityTheory.oddsRatio, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end PMF
