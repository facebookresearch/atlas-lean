/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.InputOutput.CobbDouglasEconomy
public import Domains.Economics.InputOutput.MacroeconomicTailRisk
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Aggregate output and the influence vector in a Cobb–Douglas economy
-/

namespace Domains.Economics.InputOutput.CobbDouglasEconomy.Economy

open Finset Matrix Real Filter MathlibExt.Economics.Producer
open scoped Topology

variable {ι : Type*} [Fintype ι] {E : Economy ι}
  {ε p c l x : ι → ℝ} {X : Matrix ι ι ℝ} {h : ℝ}

-- Scaling one factor by a positive number preserves feasibility, even at a zero input.
private theorem cost_share (R cost w : ℝ)
    (h : ∀ t : ℝ, 0 < t → R * t ^ w - cost * t ≤ R - cost) : cost = w * R := by
  have hm : IsLocalMax (fun t : ℝ => R * t ^ w - cost * t) 1 := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    simpa using h t ht
  have hd := ((Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := w)
    (Or.inl one_ne_zero)).const_mul R).sub ((hasDerivAt_id' (1 : ℝ)).const_mul cost)
  have he := hm.hasDerivAt_eq_zero hd
  simp only [one_rpow, mul_one] at he
  linarith

private theorem factor_shares (eqm : E.IsCompetitiveEquilibrium ε p h c l x X) (i : ι) :
    h * l i = E.α * (p i * x i) ∧
    ∀ j, p j * X i j = (1 - E.α) * E.W i j * (p i * x i) := by
  classical
  obtain ⟨⟨hl, hy, opt⟩, hx⟩ := eqm.2.1 i
  constructor
  · apply cost_share
    intro t ht
    have ho := opt (t * l i) (X i) (mul_nonneg ht.le hl) hy
    have he : E.output ε i (t * l i) (X i) = t ^ E.α * x i := by
      rw [hx, output, output, mul_rpow ht.le hl]
      ring
    rw [profit, profit, he, ← hx] at ho
    linarith
  intro j
  apply cost_share
  intro t ht
  let y (k : ι) := if j = k then t * X i k else X i k
  have hn (k) : 0 ≤ y k := by
    unfold y
    split
    · exact mul_nonneg ht.le (hy k)
    · exact hy k
  have he : E.output ε i (l i) y = t ^ ((1 - E.α) * E.W i j) * x i := by
    have hf (k) : y k ^ ((1 - E.α) * E.W i k) =
        (if j = k then t ^ ((1 - E.α) * E.W i k) else 1) * X i k ^ ((1 - E.α) * E.W i k) := by
      unfold y
      split
      · exact mul_rpow ht.le (hy k)
      · rw [one_mul]
    rw [hx, output, output, prod_congr rfl (fun k _ => hf k), prod_mul_distrib]
    simp only [prod_ite_eq, mem_univ, ite_true]
    ring
  have hc : ∑ k, p k * y k = (t - 1) * (p j * X i j) + ∑ k, p k * X i k := by
    have hf (k) : p k * y k =
        (if j = k then (t - 1) * (p k * X i k) else 0) + p k * X i k := by
      unfold y
      split <;> ring
    rw [sum_congr rfl (fun k _ => hf k), sum_add_distrib]
    simp
  have ho := opt (l i) y hl hn
  rw [profit, profit, hc, he, ← hx] at ho
  linarith

private theorem zero_profits (eqm : E.IsCompetitiveEquilibrium ε p h c l x X) (i : ι) :
    E.profit ε p h i (l i) (X i) = 0 :=
  E.profit_eq_zero_of_isProfitMaximizing (eqm.2.1 i).1

variable [Nonempty ι]

private theorem weights_sum :
    ∑ _i : ι, (1 / (Fintype.card ι : ℝ)) = 1 := by
  simp [nsmul_eq_mul, Fintype.card_ne_zero]

-- Apply weighted AM-GM to expenditures. The equal-spending bundle attains the
-- budget bound, so optimality forces equality even without assuming interiority.
private theorem spending (eqm : E.IsCompetitiveEquilibrium ε p h c l x X)
    (hp : ∀ i, 0 < p i) (hh : 0 < h) (i : ι) :
    p i * c i = h / Fintype.card ι := by
  let n := (Fintype.card ι : ℝ)
  have hn : 0 < n := by unfold n; positivity
  let d (j : ι) := h / n / p j
  have hd (j) : p j * d j = h / n := mul_div_cancel₀ _ (hp j).ne'
  have hd0 (j) : 0 ≤ d j := div_nonneg (div_nonneg hh.le hn.le) (hp j).le
  have hd1 : p ⬝ᵥ d = h := by
    simp only [dotProduct, hd, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn.ne'
  have hc := eqm.1
  simp only [zero_profits eqm, sum_const_zero, add_zero] at hc
  have hc0 : ∀ j, 0 ≤ c j := hc.1.1
  have opt := hc.2 d ⟨hd0, hd1.le⟩
  let w (_ : ι) := 1 / n
  have hw : ∑ j, w j = 1 := weights_sum
  have hw0 (j) (_ : j ∈ univ) : 0 < w j := one_div_pos.mpr hn
  have hgeom (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j) :
      ∏ j, (p j * b j) ^ w j = (∏ j, p j ^ w j) * (E.utility b / E.A) := by
    rw [prod_congr rfl fun j _ => mul_rpow (hp j).le (hb j), prod_mul_distrib,
      utility, cobbDouglas, mul_div_cancel_left₀ _ E.A_pos.ne']
  let z (j : ι) := p j * c j
  have hz (j) (_ : j ∈ univ) : 0 ≤ z j := mul_nonneg (hp j).le (hc0 j)
  have hlow : h / n ≤ ∏ j, z j ^ w j := by
    have hdg := hgeom d hd0
    simp only [hd, ← rpow_sum_of_pos (div_pos hh hn), hw, rpow_one] at hdg
    unfold z
    rw [hdg, hgeom c hc0]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right opt E.A_pos.le)
      (prod_nonneg fun j _ => rpow_nonneg (hp j).le _)
  have hu : ∑ j, w j * z j ≤ h / n := by
    unfold w
    rw [← mul_sum, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hc.1.2 hn.le
  have ha := Real.geom_mean_le_arith_mean_weighted univ w z (fun j hj => (hw0 j hj).le) hw hz
  have he := ha.antisymm (hu.trans hlow)
  exact ((Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' univ w z hw0 hw hz).mp
    he i (mem_univ i)).trans (hu.antisymm (hlow.trans ha))

omit [Nonempty ι] in
private theorem total_sales (eqm : E.IsCompetitiveEquilibrium ε p h c l x X) :
    E.α * ∑ i, p i * x i = h := by
  rw [mul_sum, sum_congr rfl fun i _ => (factor_shares eqm i).1.symm, ← mul_sum,
    eqm.2.2.2, mul_one]

variable [DecidableEq ι]

private theorem sales (eqm : E.IsCompetitiveEquilibrium ε p h c l x X)
    (hp : ∀ i, 0 < p i) (hh : 0 < h) :
    (∀ i, E.influenceVector i = p i * x i / ∑ j, p j * x j) ∧
    ∑ i, E.influenceVector i = 1 ∧
    ∀ i, E.influenceVector i = E.α / Fintype.card ι +
      (1 - E.α) * ∑ j, E.W j i * E.influenceVector j := by
  let R (i) := p i * x i
  let S := ∑ i, R i
  have he : E.α * S = h := total_sales eqm
  have hn : S ≠ 0 := right_ne_zero_of_mul (he.symm ▸ hh.ne')
  let v (i) := R i / S
  have bal (i) : v i = E.α / Fintype.card ι + (1 - E.α) * ∑ j, E.W j i * v j := by
    have hg : R i = h / Fintype.card ι + ∑ j, (1 - E.α) * E.W j i * R j := by
      calc
        _ = p i * (c i + ∑ j, X j i) := by rw [eqm.2.2.1 i]
        _ = _ := by
          rw [mul_add, spending eqm hp hh, mul_sum]
          exact congrArg (_ + ·) (sum_congr rfl fun j _ => (factor_shares eqm j).2 i)
    change R i / S = _
    rw [hg, ← he, add_div, sum_div]
    congr 1
    · rw [div_right_comm, mul_div_cancel_right₀ _ hn]
    · rw [mul_sum]
      apply sum_congr rfl
      intro j _
      unfold v
      ring
  let B := 1 - (1 - E.α) • E.Wᵀ
  have hv : B *ᵥ v = (E.α / Fintype.card ι) • (fun _ => (1 : ℝ)) := by
    rw [show B = 1 - (1 - E.α) • E.Wᵀ from rfl, sub_mulVec, one_mulVec, smul_mulVec]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, mulVec, dotProduct,
      transpose_apply]
    exact sub_eq_of_eq_add (bal i)
  have hu := (Matrix.isUnit_iff_isUnit_det B).mp E.isUnit_one_sub_smul_transpose
  have hv' : E.influenceVector = v := by
    have ht := congrArg (fun w => B⁻¹ *ᵥ w) hv
    change B⁻¹ *ᵥ (B *ᵥ v) = B⁻¹ *ᵥ _ at ht
    rw [mulVec_mulVec, nonsing_inv_mul B hu, one_mulVec, Matrix.mulVec_smul] at ht
    exact ht.symm
  rw [hv']
  refine ⟨fun _ => rfl, ?_, bal⟩
  unfold v
  rw [← sum_div]
  exact div_self hn

/-- The constant $κ$ in the log wage identity. Its weighted sum includes exactly
the positive input shares.

Source: [D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, *The network origins
of aggregate fluctuations* (§2, equations (1)–(5), §3, Theorem 2, and Appendix A,
before normalization (12))][acemoglu2012network] (not read; unverified) -/
@[expose] public noncomputable def aggregateOffset (E : Economy ι) : ℝ :=
  (E.α * log E.α + (1 - E.α) * log (1 - E.α)) / E.α +
    (1 - E.α) / E.α * ∑ i, ∑ j with 0 < E.W i j,
      E.influenceVector i * E.W i j * log (E.W i j)

omit [Nonempty ι] in
/-- Economies on the same sectors with equal labor shares and input matrices
have equal constants in the log wage identity. -/
public theorem aggregateOffset_eq {E' : Economy ι} (ha : E.α = E'.α) (hw : E.W = E'.W) :
    E.aggregateOffset = E'.aggregateOffset := by
  simp only [aggregateOffset, influenceVector, ha, hw]

omit [Nonempty ι] [DecidableEq ι] in
private theorem sector_price (eqm : E.IsCompetitiveEquilibrium ε p h c l x X)
    (hp : ∀ i, 0 < p i) (hh : 0 < h) (hx : ∀ i, 0 < x i) (i : ι) :
    log (p i) - (1 - E.α) * ∑ j, E.W i j * log (p j) =
      E.α * (log h - ε i) - (E.α * log E.α + (1 - E.α) * log (1 - E.α)) -
        (1 - E.α) * ∑ j, E.W i j * log (E.W i j) := by
  let R := p i * x i
  let γ := 1 - E.α
  have hγ : 0 < γ := sub_pos.mpr E.α_lt_one
  have hR : 0 < R := mul_pos (hp i) (hx i)
  have ha := E.α_pos
  obtain ⟨hl, hy⟩ := factor_shares eqm i
  have hlp : 0 < l i := pos_of_mul_pos_right (hl.symm ▸ mul_pos ha hR) hh.le
  have ll : log (l i) = log E.α + log R - log h := by
    rw [eq_div_iff hh.ne' |>.mpr (show l i * h = E.α * R by rw [mul_comm, hl]),
      log_div (mul_pos ha hR).ne' hh.ne', log_mul ha.ne' hR.ne']
  have input (j : ι) : (X i j ^ (γ * E.W i j) : ℝ) ≠ 0 ∧
      log (X i j ^ (γ * E.W i j)) =
        γ * (E.W i j * (log γ + log R) + E.W i j * log (E.W i j) -
          E.W i j * log (p j)) := by
    rcases (E.W_nonneg i j).eq_or_lt with hw | hw
    · simp [← hw]
    have hf := mul_pos (mul_pos hγ hw) hR
    have hi : 0 < X i j := pos_of_mul_pos_right (by rw [hy]; exact hf) (hp j).le
    refine ⟨(rpow_pos_of_pos hi _).ne', ?_⟩
    have lh := congrArg log (hy j)
    change log (p j * X i j) = log (γ * E.W i j * R) at lh
    rw [log_mul (hp j).ne' hi.ne', log_mul (mul_pos hγ hw).ne' hR.ne',
      log_mul hγ.ne' hw.ne'] at lh
    rw [log_rpow hi]
    linear_combination γ * E.W i j * lh
  have hprod : (∏ j, X i j ^ (γ * E.W i j) : ℝ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => (input j).1
  have hs := congrArg log (eqm.2.1 i).2
  change log (x i) = log (exp (ε i) ^ E.α * l i ^ E.α * ∏ j, X i j ^ (γ * E.W i j)) at hs
  have hz := rpow_pos_of_pos (exp_pos (ε i)) E.α
  have hl' := rpow_pos_of_pos hlp E.α
  rw [log_mul (mul_pos hz hl').ne' hprod, log_mul hz.ne' hl'.ne', log_rpow (exp_pos _),
    log_exp, log_rpow hlp, ll, log_prod (fun j _ => (input j).1),
    sum_congr rfl (fun j _ => (input j).2), ← mul_sum, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, E.rowSum_eq_one, one_mul] at hs
  unfold R γ at hs
  rw [log_mul (hp i).ne' (hx i).ne'] at hs
  linarith only [hs]

-- The transpose system cancels the intermediate prices upon summation.
private theorem weighted_prices (eqm : E.IsCompetitiveEquilibrium ε p h c l x X)
    (hp : ∀ i, 0 < p i) (hh : 0 < h) (hx : ∀ i, 0 < x i) :
    log h - (∑ j, log (p j)) / Fintype.card ι =
      E.influenceVector ⬝ᵥ ε + E.aggregateOffset := by
  let v := E.influenceVector
  let a := E.α
  let g := 1 - a
  let B := a * log a + g * log g
  let U (i) := ∑ j, E.W i j * log (p j)
  let V (i) := ∑ j, E.W i j * log (E.W i j)
  let n := (Fintype.card ι : ℝ)
  obtain ⟨_, hsum, hb⟩ := sales eqm hp hh
  have hs : ∑ i, v i = 1 := hsum
  have paid : ∑ i, v i * log (p i) =
      a / n * ∑ j, log (p j) + g * ∑ i, v i * U i := by
    calc
      _ = ∑ j, (a / n * log (p j) + g * ∑ i, v i * (E.W i j * log (p j))) := by
        apply sum_congr rfl
        intro j _
        change E.influenceVector j * _ = _
        rw [hb j, add_mul, mul_assoc, sum_mul]
        congr 2
        apply sum_congr rfl
        intro i _
        unfold v
        ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm (s := univ) (t := univ)]
        simp only [U, mul_sum]
  have hw : (∑ i, v i * log (p i)) - g * ∑ i, v i * U i =
      a * (log h - v ⬝ᵥ ε) - B - g * ∑ i, v i * V i := by
    have hw' (i) : v i * log (p i) - g * (v i * U i) =
        a * (v i * log h - v i * ε i) - v i * B - g * (v i * V i) := by
      have e : log (p i) - g * U i = a * (log h - ε i) - B - g * V i :=
        sector_price eqm hp hh hx i
      linear_combination v i * e
    have hw'' := sum_congr (s₁ := univ) rfl (fun i _ => hw' i)
    simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, hs, one_mul] at hw''
    exact hw''
  have ho : E.aggregateOffset = B / a + g / a * ∑ i, v i * V i := by
    unfold aggregateOffset
    congr 2
    apply sum_congr rfl
    intro i _
    rw [sum_filter, show V i = _ from rfl, mul_sum]
    apply sum_congr rfl
    intro j _
    rcases (E.W_nonneg i j).eq_or_lt with h | h
    · simp [← h]
    · rw [ite_eq_left h, mul_assoc]
  change log h - _ / n = v ⬝ᵥ ε + E.aggregateOffset
  rw [ho]
  apply mul_left_cancel₀ (show a ≠ 0 from E.α_pos.ne')
  rw [mul_add, mul_add, mul_div_cancel₀ _ (show a ≠ 0 from E.α_pos.ne'),
    ← mul_assoc a (g / a), mul_div_cancel₀ _ (show a ≠ 0 from E.α_pos.ne')]
  rw [div_mul_eq_mul_div] at paid
  rw [mul_sub, ← mul_div_assoc]
  linarith only [paid, hw]

/-- The household price index is the Cobb–Douglas cost of one unit of utility,
using the same equal weights as `utility`. -/
public noncomputable abbrev unitExpenditureIndex (E : Economy ι) (p : ι → ℝ) : ℝ :=
  cobbDouglasCost E.A (fun _ => 1 / (Fintype.card ι : ℝ)) p 1

omit [DecidableEq ι] in
/-- For a nonempty set of sectors and positive prices, `isLeast_cobbDouglasCost`
identifies the index with minimum spending for utility at least one.
It equals `Economics.Consumer.expenditure` at that utility target. The index
is positive and its log is the mean log price plus $\log n - \log A$. -/
public theorem unitExpenditureIndex_spec (E : Economy ι) (hp : ∀ i, 0 < p i) :
    IsLeast {r | ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ 1 ≤ E.utility b ∧ r = p ⬝ᵥ b}
      (E.unitExpenditureIndex p) ∧
    E.unitExpenditureIndex p = Economics.Consumer.expenditure E.utility {b | ∀ i, 0 ≤ b i} p 1 ∧
    0 < E.unitExpenditureIndex p ∧
    log (E.unitExpenditureIndex p) =
      log (Fintype.card ι) - log E.A + (∑ i, log (p i)) / Fintype.card ι := by
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  let w (_ : ι) := 1 / (Fintype.card ι : ℝ)
  have hw (i) : 0 < w i := one_div_pos.mpr hn
  have hm : ∑ i, w i = 1 := weights_sum
  have hf (i) := rpow_pos_of_pos (div_pos (hp i) (hw i)) (w i)
  have hprod := prod_pos (s := univ) fun i _ => hf i
  have hA := div_pos one_pos E.A_pos
  have least := isLeast_cobbDouglasCost E.A_pos hw hm hp zero_le_one
  refine ⟨least, ?_, mul_pos hA hprod, ?_⟩
  · obtain ⟨b, hb, hu, hcost⟩ := least.1
    refine hcost.trans (MathlibExt.Economics.ExpenditureFunction.expenditure_eq_of_minimizer
      (x := b) hb hu ?_).symm
    intro y hy hyu
    rw [← hcost]
    exact least.2 ⟨y, hy, hyu, rfl⟩
  have expand (i) : log ((p i / w i) ^ w i) =
      w i * log (p i) + w i * log (Fintype.card ι) := by
    rw [log_rpow (div_pos (hp i) (hw i)), log_div (hp i).ne' (hw i).ne']
    unfold w
    rw [log_div one_ne_zero hn.ne', log_one]
    ring
  have mean : ∑ i, w i * log (p i) = (∑ i, log (p i)) / Fintype.card ι := by
    unfold w
    rw [← mul_sum, one_div, inv_mul_eq_div]
  change log (1 / E.A * ∏ i, (p i / w i) ^ w i) = _
  rw [log_mul hA.ne' hprod.ne', log_div one_ne_zero E.A_pos.ne', log_one,
    log_prod (fun i _ => (hf i).ne'), sum_congr rfl fun i _ => expand i,
    sum_add_distrib, mean, ← sum_mul, hm]
  ring

omit [DecidableEq ι] in
private theorem utility_mul_index (eqm : E.IsCompetitiveEquilibrium ε p h c l x X)
    (hp : ∀ i, 0 < p i) (hh : 0 < h) : E.utility c * E.unitExpenditureIndex p = h := by
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  let w (_ : ι) := 1 / (Fintype.card ι : ℝ)
  have hm : ∑ i, w i = 1 := weights_sum
  have fac (i) : c i ^ w i * (p i / w i) ^ w i = h ^ w i := by
    have hw : 0 < w i := one_div_pos.mpr hn
    rw [← mul_rpow (eqm.1.1.1 i) (div_pos (hp i) hw).le, ← mul_div_assoc, mul_comm (c i),
      spending eqm hp hh]
    unfold w
    rw [div_div_div_cancel_right₀ hn.ne', div_one]
  change E.A * (∏ i, c i ^ w i) * (1 / E.A * ∏ i, (p i / w i) ^ w i) = h
  rw [mul_mul_mul_comm, mul_one_div_cancel E.A_pos.ne', one_mul, ← prod_mul_distrib,
    prod_congr rfl fun i _ => fac i, ← rpow_sum_of_pos hh, hm, rpow_one]

open Domains.Economics.InputOutput.MacroeconomicTailRisk.Economy (valueAdded)

omit [Nonempty ι] [DecidableEq ι] in
private theorem net_sales (eqm : E.IsCompetitiveEquilibrium ε p h c l x X) :
    valueAdded p x X = h := by
  have he (i) : p i * x i - ∑ j, p j * X i j = h * l i := by
    have hz := zero_profits eqm i
    rw [profit, ← (eqm.2.1 i).2] at hz
    linarith
  rw [valueAdded, sum_congr rfl fun i _ => he i, ← mul_sum, eqm.2.2.2, mul_one]

omit [Nonempty ι] in
/-- At a competitive equilibrium with positive prices, wage and outputs, the
log wage less the mean log price equals the influence-weighted shock plus
`aggregateOffset`. The influence weights are the sector sales shares and sum
to one. Value added equals the wage, and real value added equals utility.
If log prices sum to zero, the log wage less the offset is the weighted shock.

Writing $κ$ for the offset, the choice $\log A = \log n - κ$ makes log real
value added and log utility equal the weighted shock. If the unit expenditure
index is one, log nominal value added has the same value. The condition on $A$
is derived here to implement the normalization attributed to the source.

Source: [D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, *The network origins
of aggregate fluctuations* (§2, equations (1)–(5), §3, Theorem 2, and Appendix A,
before normalization (12))][acemoglu2012network] (not read; unverified) -/
public theorem influenceWeightedOutput (eqm : E.IsCompetitiveEquilibrium ε p h c l x X)
    (hp : ∀ i, 0 < p i) (hh : 0 < h) (hx : ∀ i, 0 < x i) :
    log h - (∑ j, log (p j)) / Fintype.card ι = E.influenceVector ⬝ᵥ ε + E.aggregateOffset ∧
    (∀ i, E.influenceVector i = p i * x i / ∑ j, p j * x j) ∧
    ∑ i, E.influenceVector i = 1 ∧
    valueAdded p x X = h ∧
    E.utility c = valueAdded p x X / E.unitExpenditureIndex p ∧
    ((∑ i, log (p i)) = 0 → log h - E.aggregateOffset = E.influenceVector ⬝ᵥ ε) ∧
    (log E.A = log (Fintype.card ι) - E.aggregateOffset →
      log (valueAdded p x X / E.unitExpenditureIndex p) = E.influenceVector ⬝ᵥ ε ∧
      log (E.utility c) = E.influenceVector ⬝ᵥ ε ∧
      (E.unitExpenditureIndex p = 1 → log (valueAdded p x X) = E.influenceVector ⬝ᵥ ε)) := by
  let sectors : Nonempty ι := by
    obtain ⟨i, _, _⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ i, l i ≠ 0 by rw [eqm.2.2.2]; exact one_ne_zero)
    exact ⟨i⟩
  obtain ⟨_, _, hP, hlog⟩ := E.unitExpenditureIndex_spec hp
  have wage := weighted_prices eqm hp hh hx
  obtain ⟨shares, total, _⟩ := sales eqm hp hh
  have va := net_sales eqm
  have realVA : E.utility c = valueAdded p x X / E.unitExpenditureIndex p :=
    (eq_div_iff hP.ne').mpr ((utility_mul_index eqm hp hh).trans va.symm)
  refine ⟨wage, shares, total, va, realVA, ?_, fun hA => ?_⟩
  · intro hsum
    rw [hsum, zero_div, sub_zero] at wage
    exact sub_eq_of_eq_add wage
  have out : log (valueAdded p x X / E.unitExpenditureIndex p) = E.influenceVector ⬝ᵥ ε := by
    rw [va, log_div hh.ne' hP.ne', hlog, hA]
    linarith only [wage]
  refine ⟨out, by rw [realVA, out], fun hunit => ?_⟩
  rwa [hunit, div_one] at out

end Domains.Economics.InputOutput.CobbDouglasEconomy.Economy
