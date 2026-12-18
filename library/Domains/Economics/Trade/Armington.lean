/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Macro.NominalRealDeflator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Armington model and its welfare formula

In the Armington model, `n` countries each produce one good, differentiated by country of origin,
one-to-one from labor. Country `i` has labor endowment `Lᵢ > 0` and wage `wᵢ > 0`; delivering a unit
of its good to country `j` requires shipping `τᵢⱼ ≥ 1` units. With competitive pricing, its price
there is `wᵢ τᵢⱼ`. With Dixit–Stiglitz preferences of elasticity of substitution `σ > 1`, country
`j`'s price index is `Pⱼ = (∑ᵢ (wᵢ τᵢⱼ)^(1-σ))^(1/(1-σ))` and its imports from `i` are
`Xᵢⱼ = (wᵢ τᵢⱼ / Pⱼ)^(1-σ) Yⱼ`, where `Yⱼ = ∑ᵢ Xᵢⱼ` is its total expenditure; trade is balanced,
`Yⱼ = wⱼ Lⱼ`. The share of `j`'s expenditure on goods from `i` is `λᵢⱼ = Xᵢⱼ / Yⱼ`, and `j`'s real
income is `Wⱼ = Yⱼ / Pⱼ`. Between two states with the same `Lⱼ` and `τⱼⱼ`, the change in real income
is the change in the domestic expenditure share to the power `1/(1-σ)`.

## Main definitions

* `Domains.Economics.Trade.Armington.State`: a state of the Armington model.
* `Domains.Economics.Trade.Armington.State.expenditureShare`: the expenditure shares `λᵢⱼ`.
* `Domains.Economics.Trade.Armington.State.realIncome`: real income `Wⱼ`.

## Main results

* `Domains.Economics.Trade.Armington.State.realIncome_div_realIncome`: `Ŵⱼ = λ̂ⱼⱼ^(1/(1-σ))`.

## Implementation notes

The elasticity `σ` is a parameter of the type `State ι σ` of states, so that two states share it.
The condition `Yⱼ = ∑ᵢ Xᵢⱼ` follows from the formulas for `Pⱼ` and `Xᵢⱼ`, so `State` does not carry
it as a field: `State.sum_X_eq` proves it.

## References

* C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", American
  Economic Review 102 (2012), 94–130.
-/

@[expose] public section

open Finset

namespace Domains.Economics.Trade.Armington

/-- **Armington model.** The *Armington model* is a world economy with a finite set of countries
$i = 1, \dots, n$, each producing one good, differentiated by country of origin, one-to-one from
labor, with an elasticity of substitution $\sigma > 1$. Country $i$ has an inelastic labor supply
$L_i > 0$ and wage $w_i > 0$. Delivering one unit of country $i$'s good to country $j$ requires
shipping $\tau_{ij} \ge 1$ units (iceberg cost). With competitive pricing, its price in $j$ is
$w_i \tau_{ij}$. A representative agent in each country $j$ has Dixit–Stiglitz utility over the
$n$ goods, with elasticity of substitution $\sigma$; the price index of $j$ and the value of $j$'s
imports from $i$ are
$$P_j = \Bigl[\sum_{i=1}^n (w_i\tau_{ij})^{1-\sigma}\Bigr]^{1/(1-\sigma)}, \qquad
X_{ij} = \Bigl(\frac{w_i\tau_{ij}}{P_j}\Bigr)^{1-\sigma} Y_j,$$
where $Y_j = \sum_i X_{ij}$ is $j$'s total expenditure. Trade is balanced, $Y_j = w_j L_j$. A
*state* of the model is a family $(w_i, L_i, \tau_{ij}, Y_j, P_j, X_{ij})$ with these properties.

Source: introduced here, for the Armington model of C. Arkolakis, A. Costinot and
A. Rodríguez-Clare, "New trade models, same old gains?", American Economic Review 102 (2012),
94–130 (read in the published article as posted by A. Rodríguez-Clare), Section I, p. 98, the price
index (2), the imports (3) and the trade-balance condition, which is stated there as a model with a
representative agent of given Dixit–Stiglitz utility in each country, without states. -/
structure State (ι : Type*) [Fintype ι] (σ : ℝ) where
  one_lt_sigma : 1 < σ
  /-- The labor endowments $L_i$. -/
  L : ι → ℝ
  /-- The wages $w_i$. -/
  w : ι → ℝ
  /-- The trade cost $\tau_{ij}$ of delivering country $i$'s good to country $j$. -/
  τ : ι → ι → ℝ
  /-- The total expenditures $Y_j$. -/
  Y : ι → ℝ
  /-- The price indices $P_j$. -/
  P : ι → ℝ
  /-- The value $X_{ij}$ of country $j$'s imports from country $i$. -/
  X : ι → ι → ℝ
  L_pos : ∀ i, 0 < L i
  w_pos : ∀ i, 0 < w i
  one_le_τ : ∀ i j, 1 ≤ τ i j
  P_eq : ∀ j, P j = (∑ i, (w i * τ i j) ^ (1 - σ)) ^ (1 / (1 - σ))
  X_eq : ∀ i j, X i j = (w i * τ i j / P j) ^ (1 - σ) * Y j
  Y_eq : ∀ j, Y j = w j * L j

namespace State

variable {ι : Type*} [Fintype ι] {σ : ℝ} (s : State ι σ)

/-- **Expenditure shares in the Armington model.** In a state of the Armington model, the share of
country $j$'s total expenditure $Y_j$ devoted to goods from country $i$ is
$\lambda_{ij} = X_{ij} / Y_j$, where $X_{ij}$ is the value of $j$'s imports from $i$.

Source: C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?",
American Economic Review 102 (2012), 94–130 (read in the published article as posted by
A. Rodríguez-Clare), Section I, p. 99. -/
noncomputable def expenditureShare (i j : ι) : ℝ := s.X i j / s.Y j

/-- **Real income in the Armington model.** In a state of the Armington model, the real income of
country $j$ is $W_j = Y_j / P_j$, its total expenditure divided by its price index.

Source: C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?",
American Economic Review 102 (2012), 94–130 (read in the published article as posted by
A. Rodríguez-Clare), Section I, p. 98. -/
noncomputable def realIncome (j : ι) : ℝ :=
  MathlibExt.Economics.Macro.NominalRealDeflator.realValue (s.Y j) (s.P j)

-- The total expenditure of every country is positive.
theorem Y_pos (j : ι) : 0 < s.Y j := by
  rw [s.Y_eq]
  exact mul_pos (s.w_pos j) (s.L_pos j)

-- The price index of every country is positive.
theorem P_pos (j : ι) : 0 < s.P j := by
  rw [s.P_eq]
  refine Real.rpow_pos_of_pos (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos ?_ _)
    ⟨j, mem_univ j⟩) _
  exact mul_pos (s.w_pos i) (zero_lt_one.trans_le (s.one_le_τ i j))

-- Total expenditure is the sum of the imports: `Yⱼ = ∑ᵢ Xᵢⱼ`.
theorem sum_X_eq (j : ι) : ∑ i, s.X i j = s.Y j := by
  have hσ : 1 - σ ≠ 0 := by linarith [s.one_lt_sigma]
  have hP := s.P_pos j
  have hsum : 0 < ∑ i, (s.w i * s.τ i j) ^ (1 - σ) :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos
      (mul_pos (s.w_pos i) (zero_lt_one.trans_le (s.one_le_τ i j))) _) ⟨j, mem_univ j⟩
  have hPσ : s.P j ^ (1 - σ) = ∑ i, (s.w i * s.τ i j) ^ (1 - σ) := by
    rw [s.P_eq, ← Real.rpow_mul hsum.le, one_div, inv_mul_cancel₀ hσ, Real.rpow_one]
  calc ∑ i, s.X i j = ∑ i, (s.w i * s.τ i j) ^ (1 - σ) * (s.P j ^ (1 - σ))⁻¹ * s.Y j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [s.X_eq, Real.div_rpow (mul_pos (s.w_pos i)
          (zero_lt_one.trans_le (s.one_le_τ i j))).le hP.le, div_eq_mul_inv]
    _ = (∑ i, (s.w i * s.τ i j) ^ (1 - σ)) * (s.P j ^ (1 - σ))⁻¹ * s.Y j := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = s.Y j := by rw [← hPσ, mul_inv_cancel₀ (Real.rpow_pos_of_pos hP _).ne', one_mul]

-- The domestic expenditure share to the power `1/(1-σ)` is `wⱼ τⱼⱼ / Pⱼ`.
theorem expenditureShare_self_rpow (j : ι) :
    s.expenditureShare j j ^ (1 / (1 - σ)) = s.w j * s.τ j j / s.P j := by
  have hσ : 1 - σ ≠ 0 := by linarith [s.one_lt_sigma]
  have hb : 0 < s.w j * s.τ j j / s.P j :=
    div_pos (mul_pos (s.w_pos j) (zero_lt_one.trans_le (s.one_le_τ j j))) (s.P_pos j)
  rw [expenditureShare, s.X_eq, mul_div_assoc, div_self (s.Y_pos j).ne', mul_one,
    ← Real.rpow_mul hb.le, one_div, mul_inv_cancel₀ hσ, Real.rpow_one]

-- Real income is `Wⱼ = (Lⱼ / τⱼⱼ) λⱼⱼ^(1/(1-σ))`.
theorem realIncome_eq (j : ι) :
    s.realIncome j = s.L j / s.τ j j * s.expenditureShare j j ^ (1 / (1 - σ)) := by
  have hτ : s.τ j j ≠ 0 := (zero_lt_one.trans_le (s.one_le_τ j j)).ne'
  rw [s.expenditureShare_self_rpow, realIncome,
    MathlibExt.Economics.Macro.NominalRealDeflator.realValue, s.Y_eq]
  field_simp

/-- **Welfare and the domestic share in the Armington model.** In the Armington model with
elasticity of substitution $\sigma > 1$, consider two states with the same labor endowment $L_j$ and
the same domestic trade cost $\tau_{jj}$ of country $j$, and write $\hat v = v'/v$ for the change in
a variable $v$ from the first state to the second. Then
$$\hat W_j = \hat\lambda_{jj}^{1/(1-\sigma)}:$$
the change in real income is determined by the change in the domestic expenditure share, with
exponent $1/\varepsilon$ for the trade elasticity $\varepsilon = 1 - \sigma$.

Source's version: the source states $\hat W_j = \hat\lambda_{jj}^{1/(1-\sigma)}$ for a foreign shock
in country $j$, which changes labor endowments and trade costs around the world but leaves $L_j$
and $\tau_{jj}$ unchanged, between the equilibria before and after the shock, with labor in
country $j$ as the numeraire.

Source: derived here, for the welfare formula of C. Arkolakis, A. Costinot and A. Rodríguez-Clare,
"New trade models, same old gains?", American Economic Review 102 (2012), 94–130 (read in the
published article as posted by A. Rodríguez-Clare), Section I, equation (6) (p. 99), with
equations (4) and (5), which is stated there for a foreign shock between two equilibria, with
labor in country $j$ as the numeraire. -/
theorem realIncome_div_realIncome (s s' : State ι σ) (j : ι) (hL : s'.L j = s.L j)
    (hτ : s'.τ j j = s.τ j j) :
    s'.realIncome j / s.realIncome j =
      (s'.expenditureShare j j / s.expenditureShare j j) ^ (1 / (1 - σ)) := by
  have hpos : ∀ t : State ι σ, 0 < t.expenditureShare j j := fun t =>
    div_pos (by rw [t.X_eq]; exact mul_pos (Real.rpow_pos_of_pos (div_pos (mul_pos (t.w_pos j)
      (zero_lt_one.trans_le (t.one_le_τ j j))) (t.P_pos j)) _) (t.Y_pos j)) (t.Y_pos j)
  have hc : 0 < s.L j / s.τ j j := div_pos (s.L_pos j) (zero_lt_one.trans_le (s.one_le_τ j j))
  rw [s.realIncome_eq, s'.realIncome_eq, hL, hτ,
    Real.div_rpow (hpos s').le (hpos s).le, mul_div_mul_left _ _ hc.ne']

end State

end Domains.Economics.Trade.Armington
