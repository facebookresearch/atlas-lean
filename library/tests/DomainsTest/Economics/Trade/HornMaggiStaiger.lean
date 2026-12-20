/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Trade.HornMaggiStaiger
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Horn–Maggi–Staiger model

A linear–linear sector. Home and Foreign have the technology `f(L) = √(2L)`, so that at a positive
price `q` the supply is `q` and the profit `q²/2`; Home's utility is `αc - c²/2`, with demand
`α - p`, and Foreign's is `4c - c²/2`, with demand `4 - p`. The world price that clears the market
is `p* = (α + 4 - 2τ - s)/4`.

* Home's welfare and global welfare are concave in the policies, and with the state
  `(σ, γ, α) = (1, 1, 12)` almost surely, these give a model of the class.
* In that state, the noncooperative policies are the tariff `2` and the subsidy `0`, with the
  world price `3` and imports `2`: the tariff is the efficient tariff `γ = 1` plus the optimal
  tariff `p*/η* = 1`, where `η* = 3` is the elasticity of Foreign's export supply. The efficient
  policies `(1, 0)` are not noncooperative.
* The first-best agreement `{τ = γ, s = σ - γ}` costs `2c_s + 2c_p`, the source's Example 2
  `{τ = γ, s = 5}` costs `c_s + 2c_p` and its Example 1 `{τ = 3}` costs `c_p`; in the state
  `(1, 1, 12)`, Home's choice under the first-best agreement is the pair `(1, 0)` it prescribes.
* With no contracting costs, the first-best agreement, with Home choosing `(1, 0)`, is optimal (the
  source's Remark 1): global welfare is at most its value at the efficient policies `(1, 0)`.
-/

namespace DomainsTest.Economics.HornMaggiStaiger

open Domains.Economics.HornMaggiStaiger MeasureTheory Set

-- The technology `f(L) = √2 √L = √(2L)`.
noncomputable def tech (L : ℝ) : ℝ := Real.sqrt 2 * Real.sqrt L

theorem concaveOn_tech : ConcaveOn ℝ (Ici 0) tech := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := Real.strictConcaveOn_sqrt.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  simp only [tech]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)]

-- At a positive price `q`, the labor input `q²/2` maximizes the profit `q f(L) - L`, with output
-- `q` and profit `q²/2`.
theorem isProfitMax_tech {q : ℝ} (hq : 0 < q) : ∃ L, 0 ≤ L ∧ q = tech L ∧
    q ^ 2 / 2 = q * tech L - L ∧ ∀ L', 0 ≤ L' → q * tech L' - L' ≤ q ^ 2 / 2 := by
  have hout : tech (q ^ 2 / 2) = q := by
    rw [tech, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (q ^ 2 / 2) = q ^ 2 by ring,
      Real.sqrt_sq hq.le]
  refine ⟨q ^ 2 / 2, by positivity, hout.symm, by rw [hout]; ring, fun L' hL' => ?_⟩
  have hy : tech L' ^ 2 = 2 * L' := by
    rw [tech, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hL']
  nlinarith [sq_nonneg (q - tech L')]

-- The utility `ac - c²/2` is concave.
theorem concaveOn_quadUtility (a : ℝ) : ConcaveOn ℝ univ fun c : ℝ => a * c - c ^ 2 / 2 := by
  refine ⟨convex_univ, fun x _ y _ t u ht hu htu => ?_⟩
  obtain rfl : u = 1 - t := by linarith
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x - y))]

-- With the utility `ac - c²/2`, the demand `a - p` maximizes utility net of expenditure.
theorem isUtilityMax_quad (a p c : ℝ) :
    a * c - c ^ 2 / 2 - p * c ≤ a * (a - p) - (a - p) ^ 2 / 2 - p * (a - p) := by
  nlinarith [sq_nonneg (a - p - c)]

theorem monotoneOn_half_sq : MonotoneOn (fun q : ℝ => q ^ 2 / 2) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  simp only
  nlinarith

-- The linear–linear economy.
noncomputable def economy : Economy where
  technology := tech
  concaveOn_technology := concaveOn_tech
  supply q := q
  profit q := q ^ 2 / 2
  isProfitMax q hq := isProfitMax_tech hq
  monotoneOn_supply := fun _ _ _ _ h => h
  monotoneOn_profit := monotoneOn_half_sq
  foreignTechnology := tech
  concaveOn_foreignTechnology := concaveOn_tech
  foreignSupply q := q
  foreignProfit q := q ^ 2 / 2
  isProfitMax_foreign q hq := isProfitMax_tech hq
  monotoneOn_foreignSupply := fun _ _ _ _ h => h
  monotoneOn_foreignProfit := monotoneOn_half_sq
  utility α c := α * c - c ^ 2 / 2
  concaveOn_utility α := concaveOn_quadUtility α
  demand α p := α - p
  isUtilityMax α p _ c := isUtilityMax_quad α p c
  antitoneOn_demand α := fun _ _ _ _ h => by simp only; linarith
  foreignUtility c := 4 * c - c ^ 2 / 2
  concaveOn_foreignUtility := concaveOn_quadUtility 4
  foreignDemand p := 4 - p
  isUtilityMax_foreign p _ c := isUtilityMax_quad 4 p c
  antitoneOn_foreignDemand := fun _ _ _ _ h => by simp only; linarith
  worldPrice α τ s := (α + 4 - 2 * τ - s) / 4
  clears α τ s := by ring

theorem worldPrice_eq (α τ s : ℝ) : economy.worldPrice α τ s = (α + 4 - 2 * τ - s) / 4 := rfl

theorem imports_eq (α τ s : ℝ) : economy.imports α τ s = (α - 4 - 2 * τ - s) / 2 := by
  simp only [Economy.imports, Economy.consumerPrice, Economy.producerPrice, economy]
  ring

-- Home's welfare, in closed form.
theorem homeWelfare_eq (σ γ α τ s : ℝ) : economy.homeWelfare σ γ α τ s =
    (α - ((α + 4 - 2 * τ - s) / 4 + τ)) ^ 2 / 2 + ((α + 4 - 2 * τ - s) / 4 + τ + s) ^ 2 / 2 +
      τ * ((α - 4 - 2 * τ - s) / 2) - s * ((α + 4 - 2 * τ - s) / 4 + τ + s) +
      σ * ((α + 4 - 2 * τ - s) / 4 + τ + s) - γ * (α - ((α + 4 - 2 * τ - s) / 4 + τ)) := by
  simp only [Economy.homeWelfare, Economy.consumerSurplus, Economy.imports,
    Economy.consumerPrice, Economy.producerPrice, economy]
  ring

-- Global welfare, in closed form.
theorem globalWelfare_eq (σ γ α τ s : ℝ) : economy.globalWelfare σ γ α τ s =
    economy.homeWelfare σ γ α τ s + (4 - (α + 4 - 2 * τ - s) / 4) ^ 2 / 2 +
      ((α + 4 - 2 * τ - s) / 4) ^ 2 / 2 := by
  simp only [Economy.globalWelfare, Economy.foreignWelfare, Economy.foreignConsumerSurplus,
    economy]
  ring

theorem concaveOn_homeWelfare (σ γ α : ℝ) :
    ConcaveOn ℝ univ fun x : ℝ × ℝ => economy.homeWelfare σ γ α x.1 x.2 := by
  refine ⟨convex_univ, fun x _ y _ t u ht hu htu => ?_⟩
  obtain rfl : u = 1 - t := by linarith
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    homeWelfare_eq]
  nlinarith [mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x.1 - y.1 + (x.2 - y.2) / 2)),
    mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x.2 - y.2))]

theorem concaveOn_globalWelfare (σ γ α : ℝ) :
    ConcaveOn ℝ univ fun x : ℝ × ℝ => economy.globalWelfare σ γ α x.1 x.2 := by
  refine ⟨convex_univ, fun x _ y _ t u ht hu htu => ?_⟩
  obtain rfl : u = 1 - t := by linarith
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    globalWelfare_eq, homeWelfare_eq]
  nlinarith [mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x.1 - y.1 + (x.2 - y.2) / 2)),
    mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x.2 - y.2))]

-- The state `(σ, γ, α) = (1, 1, 12)`.
def state : ℝ × ℝ × ℝ := (1, 1, 12)

-- The model with the state `(1, 1, 12)` almost surely and the contracting costs `cs` and `cp`.
noncomputable def model (cs cp : ℝ) : Model where
  economy := economy
  concaveOn_homeWelfare σ γ α _ _ := concaveOn_homeWelfare σ γ α
  concaveOn_globalWelfare σ γ α _ _ := concaveOn_globalWelfare σ γ α
  stateDist := Measure.dirac state
  isProbabilityMeasure_stateDist := inferInstance
  ae_pos := by
    rw [ae_dirac_eq]
    simp [state]
  ae_naturalImporter := by
    rw [ae_dirac_eq]
    simp only [Filter.eventually_pure, state, imports_eq]
    norm_num
  stateCost := cs
  policyCost := cp

/-! ### Noncooperative policies -/

theorem isNoncooperative_two_zero : economy.IsNoncooperative 1 1 12 2 0 := by
  refine ⟨by rw [Economy.IsNonprohibitive, imports_eq]; norm_num, fun τ s _ => ?_⟩
  rw [homeWelfare_eq, homeWelfare_eq]
  nlinarith [sq_nonneg (τ - 2 + s / 2), sq_nonneg s]

theorem worldPrice_two_zero : economy.worldPrice 12 2 0 = 3 := by
  rw [worldPrice_eq]; norm_num

theorem imports_two_zero : economy.imports 12 2 0 = 2 := by
  rw [imports_eq]; norm_num

-- The efficient policies `(γ, σ - γ) = (1, 0)` are not noncooperative: the tariff `2` gives Home
-- more.
theorem not_isNoncooperative_one_zero : ¬ economy.IsNoncooperative 1 1 12 1 0 := by
  rintro ⟨-, h⟩
  have h2 := h 2 0 (by rw [Economy.IsNonprohibitive, imports_eq]; norm_num)
  rw [homeWelfare_eq, homeWelfare_eq] at h2
  norm_num at h2

/-! ### Agreements and their costs -/

-- The clause `τ = γ`.
def clauseGamma : Clause where
  vars := {StateVar.gamma}
  value x := x.2.1
  value_eq _ _ h := h StateVar.gamma (Finset.mem_singleton_self _)

-- The clause `s = σ - γ`.
def clauseSigmaSubGamma : Clause where
  vars := {StateVar.sigma, StateVar.gamma}
  value x := x.1 - x.2.1
  value_eq x y h := by
    have h1 : x.1 = y.1 := h StateVar.sigma (by simp)
    have h2 : x.2.1 = y.2.1 := h StateVar.gamma (by simp)
    simp only [h1, h2]

-- The rigid clause prescribing the value `v`.
def clauseConst (v : ℝ) : Clause where
  vars := ∅
  value _ := v
  value_eq _ _ _ := rfl

-- The first-best agreement `{τ = γ, s = σ - γ}`.
def firstBest : Agreement := ⟨some clauseGamma, some clauseSigmaSubGamma⟩

-- The source's Example 2, `{τ = γ, s = 5}`.
def example2 : Agreement := ⟨some clauseGamma, some (clauseConst 5)⟩

-- The source's Example 1, `{τ = 3}`.
def example1 : Agreement := ⟨some (clauseConst 3), none⟩

theorem cost_firstBest (cs cp : ℝ) : firstBest.cost cs cp = 2 * cs + 2 * cp := by
  have h : firstBest.stateVars = {StateVar.sigma, StateVar.gamma} := by decide
  rw [Agreement.cost, h]
  simp [Agreement.numPolicyVars, firstBest]
  ring

theorem cost_example2 (cs cp : ℝ) : example2.cost cs cp = cs + 2 * cp := by
  have h : example2.stateVars = {StateVar.gamma} := by decide
  rw [Agreement.cost, h]
  simp [Agreement.numPolicyVars, example2]
  ring

theorem cost_example1 (cs cp : ℝ) : example1.cost cs cp = cp := by
  have h : example1.stateVars = ∅ := by decide
  rw [Agreement.cost, h]
  simp [Agreement.numPolicyVars, example1]

-- In the state `(1, 1, 12)`, Home's choice under the first-best agreement is `(1, 0)`.
theorem isHomeChoice_firstBest (cs cp : ℝ) : (model cs cp).IsHomeChoice firstBest state 1 0 := by
  refine ⟨?_, ?_, fun τ s _ hA => ?_⟩
  · change economy.IsNonprohibitive 12 1 0
    rw [Economy.IsNonprohibitive, imports_eq]
    norm_num
  · refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · cases hc
      simp [clauseGamma, state]
    · cases hc
      simp [clauseSigmaSubGamma, state]
  · obtain ⟨hτ, hs⟩ := hA
    have hτ' : τ = 1 := by simpa [clauseGamma, state] using hτ clauseGamma rfl
    have hs' : s = 0 := by simpa [clauseSigmaSubGamma, state] using hs clauseSigmaSubGamma rfl
    subst hτ' hs'
    exact le_rfl

-- With no contracting costs, the first-best agreement, with Home choosing `(1, 0)`, is optimal (the
-- source's Remark 1).
theorem isOptimalAgreement_firstBest :
    (model 0 0).IsOptimalAgreement firstBest fun _ => (1, 0) := by
  refine ⟨?_, ?_, fun A' r' _ _ => ?_⟩
  · change ∀ᵐ x ∂Measure.dirac state, _
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 (isHomeChoice_firstBest 0 0)
  · change Integrable _ (Measure.dirac state)
    refine (integrable_const ((model 0 0).ruleWelfare (fun _ => (1, 0)) state)).congr ?_
    change (fun _ => _) =ᵐ[Measure.dirac state] _
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  · change (∫ x, (model 0 0).ruleWelfare r' x ∂Measure.dirac state) - A'.cost 0 0 ≤
      (∫ x, (model 0 0).ruleWelfare (fun _ => (1, 0)) x ∂Measure.dirac state) - firstBest.cost 0 0
    rw [integral_dirac, integral_dirac]
    simp only [Agreement.cost, zero_mul, add_zero, Model.ruleWelfare, model, state]
    rw [globalWelfare_eq, globalWelfare_eq, homeWelfare_eq, homeWelfare_eq]
    nlinarith [sq_nonneg ((r' (1, 1, 12)).1 - 1 + (r' (1, 1, 12)).2 / 2),
      sq_nonneg (r' (1, 1, 12)).2]

end DomainsTest.Economics.HornMaggiStaiger
