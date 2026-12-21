/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.BinomialCollateralStatePrices

/-!
# Tests for the state prices of a binomial collateral equilibrium

In an economy with one investor, terminal states `true` (up) and `false` (down) with dividends
$2$ and $1$, and a single debt contract promising $1$, the max min contract is $1$. An asset price
$3/2$ and a contract price $4/5$ have the unique state prices $a = 7/10$ and $b = 1/10$. Holding
one unit of the asset and selling the contract is a collateralized portfolio, so its payoff lies
in the payoff cone, and the payoff $(1, 0)$ lies in the cone spanned by $(d_U - j^*, 0)$ and
$(j^*, j^*)$.
-/

open WantedExt.Economics.TwoPeriodCollateralEconomyWanted
open Domains.Economics.BinomialCollateralStatePrices

/-- One investor, dividends $2$ (up) and $1$ (down), and the single contract promising $1$. -/
private noncomputable def economy₁ : DebtEconomyData Unit Bool where
  dividend := fun s => if s then 2 else 1
  utility := fun _ c => c
  discount := fun _ => 1
  probability := fun _ _ => 1 / 2
  endowment := fun _ _ => 1
  initialAsset := fun _ => 1
  contracts := {1}

private theorem nondegenerate₁ : IsNondegenerateBinomial economy₁.dividend (Equiv.refl Bool) := by
  norm_num [IsNondegenerateBinomial, economy₁]

private theorem maxMinDebt₁ : maxMinDebt economy₁.dividend (Equiv.refl Bool) = 1 := by
  norm_num [maxMinDebt, economy₁]

private theorem mem₁ : maxMinDebt economy₁.dividend (Equiv.refl Bool) ∈ economy₁.contracts := by
  rw [maxMinDebt₁]
  exact Set.mem_singleton 1

-- Any state prices of the asset price `3/2` and the contract price `4/5` are `7/10` and `1/10`.
example {a b : ℝ} (h1 : (3 / 2 : ℝ) = a * economy₁.dividend true + b * economy₁.dividend false)
    (h2 : (4 / 5 : ℝ) = (a + b) * maxMinDebt economy₁.dividend (Equiv.refl Bool)) :
    (a, b) = (7 / 10, 1 / 10) :=
  (existsUnique_statePrices nondegenerate₁ mem₁ (3 / 2) (fun _ => 4 / 5)).unique ⟨h1, h2⟩
    ⟨by norm_num [economy₁], by rw [maxMinDebt₁]; norm_num⟩

-- Holding one unit of the asset and selling the contract has a payoff in the cone.
example : payoff economy₁.dividend 1 (fun _ : ({1} : Set ℝ) => (1 : ℝ)) false ≤
      payoff economy₁.dividend 1 (fun _ : ({1} : Set ℝ) => (1 : ℝ)) true ∧
    0 ≤ payoff economy₁.dividend 1 (fun _ : ({1} : Set ℝ) => (1 : ℝ)) false := by
  have hJ : ∀ j ∈ ({1} : Set ℝ), (0 : ℝ) < j := fun j hj => by
    rw [Set.mem_singleton_iff.1 hj]; exact one_pos
  refine payoff_cone (e := Equiv.refl Bool) nondegenerate₁ hJ (fun _ => Summable.of_finite) ?_
  rw [isCollateralized_iff, tsum_fintype, Fintype.sum_unique]
  exact ⟨Summable.of_finite, by norm_num⟩

-- The payoff `(1, 0)` lies in the cone.
example : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
    (fun s : Bool => if s then (1 : ℝ) else 0) true =
      α * (economy₁.dividend true - maxMinDebt economy₁.dividend (Equiv.refl Bool)) +
        β * maxMinDebt economy₁.dividend (Equiv.refl Bool) ∧
    (fun s : Bool => if s then (1 : ℝ) else 0) false =
      β * maxMinDebt economy₁.dividend (Equiv.refl Bool) :=
  (payoff_cone_iff (e := Equiv.refl Bool) nondegenerate₁
    (fun s : Bool => if s then (1 : ℝ) else 0)).1 (by simp)
