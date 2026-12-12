/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.InputOutput.LeontiefNeumann
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cobb–Douglas production networks with distortions -/

@[expose] public section

namespace Domains.Economics.InputOutput.DistortionBottlenecks

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fixed Cobb–Douglas network data: labor shares, input shares by buyer, and final-demand shares.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, §4.2, p. 16. -/
structure Economy (ι : Type*) [Fintype ι] where
  α : ι → ℝ
  G : Matrix ι ι ℝ
  v : ι → ℝ
  labor_pos : ∀ i, 0 < α i
  labor_le_one : ∀ i, α i ≤ 1
  input_nonneg : ∀ i j, 0 ≤ G i j
  input_sum : ∀ i, ∑ j, G i j = 1
  demand_nonneg : ∀ i, 0 ≤ v i
  demand_sum : ∑ i, v i = 1

/-- The input coefficient matrix, with the buying sector as the row index.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, §4.2, Lemma 1. -/
def inputs (E : Economy ι) : Matrix ι ι ℝ := diagonal (fun i => 1 - E.α i) * E.G

/-- The Leontief price inverse `(I - diag(1-α) G)⁻¹`.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, §4.2, Lemma 1. -/
noncomputable def leontief (E : Economy ι) : Matrix ι ι ℝ := (1 - inputs E)⁻¹

/-- The Cobb–Douglas price system is invertible because each row of its input matrix
has sum `1 - α i < 1`.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, §4.2, Lemma 1. -/
theorem priceSystem_isUnit (E : Economy ι) : IsUnit (1 - inputs E) := by
  apply MathlibExt.Economics.InputOutput.isUnit_one_sub_of_rowSum_lt_one
  · intro i j
    rw [inputs, diagonal_mul]
    exact mul_nonneg (sub_nonneg.mpr (E.labor_le_one i)) (E.input_nonneg i j)
  · intro i
    simp_rw [inputs, diagonal_mul]
    rw [← Finset.mul_sum, E.input_sum, mul_one]
    exact sub_lt_self _ (E.labor_pos i)

/-- The influence vector `βᵀ = vᵀ L`.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Eq. (18). -/
noncomputable def influence (E : Economy ι) : ι → ℝ := E.v ᵥ* leontief E

/-- Coefficient matrix of the system for sales times distortions. Intermediate goods
are purchased from columns of the input matrix; aggregate sales use its transpose.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, §5.2, Eq. (21). -/
noncomputable def salesMatrix (E : Economy ι) (φ : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => (φ i)⁻¹) - (inputs E)ᵀ

/-- Supply bottlenecks are the entries of the row `αᵀ M⁻¹`.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, §5.2, Eq. (21). -/
noncomputable def supply (E : Economy ι) (φ : ι → ℝ) : ι → ℝ := E.α ᵥ* (salesMatrix E φ)⁻¹

/-- Demand bottlenecks are the entries of the column `M⁻¹ v`. They also give sectoral
sales scaled by `φ` and normalized by household outlay.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, §5.2, Eq. (22) and Proposition 5.

Equation (22) prints `vᵀ M⁻¹ eᵢ`; differentiating the sales solution instead gives `eᵢᵀ M⁻¹ v`. -/
noncomputable def demand (E : Economy ι) (φ : ι → ℝ) : ι → ℝ := (salesMatrix E φ)⁻¹ *ᵥ E.v

/-- The labor wedge is total wage payments divided by final outlay. In the solved
accounts it equals `αᵀ M⁻¹ v`.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Definition 2 and Proposition 5. -/
noncomputable def laborWedge (E : Economy ι) (φ : ι → ℝ) : ℝ := E.α ⬝ᵥ demand E φ

/-- State accounts at unit effective productivity, in units of the final good. For a
sector with net sales `s`, its spending on an input is its Cobb–Douglas input share of
`φ s`, and its wage bill is the labor share of `φ s`. The goods and labor markets clear.
The relative-price equation is the log of the Cobb–Douglas unit-cost condition, and
`logRealWage_eq` is the household's Cobb–Douglas price-index equation. `k` and `kC`
are fixed price constants. The positive wage bill and consumption are those of an
interior equilibrium, so both aggregate wedges have meaningful logarithms.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Proposition 1, Definition 2, §4.2 and §5.2. -/
structure Accounts (E : Economy ι) (φ k : ι → ℝ) (kC : ℝ) where
  consumption : ℝ
  labor : ℝ
  realWage : ℝ
  sales : ι → ℝ
  laborBySector : ι → ℝ
  relativeLogPrice : ι → ℝ
  consumption_pos : 0 < consumption
  labor_pos : 0 < labor
  wage_pos : 0 < realWage
  distortion_pos : ∀ i, 0 < φ i
  clearing : ∀ i, sales i = E.v i * consumption + ∑ j, inputs E j i * (φ j * sales j)
  labor_clearing : labor = ∑ i, laborBySector i
  labor_share : ∀ i, realWage * laborBySector i = E.α i * (φ i * sales i)
  price_eq : (1 - inputs E) *ᵥ relativeLogPrice = k - fun i => Real.log (φ i)
  logRealWage_eq : Real.log realWage = kC - E.v ⬝ᵥ relativeLogPrice

/-- The sales matrix times distortion-scaled, normalized sales is final demand `v`.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, §4.2 and §5.2, before Proposition 5.

The normalization is derived from market clearing and the spending shares. -/
theorem salesSystem {E : Economy ι} {φ k : ι → ℝ} {kC : ℝ} (s : Accounts E φ k kC) :
    salesMatrix E φ *ᵥ (fun i => φ i * s.sales i / s.consumption) = E.v := by
  have hc : s.consumption ≠ 0 := ne_of_gt s.consumption_pos
  ext i
  rw [salesMatrix, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  have he : (φ i)⁻¹ * (φ i * s.sales i / s.consumption) = s.sales i / s.consumption := by
    rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (s.distortion_pos i)), one_mul]
  rw [he]
  change s.sales i / s.consumption - (∑ j, inputs E j i *
    (φ j * s.sales j / s.consumption)) = E.v i
  simp_rw [← mul_div_assoc, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← sub_mul, s.clearing i, add_sub_cancel_right, mul_assoc,
    mul_inv_cancel₀ hc, mul_one]

/-- Invertible sales accounts identify the corrected demand bottlenecks with scaled sales.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Proposition 5.

The column orientation follows by solving the market-clearing equations. -/
theorem demand_eq_sales {E : Economy ι} {φ k : ι → ℝ} {kC : ℝ} (s : Accounts E φ k kC)
    (hM : IsUnit (salesMatrix E φ)) : demand E φ = fun i => φ i * s.sales i / s.consumption := by
  rw [demand, ← salesSystem s, mulVec_mulVec, nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hM), one_mulVec]

/-- The labor wedge in the solved model matches the state's wage bill over consumption.
The household labor condition makes this the ratio of the real wage to `C/L`.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Definition 2 and Proposition 5.

This expression follows by summing the sectoral labor payments, using the solved sales. -/
theorem laborWedge_eq_accounts {E : Economy ι} {φ k : ι → ℝ} {kC : ℝ} (s : Accounts E φ k kC)
    (hM : IsUnit (salesMatrix E φ)) : laborWedge E φ = s.realWage * s.labor / s.consumption := by
  rw [laborWedge, demand_eq_sales s hM, dotProduct]
  simp_rw [← mul_div_assoc, ← s.labor_share, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← s.labor_clearing]

/-- The closed-form log real wage, with fixed constants and unit effective productivity.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Eq. (16) and Eq. (18). -/
noncomputable def logRealWage (E : Economy ι) (k : ι → ℝ) (kC : ℝ) (φ : ι → ℝ) : ℝ :=
  kC - influence E ⬝ᵥ k + influence E ⬝ᵥ (fun i => Real.log (φ i))

/-- The actual equilibrium log real wage is affine in log distortions with slopes `β`.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Lemma 1 and Theorem 3.

This is derived from the price equations and the final consumption price index. -/
theorem logRealWage_eq_accounts {E : Economy ι} {φ k : ι → ℝ} {kC : ℝ}
    (s : Accounts E φ k kC) : logRealWage E k kC φ = Real.log s.realWage := by
  have hp : leontief E *ᵥ (k - fun i => Real.log (φ i)) = s.relativeLogPrice := by
    rw [← s.price_eq, leontief, mulVec_mulVec,
      nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (priceSystem_isUnit E)), one_mulVec]
  rw [s.logRealWage_eq, ← hp, dotProduct_mulVec, dotProduct_sub, logRealWage, influence]
  ring

/-- The log of aggregate efficiency, obtained by subtracting the log labor wedge
from the log real wage.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Definition 2 and Proposition 5. -/
noncomputable def logEfficiency (E : Economy ι) (k : ι → ℝ) (kC : ℝ) (φ : ι → ℝ) : ℝ :=
  logRealWage E k kC φ - Real.log (laborWedge E φ)

/-- The solved log efficiency at a state is the log of consumption per unit of labor.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Definition 2 and Proposition 5.

The identity follows from the solved labor wedge and the household labor condition. -/
theorem logEfficiency_eq_accounts {E : Economy ι} {φ k : ι → ℝ} {kC : ℝ}
    (s : Accounts E φ k kC) (hM : IsUnit (salesMatrix E φ)) :
    logEfficiency E k kC φ = Real.log (s.consumption / s.labor) := by
  rw [logEfficiency, logRealWage_eq_accounts s, laborWedge_eq_accounts s hM,
    Real.log_div (mul_ne_zero s.wage_pos.ne' s.labor_pos.ne') s.consumption_pos.ne',
    Real.log_mul s.wage_pos.ne' s.labor_pos.ne',
    Real.log_div s.consumption_pos.ne' s.labor_pos.ne']
  ring

/-- With all distortions equal to one, the supply bottleneck vector is all ones,
the demand bottleneck vector is the influence vector, and the labor wedge is one.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Theorem 3(ii) and Proposition 5.

The benchmark identities are derived here using the corrected demand column. -/
theorem efficient_bottlenecks (E : Economy ι) :
    supply E (fun _ => 1) = (fun _ => 1) ∧
      demand E (fun _ => 1) = influence E ∧ laborWedge E (fun _ => 1) = 1 := by
  have hM : salesMatrix E (fun _ => 1) = (1 - inputs E)ᵀ := by
    simp [salesMatrix, transpose_sub]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (priceSystem_isUnit E)
  have hb : (1 - inputs E) *ᵥ (fun _ => 1) = E.α := by
    ext i
    rw [sub_mulVec, one_mulVec, Pi.sub_apply]
    change 1 - ∑ j, (diagonal (fun i => 1 - E.α i) * E.G) i j * 1 = E.α i
    simp_rw [diagonal_mul, mul_one]
    rw [← Finset.mul_sum, E.input_sum, mul_one]
    ring
  have hs : supply E (fun _ => 1) = (fun _ => 1) := by
    rw [supply, hM, ← transpose_nonsing_inv, vecMul_transpose, ← hb, mulVec_mulVec,
      nonsing_inv_mul _ hu, one_mulVec]
  refine ⟨hs, ?_, ?_⟩
  · rw [demand, hM, ← transpose_nonsing_inv, mulVec_transpose, influence, leontief]
  · unfold laborWedge demand
    rw [dotProduct_mulVec, ← supply, hs]
    simp [dotProduct, E.demand_sum]

end Domains.Economics.InputOutput.DistortionBottlenecks
