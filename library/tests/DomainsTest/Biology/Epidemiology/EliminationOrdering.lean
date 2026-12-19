/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EliminationOrdering

/-! Tests for the burden and cost comparison of elimination orderings: values of the prevalence
(including the convention at `R = 0`), of the saturating relations and of the linear vulnerability;
the SIS justification of the prevalence on the constant endemic solution; the sequential burden of
three areas under two orders with unequal and with equal durations, the decreasing-burden order as
the minimizer and the identity order (burdens `1, 3, 2`) as a non-minimizer; the two-area burdens
and the page's
equality example `(B₁, B₂) = (T₁, T₂) = (2, 1)`; the saturating burden comparison; and the
surveillance costs and cost differences in the low-transmission, prevalence-based, saturated and
saturating cases. -/

@[expose] public section

open Real Filter Finset
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.EliminationOrdering

open Domains.Biology.Epidemiology.EliminationOrdering

/-! ### Prevalence -/

/-- The prevalence `1 - 1 / R` at `R = 2`, `R = 4`, at the threshold `R = 1`, at `R = 0` (where
`1 / 0 = 0` gives `1`) and at `R = -1`. -/
example : prevalence 2 = 1 / 2 ∧ prevalence 4 = 3 / 4 ∧ prevalence 1 = 0 ∧ prevalence 0 = 1 ∧
    prevalence (-1) = 2 := by
  norm_num [prevalence]

/-- The constant endemic solution of the SIS model with `β = 2`, `γ = 1`, `N = 1` has infected
fraction tending to `prevalence 2 = 1 / 2`. -/
example : Tendsto (fun _ : ℝ => (1 : ℝ) * (1 - 1 / 2) / 1) atTop (𝓝 (prevalence (2 / 1))) :=
  tendsto_infected_div_nhds_prevalence
    (MathlibExt.Biology.Epidemiology.SIS.isSolution_const_endemic two_ne_zero) one_pos
    one_lt_two one_pos (by norm_num) (by norm_num)

/-- The slope of the prevalence at `R = 2` is `1 / 4`, and at `R = 1` it is `1`. -/
example : HasDerivAt prevalence (1 / 4) 2 :=
  (hasDerivAt_prevalence two_ne_zero).congr_deriv (by norm_num)

example : deriv prevalence 1 = 1 :=
  deriv_prevalence_one

/-- At `R = 2` the gap `(R - 1) - p = 1 - 1 / 2` equals `(R - 1)² / R = 1 / 2`, inside `[0, 1]`. -/
example : (2 : ℝ) - 1 - prevalence 2 = 1 / 2 := by
  rw [sub_one_sub_prevalence two_ne_zero]
  norm_num

example : (3 : ℝ) - 1 - prevalence 3 ∈ Set.Icc 0 ((3 - 1) ^ 2) :=
  sub_one_sub_prevalence_mem_Icc (by norm_num)

/-! ### Saturating relations and vulnerabilities -/

/-- A saturating relation vanishes at `R = 1`, for a zero maximum and for a zero saturation
factor. -/
example : saturating 3 2 1 = 0 ∧ saturating 0 2 5 = 0 ∧ saturating 3 0 5 = 0 := by
  refine ⟨saturating_one 3 2, ?_, ?_⟩ <;> simp [saturating]

/-- Values at `e^{-ψ (R - 1)} = 1 / 2`: `saturating 2 1 (1 + log 2) = 1` and
`saturating 4 (log 2) 2 = 2`; below the threshold, `saturating 3 1 0 = 3 (1 - e)`. -/
example : saturating 2 1 (1 + log 2) = 1 := by
  simp [saturating, exp_neg, exp_log]
  norm_num

example : saturating 4 (log 2) 2 = 2 := by
  rw [saturating, show -(log 2 * (2 - 1)) = -log 2 by ring, exp_neg, exp_log two_pos]
  norm_num

example : saturating 3 1 0 = 3 * (1 - exp 1) := by
  simp [saturating]

/-- The slope at the threshold is `m ψ = 6` for `m = 2`, `ψ = 3`, and the derivative at `R = 2`
is `m ψ e^{-ψ}`. -/
example : deriv (saturating 2 3) 1 = 6 := by
  rw [deriv_saturating_one]
  norm_num

example : HasDerivAt (saturating 2 3) (2 * 3 * exp (-(3 * (2 - 1)))) 2 :=
  hasDerivAt_saturating 2 3 2

/-- Monotonicity, positivity, the bound by the maximum and the limit. -/
example : saturating 2 1 2 < saturating 2 1 3 :=
  strictMono_saturating two_pos one_pos (by norm_num)

example : 0 < saturating 2 1 (3 / 2) ∧ saturating 2 1 (3 / 2) < 2 :=
  ⟨saturating_pos two_pos one_pos (by norm_num), saturating_lt two_pos 1 (3 / 2)⟩

example : Tendsto (saturating 5 1) atTop (𝓝 5) :=
  tendsto_saturating 5 one_pos

/-- The linear vulnerability `η (R - 1)`: `4` for `η = 2`, `R = 3`, and `0` at `R = 1`. -/
example : linearVulnerability 2 3 = 4 ∧ linearVulnerability 2 1 = 0 := by
  norm_num [linearVulnerability]

/-- The prevalence-based vulnerability `η p` at `η = 2`, `R = 2` is `1`, below `η (R - 1) = 2` by
`1 ≤ η (R - 1)² = 2`. -/
example : linearVulnerability 2 2 - 2 * prevalence 2 = 1 := by
  norm_num [linearVulnerability, prevalence]

example : linearVulnerability 2 2 - 2 * prevalence 2 ∈ Set.Icc 0 (2 * (2 - 1) ^ 2) :=
  linearVulnerability_sub_mem_Icc (by norm_num) (by norm_num)

/-- The tangent bound at `m = 2`, `ψ = 1`, `R = 1 + log 2`: `1 ≤ 2 log 2`. -/
example : saturating 2 1 (1 + log 2) ≤ linearVulnerability (2 * 1) (1 + log 2) :=
  saturating_le_linearVulnerability (by norm_num) 1 (1 + log 2)

/-! ### Burden of an elimination order -/

/-- The order of three areas that controls area `1`, then area `2`, then area `0`. -/
def threeAreaOrder : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

theorem threeAreaOrder_apply :
    threeAreaOrder 0 = 1 ∧ threeAreaOrder 1 = 2 ∧ threeAreaOrder 2 = 0 := by
  decide

theorem Iio_fin_three : Iio (0 : Fin 3) = ∅ ∧ Iio (1 : Fin 3) = {0} ∧ Iio (2 : Fin 3) = {0, 1} := by
  decide

/-- With burdens `B = (1, 3, 2)`, `b = (4, 5, 6)` and durations `T = (2, 7, 4)`, the order
`1, 2, 0` has total burden `5·7 + (2·7 + 6·4) + (1·11 + 4·2) = 92`. -/
theorem orderBurden_threeAreaOrder :
    orderBurden ![1, 3, 2] ![4, 5, 6] ![2, 7, 4] threeAreaOrder = 92 := by
  obtain ⟨e0, e1, e2⟩ := threeAreaOrder_apply
  obtain ⟨h0, h1, h2⟩ := Iio_fin_three
  simp [orderBurden, Fin.sum_univ_three, e0, e1, e2, h0, h1, h2]
  norm_num

/-- The identity order of the same areas has total burden `4·2 + (3·2 + 5·7) + (2·9 + 6·4) = 91`. -/
theorem orderBurden_one :
    orderBurden ![1, 3, 2] ![4, 5, 6] ![2, 7, 4] 1 = 91 := by
  obtain ⟨h0, h1, h2⟩ := Iio_fin_three
  simp [orderBurden, Fin.sum_univ_three, h0, h1, h2]
  norm_num

/-- With equal durations `τ = 2` the order `1, 2, 0` has burden `2·4 + 2·15 = 38` and the identity
order `2·7 + 2·15 = 44`. -/
example : orderBurden ![1, 3, 2] ![4, 5, 6] (fun _ => 2) threeAreaOrder = 38 ∧
    orderBurden ![1, 3, 2] ![4, 5, 6] (fun _ => 2) 1 = 44 := by
  obtain ⟨e0, e1, e2⟩ := threeAreaOrder_apply
  rw [orderBurden_const, orderBurden_const]
  simp [Fin.sum_univ_three, e0, e1, e2]
  norm_num

/-- No area or a single area: the burden is `0`, respectively `b T`. -/
example : orderBurden (n := 0) ![] ![] ![] 1 = 0 := by
  simp [orderBurden]

example (B b T : ℝ) : orderBurden ![B] ![b] ![T] 1 = b * T := by
  simp [orderBurden]

/-- The order `1, 2, 0` visits `B = (1, 3, 2)` in decreasing order `3, 2, 1`, so it minimizes the
burden with equal durations; the identity order visits `1, 3, 2` and does not. -/
theorem antitone_threeAreaOrder : Antitone (![(1 : ℝ), 3, 2] ∘ threeAreaOrder) := by
  obtain ⟨e0, e1, e2⟩ := threeAreaOrder_apply
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [e0, e1, e2] at hij ⊢
  norm_num

example (σ' : Equiv.Perm (Fin 3)) :
    orderBurden ![1, 3, 2] ![4, 5, 6] (fun _ => 2) threeAreaOrder ≤
      orderBurden ![1, 3, 2] ![4, 5, 6] (fun _ => 2) σ' :=
  orderBurden_le_of_antitone _ (by norm_num) antitone_threeAreaOrder σ'

example : ¬ ∀ σ' : Equiv.Perm (Fin 3), orderBurden ![1, 3, 2] ![4, 5, 6] (fun _ => 2) 1 ≤
    orderBurden ![1, 3, 2] ![4, 5, 6] (fun _ => 2) σ' := by
  rw [orderBurden_le_forall_iff_antitone _ _ two_pos]
  intro h
  have h01 := h (show (0 : Fin 3) ≤ 1 by decide)
  norm_num at h01

example : ∃ σ : Equiv.Perm (Fin 3), Antitone (![(1 : ℝ), 3, 2] ∘ σ) :=
  exists_antitone_comp _

/-! ### Two areas -/

/-- The two strategies as orders. -/
example : strategyA 0 = 0 ∧ strategyA 1 = 1 ∧ strategyB 0 = 1 ∧ strategyB 1 = 0 := by
  decide

/-- With `B = (5, 3)`, `b = (1, 2)` and `T = (2, 7)`: `E_A = 4·2 + 2·7 = 22`,
`E_B = 7·7 + 1·2 = 51`, and `E_B - E_A = 5·7 - 3·2 = 29`, computed from the sequential model and
from Eqs. (9)–(11). -/
example : burdenA 5 3 1 2 2 7 = 22 ∧ burdenB 5 3 1 2 2 7 = 51 := by
  have h0 : Iio (0 : Fin 2) = ∅ := by decide
  have h1 : Iio (1 : Fin 2) = {0} := by decide
  simp [burdenA, burdenB, orderBurden, strategyA, strategyB, Fin.sum_univ_two, h0, h1]
  norm_num

example : burdenA 5 3 1 2 2 7 = 22 ∧ burdenB 5 3 1 2 2 7 = 51 := by
  rw [burdenA_eq, burdenB_eq]
  norm_num

example : burdenB 5 3 1 2 2 7 - burdenA 5 3 1 2 2 7 = 29 := by
  rw [burdenB_sub_burdenA]
  norm_num

/-- With no time in area 1, strategy A has only the burden of area 2's control phase. -/
example (B₁ B₂ b₁ b₂ T₂ : ℝ) : burdenA B₁ B₂ b₁ b₂ 0 T₂ = b₂ * T₂ := by
  rw [burdenA_eq]
  ring

/-- Equal durations `T = 3` and `B₁ = 5 > B₂ = 2`: strategy A has strictly lower burden. -/
example : burdenA 5 2 1 1 3 3 < burdenB 5 2 1 1 3 3 :=
  burdenA_lt_burdenB_of_eq_duration 1 1 (by norm_num) (by norm_num)

/-- The page's example `(B₁, B₂) = (T₁, T₂) = (2, 1)`: equal burdens, so `A` minimizes weakly but
not strictly. -/
example : burdenA 2 1 0 0 2 1 = burdenB 2 1 0 0 2 1 :=
  (burdenA_eq_burdenB_iff_div 0 0 one_pos one_pos).mpr rfl

example : burdenA 2 1 0 0 2 1 ≤ burdenB 2 1 0 0 2 1 ∧ ¬ burdenA 2 1 0 0 2 1 < burdenB 2 1 0 0 2 1 :=
  ⟨(burdenA_le_burdenB_iff_div 0 0 one_pos one_pos).mpr le_rfl,
    fun h => lt_irrefl _ ((burdenA_lt_burdenB_iff_div 0 0 one_pos one_pos).mp h)⟩

/-- `B₁ / B₂ = 3 / 2 < T₁ / T₂ = 5`: strategy B has strictly lower burden. -/
example : burdenB 3 2 1 1 5 1 < burdenA 3 2 1 1 5 1 := by
  rw [burdenA_eq, burdenB_eq]
  norm_num

example : ¬ burdenA 3 2 1 1 5 1 < burdenB 3 2 1 1 5 1 := by
  rw [burdenA_lt_burdenB_iff]
  norm_num

/-- Saturating burdens and durations with `ψ_B = 1 < ψ_T = 2`, `R₁ = 3`, `R₂ = 2`: strategy A has
strictly lower burden; with `ψ_B = ψ_T = 1` the burdens are equal. -/
example (b₁ b₂ : ℝ) :
    burdenA (saturating 1 1 3) (saturating 1 1 2) b₁ b₂ (saturating 1 2 3) (saturating 1 2 2) <
      burdenB (saturating 1 1 3) (saturating 1 1 2) b₁ b₂ (saturating 1 2 3)
        (saturating 1 2 2) :=
  (burdenA_lt_burdenB_saturating_iff b₁ b₂ one_pos one_pos one_pos two_pos one_lt_two
    (by norm_num)).mpr one_lt_two

example (b₁ b₂ : ℝ) :
    burdenB (saturating 1 2 3) (saturating 1 2 2) b₁ b₂ (saturating 1 1 3) (saturating 1 1 2) <
      burdenA (saturating 1 2 3) (saturating 1 2 2) b₁ b₂ (saturating 1 1 3)
        (saturating 1 1 2) := by
  have hne := (burdenA_eq_burdenB_saturating_iff b₁ b₂ one_pos one_pos two_pos one_pos one_lt_two
    (by norm_num : (2 : ℝ) < 3)).not.mpr (by norm_num)
  have hnlt := (burdenA_lt_burdenB_saturating_iff b₁ b₂ one_pos one_pos two_pos one_pos one_lt_two
    (by norm_num : (2 : ℝ) < 3)).not.mpr (by norm_num)
  exact lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne)

example (b₁ b₂ : ℝ) :
    burdenA (saturating 1 1 3) (saturating 1 1 2) b₁ b₂ (saturating 1 1 3) (saturating 1 1 2) =
      burdenB (saturating 1 1 3) (saturating 1 1 2) b₁ b₂ (saturating 1 1 3)
        (saturating 1 1 2) :=
  (burdenA_eq_burdenB_saturating_iff b₁ b₂ one_pos one_pos one_pos one_pos one_lt_two
    (by norm_num)).mpr rfl

/-! ### Costs -/

/-- `S₀ = 10`, `β = 2`, `γ = 3`, `V = 4`, `T = 5`, `R = 2`: `10 + 2·20 + 3·40 = 170`. -/
example : surveillanceCost 10 2 3 4 5 2 = 170 := by
  norm_num [surveillanceCost]

/-- `β = 1`, `γ = 2`, `R = (3, 2)`, `V = (5, 7)`, `T = (11, 13)`: `5·13·7 - 7·11·5 = 70`. -/
example : costDifference 1 2 3 2 5 7 11 13 = 70 := by
  norm_num [costDifference]

example : 100 + surveillanceCost 10 1 2 5 13 3 - (100 + surveillanceCost 10 1 2 7 11 2) = 70 := by
  rw [sub_surveillanceCost]
  norm_num [costDifference]

example : ¬ costDifference 1 2 3 2 5 7 11 13 < 0 := by
  rw [costDifference_neg_iff]
  norm_num

/-- Low transmission with `η = 2`, `β = 1`, `γ = 2`, `R = (3, 2)`: `ΔC = -18` for `T = 3`, and
`ΔC = 2·3·7 - 4·5·5 = -58 ≤ -18` for `T = (5, 3)`. -/
example : costDifference 1 2 3 2 (linearVulnerability 2 2) (linearVulnerability 2 3) 3 3 = -18 := by
  rw [costDifference_linear_eq]
  norm_num

example : costDifference 1 2 3 2 (linearVulnerability 2 2) (linearVulnerability 2 3) 3 3 < 0 :=
  costDifference_linear_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : costDifference 1 2 3 2 (linearVulnerability 2 2) (linearVulnerability 2 3) 5 3 = -58 := by
  rw [costDifference_linear_eq_sub]
  norm_num

example : costDifference 1 2 3 2 (linearVulnerability 2 2) (linearVulnerability 2 3) 5 3 ≤
    2 * 3 * (1 + 2) * (2 - 3) :=
  costDifference_linear_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example : costDifference 1 2 3 2 (linearVulnerability 2 2) (linearVulnerability 2 3) 5 3 < 0 :=
  costDifference_linear_neg_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The page's prevalence-based example: `ΔC = -3/20`, not `-1/5`. -/
example : costDifference 1 1 (6 / 5) (11 / 10) (prevalence (11 / 10)) (prevalence (6 / 5)) 1 1 ≠
    1 * 1 * (1 + 1) * (11 / 10 - 6 / 5) := by
  rw [costDifference_prevalence_example.1]
  norm_num

/-- Saturated vulnerability `V = 2` with `T = 3`, `γ = 2`, `R = (3, 2)`: `ΔC = 12 > 0`. -/
example : costDifference 1 2 3 2 2 2 3 3 = 12 := by
  rw [costDifference_saturated_eq]
  norm_num

example : 0 < costDifference 1 2 3 2 2 2 3 3 :=
  costDifference_saturated_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Saturated vulnerability with `γ = 2β` and `T₁ = 2 T₂` (Fig. 3(a) of the source), `R₁ = 3`:
the threshold is `R₂ > 5 / 4`; `R₂ = 2` gives `ΔC = -3 V < 0`, `R₂ = 11/10` gives `ΔC > 0`. -/
example : costDifference 1 2 3 2 1 1 2 1 = -3 := by
  rw [costDifference_saturated_eq_add]
  norm_num

example : costDifference 1 2 3 2 1 1 2 1 < 0 :=
  (costDifference_saturated_neg_iff one_pos two_pos two_pos one_pos).mpr (by norm_num)

example : ¬ costDifference 1 2 3 (11 / 10) 1 1 2 1 < 0 := by
  rw [costDifference_saturated_neg_iff one_pos two_pos two_pos one_pos]
  norm_num

/-- Saturating vulnerabilities and durations with `V_max = T_max = ψ_V = ψ_T = 1`, `R₁ = 3`,
`R₂ = 2`, `β = 1`, `γ = 0`: `ΔC < 0` iff the ratio of Eq. (23) exceeds `1`. -/
example :
    costDifference 1 0 3 2 (saturating 1 1 2) (saturating 1 1 3) (saturating 1 1 3)
        (saturating 1 1 2) < 0 ↔
      1 < (1 - exp (-(1 * (3 - 1)))) * (1 - exp (-(1 * (3 - 1)))) * (1 + 0 * 2) /
        ((1 - exp (-(1 * (2 - 1)))) * (1 - exp (-(1 * (2 - 1)))) * (1 + 0 * 3)) :=
  costDifference_saturating_neg_iff one_pos one_pos one_pos one_pos one_lt_two (by norm_num)

end DomainsTest.Biology.Epidemiology.EliminationOrdering
