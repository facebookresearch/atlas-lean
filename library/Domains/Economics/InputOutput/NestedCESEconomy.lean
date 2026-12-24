/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Economics.Consumer.ExpenditureDuality
public import Domains.Economics.Producer.CobbDouglasCost
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The nested CES production network economy

Dew-Becker's nested CES production network economy. Finitely many production units each produce a
distinct good from labor and the goods of the units, with a technology that is Cobb–Douglas in
labor and a material aggregate, CES in the material inputs; a representative consumer with
Cobb–Douglas utility supplies one unit of labor. A competitive equilibrium consists of prices, a
wage and quantities at which every unit maximizes its profit, the consumer maximizes utility, and
the markets for the goods and for labor clear.

## Main definitions

* `Domains.Economics.InputOutput.NestedCESEconomy.Economy.IsCompetitiveEquilibrium`: the
  competitive equilibria of an economy
  `Domains.Economics.InputOutput.NestedCESEconomy.Economy`, whose data it describes.

## Implementation notes

The units are indexed by a finite type `ι`. The consumer's weights sum to one, so `ι` is nonempty.

The material aggregate of unit `i` is `materials (σ i) (A i)`. For `σᵢ ≠ 1` it is the CES
aggregate `(∑ⱼ Aᵢⱼ^(1/σᵢ) Xᵢⱼ^((σᵢ-1)/σᵢ))^(σᵢ/(σᵢ-1))`; for `σᵢ < 1` it is `0` when some good `j`
with `Aᵢⱼ > 0` is not used, the value of the formula with `0^((σᵢ-1)/σᵢ) = +∞`, which the real power
`0 ^ t = 0` would not give. For `σᵢ = 1` it is the Cobb–Douglas aggregate
`∏ⱼ (Xᵢⱼ / Aᵢⱼ)^Aᵢⱼ` over the goods with `Aᵢⱼ > 0` (in Lean a factor with `Aᵢⱼ = 0` is
`(Xᵢⱼ / 0)^0 = 1`), the limit of the CES aggregate of positive inputs as `σᵢ → 1`
(`tendsto_materials`). Output is `ζ Zᵢ Lᵢ^(1-α) Mᵢ^α`: for nonnegative inputs, `Mᵢ^α` is the CES
sum to the power `ασᵢ/(σᵢ-1)` of the source's formula.

The technologies have constant returns to scale (`Economy.output_smul`), so a profit-maximizing
plan earns zero profit (`Economy.profit_eq_zero_of_isProfitMaximizing`). The consumer's income is
its wage for its unit of labor plus the units' profits, which is its wage in equilibrium, as in the
source. The consumer's choice is main's `IsMarshallianDemand` and its utility main's Cobb–Douglas
function `cobbDouglas`. Prices and the wage may be any real numbers.

## References

* [I. Dew-Becker, *Tail risk in production networks* (Section 2, equations (1) and (2),
  footnote 10 and the definition of a competitive equilibrium, pp. 2093–2094)][dewbecker2023tail]
-/

@[expose] public section

open Finset

namespace Domains.Economics.InputOutput.NestedCESEconomy

-- The constant `ζ = (1 - α)^(-(1-α)) α^(-α)` of the production functions.
noncomputable def normalization (α : ℝ) : ℝ :=
  (1 - α) ^ (-(1 - α)) * α ^ (-α)

-- The material aggregate of a unit with elasticity of substitution `σ` and input weights `a`, from
-- the input quantities `x`: the CES aggregate `(∑ⱼ aⱼ^(1/σ) xⱼ^((σ-1)/σ))^(σ/(σ-1))` for `σ ≠ 1`,
-- which is `0` for `σ < 1` when some good `j` with `aⱼ > 0` is not used, and the Cobb–Douglas
-- aggregate `∏ⱼ (xⱼ / aⱼ)^aⱼ` for `σ = 1`.
noncomputable def materials {ι : Type*} [Fintype ι] (σ : ℝ) (a x : ι → ℝ) : ℝ :=
  if σ = 1 then ∏ j, (x j / a j) ^ a j
  else if σ < 1 ∧ ∃ j, 0 < a j ∧ x j = 0 then 0
  else (∑ j, a j ^ (1 / σ) * x j ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

-- The material aggregate of nonnegative inputs is nonnegative.
theorem materials_nonneg {ι : Type*} [Fintype ι] (σ : ℝ) {a x : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ materials σ a x := by
  unfold materials
  split_ifs
  · exact prod_nonneg fun j _ => Real.rpow_nonneg (div_nonneg (hx j) (ha j)) _
  · exact le_rfl
  · exact Real.rpow_nonneg (sum_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (ha j) _) (Real.rpow_nonneg (hx j) _)) _

-- The material aggregate is homogeneous of degree one in the input quantities.
theorem materials_smul {ι : Type*} [Fintype ι] {σ : ℝ} (hσ : 0 < σ) {a x : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = 1) (hx : ∀ j, 0 ≤ x j) {t : ℝ} (ht : 0 < t) :
    materials σ a (fun j => t * x j) = t * materials σ a x := by
  unfold materials
  by_cases h1 : σ = 1
  · simp only [h1, ↓reduceIte]
    rw [prod_congr rfl fun j _ => by
        rw [mul_div_assoc, Real.mul_rpow ht.le (div_nonneg (hx j) (ha j))],
      prod_mul_distrib, ← Real.rpow_sum_of_pos ht, hsum, Real.rpow_one]
  · simp only [h1, ↓reduceIte, mul_eq_zero, ht.ne', false_or]
    split_ifs with h2
    · rw [mul_zero]
    · have hρ : (σ - 1) / σ * (σ / (σ - 1)) = 1 := by
        field_simp [sub_ne_zero.2 h1, hσ.ne']
      have hS : 0 ≤ ∑ j, a j ^ (1 / σ) * x j ^ ((σ - 1) / σ) :=
        sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (ha j) _) (Real.rpow_nonneg (hx j) _)
      rw [sum_congr rfl fun j _ => by
          rw [Real.mul_rpow ht.le (hx j), mul_left_comm],
        ← mul_sum, Real.mul_rpow (Real.rpow_nonneg ht.le _) hS, ← Real.rpow_mul ht.le, hρ,
        Real.rpow_one]

open Filter Topology in
-- As `σ → 1`, the CES aggregate of positive inputs tends to the Cobb–Douglas aggregate, the
-- material aggregate at `σ = 1`.
theorem tendsto_materials {ι : Type*} [Fintype ι] {a x : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hsum : ∑ j, a j = 1) (hx : ∀ j, 0 < x j) :
    Tendsto (fun σ => materials σ a x) (𝓝[≠] 1) (𝓝 (materials 1 a x)) := by
  -- The CES sum as a function of `ρ = (σ - 1)/σ`, and its derivative at `0`.
  set g : ℝ → ℝ := fun ρ => ∑ j, a j * Real.exp (ρ * Real.log (x j / a j)) with hg
  set d : ℝ := ∑ j, a j * Real.log (x j / a j) with hd
  have hg0 : g 0 = 1 := by simp [hg, hsum]
  have hgd : HasDerivAt g d 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (((hasDerivAt_id (0 : ℝ)).mul_const (Real.log (x j / a j))).exp).const_mul (a j)
    convert h using 1
    · funext ρ
      simp [hg]
    · simp [hd]
  have hgpos : ∀ ρ, 0 < g ρ := by
    intro ρ
    obtain ⟨j, hj⟩ : ∃ j, 0 < a j := by
      by_contra h
      push Not at h
      have : ∑ j, a j ≤ 0 := Finset.sum_nonpos fun j _ => h j
      linarith
    exact lt_of_lt_of_le (mul_pos hj (Real.exp_pos _)) (Finset.single_le_sum
      (fun k _ => mul_nonneg (ha k) (Real.exp_pos _).le) (Finset.mem_univ j))
  have hslope : Tendsto (fun ρ => Real.log (g ρ) / ρ) (𝓝[≠] 0) (𝓝 d) := by
    have h := (hgd.log (by rw [hg0]; exact one_ne_zero)).tendsto_slope_zero
    simp only [hg0, div_one, zero_add, Real.log_one, sub_zero, smul_eq_mul] at h
    refine h.congr fun ρ => ?_
    rw [div_eq_inv_mul]
  have hρ : Tendsto (fun σ : ℝ => (σ - 1) / σ) (𝓝[≠] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun σ : ℝ => (σ - 1) / σ) (𝓝 1) (𝓝 ((1 - 1) / 1)) :=
        ((continuous_id.sub continuous_const).tendsto 1).div (continuous_id.tendsto 1)
          one_ne_zero
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds]
        with σ hσ1 hσ0
      exact div_ne_zero (sub_ne_zero.2 hσ1) hσ0.ne'
  have hlim := (Real.continuous_exp.tendsto d).comp (hslope.comp hρ)
  have hCD : materials 1 a x = Real.exp d := by
    simp only [materials, ↓reduceIte]
    rw [hd, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases (ha j).lt_or_eq with hj | hj
    · rw [Real.rpow_def_of_pos (div_pos (hx j) hj), mul_comm]
    · simp [← hj]
  rw [hCD]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds]
    with σ hσ1 hσ0
  have hσ1' : σ - 1 ≠ 0 := sub_ne_zero.2 hσ1
  have hterm : ∀ j, a j ^ (1 / σ) * x j ^ ((σ - 1) / σ) =
      a j * Real.exp ((σ - 1) / σ * Real.log (x j / a j)) := by
    intro j
    rcases (ha j).lt_or_eq with hj | hj
    · rw [Real.rpow_def_of_pos hj, Real.rpow_def_of_pos (hx j), ← Real.exp_add,
        Real.log_div (hx j).ne' hj.ne', show a j * Real.exp ((σ - 1) / σ *
          (Real.log (x j) - Real.log (a j))) = Real.exp (Real.log (a j) + (σ - 1) / σ *
          (Real.log (x j) - Real.log (a j))) by rw [Real.exp_add, Real.exp_log hj]]
      congr 1
      field_simp
      ring
    · rw [← hj, Real.zero_rpow (one_div_ne_zero hσ0.ne'), zero_mul, zero_mul]
  have hσne : σ ≠ 1 := hσ1
  have hnot : ¬(σ < 1 ∧ ∃ j, 0 < a j ∧ x j = 0) := fun ⟨_, j, _, hj⟩ => (hx j).ne' hj
  simp only [Function.comp_apply, materials, hσne, hnot, ↓reduceIte, hterm]
  rw [Real.rpow_def_of_pos (hgpos _)]
  congr 1
  field_simp

-- A nested CES production network economy with its units indexed by `ι`. Its competitive
-- equilibria are `Economy.IsCompetitiveEquilibrium`, whose docstring describes its data.
structure Economy (ι : Type*) [Fintype ι] where
  -- The productivity `Zᵢ` of unit `i`.
  Z : ι → ℝ
  Z_pos : ∀ i, 0 < Z i
  -- The input weights `Aᵢⱼ`.
  A : Matrix ι ι ℝ
  A_nonneg : ∀ i j, 0 ≤ A i j
  rowSum_eq_one : ∀ i, ∑ j, A i j = 1
  -- The parameter `α` of the material aggregate; the labor share is `1 - α`.
  α : ℝ
  α_nonneg : 0 ≤ α
  α_lt_one : α < 1
  -- The elasticity of substitution `σᵢ` among the material inputs of unit `i`.
  σ : ι → ℝ
  σ_pos : ∀ i, 0 < σ i
  -- The consumer's utility weights `βᵢ`.
  β : ι → ℝ
  β_nonneg : ∀ i, 0 ≤ β i
  sum_β_eq_one : ∑ i, β i = 1

namespace Economy

variable {ι : Type*} [Fintype ι] (E : Economy ι)

-- The output of unit `i` from labor `l` and input quantities `x`.
noncomputable def output (i : ι) (l : ℝ) (x : ι → ℝ) : ℝ :=
  normalization E.α * E.Z i * l ^ (1 - E.α) * materials (E.σ i) (E.A i) x ^ E.α

-- The profit of unit `i` at prices `P` and wage `W` from labor `l` and input quantities `x`.
noncomputable def profit (P : ι → ℝ) (W : ℝ) (i : ι) (l : ℝ) (x : ι → ℝ) : ℝ :=
  P i * E.output i l x - W * l - ∑ j, P j * x j

-- Unit `i`'s plan of labor `l` and input quantities `x` maximizes its profit.
def IsProfitMaximizing (P : ι → ℝ) (W : ℝ) (i : ι) (l : ℝ) (x : ι → ℝ) : Prop :=
  0 ≤ l ∧ (∀ j, 0 ≤ x j) ∧ ∀ l' (x' : ι → ℝ), 0 ≤ l' → (∀ j, 0 ≤ x' j) →
    E.profit P W i l' x' ≤ E.profit P W i l x

-- The consumer's utility `∏ᵢ Cᵢ^βᵢ`, main's Cobb–Douglas function with the exponents `β`.
noncomputable def utility (C : ι → ℝ) : ℝ :=
  MathlibExt.Economics.Producer.cobbDouglas 1 E.β C

/-- **Nested CES production network economy.** There are $N$ production units, indexed by a
finite type, each producing a distinct good. Unit $i$ produces
$$Y_i = \zeta\, Z_i\, L_i^{1-\alpha} M_i^{\alpha}, \qquad
M_i = \Bigl(\sum_j A_{i,j}^{1/\sigma_i}
X_{i,j}^{(\sigma_i - 1)/\sigma_i}\Bigr)^{\sigma_i/(\sigma_i - 1)}, \qquad
\zeta = (1 - \alpha)^{-(1-\alpha)} \alpha^{-\alpha},$$
so that $Y_i = \zeta Z_i L_i^{1-\alpha} \bigl(\sum_j A_{i,j}^{1/\sigma_i}
X_{i,j}^{(\sigma_i - 1)/\sigma_i}\bigr)^{\alpha\sigma_i/(\sigma_i - 1)}$ for $\sigma_i \ne 1$,
from labor $L_i \ge 0$ and quantities $X_{i,j} \ge 0$ of the goods $j$, where $Z_i > 0$ is its
productivity, $A_{i,j} \ge 0$ with $\sum_j A_{i,j} = 1$, $0 < 1 - \alpha \le 1$ is the labor share
and $\sigma_i > 0$ is the elasticity of substitution among material inputs; goods with
$A_{i,j} = 0$ do not enter the sum. For $\sigma_i < 1$, the material aggregate $M_i$ is $0$ when
the unit uses none of a good $j$ with $A_{i,j} > 0$. For $\sigma_i = 1$ it is the Cobb–Douglas
aggregate $M_i = \prod_{j : A_{i,j} > 0} (X_{i,j}/A_{i,j})^{A_{i,j}}$. Real powers take $0^0 = 1$.
A representative consumer supplies one unit of labor inelastically and has utility
$U(C_1, \dots, C_N) = \prod_i C_i^{\beta_i}$ with $\beta_i \ge 0$ and $\sum_j \beta_j = 1$.

A *competitive equilibrium* consists of prices $P_i$ and a wage $W$, any real numbers, and
quantities $Y_i$, $X_{i,j}$, $C_i$ and $L_i$ such that:

- each unit maximizes its profit: $Y_i$ is unit $i$'s output from $L_i \ge 0$ and
  $X_{i,j} \ge 0$, and no nonnegative labor and input quantities give a larger profit than
  $P_i Y_i - W L_i - \sum_j P_j X_{i,j}$;
- the consumer maximizes utility: $C_i \ge 0$, $\sum_i P_i C_i \le W + \sum_i \pi_i$, and
  $U(C') \le U(C)$ for every $C' \ge 0$ with $\sum_i P_i C'_i \le W + \sum_i \pi_i$, where
  $\pi_i = P_i Y_i - W L_i - \sum_j P_j X_{i,j}$ is unit $i$'s profit;
- markets clear: $Y_i = C_i + \sum_j X_{j,i}$ for every good $i$, and $\sum_i L_i = 1$.

Source: introduced here, for the economy and the competitive equilibrium of
[I. Dew-Becker, *Tail risk in production networks* (Section 2, equations (1) and (2), footnote 10
and the definition of a competitive equilibrium, pp. 2093–2094)][dewbecker2023tail], which gives
the Cobb–Douglas technology as the limit $\sigma_i \to 1$ and has the consumer buy with wages, with
no budget written. -/
def IsCompetitiveEquilibrium (P : ι → ℝ) (W : ℝ) (Y : ι → ℝ) (X : Matrix ι ι ℝ)
    (C L : ι → ℝ) : Prop :=
  (∀ i, E.IsProfitMaximizing P W i (L i) (X i) ∧ Y i = E.output i (L i) (X i)) ∧
    Economics.Consumer.IsMarshallianDemand E.utility {C' | ∀ i, 0 ≤ C' i} P
      (W + ∑ i, E.profit P W i (L i) (X i)) C ∧
    (∀ i, Y i = C i + ∑ j, X j i) ∧ ∑ i, L i = 1

-- Output is homogeneous of degree one: scaling labor and inputs by `t > 0` scales it by `t`.
theorem output_smul (i : ι) {t l : ℝ} (ht : 0 < t) (hl : 0 ≤ l) {x : ι → ℝ}
    (hx : ∀ j, 0 ≤ x j) : E.output i (t * l) (fun j => t * x j) = t * E.output i l x := by
  have hM := materials_nonneg (E.σ i) (E.A_nonneg i) hx
  have hα : t ^ (1 - E.α) * t ^ E.α = t := by
    rw [← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
  simp only [output]
  rw [materials_smul (E.σ_pos i) (E.A_nonneg i) (E.rowSum_eq_one i) hx ht,
    Real.mul_rpow ht.le hl, Real.mul_rpow ht.le hM]
  linear_combination
    (normalization E.α * E.Z i * l ^ (1 - E.α) * materials (E.σ i) (E.A i) x ^ E.α) * hα

-- With constant returns to scale, a profit-maximizing plan earns zero profit.
theorem profit_eq_zero_of_isProfitMaximizing {P : ι → ℝ} {W : ℝ} {i : ι} {l : ℝ} {x : ι → ℝ}
    (hmax : E.IsProfitMaximizing P W i l x) : E.profit P W i l x = 0 := by
  obtain ⟨hl, hx, hle⟩ := hmax
  have hzero : E.profit P W i 0 (fun _ => 0) = 0 := by
    have h1 : (1 - E.α) ≠ 0 := by linarith [E.α_lt_one]
    simp [profit, output, Real.zero_rpow h1]
  have htwo : E.profit P W i (2 * l) (fun j => 2 * x j) = 2 * E.profit P W i l x := by
    have hsum : ∑ j, P j * (2 * x j) = 2 * ∑ j, P j * x j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp only [profit, E.output_smul i two_pos hl hx, hsum]
    ring
  have h0 := hle 0 (fun _ => 0) le_rfl fun _ => le_rfl
  have h2 := hle (2 * l) (fun j => 2 * x j) (by positivity) fun j => by linarith [hx j]
  rw [hzero] at h0
  rw [htwo] at h2
  linarith

end Economy

end Domains.Economics.InputOutput.NestedCESEconomy
