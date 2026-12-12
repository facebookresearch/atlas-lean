/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Domains.Economics.Consumer.ExpenditureDuality
public import Domains.Economics.Producer.CobbDouglasCost
import Domains.Economics.InputOutput.LeontiefNeumann

/-!
# The Cobb–Douglas input–output economy and its influence vector

An economy with a finite set of `n` sectors has a labor share `α ∈ (0, 1)`, an input–output
matrix `W` with nonnegative entries and row sums one, independent sectoral productivity shocks
`zᵢ = exp εᵢ` with `εᵢ` of law `Fᵢ`, and a household with utility `A ∏ cᵢ^{1/n}` that supplies one
unit of labor. Sector `i` produces `xᵢ = zᵢ^α ℓᵢ^α ∏ⱼ xᵢⱼ^{(1-α) wᵢⱼ}`. A competitive equilibrium
has the household maximize utility, each sector maximize profit, and markets clear. The degree of
sector `i` is `dᵢ = ∑ⱼ wⱼᵢ`; the coefficient of variation of the degrees and the influence vector
`v = (α/n) [I - (1-α) Wᵀ]⁻¹ 𝟙` summarize the network, and `I - (1-α) Wᵀ` is invertible.

## Main definitions

* `Domains.Economics.InputOutput.CobbDouglasEconomy.Economy`: the economy, and
  `Domains.Economics.InputOutput.CobbDouglasEconomy.Economy.shockLaw`, the joint law of its shocks.
* `Domains.Economics.InputOutput.CobbDouglasEconomy.Economy.IsCompetitiveEquilibrium`.
* `Domains.Economics.InputOutput.CobbDouglasEconomy.Economy.degree`,
  `Domains.Economics.InputOutput.CobbDouglasEconomy.Economy.averageDegree` and
  `Domains.Economics.InputOutput.CobbDouglasEconomy.Economy.coefficientOfVariation`.
* `Domains.Economics.InputOutput.CobbDouglasEconomy.Economy.influenceVector`.

## Main results

* `Domains.Economics.InputOutput.CobbDouglasEconomy.Economy.isUnit_one_sub_smul_transpose`: the
  matrix `I - (1-α) Wᵀ` is invertible.

## Implementation notes

The shocks are parameters of the equilibrium: `IsCompetitiveEquilibrium` takes the vector `ε` of
log shocks, and `shockLaw`, the product of the laws `Fᵢ`, is the joint law of independent `εᵢ`.
The household's income is its wage `h` for its unit of labor plus the sectors' profits, which
vanish at a profit maximum since the technologies have constant returns to scale
(`profit_eq_zero_of_isProfitMaximizing`). The household's choice is main's `IsMarshallianDemand`,
and its utility main's Cobb–Douglas function `cobbDouglas`. With `n = 1`, the factor `1/(n - 1)`
in the coefficient of variation is Lean's `1/0 = 0`; with no sectors, the average degree is
`0/0 = 0`, the coefficient of variation is `0` and the influence vector is the empty vector.

## References

* D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of
  aggregate fluctuations", Econometrica 80 (2012), 1977–2016.
-/

@[expose] public section

open Matrix MeasureTheory

namespace Domains.Economics.InputOutput.CobbDouglasEconomy

/-- **Cobb–Douglas input–output economy.** An economy with a finite set $I$ of $n$ sectors has a
labor share $\alpha \in (0, 1)$, an input–output matrix $W = (w_{ij})$ with $w_{ij} \ge 0$ and
every row sum equal to one, $\sum_{j} w_{ij} = 1$, independent sectoral productivity shocks
$z_i = e^{\varepsilon_i}$, where $\varepsilon_i$ has the probability distribution $F_i$, and a
normalization constant $A > 0$. A representative household supplies one unit of labor inelastically
and has utility $A \prod_{i} c_i^{1/n}$ over consumption. Sector $i$ is competitive and produces
$$x_i = z_i^{\alpha}\, \ell_i^{\alpha} \prod_{j} x_{ij}^{(1-\alpha) w_{ij}}$$
from labor $\ell_i \ge 0$ and quantities $x_{ij} \ge 0$ of the goods $j$; $w_{ij}$ is the share of
good $j$ in sector $i$'s intermediate inputs.

Source: introduced here, for the economy of D. Acemoglu, V. M. Carvalho, A. Ozdaglar and
A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", Econometrica 80 (2012),
1977–2016 (read in the published article as posted by Columbia Business School), Section 2,
equations (1) and (2) and Assumption 1, which is stated there with the sectors numbered
$1, \dots, n$. -/
structure Economy (ι : Type*) [Fintype ι] where
  -- The labor share `α`.
  α : ℝ
  α_pos : 0 < α
  α_lt_one : α < 1
  -- The input–output matrix `W`.
  W : Matrix ι ι ℝ
  W_nonneg : ∀ i j, 0 ≤ W i j
  rowSum_eq_one : ∀ i, ∑ j, W i j = 1
  -- The law `Fᵢ` of the log shock `εᵢ` of sector `i`.
  F : ι → Measure ℝ
  isProbabilityMeasure_F : ∀ i, IsProbabilityMeasure (F i)
  -- The normalization constant `A` of the household's utility.
  A : ℝ
  A_pos : 0 < A

namespace Economy

variable {ι : Type*} [Fintype ι] (E : Economy ι)

-- Each law `Fᵢ` is a probability measure.
instance instIsProbabilityMeasureF (i : ι) : IsProbabilityMeasure (E.F i) :=
  E.isProbabilityMeasure_F i

/-- **Joint law of the shocks of the Cobb–Douglas input–output economy.** The log productivity
shocks $\varepsilon_i = \log z_i$ of the sectors are independent and $\varepsilon_i$ has the
distribution $F_i$: the vector $\varepsilon = (\varepsilon_i)_i$ has the product law
$\bigotimes_i F_i$.

Source: introduced here, for the shocks of D. Acemoglu, V. M. Carvalho, A. Ozdaglar and
A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", Econometrica 80 (2012),
1977–2016 (read in the published article as posted by Columbia Business School), Section 2, which
are stated there as independent shocks $z_i$ whose logarithms have the distributions $F_i$. -/
noncomputable def shockLaw : Measure (ι → ℝ) := Measure.pi E.F

-- The household's utility `A ∏ cᵢ^{1/n}`, main's Cobb–Douglas function with the exponents `1/n`.
noncomputable def utility (c : ι → ℝ) : ℝ :=
  MathlibExt.Economics.Producer.cobbDouglas E.A (fun _ => 1 / (Fintype.card ι : ℝ)) c

-- The output of sector `i` from labor `l` and input quantities `y`, at the log shocks `ε`.
noncomputable def output (ε : ι → ℝ) (i : ι) (l : ℝ) (y : ι → ℝ) : ℝ :=
  Real.exp (ε i) ^ E.α * l ^ E.α * ∏ j, y j ^ ((1 - E.α) * E.W i j)

-- The profit of sector `i` at prices `p` and wage `h` from labor `l` and input quantities `y`.
noncomputable def profit (ε p : ι → ℝ) (h : ℝ) (i : ι) (l : ℝ) (y : ι → ℝ) : ℝ :=
  p i * E.output ε i l y - h * l - ∑ j, p j * y j

-- Sector `i`'s plan of labor `l` and input quantities `y` maximizes its profit.
def IsProfitMaximizing (ε p : ι → ℝ) (h : ℝ) (i : ι) (l : ℝ) (y : ι → ℝ) : Prop :=
  0 ≤ l ∧ (∀ j, 0 ≤ y j) ∧ ∀ l' (y' : ι → ℝ), 0 ≤ l' → (∀ j, 0 ≤ y' j) →
    E.profit ε p h i l' y' ≤ E.profit ε p h i l y

/-- **Competitive equilibrium of the Cobb–Douglas input–output economy.** At the log shocks
$\varepsilon_i$, a *competitive equilibrium* consists of prices $p_i$, a wage $h$, consumption
$c_i$ and quantities $\ell_i, x_i, x_{ij}$ such that:
- the household maximizes utility: $c_i \ge 0$, $\sum_i p_i c_i \le h + \sum_i \pi_i$, and
  $A \prod_i c_i'^{1/n} \le A \prod_i c_i^{1/n}$ for every $c' \ge 0$ with
  $\sum_i p_i c_i' \le h + \sum_i \pi_i$, where $\pi_i = p_i x_i - h \ell_i - \sum_j p_j x_{ij}$
  is the profit of sector $i$, so that the household's income is its wage for its unit of labor
  and the sectors' profits;
- each sector maximizes profit:
  $x_i = z_i^{\alpha} \ell_i^{\alpha} \prod_j x_{ij}^{(1-\alpha) w_{ij}}$ with
  $z_i = e^{\varepsilon_i}$, and $\ell_i \ge 0$ and $x_{ij} \ge 0$ maximize
  $p_i z_i^{\alpha} \ell^{\alpha} \prod_j y_j^{(1-\alpha) w_{ij}} - h \ell - \sum_j p_j y_j$
  over all $\ell \ge 0$ and $y_j \ge 0$;
- markets clear: $c_i + \sum_j x_{ji} = x_i$ for every $i$ and $\sum_i \ell_i = 1$.

Source: introduced here, for the competitive equilibrium of D. Acemoglu, V. M. Carvalho,
A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", Econometrica 80
(2012), 1977–2016 (read in the published article as posted by Columbia Business School),
Appendix A, which is stated there without the household's budget. -/
def IsCompetitiveEquilibrium (ε p : ι → ℝ) (h : ℝ) (c l x : ι → ℝ) (X : Matrix ι ι ℝ) : Prop :=
  Economics.Consumer.IsMarshallianDemand E.utility {c' | ∀ i, 0 ≤ c' i} p
      (h + ∑ i, E.profit ε p h i (l i) (X i)) c ∧
    (∀ i, E.IsProfitMaximizing ε p h i (l i) (X i) ∧ x i = E.output ε i (l i) (X i)) ∧
    (∀ i, c i + ∑ j, X j i = x i) ∧ ∑ i, l i = 1

/-- **Degree of a sector.** If $w_{ji}$ is sector $j$'s input share for good $i$, then the
*degree* of sector $i$ is $d_i = \sum_j w_{ji}$, including the term $j=i$.

Source: D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of
aggregate fluctuations", Econometrica 80 (2012), 1977–2016 (read in the published article as
posted by Columbia Business School), Section 2, p. 1985. -/
def degree (i : ι) : ℝ := ∑ j, E.W j i

/-- **Average degree.** The *average degree* of an economy with $n$ sectors is
$\bar d = \frac1n \sum_{i} d_i$, where $d_i = \sum_j w_{ji}$ is the degree of sector $i$. With no
sectors, $n = 0$, it is read as $0/0 = 0$.

Source: D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of
aggregate fluctuations", Econometrica 80 (2012), 1977–2016 (read in the published article as
posted by Columbia Business School), Section 3.3, Definition 1. -/
noncomputable def averageDegree : ℝ := (∑ i, E.degree i) / Fintype.card ι

/-- **Coefficient of variation of the degrees.** For an economy with $n$ sectors, degrees
$d_i = \sum_j w_{ji}$ and average degree $\bar d$, the *coefficient of variation* of the degrees is
$$CV = \frac{1}{\bar d} \Bigl[\frac{1}{n-1} \sum_{i} (d_i - \bar d)^2\Bigr]^{1/2}.$$
For $n = 1$ the factor $\frac{1}{n-1}$ is read as $0$, and with no sectors the factor
$\frac{1}{\bar d}$ is read as $\frac10 = 0$; in both cases $CV = 0$.

Source: D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of
aggregate fluctuations", Econometrica 80 (2012), 1977–2016 (read in the published article as
posted by Columbia Business School), Section 3.3, Definition 1. -/
noncomputable def coefficientOfVariation : ℝ :=
  1 / E.averageDegree *
    Real.sqrt (1 / ((Fintype.card ι : ℝ) - 1) * ∑ i, (E.degree i - E.averageDegree) ^ 2)

/-- **Influence vector.** For an economy with $n$ sectors, labor share $\alpha$ and input–output
matrix $W$, the *influence vector* is
$$v = \frac{\alpha}{n} \bigl[I - (1-\alpha) W^{\top}\bigr]^{-1} \mathbf 1.$$

Source: D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of
aggregate fluctuations", Econometrica 80 (2012), 1977–2016 (read in the published article as
posted by Columbia Business School), Section 2, equation (4). -/
noncomputable def influenceVector [DecidableEq ι] : ι → ℝ :=
  (E.α / Fintype.card ι) • ((1 - (1 - E.α) • E.Wᵀ)⁻¹ *ᵥ fun _ => 1)

/-- **The Leontief inverse in the influence vector exists.** For an economy with labor share
$\alpha \in (0, 1)$ and input–output matrix $W$ with nonnegative entries and row sums one, the
matrix $I - (1-\alpha) W^{\top}$ is invertible.

Source: derived here, for the Leontief inverse in the influence vector of D. Acemoglu,
V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations",
Econometrica 80 (2012), 1977–2016 (read in the published article as posted by Columbia Business
School), Section 2, equation (4) (p. 1985), which is written there without a statement that it
exists. -/
theorem isUnit_one_sub_smul_transpose [DecidableEq ι] : IsUnit (1 - (1 - E.α) • E.Wᵀ) := by
  have h : IsUnit (1 - (1 - E.α) • E.W) :=
    MathlibExt.Economics.InputOutput.isUnit_one_sub_of_rowSum_lt_one
      (fun i j => mul_nonneg (sub_nonneg.2 E.α_lt_one.le) (E.W_nonneg i j))
      (fun i => by
        change ∑ j, (1 - E.α) * E.W i j < 1
        rw [← Finset.mul_sum, E.rowSum_eq_one, mul_one]
        linarith [E.α_pos])
  rw [← isUnit_transpose, transpose_sub, transpose_one, transpose_smul, transpose_transpose]
  exact h

-- The output is homogeneous of degree one: scaling labor and inputs by `t > 0` scales it by `t`.
theorem output_smul (ε : ι → ℝ) (i : ι) {t l : ℝ} (ht : 0 < t) (hl : 0 ≤ l) {y : ι → ℝ}
    (hy : ∀ j, 0 ≤ y j) : E.output ε i (t * l) (fun j => t * y j) = t * E.output ε i l y := by
  have hprod : ∏ j, (t * y j) ^ ((1 - E.α) * E.W i j) =
      t ^ (1 - E.α) * ∏ j, y j ^ ((1 - E.α) * E.W i j) := by
    rw [Finset.prod_congr rfl fun j _ => Real.mul_rpow ht.le (hy j), Finset.prod_mul_distrib,
      ← Real.rpow_sum_of_pos ht, ← Finset.mul_sum, E.rowSum_eq_one, mul_one]
  have hα : t ^ E.α * t ^ (1 - E.α) = t := by
    rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
  simp only [output]
  rw [Real.mul_rpow ht.le hl, hprod]
  linear_combination (Real.exp (ε i) ^ E.α * l ^ E.α * ∏ j, y j ^ ((1 - E.α) * E.W i j)) * hα

-- With constant returns to scale, a profit-maximizing plan earns zero profit.
theorem profit_eq_zero_of_isProfitMaximizing {ε p : ι → ℝ} {h : ℝ} {i : ι} {l : ℝ}
    {y : ι → ℝ} (hmax : E.IsProfitMaximizing ε p h i l y) : E.profit ε p h i l y = 0 := by
  obtain ⟨hl, hy, hle⟩ := hmax
  have hzero : E.profit ε p h i 0 (fun _ => 0) = 0 := by
    simp [profit, output, Real.zero_rpow E.α_pos.ne']
  have htwo : E.profit ε p h i (2 * l) (fun j => 2 * y j) = 2 * E.profit ε p h i l y := by
    have hsum : ∑ j, p j * (2 * y j) = 2 * ∑ j, p j * y j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [profit, E.output_smul ε i two_pos hl hy, hsum]
    ring
  have h0 := hle 0 (fun _ => 0) le_rfl fun _ => le_rfl
  have h2 := hle (2 * l) (fun j => 2 * y j) (by positivity) fun j => by linarith [hy j]
  rw [hzero] at h0
  rw [htwo] at h2
  linarith

end Economy

end Domains.Economics.InputOutput.CobbDouglasEconomy
