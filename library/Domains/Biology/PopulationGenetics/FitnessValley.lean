/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.BranchingProcess.KilledLinearBirthDeathAbsorption

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

/-!
# Success probability of a mutant lineage in a fitness valley

An asexual population must acquire `K ≥ 2` mutations in a fixed order to reach a beneficial
genotype (Weissman, Desai, Fisher and Feldman 2009, Section II). An individual carrying `k` of
them has fitness `w_0 = 1`, `w_k = 1 - δ_k` with `0 ≤ δ_k < 1` for `1 ≤ k ≤ K - 1`, and
`w_K = 1 + s`, and mutates to the next genotype at rate `μ_k` (`IsFitnessValley`). While the
intermediate genotypes are rare, each `k`-mutant independently dies at rate `1`, divides into two
`k`-mutants at rate `1 - δ_k` and produces a `(k + 1)`-mutant at rate `μ_k`. A mutant is
*successful* if some descendant is a `K`-mutant whose lineage establishes, and `p_K` is the
probability that a `K`-mutant is successful.

Following the source (Section IV.A, Eq. (8)), each `(k + 1)`-mutant that a `k`-mutant lineage
produces is successful with probability `p_{k+1}`, independently, so successful `(k + 1)`-mutants
arise at rate `μ_k p_{k+1}` per `k`-mutant, and a `k`-mutant is successful when its lineage
produces one. Taking that birth as a killing, the `k`-mutant lineage is the linear birth–death
process with killing of `MathlibExt.Probability.KilledLinearBirthDeath` with birth rate `1 - δ_k`,
death rate `1` and killing rate `μ_k p_{k+1}`. The *reduced success probability* `successProb` is
defined by this reduction, as that killing probability; that it is the probability that a
`k`-mutant of the multitype process is successful is the source's reduction, which the definition
takes as given rather than derives. The main theorem `successProb_eq_and_bounds` gives the exact
recursion for the reduced success probability (Eq. (12)), its first-step quadratic (Eq. (50)),
and explicit two-sided bounds for the approximations of Eqs. (13)–(15) and for `p_K ≈ s`.

## Main definitions

* `IsFitnessValley K δ μ pK`: the hypotheses of the model.
* `successProb K δ μ pK k`: the reduced success probability `p_k` of a `k`-mutant.

## Main results

* `successProb_eq_and_bounds`: Eqs. (12)–(15) and (50) of the source for the reduced success
  probability, with each approximation given as an explicit two-sided bound.

## Conventions

Time is measured in units of the death rate `1`; `δ_k`, `μ_k` and `1 - δ_k` are rates per
individual per unit time, as in the source, not the diffusion-scaled parameters of
`Domains/Biology/README.md`. The source's population is haploid, of `N` individuals; `N` enters
only through the source's value of `p_K` (item 6 of `successProb_eq_and_bounds`). Only the values
of `δ` and `μ` at `1 ≤ k ≤ K - 1` enter. Each `k`-mutant lineage is described by the forward
equations of its laws, through `MathlibExt.Probability.KilledLinearBirthDeath.killingProb`, as the
source's reduction (Eq. (8)) allows, rather than by a path of the multitype branching process.
Each `≈` of the source is stated as a two-sided bound whose relative error vanishes in the
source's regime.

## References

* D. B. Weissman, M. M. Desai, D. S. Fisher and M. W. Feldman, *The rate at which asexual
  populations cross fitness valleys*, Theor. Popul. Biol. 75 (2009), 286–300,
  doi:10.1016/j.tpb.2009.02.006: Section II and Eq. (1) (the model), Section III and IV.A
  (`p_K`, Eqs. (8)–(15)), Appendix C (Eq. (50)).
-/

@[expose] public section

open Set

open MathlibExt.Probability.KilledLinearBirthDeath

namespace Domains.Biology.PopulationGenetics.FitnessValley

/-- **Hypotheses of the fitness-valley model** of Weissman, Desai, Fisher and Feldman (2009,
Section II and Eq. (1)). An asexual population acquires `K` mutations in a fixed order; an
individual carrying `k` of them has fitness `w_0 = 1`, `w_k = 1 - δ_k` for `1 ≤ k ≤ K - 1` and
`w_K = 1 + s`, and mutates to the next genotype at rate `μ_k`. While the intermediate genotypes
are rare, each `k`-mutant with `1 ≤ k ≤ K - 1` independently dies at rate `1`, divides into two
`k`-mutants at rate `1 - δ_k` and produces a `(k + 1)`-mutant at rate `μ_k`. A mutant is
successful if some descendant is a `K`-mutant whose lineage establishes, and `pK` is the
probability that a `K`-mutant is successful. The hypotheses are `K ≥ 2`, `0 ≤ δ_k < 1` and
`μ_k ≥ 0` for `1 ≤ k ≤ K - 1`, and `0 ≤ pK ≤ 1`; the values of `δ` and `μ` at other indices do
not enter. -/
structure IsFitnessValley (K : ℕ) (δ μ : ℕ → ℝ) (pK : ℝ) : Prop where
  /-- At least two mutations, so at least one intermediate genotype. -/
  two_le : 2 ≤ K
  /-- The intermediate genotypes are neutral or deleterious: `δ_k ≥ 0`. -/
  delta_nonneg : ∀ k, 1 ≤ k → k < K → 0 ≤ δ k
  /-- The intermediate genotypes divide: `δ_k < 1`, so `w_k = 1 - δ_k > 0`. -/
  delta_lt_one : ∀ k, 1 ≤ k → k < K → δ k < 1
  /-- The mutation rates of the intermediate genotypes are nonnegative. -/
  mu_nonneg : ∀ k, 1 ≤ k → k < K → 0 ≤ μ k
  /-- The success probability of a `K`-mutant is nonnegative. -/
  pK_nonneg : 0 ≤ pK
  /-- The success probability of a `K`-mutant is at most `1`. -/
  pK_le_one : pK ≤ 1

/-- **The reduced success probability** `p_k = successProb K δ μ pK k` of a `k`-mutant in the
fitness-valley model, defined downwards from `p_K = pK` by the reduction of Weissman, Desai, Fisher
and Feldman (2009, Section IV.A, Eq. (8), and Appendix C): for `k < K`, `p_k` is the probability
`killingProb (1 - δ_k) 1 (μ_k p_{k+1}) 1` that the linear birth–death process with killing with
birth rate `1 - δ_k`, death rate `1` and killing rate `μ_k p_{k+1}`, started from one individual,
is ever killed; for `k ≥ K`, `successProb K δ μ pK k = pK`. In the source's reduction, each
`(k + 1)`-mutant that a `k`-mutant lineage produces is successful with probability `p_{k+1}`,
independently, so the lineage produces successful `(k + 1)`-mutants at rate `μ_k p_{k+1}` per
`k`-mutant, the births of unsuccessful ones leave the `k`-mutants unchanged, and a `k`-mutant is
successful when its lineage produces a successful `(k + 1)`-mutant, the killing here. That `p_k` is
then the probability that a `k`-mutant of the source's multitype branching process is successful
(some descendant is a `K`-mutant whose lineage establishes) is the source's claim, which this
definition takes as given rather than derives. -/
noncomputable def successProb (K : ℕ) (δ μ : ℕ → ℝ) (pK : ℝ) (k : ℕ) : ℝ :=
  if _h : k < K then killingProb (1 - δ k) 1 (μ k * successProb K δ μ pK (k + 1)) 1 else pK
termination_by K - k
decreasing_by omega

variable {K : ℕ} {δ μ : ℕ → ℝ} {pK : ℝ}

-- The recursion of `successProb` below `K`.
theorem successProb_of_lt {k : ℕ} (hk : k < K) :
    successProb K δ μ pK k =
      killingProb (1 - δ k) 1 (μ k * successProb K δ μ pK (k + 1)) 1 := by
  rw [successProb, dite_eq_left hk]

-- `successProb K δ μ pK k = pK` for `k ≥ K`.
theorem successProb_of_le {k : ℕ} (hk : K ≤ k) : successProb K δ μ pK k = pK := by
  rw [successProb, dite_eq_right (not_lt.2 hk)]

-- The success probabilities `p_k`, `k ≥ 1`, lie in `[0, 1]`.
theorem successProb_mem_Icc (h : IsFitnessValley K δ μ pK) {k : ℕ} (hk : 1 ≤ k) :
    successProb K δ μ pK k ∈ Icc (0 : ℝ) 1 := by
  induction hm : K - k generalizing k with
  | zero =>
    rw [successProb_of_le (by omega)]
    exact ⟨h.pK_nonneg, h.pK_le_one⟩
  | succ m ih =>
    have hkK : k < K := by omega
    rw [successProb_of_lt hkK]
    have hq := ih (k := k + 1) (by omega) (by omega)
    exact killingProb_mem_Icc (by linarith [h.delta_lt_one k hk hkK]) zero_le_one
      (mul_nonneg (h.mu_nonneg k hk hkK) hq.1) 1

-- One step of the recursion (Eq. (12)): for `0 ≤ δ₀ < 1` and `y ≥ 0`, the killing probability
-- with birth rate `1 - δ₀`, death rate `1` and killing rate `y`.
theorem killingProb_step {δ₀ y : ℝ} (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ < 1) (hy : 0 ≤ y) :
    killingProb (1 - δ₀) 1 y 1 = (-δ₀ - y + √((δ₀ - y) ^ 2 + 4 * y)) / (2 * (1 - δ₀)) := by
  rw [killingProb_one_eq (by linarith) zero_le_one hy (Or.inr (by linarith))]
  have : (1 - δ₀ + 1 + y) ^ 2 - 4 * (1 - δ₀) * 1 = (δ₀ - y) ^ 2 + 4 * y := by ring
  rw [this]
  ring

/-! ### One step: the exact value and its approximations -/

-- The exact one-step value, Eq. (12).
private noncomputable def stepP (a y : ℝ) : ℝ := (-a - y + √((a - y) ^ 2 + 4 * y)) / (2 * (1 - a))

-- Its approximation, Eq. (13).
private noncomputable def stepG (a y : ℝ) : ℝ := (-a + √(a ^ 2 + 4 * y)) / 2

section Step

variable {a y : ℝ}

private lemma stepP_quadratic (ha1 : a < 1) (hy : 0 ≤ y) :
    (1 - a) * stepP a y ^ 2 + (a + y) * stepP a y - y = 0 := by
  have hD := Real.sq_sqrt (show 0 ≤ (a - y) ^ 2 + 4 * y by positivity)
  unfold stepP
  set D := √((a - y) ^ 2 + 4 * y)
  have h1 : (1 - a) ≠ 0 := by linarith
  have key : (1 - a) * ((-a - y + D) / (2 * (1 - a))) ^ 2 + (a + y) * ((-a - y + D) / (2 * (1 - a)))
      - y = (D ^ 2 - (a + y) ^ 2 - 4 * (1 - a) * y) / (4 * (1 - a)) := by
    field_simp
    ring
  rw [key, hD]
  ring

private lemma stepP_nonneg (ha1 : a < 1) (hy : 0 ≤ y) : 0 ≤ stepP a y := by
  unfold stepP
  have hle : a + y ≤ √((a - y) ^ 2 + 4 * y) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  exact div_nonneg (by linarith) (by linarith)

-- The first-step quadratic `Q x = (1 - a) x² + (a + y) x - y` is negative below `stepP a y` and
-- positive above it, on `[0, ∞)`.
private lemma le_stepP_of_quad_nonpos (ha0 : 0 ≤ a) (ha1 : a < 1) (hy : 0 ≤ y) {x : ℝ}
    (hq : (1 - a) * x ^ 2 + (a + y) * x - y ≤ 0) : x ≤ stepP a y := by
  have hp := stepP_quadratic ha1 hy
  have hp0 := stepP_nonneg ha1 hy
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hx0 : 0 < x := hp0.trans_lt hlt
  have hpos : 0 < (x - stepP a y) * ((1 - a) * (x + stepP a y) + a + y) :=
    mul_pos (by linarith) (by nlinarith)
  nlinarith

private lemma stepP_le_of_quad_nonneg (ha0 : 0 ≤ a) (ha1 : a < 1) (hy : 0 ≤ y) {x : ℝ}
    (hx : 0 ≤ x) (hq : 0 ≤ (1 - a) * x ^ 2 + (a + y) * x - y) : stepP a y ≤ x := by
  have hp := stepP_quadratic ha1 hy
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hp0 : 0 < stepP a y := hx.trans_lt hlt
  have hneg : (x - stepP a y) * ((1 - a) * (x + stepP a y) + a + y) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
  nlinarith

private lemma stepG_sq_add (hy : 0 ≤ y) : stepG a y ^ 2 + a * stepG a y = y := by
  have hE := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 * y by positivity)
  unfold stepG
  linear_combination hE / 4

private lemma stepG_nonneg (hy : 0 ≤ y) : 0 ≤ stepG a y := by
  unfold stepG
  have : a ≤ √(a ^ 2 + 4 * y) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

private lemma stepP_le_stepG (ha0 : 0 ≤ a) (ha1 : a < 1) (hy : 0 ≤ y) :
    stepP a y ≤ stepG a y := by
  have hg := stepG_sq_add (a := a) hy
  have hg0 := stepG_nonneg (a := a) hy
  refine stepP_le_of_quad_nonneg ha0 ha1 hy hg0 ?_
  have : (1 - a) * stepG a y ^ 2 + (a + y) * stepG a y - y = stepG a y ^ 3 := by
    linear_combination (1 - stepG a y) * hg
  rw [this]
  positivity

private lemma stepG_le_sqrt (ha0 : 0 ≤ a) (hy : 0 ≤ y) : stepG a y ≤ √y := by
  unfold stepG
  have hs := Real.sq_sqrt hy
  have hs0 := Real.sqrt_nonneg y
  have : √(a ^ 2 + 4 * y) ≤ a + 2 * √y := by
    calc √(a ^ 2 + 4 * y) ≤ √((a + 2 * √y) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = a + 2 * √y := Real.sqrt_sq (by positivity)
  linarith

private lemma sqrt_sub_le_stepG (hy : 0 ≤ y) : √y - a / 2 ≤ stepG a y := by
  unfold stepG
  have hs := Real.sq_sqrt hy
  have hs0 := Real.sqrt_nonneg y
  have : 2 * √y ≤ √(a ^ 2 + 4 * y) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])
  linarith

private lemma one_sub_stepG_mul_le (ha0 : 0 ≤ a) (ha1 : a < 1) (hy : 0 ≤ y) :
    (1 - stepG a y) * stepG a y ≤ stepP a y := by
  have hg := stepG_sq_add (a := a) hy
  have hg0 := stepG_nonneg (a := a) hy
  set g := stepG a y
  rcases le_or_gt g 1 with hg1 | hg1
  · refine le_stepP_of_quad_nonpos ha0 ha1 hy ?_
    have : (1 - a) * ((1 - g) * g) ^ 2 + (a + y) * ((1 - g) * g) - y =
        -a * g ^ 2 * (1 - g + g ^ 2) - g ^ 3 := by
      linear_combination (1 - g + g ^ 2) * hg
    rw [this]
    have : 0 ≤ 1 - g + g ^ 2 := by nlinarith [sq_nonneg (g - 1 / 2)]
    nlinarith [mul_nonneg (mul_nonneg ha0 (sq_nonneg g)) this, pow_nonneg hg0 3]
  · have := stepP_nonneg ha1 hy
    nlinarith

private lemma stepG_le_div (ha : 0 < a) (hy : 0 ≤ y) : stepG a y ≤ y / a := by
  unfold stepG
  have hsq : (a + 2 * y / a) ^ 2 = a ^ 2 + 4 * y + (2 * y / a) ^ 2 := by
    field_simp
    ring
  have : √(a ^ 2 + 4 * y) ≤ a + 2 * y / a := by
    calc √(a ^ 2 + 4 * y) ≤ √((a + 2 * y / a) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (2 * y / a)])
      _ = a + 2 * y / a := Real.sqrt_sq (by positivity)
  have h2 : 2 * y / a = 2 * (y / a) := by ring
  linarith

private lemma div_mul_le_stepG (ha : 0 < a) (hy : 0 ≤ y) :
    y / a * (1 - y / a ^ 2) ≤ stepG a y := by
  have hE := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 * y by positivity)
  have hg0 := stepG_nonneg (a := a) hy
  have hle := stepG_le_div ha hy
  -- `g (a + E) = 2 y` and `E ≤ a + 2 y / a`
  have hprod : stepG a y * (a + √(a ^ 2 + 4 * y)) = 2 * y := by
    unfold stepG
    linear_combination hE / 2
  have hEle : √(a ^ 2 + 4 * y) ≤ a + 2 * (y / a) := by
    unfold stepG at hle
    linarith
  set g := stepG a y
  set u := y / a ^ 2 with hu
  have hya : y / a = a * u := by
    rw [hu]
    field_simp
  have hy' : y = a ^ 2 * u := by
    rw [hu]
    field_simp
  have hu0 : 0 ≤ u := by positivity
  rw [hya]
  -- `2 y ≤ g (2 a + 2 a u)`, so `a u ≤ g (1 + u)`
  have h1 : 2 * y ≤ g * (2 * a + 2 * (a * u)) := by
    rw [← hprod, ← hya]
    nlinarith
  have h2 : a * u ≤ g * (1 + u) := by
    rw [hy'] at h1
    nlinarith
  rcases le_or_gt u 1 with hu1 | hu1
  · nlinarith [mul_nonneg hg0 (sq_nonneg u)]
  · nlinarith

end Step

/-! ### Iterating the bounds -/

-- The product `p_K ^ (1 / 2 ^ (K - k)) ∏_{j=k}^{K-1} μ_j ^ (1 / 2 ^ (j + 1 - k))` of the
-- effectively neutral regime, and `p_K ∏_{j=k}^{K-1} μ_j / δ_j` of the strongly deleterious one.
private noncomputable def neutralProd (K : ℕ) (μ : ℕ → ℝ) (pK : ℝ) (k : ℕ) : ℝ :=
  pK ^ ((1 / 2 : ℝ) ^ (K - k)) * ∏ j ∈ Finset.Ico k K, μ j ^ ((1 / 2 : ℝ) ^ (j + 1 - k))

private noncomputable def deleteriousProd (K : ℕ) (δ μ : ℕ → ℝ) (pK : ℝ) (k : ℕ) : ℝ :=
  pK * ∏ j ∈ Finset.Ico k K, μ j / δ j

private lemma neutralProd_self : neutralProd K μ pK K = pK := by
  simp [neutralProd]

private lemma neutralProd_nonneg (hμ : ∀ j, 1 ≤ j → j < K → 0 ≤ μ j) (hpK : 0 ≤ pK) {k : ℕ}
    (hk : 1 ≤ k) : 0 ≤ neutralProd K μ pK k := by
  unfold neutralProd
  refine mul_nonneg (Real.rpow_nonneg hpK _) (Finset.prod_nonneg fun j hj ↦ Real.rpow_nonneg ?_ _)
  rw [Finset.mem_Ico] at hj
  exact hμ j (by omega) hj.2

private lemma neutralProd_of_lt (hμ : ∀ j, 1 ≤ j → j < K → 0 ≤ μ j) (hpK : 0 ≤ pK) {k : ℕ}
    (hk : 1 ≤ k) (hkK : k < K) :
    neutralProd K μ pK k = √(μ k * neutralProd K μ pK (k + 1)) := by
  have hμk := hμ k hk hkK
  have hμ' : ∀ j ∈ Finset.Ico (k + 1) K, 0 ≤ μ j ^ ((1 / 2 : ℝ) ^ (j + 1 - (k + 1))) :=
    fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact Real.rpow_nonneg (hμ j (by omega) hj.2) _
  unfold neutralProd
  rw [Finset.prod_eq_prod_Ico_succ_bot hkK, Real.sqrt_eq_rpow,
    Real.mul_rpow hμk (mul_nonneg (Real.rpow_nonneg hpK _) (Finset.prod_nonneg hμ')),
    Real.mul_rpow (Real.rpow_nonneg hpK _) (Finset.prod_nonneg hμ'),
    ← Real.finsetProd_rpow _ _ hμ', ← Real.rpow_mul hpK]
  have hK : (1 / 2 : ℝ) ^ (K - k) = (1 / 2) ^ (K - (k + 1)) * (1 / 2) := by
    rw [← pow_succ]
    congr 1
    omega
  have hk1 : (1 / 2 : ℝ) ^ (k + 1 - k) = 1 / 2 := by
    rw [Nat.add_sub_cancel_left, pow_one]
  have hprod : ∏ j ∈ Finset.Ico (k + 1) K, μ j ^ ((1 / 2 : ℝ) ^ (j + 1 - k)) =
      ∏ j ∈ Finset.Ico (k + 1) K, (μ j ^ ((1 / 2 : ℝ) ^ (j + 1 - (k + 1)))) ^ (1 / 2 : ℝ) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [← Real.rpow_mul (hμ j (by omega) hj.2), ← pow_succ]
    congr 2
    omega
  rw [hK, hk1, hprod]
  ring

private lemma deleteriousProd_self : deleteriousProd K δ μ pK K = pK := by
  simp [deleteriousProd]

private lemma deleteriousProd_of_lt {k : ℕ} (hkK : k < K) :
    deleteriousProd K δ μ pK k = μ k / δ k * deleteriousProd K δ μ pK (k + 1) := by
  unfold deleteriousProd
  rw [Finset.prod_eq_prod_Ico_succ_bot hkK]
  ring

private lemma deleteriousProd_nonneg (hδ : ∀ j, 1 ≤ j → j < K → 0 ≤ δ j)
    (hμ : ∀ j, 1 ≤ j → j < K → 0 ≤ μ j) (hpK : 0 ≤ pK) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ deleteriousProd K δ μ pK k := by
  unfold deleteriousProd
  refine mul_nonneg hpK (Finset.prod_nonneg fun j hj ↦ ?_)
  rw [Finset.mem_Ico] at hj
  exact div_nonneg (hμ j (by omega) hj.2) (hδ j (by omega) hj.2)

-- The value of `p_k` for `1 ≤ k < K`, in terms of `stepP`.
private lemma successProb_eq_stepP (h : IsFitnessValley K δ μ pK) {k : ℕ} (hk : 1 ≤ k)
    (hkK : k < K) :
    successProb K δ μ pK k = stepP (δ k) (μ k * successProb K δ μ pK (k + 1)) := by
  rw [successProb_of_lt hkK, killingProb_step (h.delta_nonneg k hk hkK) (h.delta_lt_one k hk hkK)
    (mul_nonneg (h.mu_nonneg k hk hkK) (successProb_mem_Icc h (by omega)).1)]
  rfl

-- The effectively neutral regime, by downward induction from `p_K = pK`.
private lemma neutral_bounds (h : IsFitnessValley K δ μ pK) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hreg : ∀ k, 1 ≤ k → k < K →
      δ k ≤ 2 * η * √(μ k * successProb K δ μ pK (k + 1)) ∧
        √(μ k * successProb K δ μ pK (k + 1)) ≤ η)
    {k : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) :
    (1 - η) ^ 4 * neutralProd K μ pK k ≤ successProb K δ μ pK k ∧
      successProb K δ μ pK k ≤ neutralProd K μ pK k := by
  have hc0 : 0 ≤ 1 - η := by linarith
  induction hm : K - k generalizing k with
  | zero =>
    have hk' : k = K := by omega
    subst hk'
    rw [successProb_of_le le_rfl, neutralProd_self]
    refine ⟨?_, le_rfl⟩
    have : (1 - η) ^ 4 ≤ 1 := pow_le_one₀ hc0 (by linarith)
    nlinarith [h.pK_nonneg]
  | succ m ih =>
    have hkK' : k < K := by omega
    obtain ⟨ih1, ih2⟩ := ih (k := k + 1) (by omega) (by omega) (by omega)
    have hμk := h.mu_nonneg k hk hkK'
    have hδ0 := h.delta_nonneg k hk hkK'
    have hδ1 := h.delta_lt_one k hk hkK'
    have hq0 := (successProb_mem_Icc h (k := k + 1) (by omega)).1
    have hF0 := neutralProd_nonneg h.mu_nonneg h.pK_nonneg (k := k + 1) (by omega)
    set q := successProb K δ μ pK (k + 1)
    set F := neutralProd K μ pK (k + 1)
    have hy0 : 0 ≤ μ k * q := mul_nonneg hμk hq0
    rw [successProb_eq_stepP h hk hkK', neutralProd_of_lt h.mu_nonneg h.pK_nonneg hk hkK']
    obtain ⟨hδreg, hsreg⟩ := hreg k hk hkK'
    set s := √(μ k * q) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    constructor
    · -- `p_k ≥ (1 - √y) g ≥ (1 - η)² √y ≥ (1 - η)⁴ √(μ_k F)`
      have h1 := one_sub_stepG_mul_le hδ0 hδ1 hy0
      have h2 := stepG_le_sqrt hδ0 hy0
      have h3 := sqrt_sub_le_stepG (a := δ k) hy0
      have h4 : (1 - η) ^ 2 * s ≤ stepP (δ k) (μ k * q) := by
        have hgs : (1 - η) * s ≤ stepG (δ k) (μ k * q) := by nlinarith
        have hsg : stepG (δ k) (μ k * q) ≤ η := h2.trans hsreg
        nlinarith [stepG_nonneg (a := δ k) hy0]
      have h5 : (1 - η) ^ 2 * √(μ k * F) ≤ s := by
        have : √(μ k * ((1 - η) ^ 4 * F)) = (1 - η) ^ 2 * √(μ k * F) := by
          rw [show μ k * ((1 - η) ^ 4 * F) = ((1 - η) ^ 2) ^ 2 * (μ k * F) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        rw [← this, hs]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ih1 hμk)
      calc (1 - η) ^ 4 * √(μ k * F) = (1 - η) ^ 2 * ((1 - η) ^ 2 * √(μ k * F)) := by ring
        _ ≤ (1 - η) ^ 2 * s := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ _ := h4
    · -- `p_k ≤ g ≤ √y ≤ √(μ_k F)`
      calc stepP (δ k) (μ k * q) ≤ stepG (δ k) (μ k * q) := stepP_le_stepG hδ0 hδ1 hy0
        _ ≤ s := stepG_le_sqrt hδ0 hy0
        _ ≤ √(μ k * F) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ih2 hμk)

-- The strongly deleterious regime, by downward induction from `p_K = pK`.
private lemma deleterious_bounds (h : IsFitnessValley K δ μ pK) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1)
    (hreg : ∀ k, 1 ≤ k → k < K →
      0 < δ k ∧ 2 * √(μ k * successProb K δ μ pK (k + 1)) ≤ η * δ k)
    {k : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) :
    (1 - η) ^ (K - k) * deleteriousProd K δ μ pK k ≤ successProb K δ μ pK k ∧
      successProb K δ μ pK k ≤ deleteriousProd K δ μ pK k := by
  have hc0 : 0 ≤ 1 - η := by linarith
  induction hm : K - k generalizing k with
  | zero =>
    have hk' : k = K := by omega
    subst hk'
    rw [successProb_of_le le_rfl, deleteriousProd_self, pow_zero, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    have hkK' : k < K := by omega
    obtain ⟨ih1, ih2⟩ := ih (k := k + 1) (by omega) (by omega) (by omega)
    have hμk := h.mu_nonneg k hk hkK'
    have hδ1 := h.delta_lt_one k hk hkK'
    obtain ⟨hδpos, hsreg⟩ := hreg k hk hkK'
    have hq0 := (successProb_mem_Icc h (k := k + 1) (by omega)).1
    have hG0 := deleteriousProd_nonneg h.delta_nonneg h.mu_nonneg h.pK_nonneg (k := k + 1)
      (by omega)
    set q := successProb K δ μ pK (k + 1)
    set G := deleteriousProd K δ μ pK (k + 1)
    have hy0 : 0 ≤ μ k * q := mul_nonneg hμk hq0
    rw [successProb_eq_stepP h hk hkK', deleteriousProd_of_lt hkK', pow_succ]
    set y := μ k * q with hydef
    have hs0 : 0 ≤ √y := Real.sqrt_nonneg _
    have hsq : √y ^ 2 = y := Real.sq_sqrt hy0
    constructor
    · -- `p_k ≥ (1 - √y) (y / δ_k) (1 - y / δ_k²) ≥ (1 - η) y / δ_k`
      have hg0 := stepG_nonneg (a := δ k) hy0
      have hgs := stepG_le_sqrt hδpos.le hy0
      have hgl := div_mul_le_stepG hδpos hy0
      have h1 := one_sub_stepG_mul_le hδpos.le hδ1 hy0
      have hs2 : √y ≤ η / 2 := by nlinarith [mul_nonneg hη0 (sub_nonneg.2 hδ1.le)]
      have h4y : 4 * y ≤ η ^ 2 * δ k ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hsreg)
          (add_nonneg (mul_nonneg hη0 hδpos.le) (mul_nonneg zero_le_two hs0))]
      have hu : y / δ k ^ 2 ≤ η ^ 2 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hyd0 : 0 ≤ y / δ k := div_nonneg hy0 hδpos.le
      have hgl' : y / δ k * (1 - η ^ 2 / 4) ≤ stepG (δ k) y :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith) hyd0) hgl
      have hfac : 1 - η ≤ (1 - η / 2) * (1 - η ^ 2 / 4) := by
        nlinarith [mul_nonneg hη0 (sq_nonneg (η - 1)), sq_nonneg η]
      have hp1 : (1 - η) * (y / δ k) ≤ stepP (δ k) y := by
        calc (1 - η) * (y / δ k) ≤ (1 - η / 2) * (y / δ k * (1 - η ^ 2 / 4)) := by
              nlinarith [mul_le_mul_of_nonneg_left hfac hyd0]
          _ ≤ (1 - stepG (δ k) y) * stepG (δ k) y :=
              mul_le_mul (by linarith) hgl' (mul_nonneg hyd0 (by nlinarith)) (by linarith)
          _ ≤ _ := h1
      have hyq : y / δ k = μ k / δ k * q := by
        rw [hydef]
        ring
      have hy' : (1 - η) ^ m * (μ k / δ k * G) ≤ y / δ k := by
        rw [hyq]
        calc (1 - η) ^ m * (μ k / δ k * G) = μ k / δ k * ((1 - η) ^ m * G) := by ring
          _ ≤ μ k / δ k * q := mul_le_mul_of_nonneg_left ih1 (div_nonneg hμk hδpos.le)
      calc (1 - η) ^ m * (1 - η) * (μ k / δ k * G)
          = (1 - η) * ((1 - η) ^ m * (μ k / δ k * G)) := by ring
        _ ≤ (1 - η) * (y / δ k) := mul_le_mul_of_nonneg_left hy' hc0
        _ ≤ _ := hp1
    · -- `p_k ≤ y / δ_k ≤ μ_k G / δ_k`
      calc stepP (δ k) y ≤ stepG (δ k) y := stepP_le_stepG hδpos.le hδ1 hy0
        _ ≤ y / δ k := stepG_le_div hδpos hy0
        _ ≤ μ k / δ k * G := by
          rw [hydef, mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left ih2 (div_nonneg hμk hδpos.le)

/-! ### The main theorem -/

/-- **Recursion and explicit bounds for the reduced success probability in a fitness valley**
(Weissman, Desai, Fisher and Feldman 2009, Eqs. (12)–(15) and (50)). Assume the hypotheses of the
fitness-valley model (`IsFitnessValley K δ μ pK`: `K ≥ 2`, `0 ≤ δ_k < 1` and `μ_k ≥ 0` for
`1 ≤ k ≤ K - 1`, and `0 ≤ p_K ≤ 1`), let `p_k = successProb K δ μ pK k` be the reduced success
probability of a `k`-mutant, defined by the source's reduction (Eq. (8)) as a killing probability
(`successProb`; by the source, it is the success probability of a `k`-mutant of its multitype
branching process, which this theorem does not state), and write `y_k = μ_k p_{k+1}` and
`g_k = (-δ_k + √(δ_k² + 4 y_k)) / 2`. Then:

1. (Eqs. (12) and (50)) for `1 ≤ k ≤ K - 1`,
   `p_k = (-δ_k - y_k + √((δ_k - y_k)² + 4 y_k)) / (2 (1 - δ_k))`, `p_k ∈ [0, 1]`, and `p_k` is
   the only nonnegative root of the first-step quadratic `(1 - δ_k) x² + (δ_k + y_k) x - y_k`;
2. (Eq. (13)) for `1 ≤ k ≤ K - 1`, `(1 - √y_k) g_k ≤ p_k ≤ g_k`;
3. (Eq. (14)) for `1 ≤ k ≤ K - 1`, `√y_k - δ_k / 2 ≤ g_k ≤ √y_k`, and, if `δ_k > 0`,
   `(y_k / δ_k) (1 - y_k / δ_k²) ≤ g_k ≤ y_k / δ_k`;
4. (Eq. (15), effectively neutral intermediates) if `0 ≤ η ≤ 1`, `δ_k ≤ 2 η √y_k` and
   `√y_k ≤ η` for every `1 ≤ k ≤ K - 1`, then `(1 - η)⁴ F ≤ p_1 ≤ F`, where
   `F = p_K ^ (1 / 2 ^ (K - 1)) ∏_{j=1}^{K-1} μ_j ^ (1 / 2 ^ j)`;
5. (Eq. (15), strongly deleterious intermediates) if `0 ≤ η ≤ 1`, `δ_k > 0` and
   `2 √y_k ≤ η δ_k` for every `1 ≤ k ≤ K - 1`, then `(1 - η) ^ (K - 1) G ≤ p_1 ≤ G`, where
   `G = p_K ∏_{j=1}^{K-1} μ_j / δ_j`;
6. (`p_K` for `1/N ≪ s ≪ 1`) if `p_K = (1 - e^{-s}) / (1 - e^{-N s})`, the probability that the
   source takes, in its haploid model, for the establishment of a `K`-mutant of advantage `s > 0`
   in a population of `N ≥ 1` haploid individuals (Section III, citing Ewens 2004, p. 99), then
   `s (1 - s) ≤ p_K ≤ s / (1 - e^{-N s})`.

Each approximate formula of the source thus holds up to the factor between the two sides of its
bound: `1 - √y_k` in item 2; `1 - δ_k / (2 √y_k)` for `g_k ≈ √y_k` (the regime
`δ_k ≪ 2 √(μ_k p_{k+1})`) and `1 - y_k / δ_k²` for `g_k ≈ y_k / δ_k` (the regime
`δ_k ≫ 2 √(μ_k p_{k+1})`) in item 3; `(1 - η)⁴` and `(1 - η) ^ (K - 1)` in items 4 and 5; and
`(1 - s) (1 - e^{-N s})` in item 6. For `p_K = s`, `F` and `G` are the source's
`s ^ (1 / 2 ^ (K - 1)) ∏ μ_j ^ (1 / 2 ^ j)` and `s ∏ μ_j / δ_j`. -/
theorem successProb_eq_and_bounds (h : IsFitnessValley K δ μ pK) :
    let p := successProb K δ μ pK
    let y := fun k ↦ μ k * p (k + 1)
    let g := fun k ↦ (-δ k + √(δ k ^ 2 + 4 * y k)) / 2
    (∀ k, 1 ≤ k → k < K →
      p k = (-δ k - y k + √((δ k - y k) ^ 2 + 4 * y k)) / (2 * (1 - δ k)) ∧
        0 ≤ p k ∧ p k ≤ 1 ∧ (1 - δ k) * p k ^ 2 + (δ k + y k) * p k - y k = 0 ∧
        ∀ x, 0 ≤ x → (1 - δ k) * x ^ 2 + (δ k + y k) * x - y k = 0 → x = p k) ∧
    (∀ k, 1 ≤ k → k < K → (1 - √(y k)) * g k ≤ p k ∧ p k ≤ g k) ∧
    (∀ k, 1 ≤ k → k < K → √(y k) - δ k / 2 ≤ g k ∧ g k ≤ √(y k) ∧
      (0 < δ k → y k / δ k * (1 - y k / δ k ^ 2) ≤ g k ∧ g k ≤ y k / δ k)) ∧
    (∀ η : ℝ, 0 ≤ η → η ≤ 1 → (∀ k, 1 ≤ k → k < K → δ k ≤ 2 * η * √(y k) ∧ √(y k) ≤ η) →
      (1 - η) ^ 4 * (pK ^ ((1 / 2 : ℝ) ^ (K - 1)) *
          ∏ j ∈ Finset.Ico 1 K, μ j ^ ((1 / 2 : ℝ) ^ j)) ≤ p 1 ∧
        p 1 ≤ pK ^ ((1 / 2 : ℝ) ^ (K - 1)) * ∏ j ∈ Finset.Ico 1 K, μ j ^ ((1 / 2 : ℝ) ^ j)) ∧
    (∀ η : ℝ, 0 ≤ η → η ≤ 1 → (∀ k, 1 ≤ k → k < K → 0 < δ k ∧ 2 * √(y k) ≤ η * δ k) →
      (1 - η) ^ (K - 1) * (pK * ∏ j ∈ Finset.Ico 1 K, μ j / δ j) ≤ p 1 ∧
        p 1 ≤ pK * ∏ j ∈ Finset.Ico 1 K, μ j / δ j) ∧
    (∀ (N : ℕ) (s : ℝ), 1 ≤ N → 0 < s → pK = (1 - Real.exp (-s)) / (1 - Real.exp (-(N * s))) →
      s * (1 - s) ≤ pK ∧ pK ≤ s / (1 - Real.exp (-(N * s)))) := by
  intro p y g
  have hK1 : 1 ≤ K := by linarith [h.two_le]
  have hy0 : ∀ k, 1 ≤ k → k < K → 0 ≤ y k := fun k hk hkK ↦
    mul_nonneg (h.mu_nonneg k hk hkK) (successProb_mem_Icc h (by omega)).1
  refine ⟨fun k hk hkK ↦ ?_, fun k hk hkK ↦ ?_, fun k hk hkK ↦ ?_, fun η hη0 hη1 hreg ↦ ?_,
    fun η hη0 hη1 hreg ↦ ?_, fun N s hN hs hpK ↦ ?_⟩
  · -- item 1
    have hδ0 := h.delta_nonneg k hk hkK
    have hδ1 := h.delta_lt_one k hk hkK
    have hpk : p k = stepP (δ k) (y k) := successProb_eq_stepP h hk hkK
    refine ⟨hpk, (successProb_mem_Icc h hk).1, (successProb_mem_Icc h hk).2, ?_,
      fun x hx hq ↦ ?_⟩
    · rw [hpk]
      exact stepP_quadratic hδ1 (hy0 k hk hkK)
    · rw [hpk]
      exact le_antisymm (le_stepP_of_quad_nonpos hδ0 hδ1 (hy0 k hk hkK) hq.le)
        (stepP_le_of_quad_nonneg hδ0 hδ1 (hy0 k hk hkK) hx hq.ge)
  · -- item 2
    have hδ0 := h.delta_nonneg k hk hkK
    have hδ1 := h.delta_lt_one k hk hkK
    have hy := hy0 k hk hkK
    have hpk : p k = stepP (δ k) (y k) := successProb_eq_stepP h hk hkK
    have hgk : g k = stepG (δ k) (y k) := rfl
    rw [hpk, hgk]
    have hg := stepG_le_sqrt hδ0 hy
    have hg0 := stepG_nonneg (a := δ k) hy
    exact ⟨le_trans (by nlinarith) (one_sub_stepG_mul_le hδ0 hδ1 hy), stepP_le_stepG hδ0 hδ1 hy⟩
  · -- item 3
    have hδ0 := h.delta_nonneg k hk hkK
    have hy := hy0 k hk hkK
    have hgk : g k = stepG (δ k) (y k) := rfl
    rw [hgk]
    exact ⟨sqrt_sub_le_stepG hy, stepG_le_sqrt hδ0 hy,
      fun hδ ↦ ⟨div_mul_le_stepG hδ hy, stepG_le_div hδ hy⟩⟩
  · -- item 4
    have hF : neutralProd K μ pK 1 =
        pK ^ ((1 / 2 : ℝ) ^ (K - 1)) * ∏ j ∈ Finset.Ico 1 K, μ j ^ ((1 / 2 : ℝ) ^ j) := by
      simp only [neutralProd, Nat.add_sub_cancel]
    rw [← hF]
    exact neutral_bounds h hη0 hη1 hreg le_rfl hK1
  · -- item 5
    exact deleterious_bounds h hη0 hη1 hreg le_rfl hK1
  · -- item 6
    have hNs : 0 < (N : ℝ) * s := mul_pos (by exact_mod_cast hN) hs
    have hB : 0 < 1 - Real.exp (-(N * s)) := by
      linarith [Real.exp_lt_one_iff.2 (show -((N : ℝ) * s) < 0 by linarith)]
    have hB1 : 1 - Real.exp (-(N * s)) ≤ 1 := by linarith [Real.exp_pos (-((N : ℝ) * s))]
    have hA : 1 - Real.exp (-s) ≤ s := by linarith [Real.one_sub_le_exp_neg s]
    have hA0 : 0 ≤ 1 - Real.exp (-s) := by
      linarith [Real.exp_le_one_iff.2 (show -s ≤ 0 by linarith)]
    rw [hpK]
    refine ⟨?_, div_le_div_of_nonneg_right hA hB.le⟩
    rcases le_or_gt 1 s with hs1 | hs1
    · exact (mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith)).trans (div_nonneg hA0 hB.le)
    · have habs := Real.abs_exp_sub_one_sub_id_le (x := -s)
        (by rw [abs_neg, abs_of_pos hs]; exact hs1.le)
      have hA' : s * (1 - s) ≤ 1 - Real.exp (-s) := by
        have := (abs_le.1 habs).2
        nlinarith
      exact hA'.trans (le_div_self hA0 hB hB1)

end Domains.Biology.PopulationGenetics.FitnessValley
