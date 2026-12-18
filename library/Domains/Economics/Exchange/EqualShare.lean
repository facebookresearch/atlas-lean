/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.CobbDouglas
public import Domains.Economics.Exchange.PriceNormalization

/-!
# Equal-share demand and competitive exchange

Two consumers own opposite corners of a two-good exchange economy. They both evaluate a bundle
by the geometric mean of its coordinates. The budget-share bundle is not just *one* maximizer:
at positive prices it is the only maximizer, including when wealth is zero. This distinction is
needed to characterize all clearing prices, rather than just exhibit one equilibrium.

Source: M. J. Osborne and A. Rubinstein, *Models in Microeconomic Theory*, second edition (2023),
Example 5.7 and Example 10.3. On the nonnegative orthant the square root preserves the ordering
of products. We use endowments `(2,0)` and `(0,2)` and leave both prices unnormalized.
-/

@[expose] public section

namespace MathlibExt.Economics.Exchange.EqualShare

open Matrix
open MathlibExt.Economics.Consumer

/-- Utility on the two-good consumption set: the geometric mean of the two quantities. -/
noncomputable def utility (x : Fin 2 → ℝ) : ℝ := Real.sqrt (x 0 * x 1)

/-- On nonnegative bundles the geometric mean is the equal-exponent Cobb–Douglas utility. -/
theorem utility_eq_cobbDouglas {x : Fin 2 → ℝ} (hx : x ∈ twoGoodSet) :
    utility x = cobbDouglas (1 / 2) x := by
  rw [utility, Real.sqrt_mul (hx 0), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, cobbDouglas]
  norm_num

private theorem share_demand {p : Fin 2 → ℝ} {w : ℝ} (hp : ∀ j, 0 < p j) (hw : 0 ≤ w) :
    IsMarshallianDemand utility twoGoodSet p w (cobbDouglasDemand (1 / 2) p w) := by
  obtain ⟨hd, hmax⟩ := isMarshallianDemand_cobbDouglas (α := 1 / 2) (by norm_num)
    (by norm_num) hp hw
  refine ⟨hd, fun y hy => ?_⟩
  rw [utility_eq_cobbDouglas hy.1, utility_eq_cobbDouglas hd.1]
  exact hmax y hy

private theorem equal_spending {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 2 * c) (hprod : c * c ≤ a * b) : a = c ∧ b = c := by
  have hc : 0 ≤ c := by linarith
  have hsq := mul_self_le_mul_self (add_nonneg ha hb) hab
  have he : a = b := by nlinarith [sq_nonneg (a - b)]
  subst b
  have hac : a ≤ c := by linarith
  have hca : c ≤ a := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < c + a)]
  exact ⟨le_antisymm hac hca, le_antisymm hac hca⟩

/-- At positive prices and nonnegative wealth the demand correspondence for `√(x₀ x₁)` is the
singleton containing the bundle that spends half the wealth on each good (Example 5.7). -/
theorem isMarshallianDemand_iff {p : Fin 2 → ℝ} {w : ℝ} (hp : ∀ j, 0 < p j) (hw : 0 ≤ w)
    (x : Fin 2 → ℝ) : IsMarshallianDemand utility twoGoodSet p w x ↔
      x = cobbDouglasDemand (1 / 2) p w := by
  let d := cobbDouglasDemand (1 / 2) p w
  have hd : IsMarshallianDemand utility twoGoodSet p w d := share_demand hp hw
  refine ⟨fun hx => ?_, fun he => he ▸ hd⟩
  have hprod : d 0 * d 1 ≤ x 0 * x 1 :=
    (Real.sqrt_le_sqrt_iff (mul_nonneg (hx.1.1 0) (hx.1.1 1))).mp (hx.2 d hd.1)
  obtain ⟨hs₀, hs₁⟩ := cobbDouglasDemand_shares (α := 1 / 2) (w := w) hp
  change p 0 * d 0 = _ at hs₀
  change p 1 * d 1 = _ at hs₁
  have h₀ : p 0 * d 0 = w / 2 := by linarith
  have h₁ : p 1 * d 1 = w / 2 := by linarith
  have hbudget : p 0 * x 0 + p 1 * x 1 ≤ w := by
    simpa only [dotProduct, Fin.sum_univ_two] using hx.1.2
  have hmul : w / 2 * (w / 2) ≤ p 0 * x 0 * (p 1 * x 1) := calc
    _ = (p 0 * d 0) * (p 1 * d 1) := by rw [h₀, h₁]
    _ = (p 0 * p 1) * (d 0 * d 1) := by ring
    _ ≤ (p 0 * p 1) * (x 0 * x 1) := mul_le_mul_of_nonneg_left hprod (mul_pos (hp 0) (hp 1)).le
    _ = _ := by ring
  obtain ⟨hx₀, hx₁⟩ := equal_spending (mul_nonneg (hp 0).le (hx.1.1 0))
    (mul_nonneg (hp 1).le (hx.1.1 1)) (by linarith : p 0 * x 0 + p 1 * x 1 ≤ 2 * (w / 2)) hmul
  change x = d
  funext j
  fin_cases j
  · exact mul_left_cancel₀ (hp 0).ne' (hx₀.trans h₀.symm)
  · exact mul_left_cancel₀ (hp 1).ne' (hx₁.trans h₁.symm)

/-- Two consumers with identical geometric-mean utility own `(2,0)` and `(0,2)`. -/
noncomputable def economy : ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := ![![2, 0], ![0, 2]]
  utility := fun _ => utility

/-- Two consumers with geometric-mean utility own `(2,0)` and `(0,2)`, respectively. At prices
`(a,b)` with `a,b > 0`, their bundles maximize utility on their respective endowment budgets
if and only if consumer 0 receives `(1,a/b)` and consumer 1 receives `(b/a,1)`. -/
theorem demands_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Fin 2 → Fin 2 → ℝ) :
    (∀ i, _root_.Economics.Consumer.IsMarshallianDemand (economy.utility i) {z | 0 ≤ z}
      ![a, b] (![a, b] ⬝ᵥ economy.endowment i) (x i)) ↔ x = ![![1, a / b], ![b / a, 1]] := by
  have hp : ∀ j, 0 < (![a, b] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> assumption
  have h₀ : ![a, b] ⬝ᵥ economy.endowment 0 = 2 * a := by
    simp [economy, dotProduct, Fin.sum_univ_two, mul_comm]
  have h₁ : ![a, b] ⬝ᵥ economy.endowment 1 = 2 * b := by
    simp [economy, dotProduct, Fin.sum_univ_two, mul_comm]
  have hdem (i : Fin 2) : _root_.Economics.Consumer.IsMarshallianDemand (economy.utility i)
      {z | 0 ≤ z} ![a, b] (![a, b] ⬝ᵥ economy.endowment i) (x i) ↔
      x i = (![![1, a / b], ![b / a, 1]] : Fin 2 → Fin 2 → ℝ) i := by
    change IsMarshallianDemand utility twoGoodSet ![a, b] _ _ ↔ _
    fin_cases i
    · change IsMarshallianDemand utility twoGoodSet ![a, b] (![a, b] ⬝ᵥ economy.endowment 0)
        (x 0) ↔ x 0 = ![1, a / b]
      rw [h₀, isMarshallianDemand_iff hp (by positivity)]
      rw [show cobbDouglasDemand (1 / 2) ![a, b] (2 * a) = ![1, a / b] by
        ext j
        fin_cases j <;> norm_num [cobbDouglasDemand] <;> field_simp [ha.ne', hb.ne']]
    · change IsMarshallianDemand utility twoGoodSet ![a, b] (![a, b] ⬝ᵥ economy.endowment 1)
        (x 1) ↔ x 1 = ![b / a, 1]
      rw [h₁, isMarshallianDemand_iff hp (by positivity)]
      rw [show cobbDouglasDemand (1 / 2) ![a, b] (2 * b) = ![b / a, 1] by
        ext j
        fin_cases j <;> norm_num [cobbDouglasDemand] <;> field_simp [ha.ne', hb.ne']]
  exact (forall_congr' hdem).trans funext_iff.symm

/-- For two consumers with geometric-mean utility and endowments `(2,0)` and `(0,2)`, prices
`(1,1)` and the allocation giving each consumer `(1,1)` form a Walrasian equilibrium. -/
theorem unit_equilibrium : economy.IsWalrasianEquilibrium ![1, 1] (fun _ => ![1, 1]) := by
  let p : Fin 2 → ℝ := ![1, 1]
  let x : Fin 2 → Fin 2 → ℝ := fun _ => ![1, 1]
  have htot : ∑ i, x i = ∑ i, economy.endowment i := by
    ext j
    fin_cases j <;> norm_num [x, economy, Fin.sum_univ_two]
  refine ⟨?_, ?_, ⟨?_, htot.le⟩, fun j _ => congrFun htot j, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro h
    have h' := congrFun h 0
    norm_num at h'
  · intro i j; fin_cases j <;> norm_num [x]
  · apply (demands_iff (a := 1) (b := 1) one_pos one_pos x).2
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [x]

/-- In the two-consumer geometric-mean economy with endowments `(2,0)` and `(0,2)`, let `a,b > 0`.
Prices `(a,b)` and allocation `x` form a Walrasian equilibrium if and only if `a = b` and both
consumers receive `(1,1)`. -/
theorem equilibrium_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Fin 2 → Fin 2 → ℝ) :
    economy.IsWalrasianEquilibrium ![a, b] x ↔ a = b ∧ x = fun _ => ![1, 1] := by
  constructor
  · intro he
    have hd := (demands_iff ha hb x).1 he.2.2.2.2
    have hclear := he.2.2.2.1 0 ha
    rw [hd] at hclear
    have hr : 1 + b / a = (2 : ℝ) := by
      simpa [economy, Fin.sum_univ_two] using hclear
    have hba : b / a = 1 := by linarith
    have heq : a = b := by linarith [(div_eq_iff ha.ne').1 hba]
    refine ⟨heq, ?_⟩
    rw [hd, ← heq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha.ne']
  · rintro ⟨rfl, rfl⟩
    have hp : a • (![1, 1] : Fin 2 → ℝ) = ![a, a] := by
      ext j; fin_cases j <;> simp
    rw [← hp]
    exact (economy.isWalrasianEquilibrium_smul_iff ha _ _).2 unit_equilibrium

/-- Both prices are strictly positive in every Walrasian equilibrium of the two-consumer
geometric-mean economy with endowments `(2,0)` and `(0,2)`. -/
theorem prices_pos {p : Fin 2 → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (h : economy.IsWalrasianEquilibrium p x) : ∀ j, 0 < p j := by
  -- On either boundary ray the owner of the priced good can keep both units of it and take
  -- enough of the free good to improve strictly while remaining within the endowment budget.
  intro j
  by_contra! hz
  have hzero := le_antisymm hz (h.1 j)
  fin_cases j
  · change p 0 = 0 at hzero
    let v := x 1 0 * x 1 1
    have hv : 0 ≤ v := mul_nonneg (h.2.2.1.1 1 0) (h.2.2.1.1 1 1)
    let y : Fin 2 → ℝ := ![v + 1, 2]
    have hy : y ∈ budgetSet twoGoodSet p (p ⬝ᵥ economy.endowment 1) := by
      refine ⟨?_, ?_⟩
      · intro k
        fin_cases k <;> simp [y]
        linarith
      · simp [dotProduct, Fin.sum_univ_two, hzero, economy, y]
    have hopt := (h.2.2.2.2 1).2 y hy
    have hlt := Real.sqrt_lt_sqrt hv (by linarith : v < (v + 1) * 2)
    exact (not_lt_of_ge hopt) hlt
  · change p 1 = 0 at hzero
    let v := x 0 0 * x 0 1
    have hv : 0 ≤ v := mul_nonneg (h.2.2.1.1 0 0) (h.2.2.1.1 0 1)
    let y : Fin 2 → ℝ := ![2, v + 1]
    have hy : y ∈ budgetSet twoGoodSet p (p ⬝ᵥ economy.endowment 0) := by
      refine ⟨?_, ?_⟩
      · intro k
        fin_cases k <;> simp [y]
        linarith
      · simp [dotProduct, Fin.sum_univ_two, hzero, economy, y]
    have hopt := (h.2.2.2.2 0).2 y hy
    have hlt := Real.sqrt_lt_sqrt hv (by linarith : v < 2 * (v + 1))
    exact (not_lt_of_ge hopt) hlt

/-- In the two-consumer geometric-mean economy with endowments `(2,0)` and `(0,2)`, prices `p`
and allocation `x` form a Walrasian equilibrium if and only if `p = t(1,1)` for some `t > 0` and
each consumer receives `(1,1)`. No sign or normalization hypothesis on `p` is required. -/
theorem equilibrium_ray_iff (p : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) :
    economy.IsWalrasianEquilibrium p x ↔
      (∃ t : ℝ, 0 < t ∧ p = t • ![1, 1]) ∧ x = fun _ => ![1, 1] := by
  constructor
  · intro h
    have hp := prices_pos h
    have he : ![p 0, p 1] = p := by ext j; fin_cases j <;> rfl
    obtain ⟨hab, hx⟩ := (equilibrium_iff (hp 0) (hp 1) x).1 (he ▸ h)
    refine ⟨⟨p 0, hp 0, ?_⟩, hx⟩
    ext j; fin_cases j <;> simp [hab]
  · rintro ⟨⟨t, ht, rfl⟩, rfl⟩
    exact (economy.isWalrasianEquilibrium_smul_iff ht _ _).2 unit_equilibrium

end MathlibExt.Economics.Exchange.EqualShare
