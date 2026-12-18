/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.LargeEconomies.QuasilinearIndivisible
import Mathlib.Tactic

/-!
# Tests for the continuum quasilinear economy with indivisible goods

The continuum replication of the two-good example of [E. M. Azevedo, E. G. Weyl and A. White,
*Walrasian equilibrium in large, quasilinear markets* (§2, pp. 283–284)][azevedo2013walrasian]: half
of the agents are Charlie, who values the two goods as perfect complements (`1` for both, `0`
otherwise), and half are Sonia, who values them as perfect substitutes (`3/4` for any nonempty
bundle); the supply of each good is `1/2`. At the prices `(1/2, 1/2)`, the allocation that gives
Charlie the bundle of both goods or nothing with probability `1/2` each, Sonia one good or the other
with probability `1/2` each, and every other type a best bundle at those prices, is a competitive
equilibrium. It is efficient, and `W*(q) = 5/8`.
-/

open MeasureTheory Convexity Domains.Economics.LargeEconomies MathlibExt.GameTheory.MechanismDesign
open scoped ENNReal

namespace DomainsTest.Economics.LargeEconomies.QuasilinearIndivisible

/-! ### The economy -/

-- Charlie: `1` for the bundle of both goods, `0` otherwise.
private noncomputable def charlie : TypeSpace (Fin 2) :=
  show {S : Finset (Fin 2) // S.Nonempty} → ℝ from fun S => if S.1 = Finset.univ then 1 else 0

-- Sonia: `3/4` for every nonempty bundle.
private noncomputable def sonia : TypeSpace (Fin 2) :=
  show {S : Finset (Fin 2) // S.Nonempty} → ℝ from fun _ => 3 / 4

private noncomputable def η : Measure (TypeSpace (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac charlie + (1 / 2 : ℝ≥0∞) • Measure.dirac sonia

private noncomputable def q : Fin 2 → ℝ := fun _ => 1 / 2

private noncomputable def p : Fin 2 → ℝ := fun _ => 1 / 2

private theorem bundles (T : Finset (Fin 2)) : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = Finset.univ := by
  revert T
  decide

private theorem bundleValue_charlie (T : Finset (Fin 2)) :
    bundleValue charlie T = if T = Finset.univ then 1 else 0 := by
  by_cases h : T.Nonempty
  · simp [bundleValue, charlie, h]
  · have hT : T ≠ Finset.univ := fun hT => h (hT ▸ Finset.univ_nonempty)
    simp [bundleValue, h, hT]

private theorem bundleValue_sonia (T : Finset (Fin 2)) :
    bundleValue sonia T = if T.Nonempty then 3 / 4 else 0 := by
  by_cases h : T.Nonempty <;> simp [bundleValue, sonia, h]

-- The values and prices of the four bundles.
private theorem bvC_empty : bundleValue charlie ∅ = 0 := by
  simp [bundleValue_charlie, (by decide : (∅ : Finset (Fin 2)) ≠ Finset.univ)]

private theorem bvC_zero : bundleValue charlie {0} = 0 := by
  simp [bundleValue_charlie, (by decide : ({0} : Finset (Fin 2)) ≠ Finset.univ)]

private theorem bvC_one : bundleValue charlie {1} = 0 := by
  simp [bundleValue_charlie, (by decide : ({1} : Finset (Fin 2)) ≠ Finset.univ)]

private theorem bvC_univ : bundleValue charlie Finset.univ = 1 := by
  simp [bundleValue_charlie]

private theorem bvS_empty : bundleValue sonia ∅ = 0 := by
  simp [bundleValue_sonia]

private theorem bvS_zero : bundleValue sonia {0} = 3 / 4 := by
  simp [bundleValue_sonia]

private theorem bvS_one : bundleValue sonia {1} = 3 / 4 := by
  simp [bundleValue_sonia]

private theorem bvS_univ : bundleValue sonia Finset.univ = 3 / 4 := by
  simp [bundleValue_sonia]

private theorem charlie_ne_sonia : charlie ≠ sonia := by
  intro h
  have := bvC_zero
  rw [h, bvS_zero] at this
  norm_num at this

-- The type distribution is a probability measure, and the supply lies in `(0, 1)^G`.
example : IsProbabilityMeasure η := by
  constructor
  simp [η, ENNReal.inv_two_add_inv_two]

example : ∀ g, q g ∈ Set.Ioo (0 : ℝ) 1 := fun _ => by norm_num [q]

private theorem integral_η {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : TypeSpace (Fin 2) → E) :
    ∫ u, f u ∂η = (1 / 2 : ℝ) • f charlie + (1 / 2 : ℝ) • f sonia := by
  have hC : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac charlie) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hS : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac sonia) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [η, integral_add_measure hC hS, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  simp

/-! ### The allocation -/

-- Charlie: nothing or both goods, with probability `1/2` each.
private noncomputable def mixC : StdSimplex ℝ (Finset (Fin 2)) :=
  StdSimplex.duple ∅ Finset.univ (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

-- Sonia: good `0` or good `1`, with probability `1/2` each.
private noncomputable def mixS : StdSimplex ℝ (Finset (Fin 2)) :=
  StdSimplex.duple {0} {1} (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

open Classical in
-- A best bundle for `u` at the prices `p` (`main`'s item-price demand), chosen in the order `∅`,
-- `{0}`, `{1}`, `{0, 1}`.
private noncomputable def sel (u : TypeSpace (Fin 2)) : StdSimplex ℝ (Finset (Fin 2)) :=
  if ∅ ∈ CombinatorialAuction.demand (bundleValue u) p then .single ∅
  else if {0} ∈ CombinatorialAuction.demand (bundleValue u) p then .single {0}
  else if {1} ∈ CombinatorialAuction.demand (bundleValue u) p then .single {1}
  else .single Finset.univ

open Classical in
private noncomputable def alloc (u : TypeSpace (Fin 2)) : StdSimplex ℝ (Finset (Fin 2)) :=
  if u = charlie then mixC else if u = sonia then mixS else sel u

private theorem alloc_charlie : alloc charlie = mixC := by simp [alloc]

private theorem alloc_sonia : alloc sonia = mixS := by
  simp [alloc, charlie_ne_sonia.symm]

private theorem sel_mem_demand (u : TypeSpace (Fin 2)) : sel u ∈ demand p u := by
  obtain ⟨T₀, hbest⟩ := CombinatorialAuction.demand_nonempty (bundleValue u) p
  unfold sel
  split_ifs with h0 h1 h2
  · exact single_mem_demand_iff.2 h0
  · exact single_mem_demand_iff.2 h1
  · exact single_mem_demand_iff.2 h2
  · rcases bundles T₀ with rfl | rfl | rfl | rfl
    · exact absurd hbest h0
    · exact absurd hbest h1
    · exact absurd hbest h2
    · exact single_mem_demand_iff.2 hbest

private theorem sum_p (T : Finset (Fin 2)) : ∑ g ∈ T, p g = T.card / 2 := by
  simp [p, Finset.sum_const, div_eq_mul_inv]

private theorem card_univ : (Finset.univ : Finset (Fin 2)).card = 2 := by
  simp

private theorem mixC_weights_zero : mixC.weights {0} = 0 := by
  simp [mixC]

private theorem mixC_weights_one : mixC.weights {1} = 0 := by
  simp [mixC]

private theorem mixS_weights_empty : mixS.weights ∅ = 0 := by
  simp [mixS]

private theorem mixS_weights_univ : mixS.weights Finset.univ = 0 := by
  simp [mixS]

private theorem mixC_mem_demand : mixC ∈ demand p charlie := by
  simp only [mem_demand_iff, CombinatorialAuction.demand, Set.mem_ofPred_eq]
  intro S hS T
  rcases bundles S with rfl | rfl | rfl | rfl
  · rcases bundles T with rfl | rfl | rfl | rfl <;>
      simp only [bvC_empty, bvC_zero, bvC_one, bvC_univ, sum_p, card_univ, Finset.card_empty,
        Finset.card_singleton] <;> norm_num
  · exact absurd mixC_weights_zero hS
  · exact absurd mixC_weights_one hS
  · rcases bundles T with rfl | rfl | rfl | rfl <;>
      simp only [bvC_empty, bvC_zero, bvC_one, bvC_univ, sum_p, card_univ, Finset.card_empty,
        Finset.card_singleton] <;> norm_num

private theorem mixS_mem_demand : mixS ∈ demand p sonia := by
  simp only [mem_demand_iff, CombinatorialAuction.demand, Set.mem_ofPred_eq]
  intro S hS T
  rcases bundles S with rfl | rfl | rfl | rfl
  · exact absurd mixS_weights_empty hS
  · rcases bundles T with rfl | rfl | rfl | rfl <;>
      simp only [bvS_empty, bvS_zero, bvS_one, bvS_univ, sum_p, card_univ, Finset.card_empty,
        Finset.card_singleton] <;> norm_num
  · rcases bundles T with rfl | rfl | rfl | rfl <;>
      simp only [bvS_empty, bvS_zero, bvS_one, bvS_univ, sum_p, card_univ, Finset.card_empty,
        Finset.card_singleton] <;> norm_num
  · exact absurd mixS_weights_univ hS

private theorem alloc_mem_demand (u : TypeSpace (Fin 2)) : alloc u ∈ demand p u := by
  unfold alloc
  split_ifs with hC hS
  · exact hC ▸ mixC_mem_demand
  · exact hS ▸ mixS_mem_demand
  · exact sel_mem_demand u

private theorem measurableSet_demand (S : Finset (Fin 2)) :
    MeasurableSet {u : TypeSpace (Fin 2) | S ∈ CombinatorialAuction.demand (bundleValue u) p} := by
  change MeasurableSet
    {u : TypeSpace (Fin 2) | ∀ T, bundleValue u T - ∑ g ∈ T, p g ≤ bundleValue u S - ∑ g ∈ S, p g}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun T => measurableSet_le
    ((measurable_bundleValue T).sub_const _) ((measurable_bundleValue S).sub_const _)

private theorem measurable_alloc (S : Finset (Fin 2)) :
    Measurable fun u => (alloc u).weights S := by
  classical
  have h : (fun u => (alloc u).weights S) = fun u =>
      if u = charlie then mixC.weights S else if u = sonia then mixS.weights S
      else if ∅ ∈ CombinatorialAuction.demand (bundleValue u) p then
        (StdSimplex.single (R := ℝ) ∅).weights S
      else if {0} ∈ CombinatorialAuction.demand (bundleValue u) p then
        (StdSimplex.single (R := ℝ) {0}).weights S
      else if {1} ∈ CombinatorialAuction.demand (bundleValue u) p then
        (StdSimplex.single (R := ℝ) {1}).weights S
      else (StdSimplex.single (R := ℝ) Finset.univ).weights S := by
    funext u
    unfold alloc sel
    split_ifs <;> rfl
  rw [h]
  refine Measurable.ite (measurableSet_singleton charlie) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton sonia) measurable_const ?_
  refine Measurable.ite (measurableSet_demand ∅) measurable_const ?_
  refine Measurable.ite (measurableSet_demand {0}) measurable_const ?_
  exact Measurable.ite (measurableSet_demand {1}) measurable_const measurable_const

private theorem marginal_mixC : marginal mixC = fun _ => 1 / 2 := by
  funext g
  simp [marginal, mixC, Finsupp.single_apply, Finset.sum_add_distrib, Finset.sum_ite_eq]

private theorem marginal_mixS : marginal mixS = fun _ => 1 / 2 := by
  funext g
  fin_cases g <;>
    simp [marginal, mixS, Finsupp.single_apply, Finset.sum_add_distrib, Finset.sum_ite_eq]

private theorem isFeasible_alloc : IsFeasible q η alloc := by
  refine ⟨measurable_alloc, ?_⟩
  rw [integral_η, alloc_charlie, alloc_sonia, marginal_mixC, marginal_mixS]
  funext g
  simp [q]
  norm_num

/-! ### Equilibrium, efficiency and maximal welfare -/

-- The prices `(1/2, 1/2)` and the allocation form a competitive equilibrium.
example : IsCompetitiveEquilibrium q η p alloc :=
  ⟨isFeasible_alloc, alloc_mem_demand⟩

private theorem value_mixC : value charlie mixC = 1 / 2 := by
  simp only [value, mixC, StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_apply,
    add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, bvC_empty, bvC_univ]
  norm_num

private theorem value_mixS : value sonia mixS = 3 / 4 := by
  simp only [value, mixS, StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_apply,
    add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, bvS_zero, bvS_one]
  norm_num

-- The largest absolute bundle value is integrable under the two-type distribution, so efficiency
-- and `W*(q)` are defined.
private theorem integrable_maxAbsValue : Integrable (fun u => maxAbsValue u) η :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private theorem welfare_alloc : welfare η alloc = 5 / 8 := by
  rw [welfare, integral_η, alloc_charlie, alloc_sonia, value_mixC, value_mixS]
  norm_num

-- The allocation is efficient: Charlie's and Sonia's utilities minus expenditure are maximal, and
-- every feasible allocation has expenditure `p · q = 1/2`.
private theorem isEfficient_alloc : IsEfficient q η integrable_maxAbsValue alloc := by
  refine ⟨isFeasible_alloc, fun y hy => ?_⟩
  have hfeas := hy.2
  rw [integral_η] at hfeas
  have h0 := congrFun hfeas 0
  have h1 := congrFun hfeas 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q] at h0 h1
  have hC := mixC_mem_demand (y charlie)
  have hS := mixS_mem_demand (y sonia)
  simp only [Fin.sum_univ_two, p, marginal_mixC, marginal_mixS, value_mixC, value_mixS] at hC hS
  rw [welfare_alloc, welfare, integral_η]
  simp only [smul_eq_mul]
  linarith

example : IsEfficient q η integrable_maxAbsValue alloc := isEfficient_alloc

-- The maximal welfare is `5/8`.
example : maxWelfare q η integrable_maxAbsValue = 5 / 8 := by
  rw [maxWelfare, ← welfare_alloc]
  refine IsGreatest.csSup_eq ⟨⟨alloc, isFeasible_alloc, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact isEfficient_alloc.2 y hy

/-! ### Splitting a type is needed -/

-- With supply `1/2` of each good and half of the agents of each type, an allocation that gives
-- Charlie and Sonia one bundle each is feasible only if it gives both goods to Charlie or to
-- Sonia, or one good to each. At no prices are both bundles demanded.
example (p' : Fin 2 → ℝ) :
    ¬ (StdSimplex.single Finset.univ ∈ demand p' charlie ∧
      StdSimplex.single ∅ ∈ demand p' sonia) := by
  rintro ⟨hC, hS⟩
  have h1 := single_mem_demand_iff.1 hC ∅
  have h2 := single_mem_demand_iff.1 hS {0}
  have h3 := single_mem_demand_iff.1 hS {1}
  simp only [bvC_empty, bvC_univ, bvS_empty, bvS_zero, bvS_one, Finset.sum_empty,
    Finset.sum_singleton, Fin.sum_univ_two] at h1 h2 h3
  linarith

example (p' : Fin 2 → ℝ) :
    ¬ (StdSimplex.single ∅ ∈ demand p' charlie ∧
      StdSimplex.single Finset.univ ∈ demand p' sonia) := by
  rintro ⟨hC, hS⟩
  have h1 := single_mem_demand_iff.1 hC Finset.univ
  have h2 := single_mem_demand_iff.1 hS {0}
  have h3 := single_mem_demand_iff.1 hS {1}
  simp only [bvC_empty, bvC_univ, bvS_univ, bvS_zero, bvS_one, Finset.sum_empty,
    Finset.sum_singleton, Fin.sum_univ_two] at h1 h2 h3
  linarith

example (p' : Fin 2 → ℝ) :
    ¬ (StdSimplex.single {0} ∈ demand p' charlie ∧ StdSimplex.single {1} ∈ demand p' sonia) := by
  rintro ⟨hC, hS⟩
  have h1 := single_mem_demand_iff.1 hC Finset.univ
  have h2 := single_mem_demand_iff.1 hS ∅
  simp only [bvC_zero, bvC_univ, bvS_empty, bvS_one, Finset.sum_empty,
    Finset.sum_singleton, Fin.sum_univ_two] at h1 h2
  linarith

example (p' : Fin 2 → ℝ) :
    ¬ (StdSimplex.single {1} ∈ demand p' charlie ∧ StdSimplex.single {0} ∈ demand p' sonia) := by
  rintro ⟨hC, hS⟩
  have h1 := single_mem_demand_iff.1 hC Finset.univ
  have h2 := single_mem_demand_iff.1 hS ∅
  simp only [bvC_one, bvC_univ, bvS_empty, bvS_zero, Finset.sum_empty,
    Finset.sum_singleton, Fin.sum_univ_two] at h1 h2
  linarith

end DomainsTest.Economics.LargeEconomies.QuasilinearIndivisible
