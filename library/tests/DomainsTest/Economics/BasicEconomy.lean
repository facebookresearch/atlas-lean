/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.BasicEconomy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for basic economies with a vector lattice of commodities

* The two laws of `basicEconomyPredicates` unfold the predicates, and a weighted-price certificate
  gives a feasible Pareto-optimal allocation that meets every budget equation.
* In the economy with one consumer, commodity space `ℝ`, utility the identity and endowment `1`,
  the allocation that gives the consumer its endowment and the price `id` satisfy the certificate,
  while an allocation that does not sum to the endowment has no certificate at any price.
-/

namespace DomainsTest.Economics.BasicEconomy

open WantedExt.Economics.BasicEconomyWanted

section General

variable {m : ℕ} {X : Type*} [Lattice X] [AddCommGroup X] [IsOrderedAddMonoid X] [Module ℝ X]
  [PosSMulMono ℝ X] [TopologicalSpace X] [T2Space X] [IsTopologicalAddGroup X]
  [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] {U : Fin m → X → ℝ} {e : Fin m → X}

/-- A weighted-price certificate makes the allocation feasible and Pareto optimal. -/
example {x : Fin m → X} {p : X →L[ℝ] ℝ}
    (h : (basicEconomyPredicates m X U e).HasWeightedPriceCertificate x p) :
    x ∈ paretoSet m X U e :=
  (((basicEconomyPredicates m X U e).weightedPriceCertificate_iff x p).1 h).1

/-- A weighted-price certificate meets every budget equation. -/
example {x : Fin m → X} {p : X →L[ℝ] ℝ}
    (h : (basicEconomyPredicates m X U e).HasWeightedPriceCertificate x p) (i : Fin m) :
    p (x i - e i) = 0 :=
  (((basicEconomyPredicates m X U e).weightedPriceCertificate_iff x p).1 h).2.2 i

/-- A basic economy has a positive individual endowment for every consumer. -/
example (h : (basicEconomyPredicates m X U e).IsBasic) (i : Fin m) :
    e i ∈ positiveCone X :=
  ((basicEconomyPredicates m X U e).basic_iff.1 h).2.2.1.1 i

end General

section OneConsumer

/-- The endowment of the one consumer: one unit. -/
def endow : Fin 1 → ℝ := fun _ ↦ 1

/-- The only feasible allocation of the one-consumer economy is its endowment. -/
theorem eq_endow_of_isFeasibleAllocation {y : Fin 1 → ℝ}
    (hy : IsFeasibleAllocation 1 ℝ endow y) : y = endow := by
  funext i
  have h := hy.2
  simp only [totalEndowment, Fin.sum_univ_one] at h
  rw [Fin.fin_one_eq_zero i, h]

/-- The endowment, the identity utility and the price `id` satisfy the certificate. -/
example : (basicEconomyPredicates 1 ℝ (fun _ ↦ id) endow).HasWeightedPriceCertificate endow
    (ContinuousLinearMap.id ℝ ℝ) := by
  have hfeas : IsFeasibleAllocation 1 ℝ endow endow :=
    ⟨fun _ ↦ show (0 : ℝ) ≤ 1 from zero_le_one, rfl⟩
  refine ((basicEconomyPredicates 1 ℝ (fun _ ↦ id) endow).weightedPriceCertificate_iff _ _).2
    ⟨⟨hfeas, ?_⟩, ⟨fun _ ↦ 1, fun _ ↦ one_pos, by simp, ?_, ?_⟩, ?_⟩
  · rintro ⟨y, hy, -, i, hi⟩
    rw [eq_endow_of_isFeasibleAllocation hy] at hi
    exact lt_irrefl _ hi
  · intro y hy
    rw [eq_endow_of_isFeasibleAllocation hy]
  · refine ⟨fun _ ↦ ContinuousLinearMap.id ℝ ℝ, fun _ ↦ ⟨show (0 : ℝ) ≤ 1 from zero_le_one, ?_⟩,
      (ContinuousLinearMap.id ℝ ℝ).toLinearMap, ⟨?_, ?_⟩, 1, one_pos, by simp⟩
    · intro h _
      have hd : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t * h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h).const_add (1 : ℝ)
      exact hd.hasDerivWithinAt
    · intro i x _
      simp
    · intro h hh x hx
      simpa using hh 0 x hx
  · intro i
    simp [endow]

/-- An allocation that does not sum to the endowment has no weighted-price certificate. -/
example (p : ℝ →L[ℝ] ℝ) :
    ¬ (basicEconomyPredicates 1 ℝ (fun _ ↦ id) endow).HasWeightedPriceCertificate
      (fun _ ↦ 2) p := by
  intro h
  have hx := (((basicEconomyPredicates 1 ℝ (fun _ ↦ id) endow).weightedPriceCertificate_iff
    _ _).1 h).1.1
  have := congrFun (eq_endow_of_isFeasibleAllocation hx) 0
  norm_num [endow] at this

end OneConsumer

end DomainsTest.Economics.BasicEconomy
