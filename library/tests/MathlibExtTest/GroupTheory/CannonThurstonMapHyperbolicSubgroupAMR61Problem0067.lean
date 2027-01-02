/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CannonThurstonMapHyperbolicSubgroupAMR61Problem0067
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Order
import MathlibExt.GroupTheory.IntWordMetric

/-!
# Tests for the failure of Cannon–Thurston maps

The inclusion of the whole group induces a map of boundaries, and so does the inclusion of a finite
subgroup, in which no sequence converges at infinity. Hence the theorem gives a counterexample whose
subgroup is proper and infinite. The definitions are also evaluated on the integers, whose two ends
are distinct boundary points.
-/

namespace MathlibExtTest.GroupTheory.CannonThurstonMapHyperbolicSubgroupAMR61Problem0067

open Filter Group.Generators
open MathlibExt.GroupTheory.CannonThurstonMapHyperbolicSubgroupAMR61Problem0067Wanted

variable {G ι : Type*} [Group G] (P : Group.Generators G ι)

private theorem gromovProductAtOne_eq (x y : G) : gromovProductAtOne P x y =
    ((P.wordLength x : ℝ) + P.wordLength y - P.wordLength (x⁻¹ * y)) / 2 := by
  let _ := P.normedGroup
  have hdist : ∀ x y : G, dist x y = (P.wordLength (x⁻¹ * y) : ℝ) := fun x y => by
    rw [dist_eq_norm_inv_mul]
    rfl
  rw [gromovProductAtOne, Metric.gromovProduct_eq, hdist, hdist, hdist, inv_one, one_mul, one_mul]

/-! ### The whole group -/

/-- A generating family of `G`, seen in the subgroup `⊤`. -/
private def topGenerators : Group.Generators (⊤ : Subgroup G) ι where
  val i := ⟨P.val i, Subgroup.mem_top _⟩
  closure_eq_top := by
    apply Subgroup.map_injective (⊤ : Subgroup G).subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact P.closure_eq_top

private theorem wordLength_topGenerators (x : (⊤ : Subgroup G)) :
    (topGenerators P).wordLength x = P.wordLength (x : G) := by
  have h : ∀ l, ((topGenerators P).wordProd l : G) = P.wordProd l := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨i, _ | _⟩ := a <;>
        rw [wordProd_cons, wordProd_cons, Subgroup.coe_mul, ih] <;> rfl
  refine eq_of_forall_ge_iff fun n => ?_
  rw [wordLength_le_iff, wordLength_le_iff]
  simp only [← h, Subtype.ext_iff]

/-- The inclusion of the whole group induces the identity of its boundary. -/
private theorem inducesBoundaryMap_top : InducesBoundaryMap ⊤ P (topGenerators P) := by
  have h : ∀ x y : (⊤ : Subgroup G),
      gromovProductAtOne (topGenerators P) x y = gromovProductAtOne P (x : G) y := fun x y => by
    simp only [gromovProductAtOne_eq, wordLength_topGenerators, Subgroup.coe_mul,
      Subgroup.coe_inv]
  exact ⟨fun u hu => hu.congr fun p => h _ _, fun u v _ _ huv => huv.congr fun p => h _ _⟩

/-! ### Finite subgroups -/

private theorem not_convergesAtInfinity [Finite G] (u : ℕ → G) : ¬ ConvergesAtInfinity P u := by
  intro hu
  obtain ⟨M, hM⟩ := Finite.exists_le fun x : G => P.wordLength x
  obtain ⟨p, hp⟩ := (hu.eventually_gt_atTop (M : ℝ)).exists
  have h1 : (P.wordLength (u p.1) : ℝ) ≤ M := Nat.cast_le.2 (hM _)
  have h2 : (P.wordLength (u p.2) : ℝ) ≤ M := Nat.cast_le.2 (hM _)
  have h3 : (0 : ℝ) ≤ P.wordLength ((u p.1)⁻¹ * u p.2) := Nat.cast_nonneg _
  rw [gromovProductAtOne_eq] at hp
  linarith

private theorem inducesBoundaryMap_of_finite {κ : Type*} (H : Subgroup G) [Finite H]
    (Q : Group.Generators H κ) : InducesBoundaryMap H P Q :=
  ⟨fun u hu => absurd hu (not_convergesAtInfinity Q u),
    fun u _ hu => absurd hu (not_convergesAtInfinity Q u)⟩

/-! ### The counterexample -/

/-- The theorem yields a hyperbolic group with a proper infinite hyperbolic subgroup whose inclusion
induces no map of boundaries, whatever the finite generating families. -/
private theorem exists_counterexample : ∃ (G : Type) (_ : Group G) (H : Subgroup G),
    Group.IsHyperbolic G ∧ Group.IsHyperbolic H ∧ H ≠ ⊤ ∧ Infinite H ∧
      ∀ (ι κ : Type), Finite ι → Finite κ → ∀ (P : Group.Generators G ι)
        (Q : Group.Generators H κ), ¬ InducesBoundaryMap H P Q := by
  by_contra! h
  refine cannonThurstonMapExists_refuted fun G _ H hG hH => ?_
  rcases eq_or_ne H ⊤ with rfl | htop
  · obtain ⟨ι, hι, P, -⟩ := hG
    exact ⟨ι, ι, hι, hι, P, topGenerators P, inducesBoundaryMap_top P⟩
  rcases finite_or_infinite H with hfin | hinf
  · obtain ⟨ι, hι, P, -⟩ := hG
    obtain ⟨κ, hκ, Q, -⟩ := hH
    exact ⟨ι, κ, hι, hκ, P, Q, inducesBoundaryMap_of_finite P H Q⟩
  · obtain ⟨ι, κ, hι, hκ, P, Q, hPQ⟩ := h G _ H hG hH htop hinf
    exact ⟨ι, κ, hι, hκ, P, Q, hPQ⟩

/-- In particular the group of the counterexample is infinite. -/
example : ∃ (G : Type) (_ : Group G) (H : Subgroup G), Infinite G ∧ Group.IsHyperbolic G ∧
    Group.IsHyperbolic H ∧ ∀ (ι κ : Type), Finite ι → Finite κ → ∀ (P : Group.Generators G ι)
      (Q : Group.Generators H κ), ¬ InducesBoundaryMap H P Q := by
  obtain ⟨G, _, H, hG, hH, -, hinf, h⟩ := exists_counterexample
  exact ⟨G, _, H, Infinite.of_injective _ H.subtype_injective, hG, hH, h⟩

/-! ### The integers -/

private theorem gromovProductAtOne_int (m n : ℤ) :
    gromovProductAtOne intGenerators (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) =
      ((|m| + |n| - |n - m| : ℤ) : ℝ) / 2 := by
  rw [gromovProductAtOne_eq, ← ofAdd_neg, ← ofAdd_add, wordLength_intGenerators,
    wordLength_intGenerators, wordLength_intGenerators, neg_add_eq_sub]
  push_cast [Nat.cast_natAbs]
  rfl

/-- The positive integers converge to an end of the infinite cyclic group. -/
private theorem convergesAtInfinity_int :
    ConvergesAtInfinity intGenerators fun n : ℕ => Multiplicative.ofAdd (n : ℤ) := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge M
  filter_upwards [eventually_ge_atTop (N, N)] with p hp
  have h1 : (2 * N : ℤ) ≤ |(p.1 : ℤ)| + |(p.2 : ℤ)| - |(p.2 : ℤ) - p.1| := by
    have h2 : N ≤ p.1 := hp.1
    have h3 : N ≤ p.2 := hp.2
    rcases abs_cases ((p.2 : ℤ) - p.1) with h | h <;> rw [Nat.abs_cast, Nat.abs_cast] <;> omega
  have h2 : ((2 * N : ℤ) : ℝ) ≤ ((|(p.1 : ℤ)| + |(p.2 : ℤ)| - |(p.2 : ℤ) - p.1| : ℤ) : ℝ) :=
    Int.cast_le.2 h1
  rw [gromovProductAtOne_int]
  push_cast at h2 ⊢
  linarith

/-- The negative integers converge to an end of the infinite cyclic group. -/
private theorem convergesAtInfinity_int_neg :
    ConvergesAtInfinity intGenerators fun n : ℕ => Multiplicative.ofAdd (-(n : ℤ)) := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge M
  filter_upwards [eventually_ge_atTop (N, N)] with p hp
  have h1 : (2 * N : ℤ) ≤ |-(p.1 : ℤ)| + |-(p.2 : ℤ)| - |-(p.2 : ℤ) - -(p.1 : ℤ)| := by
    have h2 : N ≤ p.1 := hp.1
    have h3 : N ≤ p.2 := hp.2
    rw [abs_neg, abs_neg, Nat.abs_cast, Nat.abs_cast]
    rcases abs_cases (-(p.2 : ℤ) - -(p.1 : ℤ)) with h | h <;> omega
  have h2 : ((2 * N : ℤ) : ℝ) ≤
      ((|-(p.1 : ℤ)| + |-(p.2 : ℤ)| - |-(p.2 : ℤ) - -(p.1 : ℤ)| : ℤ) : ℝ) := Int.cast_le.2 h1
  rw [gromovProductAtOne_int]
  push_cast at h2 ⊢
  linarith

/-- Both rays converge at infinity and define two distinct ends of the infinite cyclic group. -/
example : ConvergesAtInfinity intGenerators (fun n : ℕ => Multiplicative.ofAdd (n : ℤ)) ∧
    ConvergesAtInfinity intGenerators (fun n : ℕ => Multiplicative.ofAdd (-n : ℤ)) ∧
    ¬ EquivAtInfinity intGenerators (fun n : ℕ => Multiplicative.ofAdd (n : ℤ))
      fun n : ℕ => Multiplicative.ofAdd (-n : ℤ) := by
  refine ⟨convergesAtInfinity_int, convergesAtInfinity_int_neg, fun h => ?_⟩
  obtain ⟨p, hp⟩ := (h.eventually_gt_atTop 0).exists
  have h1 : |(p.1 : ℤ)| + |(-p.2 : ℤ)| - |(-p.2 : ℤ) - p.1| = 0 := by
    rw [abs_neg, Nat.abs_cast, Nat.abs_cast, abs_of_nonpos (by omega)]
    ring
  rw [gromovProductAtOne_int, h1] at hp
  simp at hp

/-- The inclusion of the whole infinite cyclic group induces a map of boundaries, and its boundary
is not empty. -/
example : InducesBoundaryMap ⊤ intGenerators (topGenerators intGenerators) ∧
    ∃ u, ConvergesAtInfinity (intGenerators : Group.Generators (Multiplicative ℤ) Unit) u :=
  ⟨inducesBoundaryMap_top _, _, convergesAtInfinity_int⟩

end MathlibExtTest.GroupTheory.CannonThurstonMapHyperbolicSubgroupAMR61Problem0067
