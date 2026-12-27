/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ACRIdealCharacterization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Tests for steady-state ideals and absolute concentration robustness -/

open MathlibExt.Biology.Dynamics.ComplexBalanced Domains.Biology.Dynamics
  Domains.Biology.Dynamics.ACRIdealCharacterization MvPolynomial

namespace DomainsTest.Biology.Dynamics.ACRIdealCharacterization

/-! ### Inflow and outflow of one species -/

-- `0 → A` (reaction 0) and `A → 0` (reaction 1), with mass-action equation `x' = k₀ - k₁ x`.
private def inflowOutflow : ReactionNetwork (Fin 1) (Fin 2) :=
  ⟨![![0], ![1]], ![![1], ![0]]⟩

private theorem massActionPoly_inflowOutflow {R : Type*} [CommRing R] (k : Fin 2 → R) :
    massActionPoly inflowOutflow k 0 = C (k 0) - C (k 1) * X 0 := by
  simp [massActionPoly, inflowOutflow, Fin.sum_univ_two]
  ring

-- For `k₁ ≠ 0`, `x - k₀ / k₁` is a multiple of the mass-action polynomial.
private theorem sub_eq_C_mul_massActionPoly {K : Type*} [Field K] (k : Fin 2 → K)
    (hk : k 1 ≠ 0) : (X 0 - C (k 0 / k 1) : MvPolynomial (Fin 1) K) =
      C (-(k 1)⁻¹) * massActionPoly inflowOutflow k 0 := by
  rw [massActionPoly_inflowOutflow, mul_sub, ← C_mul, ← mul_assoc, ← C_mul]
  simp [hk, div_eq_inv_mul]
  ring

-- For `k₁ ≠ 0`, the steady-state ideal contains `x - k₀ / k₁`: condition (1) of the sufficient
-- conditions.
private theorem sub_mem_steadyStateIdeal_inflowOutflow {K : Type*} [Field K] (k : Fin 2 → K)
    (hk : k 1 ≠ 0) : X 0 - C (k 0 / k 1) ∈ steadyStateIdeal inflowOutflow k := by
  rw [sub_eq_C_mul_massActionPoly k hk]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

-- With positive rates, `k₀ / k₁` is a positive steady state of every concentration system with this
-- field.
private theorem mem_positiveSteadyStates_inflowOutflow (k : Fin 2 → ℝ) (hk : ∀ r, 0 < k r)
    {D : ConcentrationSystem (Fin 1)} (hD : D.field = inflowOutflow.massActionField k) :
    (fun _ => k 0 / k 1) ∈ D.positiveSteadyStates := by
  refine ⟨fun _ => div_pos (hk 0) (hk 1), ?_⟩
  rw [hD]
  funext s
  fin_cases s
  simp [ReactionNetwork.massActionField, inflowOutflow, Fin.sum_univ_two]
  field_simp [(hk 1).ne']
  ring

-- With positive rates, every concentration system with this field has static ACR at `k₀ / k₁`
-- (through condition (1)).
private theorem isStaticACR_inflowOutflow (k : Fin 2 → ℝ) (hk : ∀ r, 0 < k r)
    {D : ConcentrationSystem (Fin 1)} (hD : D.field = inflowOutflow.massActionField k) :
    D.IsStaticACR 0 (k 0 / k 1) :=
  ⟨div_pos (hk 0) (hk 1), ⟨_, mem_positiveSteadyStates_inflowOutflow k hk hD⟩,
    forall_eq_of_sufficient hD (Or.inl (sub_mem_steadyStateIdeal_inflowOutflow k (hk 1).ne'))⟩

-- With positive rates, a concentration system with this field exists, and it has static ACR at
-- `k₀ / k₁`.
example (k : Fin 2 → ℝ) (hk : ∀ r, 0 < k r) :
    ∃ D : ConcentrationSystem (Fin 1),
      D.field = inflowOutflow.massActionField k ∧ D.IsStaticACR 0 (k 0 / k 1) := by
  obtain ⟨D, hD⟩ := exists_concentrationSystem inflowOutflow k fun r => (hk r).le
  exact ⟨D, hD, isStaticACR_inflowOutflow k hk hD⟩

-- Condition (3) with `g(t) = k₀ - k₁ t`, whose only root is `k₀ / k₁`: every positive steady state
-- has `x = k₀ / k₁`.
example (k : Fin 2 → ℝ) (hk : ∀ r, 0 < k r) {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = inflowOutflow.massActionField k) :
    ∀ x ∈ D.positiveSteadyStates, x 0 = k 0 / k 1 := by
  refine forall_eq_of_sufficient hD (Or.inr (Or.inr ⟨Polynomial.C (k 0) - Polynomial.C (k 1) *
    Polynomial.X, ?_, fun t _ ht => ?_⟩))
  · have h : Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℝ)
        (Polynomial.C (k 0) - Polynomial.C (k 1) * Polynomial.X) =
          massActionPoly inflowOutflow k 0 := by
      rw [massActionPoly_inflowOutflow]
      simp [MvPolynomial.algebraMap_eq]
    rw [h]
    exact Ideal.subset_span ⟨0, rfl⟩
  · simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X] at ht
    field_simp [(hk 1).ne']
    linarith

-- The criterion: the real zero set of the ideal of the positive steady states lies in the
-- hyperplane `x = k₀ / k₁`.
example (k : Fin 2 → ℝ) (hk : ∀ r, 0 < k r) {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = inflowOutflow.massActionField k) :
    zeroLocus ℝ (vanishingIdeal ℝ D.positiveSteadyStates) ⊆ {x | x 0 = k 0 / k 1} :=
  ((forall_eq_iff_mem_vanishingIdeal D 0 _).2.1).1 (isStaticACR_inflowOutflow k hk hD).2.2

-- Rational rates `k₀ = 1`, `k₁ = 2`: `1/2` is a positive steady state of every concentration
-- system with this field.
private theorem half_mem_positiveSteadyStates {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = inflowOutflow.massActionField fun r => algebraMap ℚ ℝ (![1, 2] r)) :
    (fun _ => (1 / 2 : ℝ)) ∈ D.positiveSteadyStates := by
  refine ⟨fun _ => by norm_num, ?_⟩
  rw [hD]
  funext s
  fin_cases s
  simp [ReactionNetwork.massActionField, inflowOutflow, Fin.sum_univ_two]

-- Rational rates `k₀ = 1`, `k₁ = 2`: exactly two points of the real zero set of the
-- positive-restriction ideal lie over the positive steady state `1/2`.
example {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = inflowOutflow.massActionField fun r => algebraMap ℚ ℝ (![1, 2] r)) :
    {p ∈ zeroLocus ℝ (positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2]) |
        (fun s => p (Sum.inl s)) = fun _ => 1 / 2}.encard = 2 := by
  simpa using (positiveRestrictionIdeal_projection hD).2.2 _ (half_mem_positiveSteadyStates hD)

-- Rational rates `1, 2`: `x - 1/2` lies in the positive-restriction ideal.
private theorem sub_mem_positiveRestrictionIdeal_inflowOutflow :
    (X (Sum.inl 0) - C (1 / 2 : ℚ) : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) ∈
      positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2] := by
  have hgen : rename (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)
      (massActionPoly inflowOutflow ![(1 : ℚ), 2] 0) ∈
        positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2] :=
    Ideal.subset_span (Set.mem_union_left _ ⟨0, rfl⟩)
  have h := congrArg (rename (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1))
    (sub_eq_C_mul_massActionPoly ![(1 : ℚ), 2] (by norm_num))
  rw [map_sub, map_mul, rename_X, rename_C, rename_C] at h
  have h12 : (![(1 : ℚ), 2] 0 / ![(1 : ℚ), 2] 1) = 1 / 2 := by norm_num
  rw [h12] at h
  rw [h]
  exact Ideal.mul_mem_left _ _ hgen

-- Rational rates `1, 2`: `(x - 1/2)^2` lies in the positive-restriction ideal (the real-radical
-- hypothesis with `m = 1` and `σ = 0`), and every positive steady state has `x = 1/2`.
example {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = inflowOutflow.massActionField fun r => algebraMap ℚ ℝ (![1, 2] r)) :
    ∀ x ∈ D.positiveSteadyStates, x 0 = 1 / 2 := by
  have hall := forall_eq_of_mem_realRadical hD ⟨1, 0, IsSumSq.zero, by
    simpa using Ideal.pow_mem_of_mem _ sub_mem_positiveRestrictionIdeal_inflowOutflow 2 two_pos⟩
  intro x hx
  simpa using hall x hx

-- The whole ring has no real zero.
private theorem zeroLocus_top_eq_empty :
    zeroLocus ℝ (⊤ : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)) = ∅ :=
  zeroLocus_top.trans Set.bot_eq_empty

-- Rational rates `1, 2`, with `Q₁` the positive-restriction ideal `J` and `Q₂` the whole ring:
-- the membership `x - 1/2 ∈ Q₁` gives that every positive steady state has `x = 1/2`.
example {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = inflowOutflow.massActionField fun r => algebraMap ℚ ℝ (![1, 2] r)) :
    ∀ x ∈ D.positiveSteadyStates, x 0 = 1 / 2 := by
  have hall := forall_eq_of_mem_of_eq_inf hD (inf_top_eq _).symm zeroLocus_top_eq_empty
    sub_mem_positiveRestrictionIdeal_inflowOutflow
  intro x hx
  simpa using hall x hx

-- Rational rates `1, 2`, with `Q₁ = J`, `Q₂` the whole ring and the set `J` itself as a Gröbner
-- basis of `J` for any monomial order: the member `x - 1/2` has a division by the nonzero elements
-- of `J` whose remainder is reduced (no monomial of it is divisible by the leading monomial of a
-- nonzero element of `J`) and zero, and every positive steady state has `x = 1/2`.
example (m : MonomialOrder (Fin 1 ⊕ Fin 1)) {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = inflowOutflow.massActionField fun r => algebraMap ℚ ℝ (![1, 2] r)) :
    (∃ (q : ↥((positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2] :
        Set (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)) \ {0}) →₀ MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)
      (r : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ),
      (X (Sum.inl 0) - C (1 / 2) : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) =
          Finsupp.linearCombination (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) Subtype.val q + r ∧
        (∀ c ∈ r.support, ∀ b ∈ (positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2] :
          Set (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)) \ {0}, ¬ m.degree b ≤ c) ∧
        r = 0) ∧
      ∀ x ∈ D.positiveSteadyStates, x 0 = 1 / 2 := by
  have hG : MathlibExt.RingTheory.MvPolynomial.GroebnerBasis.IsGroebnerBasis m
      (positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2] : Set _)
      (positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2]) :=
    ⟨subset_rfl, fun f hf hf0 => ⟨f, hf, hf0, le_rfl⟩⟩
  obtain ⟨q, r, hdiv, hred, htest, hacr⟩ := exists_reduced_remainder_of_isGroebnerBasis hD
    (inf_top_eq _).symm zeroLocus_top_eq_empty hG 0 (1 / 2)
  have hr0 : r = 0 := htest.1 sub_mem_positiveRestrictionIdeal_inflowOutflow
  refine ⟨⟨q, r, hdiv, hred, hr0⟩, fun x hx => ?_⟩
  simpa using hacr hr0 x hx

-- Rational rates `1, 2`, with `Q₁ = J`, `Q₂` the whole ring and the set `J`, which contains `0`, as
-- a Gröbner basis of `J` for any monomial order: the nonmember `x - 1` has a division by the
-- nonzero elements of `J` whose remainder is reduced (no monomial of it is divisible by the leading
-- monomial of a nonzero element of `J`) and nonzero.
example (m : MonomialOrder (Fin 1 ⊕ Fin 1)) {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = inflowOutflow.massActionField fun r => algebraMap ℚ ℝ (![1, 2] r)) :
    ∃ (q : ↥((positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2] :
        Set (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)) \ {0}) →₀ MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)
      (r : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ),
      (X (Sum.inl 0) - C 1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) =
          Finsupp.linearCombination (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) Subtype.val q + r ∧
        (∀ c ∈ r.support, ∀ b ∈ (positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2] :
          Set (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)) \ {0}, ¬ m.degree b ≤ c) ∧
        r ≠ 0 := by
  have hG : MathlibExt.RingTheory.MvPolynomial.GroebnerBasis.IsGroebnerBasis m
      (positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2] : Set _)
      (positiveRestrictionIdeal inflowOutflow ![(1 : ℚ), 2]) :=
    ⟨subset_rfl, fun f hf hf0 => ⟨f, hf, hf0, le_rfl⟩⟩
  obtain ⟨q, r, hdiv, hred, htest, -⟩ := exists_reduced_remainder_of_isGroebnerBasis hD
    (inf_top_eq _).symm zeroLocus_top_eq_empty hG 0 1
  refine ⟨q, r, hdiv, hred, fun hr0 => ?_⟩
  obtain ⟨p, hp, hpx⟩ :=
    (positiveRestrictionIdeal_projection hD).2.1 (half_mem_positiveSteadyStates hD)
  have h0 := mem_zeroLocus_iff.1 hp _ (htest.2 hr0)
  have hp0 : p (Sum.inl 0) = 1 / 2 := congrFun hpx 0
  simp only [map_sub, aeval_X, map_one, hp0] at h0
  norm_num at h0

-- With positive rates, ACR in the positive-value form: `x - α` vanishes on the positive zeros of
-- the steady-state ideal for some `α > 0`.
example (k : Fin 2 → ℝ) (hk : ∀ r, 0 < k r) {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = inflowOutflow.massActionField k) :
    ∃ α > 0, X 0 - C α ∈ vanishingIdeal ℝ
      {x : Fin 1 → ℝ | (∀ s, 0 < x s) ∧ x ∈ zeroLocus ℝ (steadyStateIdeal inflowOutflow k)} :=
  ((acr_iff_exists_pos_mem_vanishingIdeal hD 0).1).1
    ⟨k 0 / k 1, div_pos (hk 0) (hk 1), (isStaticACR_inflowOutflow k hk hD).2.2⟩

-- With positive rates, the positive-value form of condition (3), with `g(t) = k₀ - k₁ t`, whose
-- only positive root is `k₀ / k₁`: ACR in the species.
example (k : Fin 2 → ℝ) (hk : ∀ r, 0 < k r) {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = inflowOutflow.massActionField k) :
    ∃ α > 0, ∀ x ∈ D.positiveSteadyStates, x 0 = α := by
  refine acr_of_sufficient hD (Or.inr (Or.inr ⟨Polynomial.C (k 0) - Polynomial.C (k 1) *
    Polynomial.X, ?_, k 0 / k 1, ⟨div_pos (hk 0) (hk 1), ?_⟩, fun t ht => ?_⟩))
  · have h : Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℝ)
        (Polynomial.C (k 0) - Polynomial.C (k 1) * Polynomial.X) =
          massActionPoly inflowOutflow k 0 := by
      rw [massActionPoly_inflowOutflow]
      simp [MvPolynomial.algebraMap_eq]
    rw [h]
    exact Ideal.subset_span ⟨0, rfl⟩
  · simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]
    field_simp [(hk 1).ne']
    ring
  · obtain ⟨-, ht⟩ := ht
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X] at ht
    field_simp [(hk 1).ne']
    linarith

/-! ### Catalysed production and decay -/

-- `B → A + B` (reaction 0) and `A + B → B` (reaction 1): `x_A' = x_B (k₀ - k₁ x_A)`, `x_B' = 0`.
private def catalysed : ReactionNetwork (Fin 2) (Fin 2) :=
  ⟨![![0, 1], ![1, 1]], ![![1, 1], ![0, 1]]⟩

-- Condition (2) with `m = 1`: `(x_A x_B) (x_A - k₀ / k₁)` lies in the steady-state ideal, and every
-- positive steady state has `x_A = k₀ / k₁`.
example (k : Fin 2 → ℝ) (hk : ∀ r, 0 < k r) {D : ConcentrationSystem (Fin 2)}
    (hD : D.field = catalysed.massActionField k) :
    ∀ x ∈ D.positiveSteadyStates, x 0 = k 0 / k 1 := by
  have hpoly : massActionPoly catalysed k 0 = C (k 0) * X 1 - C (k 1) * (X 0 * X 1) := by
    simp [massActionPoly, catalysed, Fin.sum_univ_two, Fin.prod_univ_two]
    ring
  have h1 : (C (-(k 1)⁻¹) * C (k 1) : MvPolynomial (Fin 2) ℝ) = -1 := by
    rw [← C_mul, neg_mul, inv_mul_cancel₀ (hk 1).ne', map_neg, map_one]
  have h2 : (C (-(k 1)⁻¹) * C (k 0) : MvPolynomial (Fin 2) ℝ) = -C (k 0 / k 1) := by
    rw [← C_mul, neg_mul, map_neg, inv_mul_eq_div]
  refine forall_eq_of_sufficient hD (Or.inr (Or.inl ⟨1, ?_⟩))
  have heq : (∏ s, X s) ^ 1 * (X 0 - C (k 0 / k 1)) =
      C (-(k 1)⁻¹) * X 0 * massActionPoly catalysed k 0 := by
    rw [hpoly, Fin.prod_univ_two, pow_one]
    linear_combination (X 0 * X 0 * X 1) * h1 - (X 0 * X 1) * h2
  rw [heq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

/-! ### Outflow only -/

-- `A → 0`: no positive steady state, so `x - α` vanishes on the (empty) set of positive steady
-- states for every `α`, while static ACR fails.
example (k : Fin 1 → ℝ) (hk : 0 < k 0) {D : ConcentrationSystem (Fin 1)}
    (hD : D.field = (⟨![![1]], ![![0]]⟩ : ReactionNetwork (Fin 1) (Fin 1)).massActionField k)
    (α : ℝ) :
    X 0 - C α ∈ vanishingIdeal ℝ D.positiveSteadyStates ∧ ¬ D.IsStaticACR 0 α := by
  have hempty : D.positiveSteadyStates = ∅ := by
    ext x
    simp only [ConcentrationSystem.positiveSteadyStates, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx h0
    rw [hD] at h0
    have := congrFun h0 0
    simp [ReactionNetwork.massActionField] at this
    rcases this with h | h
    · exact hk.ne' h
    · exact (hx 0).ne' h
  refine ⟨?_, fun h => ?_⟩
  · rw [hempty, vanishingIdeal_empty]
    trivial
  · obtain ⟨x, hx⟩ := h.2.1
    rw [hempty] at hx
    exact hx

end DomainsTest.Biology.Dynamics.ACRIdealCharacterization
