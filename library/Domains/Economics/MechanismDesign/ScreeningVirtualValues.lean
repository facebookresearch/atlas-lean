/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.RobustScreening
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Generalized virtual values in finite screening problems

In a screening problem with finitely many types and allocations and a type distribution with full
support, nonnegative multipliers $\lambda[\theta \to \hat\theta]$ and $\kappa[\theta]$ that satisfy
the flow conservation equations define generalized virtual values $\bar u(a, \theta)$. Every
mechanism earns at most the expected generalized virtual value of its allocation, which is at most
the expected maximum generalized virtual value. An optimal solution of the dual of the screening
linear program gives multipliers for which this bound is at most the optimal revenue $R^\ast$, and
then every optimal mechanism attains both bounds.

## Main results

* `profit_le_virtualValue`: the chain of bounds for every flow and every mechanism, and a flow for
  which the bound is at most $R^\ast$, attained by every optimal mechanism.

## Implementation notes

The setting is that of `Domains.Economics.MechanismDesign.RobustScreening`, with finite types and
allocations: the expected payment $\sum_\theta \pi(\theta) t(\theta)$ and the expected utility of a
random allocation are the integrals of that module, written as finite sums.

The multipliers come from
`MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype`, applied to
the screening linear program, whose variables are the allocation probabilities and the
positive and negative parts of the payments, and whose constraints are (IC), (IR) and the two
inequalities that make each allocation a probability distribution. The source indexes the
multiplier of the constraint that type $\theta$ does not prefer the option of $\hat\theta$ by
$\theta \to \hat\theta$; here it is indexed by $\hat\theta \to \theta$.

Public helpers: `IsFlow` (the multipliers and the flow conservation equations), `virtualValue`,
`expectedVirtualValue` and `maxVirtualValue`.

## References

* G. Carroll, *Robustness and separation in multidimensional screening*, Econometrica 85(2)
  (2017), 453–488, https://doi.org/10.3982/ECTA14165 (the version read: the published version, on
  the author's page), Section 4.1 and Lemma 4.1.
-/

@[expose] public section

open MeasureTheory Finset

namespace Domains.Economics.MechanismDesign.ScreeningVirtualValues

open Domains.Economics.MechanismDesign.RobustScreening

variable {Θ X : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype Θ] [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype X]

-- Nonnegative multipliers `lam θ θ'` for the arrows `θ → θ'`, zero on the diagonal, and
-- nonnegative `κ θ`, satisfying the flow conservation equations
-- `∑ θ', lam θ' θ - ∑ θ', lam θ θ' + κ θ = π {θ}`.
@[nolint docBlame]
def IsFlow (π : ProbabilityMeasure Θ) (lam : Θ → Θ → ℝ) (κ : Θ → ℝ) : Prop :=
  (∀ θ θ', 0 ≤ lam θ θ') ∧ (∀ θ, lam θ θ = 0) ∧ (∀ θ, 0 ≤ κ θ) ∧
    ∀ θ, ∑ θ', lam θ' θ - ∑ θ', lam θ θ' + κ θ = (π : Measure Θ).real {θ}

-- The generalized virtual value of the allocation `a` for the type `θ`.
@[nolint docBlame]
noncomputable def virtualValue (E : ScreeningEnvironment Θ X) (π : ProbabilityMeasure Θ)
    (lam : Θ → Θ → ℝ) (a : X) (θ : Θ) : ℝ :=
  E.utility a θ -
    ∑ θ', lam θ θ' / (π : Measure Θ).real {θ} * (E.utility a θ' - E.utility a θ)

-- The expected generalized virtual value of the random allocation `p` for the type `θ`.
@[nolint docBlame]
noncomputable def expectedVirtualValue (E : ScreeningEnvironment Θ X)
    (π : ProbabilityMeasure Θ) (lam : Θ → Θ → ℝ) (p : ProbabilityMeasure X) (θ : Θ) : ℝ :=
  ∑ a, (p : Measure X).real {a} * virtualValue E π lam a θ

-- The largest generalized virtual value of the type `θ`.
@[nolint docBlame]
noncomputable def maxVirtualValue [Nonempty X] (E : ScreeningEnvironment Θ X)
    (π : ProbabilityMeasure Θ) (lam : Θ → Θ → ℝ) (θ : Θ) : ℝ :=
  univ.sup' univ_nonempty fun a => virtualValue E π lam a θ

variable (E : ScreeningEnvironment Θ X) (π : ProbabilityMeasure Θ)

omit [Fintype Θ] in
/-- An expected utility on finitely many allocations is a finite sum. -/
private theorem expectedUtility_eq_sum (p : ProbabilityMeasure X) (θ : Θ) :
    E.expectedUtility p θ = ∑ a, (p : Measure X).real {a} * E.utility a θ := by
  rw [ScreeningEnvironment.expectedUtility, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

/-- The weighted expected virtual value in terms of expected utilities. -/
private theorem mul_expectedVirtualValue (hπ : ∀ θ, 0 < (π : Measure Θ).real {θ})
    (lam : Θ → Θ → ℝ) (p : ProbabilityMeasure X) (θ : Θ) :
    (π : Measure Θ).real {θ} * expectedVirtualValue E π lam p θ =
      (π : Measure Θ).real {θ} * E.expectedUtility p θ -
        ∑ θ', lam θ θ' * (E.expectedUtility p θ' - E.expectedUtility p θ) := by
  have hw := (hπ θ).ne'
  set w := (π : Measure Θ).real {θ}
  -- the virtual value with the division taken out of the sum
  have hv : ∀ a, virtualValue E π lam a θ =
      E.utility a θ - (∑ θ', lam θ θ' * (E.utility a θ' - E.utility a θ)) / w := fun a => by
    simp only [virtualValue, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun θ' _ => by ring
  have hl : w * expectedVirtualValue E π lam p θ =
      w * ∑ a, (p : Measure X).real {a} * E.utility a θ -
        ∑ a, ∑ θ', lam θ θ' * ((p : Measure X).real {a} * (E.utility a θ' - E.utility a θ)) := by
    simp only [expectedVirtualValue, hv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hS : ∑ θ', lam θ θ' * ((p : Measure X).real {a} * (E.utility a θ' - E.utility a θ)) =
        (p : Measure X).real {a} * ∑ θ', lam θ θ' * (E.utility a θ' - E.utility a θ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hS]
    field_simp
  have hr : ∑ θ', lam θ θ' * (E.expectedUtility p θ' - E.expectedUtility p θ) =
      ∑ θ', ∑ a, lam θ θ' * ((p : Measure X).real {a} * (E.utility a θ' - E.utility a θ)) := by
    refine Finset.sum_congr rfl fun θ' _ => ?_
    rw [expectedUtility_eq_sum, expectedUtility_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hl, hr, expectedUtility_eq_sum, Finset.sum_comm]

/-- Item 1, first inequality: the expected payment of a mechanism is at most the expected virtual
value of its allocation, for any flow. -/
private theorem sum_mul_le_sum_mul_expectedVirtualValue (hπ : ∀ θ, 0 < (π : Measure Θ).real {θ})
    {lam : Θ → Θ → ℝ} {κ : Θ → ℝ} (hf : IsFlow π lam κ) {x : Θ → ProbabilityMeasure X}
    {t : Θ → ℝ} (hm : E.IsMechanism x t) :
    ∑ θ, (π : Measure Θ).real {θ} * t θ ≤
      ∑ θ, (π : Measure Θ).real {θ} * expectedVirtualValue E π lam (x θ) θ := by
  obtain ⟨hl, -, hκ, hcons⟩ := hf
  obtain ⟨-, hic, hir⟩ := hm
  -- the payoff of type `θ` from the option of type `θ'`
  have h1 : ∀ θ, (π : Measure Θ).real {θ} * E.expectedUtility (x θ) θ -
      ∑ θ', lam θ θ' * (E.expectedUtility (x θ) θ' - E.expectedUtility (x θ) θ) -
        (π : Measure Θ).real {θ} * t θ =
      κ θ * (E.expectedUtility (x θ) θ - t θ) +
        ∑ θ', lam θ' θ * (E.expectedUtility (x θ) θ - t θ) -
          ∑ θ', lam θ θ' * (E.expectedUtility (x θ) θ' - t θ) := by
    intro θ
    rw [← hcons θ]
    have e1 : ∑ θ', lam θ θ' * (E.expectedUtility (x θ) θ' - E.expectedUtility (x θ) θ) =
        ∑ θ', lam θ θ' * E.expectedUtility (x θ) θ' -
          (∑ θ', lam θ θ') * E.expectedUtility (x θ) θ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ θ', lam θ' θ * (E.expectedUtility (x θ) θ - t θ) =
        (∑ θ', lam θ' θ) * (E.expectedUtility (x θ) θ - t θ) := by
      rw [Finset.sum_mul]
    have e3 : ∑ θ', lam θ θ' * (E.expectedUtility (x θ) θ' - t θ) =
        ∑ θ', lam θ θ' * E.expectedUtility (x θ) θ' - (∑ θ', lam θ θ') * t θ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2, e3]
    ring
  have key : ∑ θ, (π : Measure Θ).real {θ} * expectedVirtualValue E π lam (x θ) θ -
      ∑ θ, (π : Measure Θ).real {θ} * t θ =
      ∑ θ, κ θ * (E.expectedUtility (x θ) θ - t θ) +
        ∑ θ, ∑ θ', lam θ' θ * ((E.expectedUtility (x θ) θ - t θ) -
          (E.expectedUtility (x θ') θ - t θ')) := by
    rw [← Finset.sum_sub_distrib]
    simp only [mul_expectedVirtualValue E π hπ]
    rw [Finset.sum_congr rfl fun θ _ => h1 θ, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (f := fun θ θ' => lam θ θ' * (E.expectedUtility (x θ) θ' - t θ))]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnn : 0 ≤ ∑ θ, κ θ * (E.expectedUtility (x θ) θ - t θ) +
      ∑ θ, ∑ θ', lam θ' θ * ((E.expectedUtility (x θ) θ - t θ) -
        (E.expectedUtility (x θ') θ - t θ')) :=
    add_nonneg (Finset.sum_nonneg fun θ _ => mul_nonneg (hκ θ) (hir θ))
      (Finset.sum_nonneg fun θ _ => Finset.sum_nonneg fun θ' _ =>
        mul_nonneg (hl θ' θ) (sub_nonneg.2 (hic θ θ')))
  linarith

/-- Item 1, second inequality: an expected virtual value is at most the largest virtual value. -/
private theorem expectedVirtualValue_le_maxVirtualValue [Nonempty X] (lam : Θ → Θ → ℝ)
    (p : ProbabilityMeasure X) (θ : Θ) :
    expectedVirtualValue E π lam p θ ≤ maxVirtualValue E π lam θ := by
  have hsum : ∑ a, (p : Measure X).real {a} = 1 := by
    rw [sum_measureReal_singleton]
    simp
  calc expectedVirtualValue E π lam p θ
      ≤ ∑ a, (p : Measure X).real {a} * maxVirtualValue E π lam θ :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun a => virtualValue E π lam a θ) (Finset.mem_univ a))
          measureReal_nonneg
    _ = maxVirtualValue E π lam θ := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ### The linear program of a finite screening problem -/

section LP

open Matrix

variable [DecidableEq Θ]

/-- The coefficient matrix of the screening LP. Its columns are the allocation probabilities
`x_a(θ)`, the positive parts `t⁺(θ)` and the negative parts `t⁻(θ)` of the payments; its rows are
(IC) for each pair of types, (IR) for each type, and the two inequalities that make each `x(θ)` sum
to one. -/
private noncomputable def lpMatrix :
    Matrix ((Θ × Θ) ⊕ (Θ ⊕ (Θ ⊕ Θ))) ((Θ × X) ⊕ (Θ ⊕ Θ)) ℝ := fun r c =>
  match r, c with
  | .inl (θ, θ'), .inl (σ, a) =>
      (if σ = θ' then E.utility a θ else 0) - (if σ = θ then E.utility a θ else 0)
  | .inl (θ, θ'), .inr (.inl σ) => (if σ = θ then 1 else 0) - (if σ = θ' then 1 else 0)
  | .inl (θ, θ'), .inr (.inr σ) => (if σ = θ' then 1 else 0) - (if σ = θ then 1 else 0)
  | .inr (.inl θ), .inl (σ, a) => if σ = θ then -E.utility a θ else 0
  | .inr (.inl θ), .inr (.inl σ) => if σ = θ then 1 else 0
  | .inr (.inl θ), .inr (.inr σ) => if σ = θ then -1 else 0
  | .inr (.inr (.inl θ)), .inl (σ, _) => if σ = θ then 1 else 0
  | .inr (.inr (.inr θ)), .inl (σ, _) => if σ = θ then -1 else 0
  | .inr (.inr _), .inr _ => 0

/-- The right-hand side of the screening LP. -/
private def lpBound : (Θ × Θ) ⊕ (Θ ⊕ (Θ ⊕ Θ)) → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => -1

/-- The objective of the screening LP: the expected payment. -/
private noncomputable def lpObjective : (Θ × X) ⊕ (Θ ⊕ Θ) → ℝ
  | .inl _ => 0
  | .inr (.inl σ) => (π : Measure Θ).real {σ}
  | .inr (.inr σ) => -(π : Measure Θ).real {σ}

private theorem lpMatrix_mulVec_ic (z : (Θ × X) ⊕ (Θ ⊕ Θ) → ℝ) (θ θ' : Θ) :
    (lpMatrix E *ᵥ z) (.inl (θ, θ')) =
      (z (.inr (.inl θ)) - z (.inr (.inr θ))) - (z (.inr (.inl θ')) - z (.inr (.inr θ'))) -
        ∑ a, z (.inl (θ, a)) * E.utility a θ + ∑ a, z (.inl (θ', a)) * E.utility a θ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lpMatrix,
    sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun σ a => if σ = θ' then E.utility a θ * z (.inl (σ, a)) else 0),
    Finset.sum_comm (f := fun σ a => if σ = θ then E.utility a θ * z (.inl (σ, a)) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [mul_comm]
  ring

private theorem lpMatrix_mulVec_ir (z : (Θ × X) ⊕ (Θ ⊕ Θ) → ℝ) (θ : Θ) :
    (lpMatrix E *ᵥ z) (.inr (.inl θ)) =
      (z (.inr (.inl θ)) - z (.inr (.inr θ))) - ∑ a, z (.inl (θ, a)) * E.utility a θ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lpMatrix,
    ite_mul, zero_mul, one_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun σ a => if σ = θ then -(E.utility a θ * z (.inl (σ, a))) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_neg_distrib]
  simp only [mul_comm]
  ring

private theorem lpMatrix_mulVec_le (z : (Θ × X) ⊕ (Θ ⊕ Θ) → ℝ) (θ : Θ) :
    (lpMatrix E *ᵥ z) (.inr (.inr (.inl θ))) = ∑ a, z (.inl (θ, a)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lpMatrix,
    ite_mul, zero_mul, one_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm (f := fun σ a => if σ = θ then z (.inl (σ, a)) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem lpMatrix_mulVec_ge (z : (Θ × X) ⊕ (Θ ⊕ Θ) → ℝ) (θ : Θ) :
    (lpMatrix E *ᵥ z) (.inr (.inr (.inr θ))) = -∑ a, z (.inl (θ, a)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lpMatrix,
    ite_mul, zero_mul, neg_mul, one_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm (f := fun σ a => if σ = θ then -z (.inl (σ, a)) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_neg_distrib]

omit [Fintype X] in
private theorem lpMatrix_transpose_mulVec_pos (y : (Θ × Θ) ⊕ (Θ ⊕ (Θ ⊕ Θ)) → ℝ) (σ : Θ) :
    ((lpMatrix E)ᵀ *ᵥ y) (.inr (.inl σ)) =
      ∑ θ', y (.inl (σ, θ')) - ∑ θ, y (.inl (θ, σ)) + y (.inr (.inl σ)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, lpMatrix, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm (f := fun θ θ' => if σ = θ then y (.inl (θ, θ')) else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype X] in
private theorem lpMatrix_transpose_mulVec_neg (y : (Θ × Θ) ⊕ (Θ ⊕ (Θ ⊕ Θ)) → ℝ) (σ : Θ) :
    ((lpMatrix E)ᵀ *ᵥ y) (.inr (.inr σ)) =
      -(∑ θ', y (.inl (σ, θ')) - ∑ θ, y (.inl (θ, σ)) + y (.inr (.inl σ))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, lpMatrix, sub_mul, ite_mul, zero_mul, one_mul, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero,
    add_zero]
  rw [Finset.sum_comm (f := fun θ θ' => if σ = θ then y (.inl (θ, θ')) else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fintype X] in
private theorem lpMatrix_transpose_mulVec_alloc (y : (Θ × Θ) ⊕ (Θ ⊕ (Θ ⊕ Θ)) → ℝ) (σ : Θ) (a : X) :
    ((lpMatrix E)ᵀ *ᵥ y) (.inl (σ, a)) =
      ∑ θ, y (.inl (θ, σ)) * E.utility a θ - (∑ θ', y (.inl (σ, θ'))) * E.utility a σ -
        y (.inr (.inl σ)) * E.utility a σ + y (.inr (.inr (.inl σ))) -
          y (.inr (.inr (.inr σ))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, lpMatrix, sub_mul, ite_mul, zero_mul, one_mul, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun θ θ' => if σ = θ then E.utility a θ * y (.inl (θ, θ')) else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [mul_comm]
  ring

omit [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [DecidableEq Θ]
  [Fintype X] in
private theorem lpBound_dotProduct (y : (Θ × Θ) ⊕ (Θ ⊕ (Θ ⊕ Θ)) → ℝ) :
    lpBound ⬝ᵥ y = ∑ σ, (y (.inr (.inr (.inl σ))) - y (.inr (.inr (.inr σ)))) := by
  simp only [dotProduct, Fintype.sum_sum_type, lpBound, zero_mul, Finset.sum_const_zero,
    one_mul, neg_mul, zero_add, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

omit [MetricSpace Θ] [CompactSpace Θ] [BorelSpace Θ] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [DecidableEq Θ] in
private theorem lpObjective_dotProduct (z : (Θ × X) ⊕ (Θ ⊕ Θ) → ℝ) :
    lpObjective π ⬝ᵥ z =
      ∑ σ, (π : Measure Θ).real {σ} * (z (.inr (.inl σ)) - z (.inr (.inr σ))) := by
  simp only [dotProduct, Fintype.sum_sum_type, lpObjective, zero_mul, Finset.sum_const_zero,
    neg_mul, zero_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- The random allocation with the given probabilities. -/
private noncomputable def lottery (w : X → ℝ) (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) :
    ProbabilityMeasure X :=
  ⟨(PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hw a, h1, ENNReal.ofReal_one])).toMeasure,
    inferInstance⟩

omit [Fintype Θ] [DecidableEq Θ] [CompactSpace X] in
private theorem lottery_real_singleton (w : X → ℝ) (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    (a : X) : ((lottery w hw h1 : ProbabilityMeasure X) : Measure X).real {a} = w a := by
  simp only [lottery, ProbabilityMeasure.coe_mk, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (hw a)

omit [DecidableEq Θ] in
/-- Item 2: an optimal dual solution of the screening LP gives a flow whose expected maximum
virtual value is at most the optimal revenue. -/
private theorem exists_isFlow_sum_le_optimalRevenue [Nonempty X]
    (hπ : ∀ θ, 0 < (π : Measure Θ).real {θ}) :
    ∃ lam κ, IsFlow π lam κ ∧
      ∑ θ, (π : Measure Θ).real {θ} * maxVirtualValue E π lam θ ≤ E.optimalRevenue π := by
  classical
  obtain ⟨M₀, hM₀⟩ := E.exists_abs_utility_le
  set M := max M₀ 0
  have hM : ∀ a θ, |E.utility a θ| ≤ M := fun a θ => (hM₀ a θ).trans (le_max_left _ _)
  obtain ⟨a₀⟩ := ‹Nonempty X›
  set w : Θ → ℝ := fun θ => (π : Measure Θ).real {θ}
  -- a feasible point: the allocation `a₀` for every type, at the payment `-M`
  have hfeas : ∃ z : (Θ × X) ⊕ (Θ ⊕ Θ) → ℝ, (∀ k, 0 ≤ z k) ∧
      ∀ r, (lpMatrix E *ᵥ z) r ≤ lpBound r := by
    refine ⟨fun c => match c with
      | .inl (_, a) => if a = a₀ then 1 else 0
      | .inr (.inl _) => 0
      | .inr (.inr _) => M, ?_, ?_⟩
    · rintro (⟨_, a⟩ | _ | _)
      · dsimp only
        split_ifs <;> norm_num
      · exact le_rfl
      · exact le_max_right _ _
    · rintro (⟨θ, θ'⟩ | θ | θ | θ)
      · rw [lpMatrix_mulVec_ic]
        simp [lpBound]
      · rw [lpMatrix_mulVec_ir]
        simp only [lpBound, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        linarith [neg_abs_le (E.utility a₀ θ), hM a₀ θ]
      · rw [lpMatrix_mulVec_le]
        simp [lpBound]
      · rw [lpMatrix_mulVec_ge]
        simp [lpBound]
  -- every feasible point has a row sum `1` at each type
  have hsum : ∀ z : (Θ × X) ⊕ (Θ ⊕ Θ) → ℝ, (∀ r, (lpMatrix E *ᵥ z) r ≤ lpBound r) →
      ∀ θ, ∑ a, z (.inl (θ, a)) = 1 := fun z hAz θ => by
    have h1 := hAz (.inr (.inr (.inl θ)))
    have h2 := hAz (.inr (.inr (.inr θ)))
    rw [lpMatrix_mulVec_le] at h1
    rw [lpMatrix_mulVec_ge] at h2
    simp only [lpBound] at h1 h2
    linarith
  -- the objective is bounded by `M`
  have hbdd : ∃ B : ℝ, ∀ z : (Θ × X) ⊕ (Θ ⊕ Θ) → ℝ, (∀ k, 0 ≤ z k) →
      (∀ r, (lpMatrix E *ᵥ z) r ≤ lpBound r) → lpObjective π ⬝ᵥ z ≤ B := by
    refine ⟨M, fun z hz hAz => ?_⟩
    rw [lpObjective_dotProduct]
    have hpt : ∀ θ, z (.inr (.inl θ)) - z (.inr (.inr θ)) ≤ M := fun θ => by
      have h1 := hAz (.inr (.inl θ))
      rw [lpMatrix_mulVec_ir] at h1
      simp only [lpBound] at h1
      have h2 : ∑ a, z (.inl (θ, a)) * E.utility a θ ≤ ∑ a, z (.inl (θ, a)) * M :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (le_of_abs_le (hM a θ)) (hz _)
      rw [← Finset.sum_mul, hsum z hAz θ, one_mul] at h2
      linarith
    calc ∑ σ, (π : Measure Θ).real {σ} * (z (.inr (.inl σ)) - z (.inr (.inr σ)))
        ≤ ∑ σ, (π : Measure Θ).real {σ} * M :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) measureReal_nonneg
      _ = M := by
          rw [← Finset.sum_mul, sum_measureReal_singleton]
          simp
  obtain ⟨z, y, hz, hAz, hy, hAty, heq⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype
      (lpMatrix E) lpBound (lpObjective π) hfeas hbdd
  -- the source's multipliers: `y` on (IC) and (IR); the page's run the other way
  set ls : Θ → Θ → ℝ := fun θ θ' => y (.inl (θ, θ')) with hls
  set κ : Θ → ℝ := fun θ => y (.inr (.inl θ)) with hκ
  set ν : Θ → ℝ := fun θ => y (.inr (.inr (.inl θ))) - y (.inr (.inr (.inr θ))) with hν
  set lam : Θ → Θ → ℝ := fun θ θ' => if θ = θ' then 0 else ls θ' θ with hlam
  -- the source's flow conservation (4.7)
  have hcons : ∀ σ, ∑ θ', ls σ θ' - ∑ θ, ls θ σ + κ σ = w σ := fun σ => by
    have h1 := hAty (.inr (.inl σ))
    have h2 := hAty (.inr (.inr σ))
    rw [lpMatrix_transpose_mulVec_pos] at h1
    rw [lpMatrix_transpose_mulVec_neg] at h2
    simp only [lpObjective] at h1 h2
    exact le_antisymm (by linarith) h1
  -- dropping the diagonal from a sum
  have hdiag : ∀ (σ : Θ) (f : Θ → ℝ), ∑ θ, (if σ = θ then 0 else f θ) = ∑ θ, f θ - f σ :=
    fun σ f => by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_ne,
        Finset.sum_erase_eq_sub (Finset.mem_univ σ)]
  have hdiag' : ∀ (σ : Θ) (f : Θ → ℝ), ∑ θ, (if θ = σ then 0 else f θ) = ∑ θ, f θ - f σ :=
    fun σ f => by
      simp only [eq_comm (a := _) (b := σ)]
      exact hdiag σ f
  have hflow : IsFlow π lam κ := by
    refine ⟨fun θ θ' => ?_, fun θ => by simp [hlam], fun θ => hy _, fun σ => ?_⟩
    · simp only [hlam]
      split_ifs
      · exact le_rfl
      · exact hy _
    · simp only [hlam, hdiag, hdiag']
      have := hcons σ
      simp only [w] at this
      linarith
  refine ⟨lam, κ, hflow, ?_⟩
  -- the mechanism of the primal optimum
  have hzs := hsum z hAz
  set x : Θ → ProbabilityMeasure X := fun θ =>
    lottery (fun a => z (.inl (θ, a))) (fun a => hz _) (hzs θ) with hx
  set t : Θ → ℝ := fun θ => z (.inr (.inl θ)) - z (.inr (.inr θ)) with ht
  have hEu : ∀ θ θ', E.expectedUtility (x θ) θ' = ∑ a, z (.inl (θ, a)) * E.utility a θ' :=
    fun θ θ' => by
      rw [expectedUtility_eq_sum]
      simp only [hx, lottery_real_singleton]
  have hmech : E.IsMechanism x t := by
    refine ⟨measurable_of_finite _, fun θ θ' => ?_, fun θ => ?_⟩
    · have h := hAz (.inl (θ, θ'))
      rw [lpMatrix_mulVec_ic] at h
      simp only [lpBound] at h
      rw [hEu, hEu]
      simp only [ht]
      linarith
    · have h := hAz (.inr (.inl θ))
      rw [lpMatrix_mulVec_ir] at h
      simp only [lpBound] at h
      rw [hEu]
      simp only [ht]
      linarith
  have hrev := E.integral_le_optimalRevenue hmech π
  rw [integral_fintype Integrable.of_finite] at hrev
  -- each type's largest virtual value is bounded by its `ν`
  have hpt : ∀ σ, w σ * maxVirtualValue E π lam σ ≤ ν σ := fun σ => by
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := X))
      fun a => virtualValue E π lam a σ
    rw [maxVirtualValue, ha]
    have h := hAty (.inl (σ, a))
    rw [lpMatrix_transpose_mulVec_alloc] at h
    simp only [lpObjective] at h
    have hw := (hπ σ).ne'
    have hvv : w σ * virtualValue E π lam a σ =
        w σ * E.utility a σ - ∑ θ, lam σ θ * (E.utility a θ - E.utility a σ) := by
      simp only [virtualValue, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun θ _ => ?_
      simp only [w]
      field_simp
    rw [hvv]
    have hl : ∑ θ, lam σ θ * (E.utility a θ - E.utility a σ) =
        ∑ θ, ls θ σ * E.utility a θ - (∑ θ, ls θ σ) * E.utility a σ := by
      simp only [hlam]
      have : ∀ θ, (if σ = θ then 0 else ls θ σ) * (E.utility a θ - E.utility a σ) =
          ls θ σ * (E.utility a θ - E.utility a σ) := fun θ => by
        split_ifs with h
        · subst h
          ring
        · rfl
      simp only [this, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hl]
    have e := congrArg (· * E.utility a σ) (hcons σ)
    simp only [add_mul, sub_mul] at e
    simp only [w, hls, hκ, hν] at e h ⊢
    linarith
  calc ∑ θ, (π : Measure Θ).real {θ} * maxVirtualValue E π lam θ
      ≤ ∑ θ, ν θ := Finset.sum_le_sum fun θ _ => hpt θ
    _ = lpBound ⬝ᵥ y := (lpBound_dotProduct y).symm
    _ = lpObjective π ⬝ᵥ z := heq.symm
    _ = ∑ θ, (π : Measure Θ).real {θ} • t θ := by
        rw [lpObjective_dotProduct]
        simp only [ht, smul_eq_mul]
    _ ≤ E.optimalRevenue π := hrev

end LP

/-- **Generalized virtual values bound the profit of a screening mechanism.** Let $\Theta$ be a
finite set of types and $X$ a finite set of allocations, with a utility $u(a, \theta)$ for each
allocation $a$ and type $\theta$, and let $\pi$ be a probability distribution on $\Theta$ with
$\pi(\theta) > 0$ for every $\theta$. A mechanism $(x, t)$ assigns to each type $\theta$ a
probability distribution $x(\theta)$ on $X$ and a payment $t(\theta)$ such that every type prefers
its own option to that of any other type and to nothing, with expected utilities
$Eu(p, \theta) = \sum_a p(a) u(a, \theta)$; let $R^\ast$ be the supremum of the expected payments
$\sum_\theta \pi(\theta) t(\theta)$ of the mechanisms. For nonnegative numbers
$\lambda[\theta \to \hat\theta]$, with $\lambda[\theta \to \theta] = 0$, and $\kappa[\theta]$
satisfying the flow conservation equations

$$\sum_{\hat\theta} \lambda[\hat\theta \to \theta] -
\sum_{\hat\theta} \lambda[\theta \to \hat\theta] + \kappa[\theta] = \pi(\theta)
\quad \text{for each } \theta,$$

the generalized virtual value of an allocation $a$ for a type $\theta$ is

$$\bar u(a, \theta) = u(a, \theta) -
\sum_{\hat\theta} \frac{\lambda[\theta \to \hat\theta]}{\pi(\theta)}
\bigl(u(a, \hat\theta) - u(a, \theta)\bigr),$$

with $E\bar u(p, \theta) = \sum_a p(a) \bar u(a, \theta)$ and
$\bar u_{\max}(\theta) = \max_a \bar u(a, \theta)$. Then:

1. for all such numbers, every mechanism $(x, t)$ satisfies
   $\sum_\theta \pi(\theta) t(\theta) \le \sum_\theta \pi(\theta) E\bar u(x(\theta), \theta)
   \le \sum_\theta \pi(\theta) \bar u_{\max}(\theta)$;
2. there are such numbers with $\sum_\theta \pi(\theta) \bar u_{\max}(\theta) \le R^\ast$, and
   for them every optimal mechanism, one whose expected payment is at least that of every
   mechanism, satisfies both inequalities of item 1 with equality.

Source: G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica*
85(2) (2017), 453–488 (the version read: the published version, on the author's page),
Section 4.1: the linear program (4.2)–(4.5) and its dual (4.6)–(4.8) (pp. 466–467), the flow
conservation equations (4.7) and the generalized virtual values (4.9) (p. 467), the chain (4.10)
and its proof (pp. 468–469), and Lemma 4.1 (p. 469), which are stated there for finite $\Theta$
and $X$ and a type distribution with full support, with the multipliers in the opposite
orientation: there $\lambda[\theta \to \hat\theta]$ is the multiplier of the constraint that the
type $\theta$ does not prefer the option of $\hat\theta$, (4.7) reads
$\sum_{\hat\theta} \lambda[\theta \to \hat\theta] - \sum_{\hat\theta} \lambda[\hat\theta \to \theta]
+ \kappa[\theta] = \pi(\theta)$, and (4.9) has $\lambda[\hat\theta \to \theta]$ in place of
$\lambda[\theta \to \hat\theta]$. -/
theorem profit_le_virtualValue [Nonempty X] (hπ : ∀ θ, 0 < (π : Measure Θ).real {θ}) :
    (∀ (lam : Θ → Θ → ℝ) (κ : Θ → ℝ), IsFlow π lam κ →
      ∀ (x : Θ → ProbabilityMeasure X) (t : Θ → ℝ), E.IsMechanism x t →
        ∑ θ, (π : Measure Θ).real {θ} * t θ ≤
            ∑ θ, (π : Measure Θ).real {θ} * expectedVirtualValue E π lam (x θ) θ ∧
          ∑ θ, (π : Measure Θ).real {θ} * expectedVirtualValue E π lam (x θ) θ ≤
            ∑ θ, (π : Measure Θ).real {θ} * maxVirtualValue E π lam θ) ∧
    ∃ (lam : Θ → Θ → ℝ) (κ : Θ → ℝ), IsFlow π lam κ ∧
      ∑ θ, (π : Measure Θ).real {θ} * maxVirtualValue E π lam θ ≤ E.optimalRevenue π ∧
      ∀ (x : Θ → ProbabilityMeasure X) (t : Θ → ℝ), E.IsOptimalMechanism π x t →
        ∑ θ, (π : Measure Θ).real {θ} * t θ =
            ∑ θ, (π : Measure Θ).real {θ} * expectedVirtualValue E π lam (x θ) θ ∧
          ∑ θ, (π : Measure Θ).real {θ} * expectedVirtualValue E π lam (x θ) θ =
            ∑ θ, (π : Measure Θ).real {θ} * maxVirtualValue E π lam θ := by
  have hmax : ∀ (lam : Θ → Θ → ℝ) (x : Θ → ProbabilityMeasure X),
      ∑ θ, (π : Measure Θ).real {θ} * expectedVirtualValue E π lam (x θ) θ ≤
        ∑ θ, (π : Measure Θ).real {θ} * maxVirtualValue E π lam θ := fun lam x =>
    Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
      (expectedVirtualValue_le_maxVirtualValue E π lam (x θ) θ) measureReal_nonneg
  refine ⟨fun lam κ hf x t hm =>
    ⟨sum_mul_le_sum_mul_expectedVirtualValue E π hπ hf hm, hmax lam x⟩, ?_⟩
  classical
  obtain ⟨lam, κ, hf, hle⟩ := exists_isFlow_sum_le_optimalRevenue E π hπ
  refine ⟨lam, κ, hf, hle, fun x t hopt => ?_⟩
  have h1 := sum_mul_le_sum_mul_expectedVirtualValue E π hπ hf hopt.1
  have h2 := hmax lam x
  have hR : ∑ θ, (π : Measure Θ).real {θ} * t θ = E.optimalRevenue π := by
    rw [← E.integral_eq_optimalRevenue hopt, integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
  exact ⟨le_antisymm h1 (by linarith), le_antisymm h2 (by linarith)⟩

end Domains.Economics.MechanismDesign.ScreeningVirtualValues
