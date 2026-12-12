/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FisherEquilibriumExistence

@[expose] public section

/-!
# Tests for the existence of Eisenberg–Gale optima and Fisher equilibria

The general statements are checked for an arbitrary market. The two markets below,
`ownGoodMarket` and `halfValueMarket`, are original worked exercises written for these tests;
they are not exercises or examples from the publications cited in
`Domains.Economics.FisherEquilibriumExistence`.
-/

namespace FisherEquilibriumExistenceTest

open MathlibExt.Economics MathlibExt.Economics.LinearFisherMarket Matrix

/-! ### The general statements, for an arbitrary market -/

section General

variable {B G : Type*} [Fintype B] [Fintype G] (M : LinearFisherMarket B G)

/-- Attainment needs no hypothesis beyond the market's standing assumptions. -/
example : ∃ x, M.IsEisenbergGaleOptimal x := M.exists_isEisenbergGaleOptimal

/-- Existence of an equilibrium, deduced from attainment and the optimum-to-equilibrium step. -/
example : ∃ p x, M.IsEquilibrium p x := M.exists_isEquilibrium

/-- The equilibrium found satisfies the three equilibrium conditions, with positive prices. -/
example : ∃ p x, M.SatisfiesEquilibriumConditions p x ∧ ∀ j, 0 < p j := by
  obtain ⟨p, x, h⟩ := M.exists_isEquilibrium
  exact ⟨p, x, M.isEquilibrium_iff_satisfiesEquilibriumConditions.mp h, h.price_pos⟩

/-- An optimum gives every buyer positive utility and maximizes the product over the whole
feasible region, the zero-utility allocations included. -/
example : ∃ x, IsFeasible x ∧ (∀ i, 0 < M.utility i ⬝ᵥ x i) ∧
    ∀ y, IsFeasible y → M.eisenbergGaleProduct y ≤ M.eisenbergGaleProduct x := by
  obtain ⟨x, hx⟩ := M.exists_isEisenbergGaleOptimal
  exact ⟨x, hx.1, hx.2.1,
    (M.isEisenbergGaleOptimal_iff_forall_eisenbergGaleProduct_le.mp hx).2⟩

/-- A feasible allocation leaving some buyer with zero utility is never optimal, and its
product is zero. -/
example {x : B → G → ℝ} {i : B} (h : M.utility i ⬝ᵥ x i = 0) :
    ¬ M.IsEisenbergGaleOptimal x ∧ M.eisenbergGaleProduct x = 0 := by
  refine ⟨fun hx => ?_, M.eisenbergGaleProduct_eq_zero h⟩
  have := hx.2.1 i
  rw [h] at this
  exact lt_irrefl 0 this

/-- The feasible region is compact and the product is continuous on it. -/
example : IsCompact {x : B → G → ℝ | IsFeasible x} ∧ Continuous M.eisenbergGaleProduct :=
  ⟨isCompact_setOf_isFeasible, M.continuous_eisenbergGaleProduct⟩

end General

private theorem feasible_le_one {B G : Type*} [Fintype B] {x : B → G → ℝ} (hx : IsFeasible x)
    (i : B) (j : G) : x i j ≤ 1 :=
  le_trans (Finset.single_le_sum (f := fun i' => x i' j) (fun i' _ => hx.1 i' j)
    (Finset.mem_univ i)) (hx.2 j)

/-! ### Original worked exercise: buyers interested only in their own good -/

/-- **Original exercise market** (not from the cited references). Two buyers with budgets `1`
and `2` and two goods; buyer `i` values one unit of good `i` at `1` and the other good at
`0`. -/
noncomputable def ownGoodMarket : LinearFisherMarket (Fin 2) (Fin 2) where
  budget := ![1, 2]
  utility := fun i j => if i = j then 1 else 0
  budget_pos := by
    intro i
    fin_cases i <;> norm_num
  utility_nonneg := by
    intro i j
    split_ifs <;> norm_num
  exists_valued_good := fun i => ⟨i, by simp⟩
  exists_valuing_buyer := fun j => ⟨j, by simp⟩

/-- The diagonal allocation, giving each buyer the whole supply of her own good. -/
def ownGoodAllocation : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

private theorem ownGoodMarket_utility_dotProduct (y : Fin 2 → Fin 2 → ℝ) (i : Fin 2) :
    ownGoodMarket.utility i ⬝ᵥ y i = y i i := by
  simp [ownGoodMarket, dotProduct]

/-- **Original exercise, part 1.** The diagonal allocation is an optimal solution of the
Eisenberg–Gale program of `ownGoodMarket`: its Eisenberg–Gale product is `1`, and at every
feasible allocation the product `(y 0 0) ^ 1 * (y 1 1) ^ 2` is at most `1`. -/
theorem ownGoodMarket_isEisenbergGaleOptimal :
    ownGoodMarket.IsEisenbergGaleOptimal ownGoodAllocation := by
  rw [isEisenbergGaleOptimal_iff_forall_eisenbergGaleProduct_le]
  have hx : IsFeasible ownGoodAllocation := by
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · unfold ownGoodAllocation
      split_ifs <;> norm_num
    · simp [ownGoodAllocation]
  refine ⟨hx, fun y hy => ?_⟩
  have hone : ownGoodMarket.eisenbergGaleProduct ownGoodAllocation = 1 := by
    unfold eisenbergGaleProduct
    refine Finset.prod_eq_one fun i _ => ?_
    rw [ownGoodMarket_utility_dotProduct]
    simp [ownGoodAllocation]
  rw [hone]
  unfold eisenbergGaleProduct
  refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)
  · rw [ownGoodMarket_utility_dotProduct]
    exact Real.rpow_nonneg (hy.1 i i) _
  · rw [ownGoodMarket_utility_dotProduct]
    exact Real.rpow_le_one (hy.1 i i) (feasible_le_one hy i i) (ownGoodMarket.budget_pos i).le

private theorem ownGoodMarket_price_eq_budget {p : Fin 2 → ℝ}
    (h : ownGoodMarket.IsEquilibrium p ownGoodAllocation) : p = ![1, 2] := by
  obtain ⟨-, -, -, -, hspend⟩ :=
    ownGoodMarket.isEquilibrium_iff_satisfiesEquilibriumConditions.mp h
  funext i
  have hi := hspend i
  simp only [dotProduct, ownGoodAllocation, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
  exact hi

/-- **Original exercise, solution.** The diagonal allocation of `ownGoodMarket` is an
equilibrium allocation, and its equilibrium prices are exactly the budgets `(1, 2)`: buyer `i`
spends her whole budget on the unit of good `i`. -/
theorem ownGoodMarket_isEquilibrium :
    ownGoodMarket.IsEquilibrium ![1, 2] ownGoodAllocation ∧
      ∀ p, ownGoodMarket.IsEquilibrium p ownGoodAllocation → p = ![1, 2] := by
  obtain ⟨p, hp⟩ := ownGoodMarket_isEisenbergGaleOptimal.exists_isEquilibrium
  refine ⟨?_, fun q hq => ownGoodMarket_price_eq_budget hq⟩
  rwa [ownGoodMarket_price_eq_budget hp] at hp

/-- The prices `(2, 1)`, which swap the budgets, are not equilibrium prices for the diagonal
allocation. -/
example : ¬ ownGoodMarket.IsEquilibrium ![2, 1] ownGoodAllocation := by
  intro h
  have := congrFun (ownGoodMarket_isEquilibrium.2 _ h) 0
  norm_num at this

/-- Splitting each good equally between the buyers is feasible with positive utilities but is
not optimal: its product `(1 / 2) * (1 / 2) ^ 2` is below that of the diagonal allocation. -/
example : ¬ ownGoodMarket.IsEisenbergGaleOptimal (fun _ _ => 1 / 2) := by
  intro h
  have hmax := (ownGoodMarket.isEisenbergGaleOptimal_iff_forall_eisenbergGaleProduct_le.mp h).2
    ownGoodAllocation (ownGoodMarket_isEisenbergGaleOptimal.1)
  have hdiag : ownGoodMarket.eisenbergGaleProduct ownGoodAllocation = 1 := by
    simp [eisenbergGaleProduct, ownGoodMarket, ownGoodAllocation, dotProduct]
  have hhalf : ownGoodMarket.eisenbergGaleProduct (fun _ _ => 1 / 2) < 1 := by
    have hu : ∀ i, ownGoodMarket.utility i ⬝ᵥ (fun _ => (1 : ℝ) / 2) = 1 / 2 := by
      intro i
      simp [ownGoodMarket, dotProduct]
    simp only [eisenbergGaleProduct, Fin.prod_univ_two, hu]
    have h1 : ((1 : ℝ) / 2) ^ ownGoodMarket.budget 0 < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (ownGoodMarket.budget_pos 0)
    have h2 : ((1 : ℝ) / 2) ^ ownGoodMarket.budget 1 ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (ownGoodMarket.budget_pos 1).le
    have h0 : 0 ≤ ((1 : ℝ) / 2) ^ ownGoodMarket.budget 0 := Real.rpow_nonneg (by norm_num) _
    have h3 := mul_le_mul_of_nonneg_left h2 h0
    rw [mul_one] at h3
    linarith
  rw [hdiag] at hmax
  linarith

/-! ### Original worked exercise: the zero-utility boundary -/

/-- **Original boundary market** (not from the cited references). One buyer with budget `1`
and one good she values at `1 / 2` per unit. -/
noncomputable def halfValueMarket : LinearFisherMarket Unit Unit where
  budget := fun _ => 1
  utility := fun _ _ => 1 / 2
  budget_pos := fun _ => one_pos
  utility_nonneg := fun _ _ => by norm_num
  exists_valued_good := fun _ => ⟨(), by norm_num⟩
  exists_valuing_buyer := fun _ => ⟨(), by norm_num⟩

private theorem halfValueMarket_utility_dotProduct (y : Unit → Unit → ℝ) :
    halfValueMarket.utility () ⬝ᵥ y () = 1 / 2 * y () () := by
  simp [halfValueMarket, dotProduct]

/-- Giving the buyer the whole good is the optimal solution of the program of
`halfValueMarket`; its objective `log (1 / 2)` is negative. -/
theorem halfValueMarket_isEisenbergGaleOptimal_one :
    halfValueMarket.IsEisenbergGaleOptimal (fun _ _ => 1) := by
  rw [isEisenbergGaleOptimal_iff_forall_eisenbergGaleProduct_le]
  refine ⟨⟨fun _ _ => zero_le_one, fun _ => by simp⟩, fun y hy => ?_⟩
  have h1 := feasible_le_one hy () ()
  simp [eisenbergGaleProduct, halfValueMarket, dotProduct]
  linarith

/-- **Zero-utility boundary.** In `halfValueMarket` the zero allocation is feasible and gives the
buyer zero utility, so it is not an optimal solution of the program and its Eisenberg–Gale
product is `0`; yet the total-logarithm expression `eisenbergGaleObjective`, which computes
`Real.log 0 = 0`, is larger there than at the optimum. The positive-utility clauses of
`IsEisenbergGaleOptimal` therefore cannot be dropped. -/
theorem halfValueMarket_zero_boundary :
    IsFeasible (0 : Unit → Unit → ℝ) ∧
      halfValueMarket.utility () ⬝ᵥ (0 : Unit → Unit → ℝ) () = 0 ∧
      ¬ halfValueMarket.IsEisenbergGaleOptimal 0 ∧
      halfValueMarket.eisenbergGaleProduct 0 = 0 ∧
      halfValueMarket.eisenbergGaleObjective (fun _ _ => 1) <
        halfValueMarket.eisenbergGaleObjective 0 := by
  have hu0 : halfValueMarket.utility () ⬝ᵥ (0 : Unit → Unit → ℝ) () = 0 := by
    rw [halfValueMarket_utility_dotProduct]
    simp
  refine ⟨⟨fun _ _ => le_refl 0, fun _ => by simp⟩, hu0, fun h => ?_,
    halfValueMarket.eisenbergGaleProduct_eq_zero hu0, ?_⟩
  · have := h.2.1 ()
    rw [hu0] at this
    exact lt_irrefl 0 this
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp [eisenbergGaleObjective, halfValueMarket, dotProduct, Real.log_inv]
    linarith

/-- The zero allocation is feasible but not optimal. -/
example : ¬ ∀ x : Unit → Unit → ℝ, IsFeasible x → halfValueMarket.IsEisenbergGaleOptimal x :=
  fun h => halfValueMarket_zero_boundary.2.2.1 (h 0 halfValueMarket_zero_boundary.1)

/-- Maximizing the total-logarithm expression over all feasible allocations would be the wrong
program: the zero allocation beats the optimum there. -/
example : ∃ x : Unit → Unit → ℝ, IsFeasible x ∧
    halfValueMarket.eisenbergGaleObjective (fun _ _ => 1) <
      halfValueMarket.eisenbergGaleObjective x :=
  ⟨0, halfValueMarket_zero_boundary.1, halfValueMarket_zero_boundary.2.2.2.2⟩

/-- The product is the right surrogate: it is zero at the zero allocation and positive at the
optimum. -/
example : halfValueMarket.eisenbergGaleProduct 0 <
    halfValueMarket.eisenbergGaleProduct (fun _ _ => 1) := by
  rw [halfValueMarket_zero_boundary.2.2.2.1]
  simp [eisenbergGaleProduct, halfValueMarket, dotProduct]

end FisherEquilibriumExistenceTest
