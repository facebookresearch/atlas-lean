/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FinitePartialExchangeability
import Mathlib.Algebra.Polynomial.Roots

/-!
# Tests for finite partial exchangeability and counting statistics

Decompositions into single variables, into one block and into two blocks of one variable have the
expected widths. The uniform law and the point mass at the all-ones assignment are exchangeable for
every decomposition into blocks of equal size, while a point mass at an assignment whose two blocks
differ is not. For two binary variables in two blocks of width one, the numbers given by
`exchangeableDecomposition_blockCounts` agree with a direct count, and its polynomial is `X + 1`.
The sum of the two point masses on `Bool` is twice the uniform law by
`partialExchangeability_mixture`, and a point mass with a constant statistic shows that the
mixture identity needs partial exchangeability.
-/

namespace MathlibExtTest.Probability.FinitePartialExchangeability

open MeasureTheory ProbabilityTheory MathlibExt.Probability.FinitePartialExchangeability

-- Two binary variables, each forming a block of its own: two blocks of width one.
private def single : Fin 2 ≃ Fin 2 × Fin 1 := (Equiv.prodUnique (Fin 2) (Fin 1)).symm

-- The decomposition of three variables into single variables has width one, and the
-- decomposition into one block has width three.
example : decompositionWidth (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) = 1 := by
  simp only [decompositionWidth, Finpartition.parts_bot, Finset.sup_map]
  exact (Finset.sup_congr rfl fun _ _ => Finset.card_singleton _).trans
    (Finset.sup_const Finset.univ_nonempty 1)

example : decompositionWidth (Finpartition.indiscrete
    (Finset.univ_nonempty.ne_empty : (Finset.univ : Finset (Fin 3)) ≠ ⊥)) = 3 := by
  simp [decompositionWidth]

-- Two blocks of one variable each form a decomposition of width one.
example : decompositionWidth (blockPartition single) = 1 :=
  (blockPartition_card_and_width single (by norm_num)).2

-- Under the assignment (1, 0), one block has the word 1 and the other the word 0.
example : blockCounts single ![true, false] (fun _ => true) = 1 ∧
    blockCounts single ![true, false] (fun _ => false) = 1 := by
  decide

-- The uniform law on the assignments of finitely many binary variables is exchangeable for every
-- decomposition into blocks of equal size.
private theorem uniformOn_isExchangeableDecomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k w : ℕ} (e : ι ≃ Fin k × Fin w) :
    IsExchangeableDecomposition (uniformOn (Set.univ : Set (ι → Bool))) e := by
  intro π x
  rw [← Finset.coe_univ, ← Finset.coe_singleton, ← Finset.coe_singleton, uniformOn_apply_finset,
    uniformOn_apply_finset]
  simp

-- The point mass at the all-ones assignment is exchangeable for every decomposition: permuting
-- the blocks fixes the all-ones assignment and moves every other assignment to another one.
private theorem dirac_isExchangeableDecomposition {ι : Type*} [Fintype ι] {k w : ℕ}
    (e : ι ≃ Fin k × Fin w) : IsExchangeableDecomposition (Measure.dirac fun _ => true) e := by
  intro π x
  have hiff : (fun i => x (e.symm (π (e i).1, (e i).2))) = (fun _ => true) ↔
      x = fun _ => true := by
    constructor
    · intro hx
      funext i
      have := congrFun hx (e.symm (π.symm (e i).1, (e i).2))
      simpa using this
    · rintro rfl
      rfl
  simp only [Measure.dirac_apply, Set.indicator, Set.mem_singleton_iff, Pi.one_apply]
  by_cases hx : x = fun _ => true
  · subst hx
    rfl
  · have h₁ : ¬ ((fun _ => true) = fun i => x (e.symm (π (e i).1, (e i).2))) :=
      fun h => hx (hiff.1 h.symm)
    have h₂ : ¬ ((fun _ => true) = x) := fun h => hx h.symm
    simp only [h₁, h₂, ite_false]

-- The point mass at the assignment (1, 0) is not exchangeable for two blocks of width one:
-- swapping the blocks gives the assignment (0, 1), which has mass zero.
example : ¬ IsExchangeableDecomposition (Measure.dirac ![true, false]) single := by
  intro h
  have hswap := h (Equiv.swap 0 1) ![true, false]
  have hx : (fun i => ![true, false] (single.symm (Equiv.swap 0 1 (single i).1, (single i).2))) =
      ![false, true] := by
    funext i
    fin_cases i <;> rfl
  rw [hx, Measure.dirac_apply, Measure.dirac_apply] at hswap
  simp [Set.indicator] at hswap

-- For the point mass at the all-ones assignment, assignments with the same block counts have the
-- same mass, and exactly one assignment has all blocks equal to the all-ones word.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {k w : ℕ} (e : ι ≃ Fin k × Fin w) :
    Function.FactorsThrough (fun x => (Measure.dirac fun _ => true : Measure (ι → Bool)) {x})
      (blockCounts e) ∧
    (Finset.univ.filter fun x => blockCounts e x = Pi.single (fun _ => true) k).card = 1 := by
  have h := exchangeableDecomposition_blockCounts _ e (dirac_isExchangeableDecomposition e)
  refine ⟨h.1, ?_⟩
  rw [h.2.2.2.2 _ (by simp), Nat.multinomial,
    Fintype.prod_eq_single (fun _ => true) fun b hb => by simp [hb]]
  simp [Nat.div_self (Nat.factorial_pos k)]

-- With two blocks of width one there are three count vectors, (2, 0), (1, 1) and (0, 2), and two
-- of the four assignments have one block of each word; a direct count agrees.
example : Nat.card (Set.range (blockCounts single)) = 3 := by
  rw [(exchangeableDecomposition_blockCounts _ single
    (uniformOn_isExchangeableDecomposition single)).2.2.1]
  rfl

example : (Finset.univ.filter fun x => blockCounts single x = fun _ => 1).card = 2 := by
  rw [(exchangeableDecomposition_blockCounts _ single
    (uniformOn_isExchangeableDecomposition single)).2.2.2.2 _ (by decide)]
  decide

example : (Finset.univ.filter fun x => blockCounts single x = fun _ => 1).card = 2 := by
  decide

-- For blocks of width one, the polynomial given by the theorem takes the value `m + 1` at every
-- natural number `m`, so it is `X + 1`.
example : ∃ p : Polynomial ℚ, (∀ m : ℕ,
    p.eval (m : ℚ) = ((m + 2 ^ 1 - 1).choose (2 ^ 1 - 1) : ℚ)) ∧ p = Polynomial.X + 1 := by
  obtain ⟨p, hp⟩ := (exchangeableDecomposition_blockCounts _ single
    (uniformOn_isExchangeableDecomposition single)).2.2.2.1
  refine ⟨p, hp, Polynomial.eq_of_infinite_eval_eq _ _ ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℚ)) Nat.cast_injective
    fun m => ?_
  simp [hp m]

-- The point masses at 0 and 1 on {0, 1} add up to a law that gives each point mass one, so it is
-- partially exchangeable for a constant statistic, and the mixture identity writes it as twice the
-- uniform law.
example : (Measure.dirac true + Measure.dirac false : Measure Bool) =
    (2 : ENNReal) • uniformOn (Set.univ : Set Bool) := by
  have hT : Function.FactorsThrough
      (fun x => (Measure.dirac true + Measure.dirac false : Measure Bool) {x})
      (fun _ : Bool => ()) := by
    intro a b _
    cases a <;> cases b <;> simp [Set.indicator]
  have hpre : (fun _ : Bool => ()) ⁻¹' {()} = Set.univ := by ext; simp
  have h := (partialExchangeability_mixture _ _ hT).1
  rw [Finset.image_const Finset.univ_nonempty, Finset.sum_singleton, hpre] at h
  rw [h]
  congr 1
  simp [one_add_one_eq_two]

-- Partial exchangeability cannot be dropped from the mixture identity: for the point mass at 1 on
-- {0, 1} and a constant statistic, the mixture is the uniform law, which gives 0 mass 1/2.
example : Measure.dirac true ≠ ∑ t ∈ Finset.univ.image (fun _ : Bool => ()),
    Measure.dirac true ((fun _ : Bool => ()) ⁻¹' {t}) •
      uniformOn ((fun _ : Bool => ()) ⁻¹' {t}) := by
  intro h
  have hfalse := congrArg (fun μ : Measure Bool => μ {false}) h
  have hpre : (fun _ : Bool => ()) ⁻¹' {()} = ↑(Finset.univ : Finset Bool) := by ext; simp
  simp only [Finset.image_const Finset.univ_nonempty, Finset.sum_singleton, hpre] at hfalse
  rw [smul_apply, smul_eq_mul, ← Finset.coe_singleton false, uniformOn_apply_finset,
    Measure.dirac_apply, Measure.dirac_apply] at hfalse
  simp [Set.indicator] at hfalse
  exact absurd hfalse.symm (ENNReal.inv_ne_zero.2 (by simp))

end MathlibExtTest.Probability.FinitePartialExchangeability
