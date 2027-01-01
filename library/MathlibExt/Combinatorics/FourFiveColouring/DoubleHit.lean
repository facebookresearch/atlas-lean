/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.GroupedMoment
public import MathlibExt.Combinatorics.FourFiveColouring.OutsideSandwich
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Upper tail of tuple rows hit by pairs of distinct activated outside blockers. -/

@[expose] public section

namespace FourFiveColouring

namespace DoubleHit

open Finset GroupedMoment OutsideSandwich

/-- **Controlling two distinct hits inside one row.** For rows of size at most $D$, with
nonnegative weights summing to at most $U$ and column loads at most $P\geq0$, suppose $0\leq q$,
$qD\leq1$ and the finite nonnegative law has inclusion masses $q^{|T|}$. The weighted number of
hit pairs reaches the order-$r$ quadratic cutoff with budgets $U(qD)^2,P$ with mass at most
$4^{-r}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem tail {E ι Ω : Type*} [DecidableEq E] [Fintype Ω] (I : Finset ι) (O : ι → Finset E)
    (v : ι → ℝ) (hv : ∀ i ∈ I, 0 ≤ v i) {U P : ℝ} (hU : (∑ i ∈ I, v i) ≤ U)
    (hP : ∀ g, load I O v g ≤ P) (hp : 0 ≤ P) {D : ℕ} (hd : ∀ i ∈ I, (O i).card ≤ D)
    (X : Ω → Finset E) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {q : ℝ} (hq : 0 ≤ q)
    (hsmall : q * D ≤ 1) (law : ∀ T : Finset E, (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card)
    (r : ℕ) :
    (∑ ω, if cutoff 2 r (U * (q * D) ^ 2) P ≤ ∑ i ∈ I, v i * (((O i ∩ X ω).card.choose 2 : ℕ) : ℝ)
      then w ω else 0) ≤ (1 / 4 : ℝ) ^ r := by
  classical
  let F (i : ι) := (O i).powersetCard 2
  have uni (i : ι) (_ : i ∈ I) (S : Finset E) (hS : S ∈ F i) := (mem_powersetCard.mp hS).2
  have nn := (sum_nonneg hv).trans hU
  have mean : linkMass I F v ∅ * q ^ 2 ≤ U * (q * D) ^ 2 := by
    unfold linkMass
    simp only [F,empty_subset,filter_true,card_powersetCard]
    calc
      _ ≤ (∑ i ∈ I, v i * (D : ℝ) ^ 2) * q ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv i hi)
        have hb := (Nat.choose_le_pow (O i).card 2).trans (Nat.pow_le_pow_left (hd i hi) 2)
        exact_mod_cast hb
      _ = (∑ i ∈ I, v i) * (q * D) ^ 2 := by rw [← sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hU (by positivity)
  have pin (T : Finset E) (ht : T.Nonempty) (hc : T.card ≤ 2) :
      linkMass I F v T * q ^ (2 - T.card) ≤ P := by
    obtain ⟨g,hg⟩ := ht
    let j := 2 - T.card
    have col (i : ι) (hi : i ∈ I) :
        (((F i).filter (T ⊆ ·)).card : ℝ) * q ^ j ≤ if g ∈ O i then 1 else 0 := by
      by_cases ss : T ⊆ O i
      · rw [ite_eq_left (ss hg),card_filter_powersetCard_subset _ _ _ ss hc]
        have h := (Nat.choose_le_pow ((O i).card - T.card) j).trans (Nat.pow_le_pow_left
          ((Nat.sub_le _ _).trans (hd i hi)) j)
        calc
          _ ≤ (D : ℝ) ^ j * q ^ j :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
          _ = (q * D) ^ j := by rw [mul_pow]; ring
          _ ≤ _ := pow_le_one₀ (by positivity) hsmall
      · have eq : ((F i).filter (T ⊆ ·)) = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
          ss ((mem_filter.mp h).2.trans (mem_powersetCard.mp (mem_filter.mp h).1).1)
        rw [eq,card_empty,Nat.cast_zero,zero_mul]; split <;> norm_num
    calc
      _ ≤ ∑ i ∈ I, v i * (if g ∈ O i then 1 else 0) := by
        unfold linkMass; rw [sum_mul]
        exact sum_le_sum fun i hi => (mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left
          (col i hi) (hv i hi))
      _ = load I O v g := by simp [load,sum_filter,mul_ite]
      _ ≤ P := hP g
  have h := GroupedMoment.tail I F v hv uni X w hw hq (by positivity) hp law mean pin r
  have eq (ω : Ω) : count I F v (X ω) = ∑ i ∈ I, v i * (((O i ∩ X ω).card.choose 2 : ℕ) : ℝ) := by
    unfold count
    apply sum_congr rfl
    intro i _
    have eqS : ((F i).filter (· ⊆ X ω)) = (O i ∩ X ω).powersetCard 2 := by
      ext S; simp only [F,mem_filter,mem_powersetCard,subset_inter_iff]; tauto
    rw [eqS,card_powersetCard]
  simpa only [eq] using h

end DoubleHit

end FourFiveColouring
