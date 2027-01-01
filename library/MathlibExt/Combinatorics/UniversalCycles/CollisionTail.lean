/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CollisionWitness
public import MathlibExt.Combinatorics.UniversalCycles.WitnessTail
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponentially small upper tails for collision waste
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem hit_weight {I E : Type*} [Fintype I] [DecidableEq E] (P : I → Finset E)
    (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (η : ℝ) (T : Finset E)
    (load : ∀ e ∈ T, (∑ i, if e ∈ P i then p i else 0) ≤ η) :
    (∑ i, if ¬Disjoint (P i) T then p i else 0) ≤ T.card * η := by
  classical
  calc
    _ ≤ ∑ i, ∑ e ∈ T, if e ∈ P i then p i else 0 := Finset.sum_le_sum fun i _ ↦ by
      have pos (e : E) : 0 ≤ (if e ∈ P i then p i else 0) := by split_ifs <;> simp [nn]
      by_cases hit : ¬Disjoint (P i) T
      · obtain ⟨e,ei,et⟩ := Finset.not_disjoint_iff.mp hit
        simpa only [ite_eq_left hit,ite_eq_left ei] using Finset.single_le_sum
          (s := T) (fun e _ ↦ pos e) et
      · rw [ite_eq_right hit]; exact Finset.sum_nonneg fun e _ ↦ pos e
    _ ≤ _ := by rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]; exact Finset.sum_le_sum load

private theorem charge {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (η : ℝ) (hη : 0 ≤ η) (T : Finset E)
    (k : ℕ) (size : ∀ i, (P i).card ≤ k) (load : ∀ e, (∑ i, if e ∈ P i then p i else 0) ≤ η) :
    (∑ z ∈ conflictPairs P T, p z.1 * p z.2) ≤ k * η ^ 2 * T.card := by
  classical
  dsimp only [conflictPairs]; rw [Finset.sum_filter,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, (if ¬Disjoint (P i) T then p i else 0) * (k * η) :=
      Finset.sum_le_sum fun i _ ↦ by
        by_cases h : ¬Disjoint (P i) T
        · rw [ite_eq_left h]
          have cap := hit_weight P p nn η (P i) (fun e _ ↦ load e)
          apply le_trans _ (mul_le_mul_of_nonneg_left (cap.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast size i : ((P i).card : ℝ) ≤ k) hη)) (nn i))
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
          by_cases ok : i ≠ j ∧ ¬Disjoint (P i) T ∧ ¬Disjoint (P i) (P j)
          · rw [ite_eq_left ok,ite_eq_left (fun h' ↦ ok.2.2 h'.symm)]
          · rw [ite_eq_right ok]; apply mul_nonneg (nn i); split_ifs <;> simp [nn]
        · rw [ite_eq_right h,zero_mul]; apply le_of_eq; apply Finset.sum_eq_zero; intro j _
          exact ite_eq_right (fun ok ↦ h ok.2.1)
    _ = _ := (Finset.sum_mul ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hit_weight P p nn η T (fun e _ ↦ load e))
      (mul_nonneg (Nat.cast_nonneg k) hη)).trans_eq (by ring)

/-- **A per-test upper tail for actual collision waste.** Each independently marked tile
has at most $k$ edges, and the total marking probability through every edge is at most
$\eta\ge0$. For every test $T$ and integer $s\ge0$, the probability that its collision
waste exceeds $2k(k+1)s$ is at most $\exp(k\eta^2|T|)/2^s$. No lower bound on loads
and no pairwise codegree assumption are needed for this estimate.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; bound via disjoint proposal pairs)][glockKuhnLoOsthus2023]. -/
public theorem collision_waste_tail {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (p : I → ℚ) (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ)
    (size : ∀ i, (P i).card ≤ k) (η : ℝ) (hη : 0 ≤ η)
    (load : ∀ e, (∑ i, if e ∈ P i then (p i : ℝ) else 0) ≤ η) (T : Finset E) (s : ℕ) :
    (∑ b, if 2 * k * (k + 1) * s < (collisionWaste P T b).card then (proposalMass p b : ℝ)
      else 0) ≤ Real.exp (k * η ^ 2 * T.card) / 2 ^ s := by
  classical
  let bad (b : I → Bool) := 2 * k * (k + 1) * s < (collisionWaste P T b).card
  let D := conflictPairs P T
  let ends (z : I × I) := ({z.1,z.2} : Finset I)
  have moment := disjoint_proposal_tail p valid D ends s bad (fun b hb ↦ by
    obtain ⟨B,sub,marks,sep,loss⟩ := collision_witness_matching P T b k size
    refine ⟨B,sub,?_,sep,?_⟩
    · by_contra! lt; exact (not_lt_of_ge (loss.trans (Nat.mul_le_mul_left _ lt.le))) hb
    · intro z hz i hi; rcases Finset.mem_insert.mp hi with h | h
      · exact h.symm ▸ (marks z hz).1
      · exact (Finset.mem_singleton.mp h).symm ▸ (marks z hz).2)
  have factors (z) (hz : z ∈ D) : (∏ i ∈ ends z, p i) = p z.1 * p z.2 := by
    have ne := (Finset.mem_filter.mp hz).2.1
    dsimp only [ends]; rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton]
  rw [Finset.prod_congr rfl (fun z hz ↦ congrArg (1 + ·) (factors z hz))] at moment
  have realMoment := (Rat.cast_le (K := ℝ)).mpr moment
  simp only [Rat.cast_mul,Rat.cast_sum,apply_ite,Rat.cast_zero,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_prod,Rat.cast_add,Rat.cast_one] at realMoment
  apply (le_div_iff₀ (by positivity)).mpr; apply realMoment.trans
  have pos (i) : 0 ≤ (p i : ℝ) := by exact_mod_cast (valid i).1
  calc
    _ ≤ ∏ z ∈ D, Real.exp ((p z.1 : ℝ) * p z.2) := Finset.prod_le_prod₀
      (fun z _ ↦ add_nonneg zero_le_one (mul_nonneg (pos _) (pos _)))
      (fun z _ ↦ by rw [add_comm]; exact Real.add_one_le_exp _)
    _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (charge P _ pos η hη T k size load)

end MathlibExt.Combinatorics.UniversalCycles
