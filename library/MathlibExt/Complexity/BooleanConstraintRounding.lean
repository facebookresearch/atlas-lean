/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private noncomputable def better {n} (score : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if score (Function.update x i (-1)) ≤ score (Function.update x i 1) then 1 else -1

/-- **Conditional-expectation rounding of a Boolean CSP.** Suppose each constraint is given
by a Boolean payoff on its list of distinct variables. Start with one sign mean in $[-1,1]$
per variable and evaluate each constraint by its multilinear expansion. Some deterministic
assignment has average payoff at least the initial multilinear value, as successively fixing
variables to the sign giving the larger current score shows; the theorem states only existence.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercises 7.20(c) and 7.21, pp. 198–199, ask for the multilinear
interpretation of a Boolean randomized assignment and its derandomization without loss of
value. The finite existence guarantee is proved here, not a representation-level runtime
bound. -/
theorem round_boolean_constraints {n : ℕ} {C : Type*} [Fintype C] (arity : C → ℕ)
    (scope : ∀ c, Fin (arity c) ↪ Fin n) (pay : ∀ c, BoolCube (arity c) → Bool) (x : Fin n → ℝ)
    (interval : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    let score := fun v : Fin n → ℝ => 𝔼 c, ∑ S : Finset (Fin (arity c)),
      boolFourierCoeff (arity c) (fun y => if pay c y then 1 else 0) S * ∏ i ∈ S, v (scope c i)
    ∃ y : BoolCube n, score x ≤ 𝔼 c, if pay c (y ∘ scope c) then (1 : ℝ) else 0 := by
  classical
  intro score
  have step (v : Fin n → ℝ) (h : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) (j : Fin n) :
      score v ≤ score (Function.update v j (better score v j)) := by
    let t := (1+v j)/2
    have ht : t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by dsimp [t]; linarith [(h j).1],by dsimp [t]; linarith [(h j).2]⟩
    have affine (c : C) (S : Finset (Fin (arity c))) :
        (∏ i ∈ S, v (scope c i)) = t * (∏ i ∈ S, Function.update v j 1 (scope c i)) +
          (1-t) * (∏ i ∈ S, Function.update v j (-1) (scope c i)) := by
      by_cases hit : ∃ i ∈ S, scope c i = j
      · obtain ⟨i,hi,rfl⟩ := hit
        have rest (b : ℝ) : (∏ l ∈ S.erase i, Function.update v (scope c i) b (scope c l)) =
            ∏ l ∈ S.erase i, v (scope c l) := prod_congr rfl fun l hl =>
          Function.update_of_ne ((scope c).injective.ne (mem_erase.mp hl).1) ..
        rw [← mul_prod_erase S (fun l => v (scope c l)) hi,
          ← mul_prod_erase S (fun l => Function.update v (scope c i) 1 (scope c l)) hi,
          ← mul_prod_erase S (fun l => Function.update v (scope c i) (-1) (scope c l)) hi,rest,rest]
        simp only [Function.update_self,t]; ring
      · have same (b : ℝ) : (∏ l ∈ S, Function.update v j b (scope c l)) = ∏ l ∈ S, v (scope c l) :=
          prod_congr rfl fun l hl => Function.update_of_ne (fun e => hit ⟨l,hl,e⟩) ..
        rw [same,same]; ring
    have eq : score v = t * score (Function.update v j 1) +
        (1-t) * score (Function.update v j (-1)) := by
      simp only [score,mul_expect, ← expect_add_distrib]; apply expect_congr rfl; intro c _
      simp only [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro S _; rw [affine]; ring
    unfold better; split <;> rename_i q
    · rw [eq]; nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr q)]
    · rw [eq]; nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr (le_of_not_ge q))]
  have round (J : Finset (Fin n)) : ∀ v : Fin n → ℝ, (∀ i, v i ∈ Set.Icc (-1:ℝ) 1) →
      ∃ u : Fin n → ℝ, (∀ i ∈ J, u i = 1 ∨ u i = -1) ∧ (∀ i ∉ J, u i = v i) ∧
        score v ≤ score u := by
    induction J using Finset.induction_on with
    | empty => intro v _; exact ⟨v,by simp,by simp,le_rfl⟩
    | @insert j J hj ih =>
      intro v bounds; let u := Function.update v j (better score v j)
      have sgn : better score v j = 1 ∨ better score v j = -1 := by dsimp [better]; split <;> simp
      have hu (i) : u i ∈ Set.Icc (-1:ℝ) 1 := by
        by_cases e : i = j
        · subst i; rcases sgn with h|h <;> simp [u,h]
        · simpa [u,e] using bounds i
      obtain ⟨w,sg,keep,le⟩ := ih u hu
      refine ⟨w,?_,?_,(step v bounds j).trans le⟩
      · intro i hi; rcases mem_insert.mp hi with e|mem
        · subst i; rw [keep j hj]; simpa [u] using sgn
        · exact sg _ mem
      · intro i hi
        have a : i ≠ j ∧ i ∉ J := by simpa using hi
        rw [keep i a.2]; simp [u,a.1]
  obtain ⟨u,sg,_,le⟩ := round univ x interval
  let y (i : Fin n) := decide (u i = 1)
  have coord i : cubeVal (y i) = u i := by rcases sg i (mem_univ _) with h|h <;> norm_num [y,h]
  refine ⟨y,le.trans_eq ?_⟩; apply expect_congr rfl; intro c _
  simpa only [cubeChi,Function.comp_apply,coord] using
    sum_boolFourierCoeff_mul_cubeChi (fun v => if pay c v then (1:ℝ) else 0) (y ∘ scope c)

end BooleanCube
