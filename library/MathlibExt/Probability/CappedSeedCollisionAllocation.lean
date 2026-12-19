/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Seed allocation for joint collision probability

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.18 and seed-output collision analysis, pp. 179–181. Vadhan analyzes joint
collisions for a uniform hash seed. Nonuniform capped seed design and its unique optimum are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CappedSeedCollisionAllocation
open Finset

/-- **Joint collision mass when the two outputs retain their seed names.** For
independent draws from the same seeded experiment a joint collision requires both seed
and output equality. Each cell's joint probability is squared separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.18 and seed-output collision analysis, pp. 179–181. Vadhan analyzes collision
of seed-output pairs. The experiment with a freely allocated seed law is defined here. -/
def joint {I J : Type*} [Fintype I] [Fintype J] (w : I → ℝ) (P : I → J → ℝ) :=
  ∑ i,∑ j,(w i*P i j)^2

/-- **Inverse-collision allocation clipped at seed caps uniquely minimizes joint collisions.**
Assume finite seed and output alphabets, positive row collision masses, and nonnegative
seed caps with total at least one. A nonnegative level exists at which the clipped inverse
row collision weights have total one. Every competing seed law within the caps exceeds
the optimum by at least its squared allocation error weighted by row collision masses;
equality of joint collision probabilities forces equality of the seed laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.18 and seed-output collision analysis, pp. 179–181. Vadhan studies collision
probability with uniform independent hash seeds. The optimal capped allocation and quantitative
uniqueness are proved here. -/
theorem optimum {I J : Type*} [Fintype I] [Fintype J] (P : I → J → ℝ) (u : I → ℝ)
    (cap : ∀ i, 0 ≤ u i) (enough : 1 ≤ ∑ i, u i) (row : ∀ i, 0 < ∑ j, (P i j) ^ 2) :
    let c := fun i ↦ ∑ j,(P i j)^2; let w := fun (t : ℝ) i ↦ min (u i) (t/c i)
    ∃ t,0 ≤ t ∧ (∑ i,w t i)=1 ∧ (∀ i,0 ≤ w t i ∧ w t i ≤ u i) ∧
      ∀ v : I → ℝ,(∑ i,v i)=1 → (∀ i,0 ≤ v i ∧ v i ≤ u i) →
        (∑ i,c i*(v i-w t i)^2) ≤ joint v P-joint (w t) P ∧
          (joint v P=joint (w t) P ↔ v=w t) := by
  classical
  intro c w
  let big := ∑ i,u i*c i; let f := fun t ↦ ∑ i,w t i
  have nn i : 0 ≤ u i*c i := mul_nonneg (cap i) (row i).le
  have bound i : u i*c i ≤ big := single_le_sum (fun j _ ↦ nn j) (mem_univ i)
  have z : f 0=0 := by simp [f,w,cap]
  have all : f big=∑ i,u i := by
    apply sum_congr rfl; intro i _; exact min_eq_left ((le_div_iff₀ (row i)).mpr (bound i))
  have cont : Continuous f := by dsimp [f,w]; fun_prop
  obtain ⟨t,ht,fit⟩ := intermediate_value_Icc (sum_nonneg (fun i _ ↦ nn i)) cont.continuousOn
    (show 1∈Set.Icc (f 0) (f big) by rw [z,all]; exact ⟨zero_le_one,enough⟩)
  have ok i : 0 ≤ w t i ∧ w t i ≤ u i :=
    ⟨le_min (cap i) (div_nonneg ht.1 (row i).le),min_le_left ..⟩
  have form (a : I → ℝ) : joint a P=∑ i,c i*(a i)^2 := by
    dsimp [joint,c]; apply sum_congr rfl; intro i _; rw [sum_mul]
    apply sum_congr rfl; intro j _; ring
  refine ⟨t,ht.1,fit,ok,?_⟩; intro v nv bounds
  have term i : 0 ≤ (c i*w t i-t)*(v i-w t i) := by
    by_cases sat : u i ≤ t/c i
    · rw [show w t i=u i from min_eq_left sat]; apply mul_nonneg_of_nonpos_of_nonpos
      · have h := (le_div_iff₀ (row i)).mp sat; linarith only [h]
      · exact sub_nonpos.mpr (bounds i).2
    · rw [show w t i=t/c i from min_eq_right (le_of_not_ge sat)]
      have k : c i*(t/c i)=t := mul_div_cancel₀ t (show c i≠0 from (row i).ne')
      rw [k,sub_self,zero_mul]
  have sum0 : (∑ i,(v i-w t i))=0 := by rw [sum_sub_distrib,nv,show (∑ i,w t i)=1 from fit,sub_self]
  have gap : (∑ i,c i*(v i-w t i)^2) ≤ joint v P-joint (w t) P := by
    rw [form,form,← sum_sub_distrib]
    calc _ = ∑ i,(c i*(v i-w t i)^2+2*t*(v i-w t i)) := by rw [sum_add_distrib,← mul_sum,sum0]; ring
         _ ≤ _ := sum_le_sum (fun i _ ↦ by nlinarith only [term i])
  refine ⟨gap,⟨?_,fun eq ↦ by rw [eq]⟩⟩; intro eq
  rw [eq,sub_self] at gap
  have nn' i : 0 ≤ c i*(v i-w t i)^2 := mul_nonneg (row i).le (sq_nonneg _)
  have zero := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn' i)).mp
    (le_antisymm gap (sum_nonneg (fun i _ ↦ nn' i)))
  funext i; have h := zero i (mem_univ i)
  have sq := (mul_eq_zero.mp h).resolve_left (show c i≠0 from (row i).ne')
  exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp sq)

end MathlibExt.Probability.CappedSeedCollisionAllocation
