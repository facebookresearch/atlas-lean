/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Anonymous endpoints in three collision cohorts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan analyzes the collision probability of independently
sampled values. This heterogeneous-source conditioned-cohort inverse is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.AnonymousCollisionThreeCohortFiber
open Finset

/-- **Equations for three separately normalized label histograms.** The first
cohort keeps matching independent draws, one per source. For mismatches the
second cohort reports a uniformly selected endpoint, forgetting its source.
For the third, independently choose either source with probability $1/2$ and make a fresh
independent draw from it. Retain only triples with all labels equal. Normalize cohorts of
positive probability only. The third normalizer $k$ is twice its event probability; $c$ is
the pair collision probability. The third histogram and its normalizer use the same factor two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan studies collision probabilities. The three retained
cohorts with an anonymous extra source are defined here. -/
def fits {I : Type*} (h u t p q : I → ℝ) (c k : ℝ) :=
  ∀ i,p i*q i=c*h i ∧ p i+q i=2*(c*h i+(1-c)*u i) ∧ p i*q i*(p i+q i)=k*t i

/-- **Three normalized cohorts locate the missing collision rate and all coordinate swaps.**
On a finite label set, suppose the match histogram is positive and differs somewhere from the
mismatch endpoint histogram. Relative triple-versus-pair frequencies and source totals fix the
summed marginals, hence the missing stratum normalizers. The only choices left are coordinate
swaps preserving each source total: on a chosen swap set the two original masses must sum
equally. At coincident histograms the displayed binary family has the same three readings for
different collision probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan relates collisions to squared mass for independent
identical draws. The distinct-source inverse with three erased cohort frequencies is derived
here. -/
theorem classify {I : Type*} [Fintype I] [DecidableEq I] (h u t p q : I → ℝ) (c k : ℝ)
    (base : fits h u t p q c k) (live : ∀ i, 0 < h i) (pos : 0 < c ∧ 0 < k)
    (unit : (∑ i, p i) = 1 ∧ (∑ i, q i) = 1) (sep : ∃ i, h i ≠ u i) :
    (∀ P Q C K,(∑ i,P i)=1 → (∑ i,Q i)=1 → 0<C → 0<K → (fits h u t P Q C K ↔
      C=c ∧ K=k ∧ ∀ i,(P i=p i ∧ Q i=q i) ∨ (P i=q i ∧ Q i=p i))) ∧
      (∀ S : Finset I,(∑ i,(if i∈S then q i else p i))=1 ↔ (∑ i∈S,p i)=(∑ i∈S,q i)) ∧
      (∀ a : ℝ,let x := fun i : Bool ↦ if i then a else 1-a
        fits (fun _ ↦ 1/2) (fun _ ↦ 1/2) (fun _ ↦ 1/2) x (fun i ↦ x (!i))
          (2*a*(1-a)) (2*a*(1-a))) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro P Q C K normP normQ pC pK; constructor
    · intro alt
      have each i : C*k*(P i+Q i)=c*K*(p i+q i) := by
        have a := (base i).2.2; have b := (alt i).2.2; rw [(base i).1] at a; rw [(alt i).1] at b
        apply mul_left_cancel₀ (live i).ne'; linear_combination k*b-K*a
      have total := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ each i)
      simp only [←mul_sum,sum_add_distrib,normP,normQ,unit.1,unit.2] at total
      have prod : C*k=c*K := by linarith only [total]
      have add i : P i+Q i=p i+q i := by
        apply mul_left_cancel₀ (mul_pos pC pos.2).ne'; rw [each,prod]
      obtain ⟨o,ho⟩ := sep
      have eC : C=c := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr ho)
        linear_combination ((base o).2.1-(alt o).2.1+add o)/2
      subst C; have eK : K=k := (mul_left_cancel₀ pos.1.ne' prod).symm
      refine ⟨rfl,eK,?_⟩; intro i
      have root : (P i-p i)*(P i-q i)=0 := by
        linear_combination P i*(add i)-(alt i).1+(base i).1
      rcases mul_eq_zero.mp root with e|e
      · exact .inl ⟨sub_eq_zero.mp e,by linarith only [sub_eq_zero.mp e,add i]⟩
      · exact .inr ⟨sub_eq_zero.mp e,by linarith only [sub_eq_zero.mp e,add i]⟩
    · rintro ⟨rfl,rfl,sw⟩ i; rcases sw i with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f]
      · exact base i
      · simpa only [mul_comm (q i) (p i),add_comm (q i) (p i)] using base i
  · intro S; have e := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ show
        (if i∈S then q i else p i)=p i+(if i∈S then q i-p i else 0) by split <;> ring)
    rw [e,sum_add_distrib,unit.1]; simp [sum_ite_mem,sum_sub_distrib]; grind
  · intro a x i; cases i <;> dsimp [x] <;> refine ⟨?_,?_,?_⟩ <;> ring

end MathlibExt.Probability.AnonymousCollisionThreeCohortFiber
