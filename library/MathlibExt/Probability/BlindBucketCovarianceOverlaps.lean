/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Overlap census without bucket occupancies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan describes addresses that receive keys under hashing. Our random subset of
resident keys can light several banks, and the individual occupied fractions are not reported.
-/

@[expose] public section
namespace MathlibExt.Probability.BlindBucketCovarianceOverlaps

/-- **Gain-scaled covariance of two occupancy lamps at an avoidance setting.**
At level $n$ a resident is missed with probability $t^n$, independently across residents.
The union size is $u$ and the sum of the two loads is $s$. Both lamps being
empty has probability $(t^u)^n$, whereas their empty marginals multiply to $(t^s)^n$.
Their occupancy covariance is the same difference. A pair-specific gain $g$
multiplies this reading; the individual lamp means are not reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan assigns keys to addresses. Our thinning experiment uses shared residents
and an uncalibrated covariance readout. -/
noncomputable def lamp (t g : ℝ) (u s n : ℕ) := g*((t^u)^n-(t^s)^n)

private theorem three (a b A B g G : ℝ) (hp : 0 < g ∧ 0 < G) (ord : b ≤ a ∧ B ≤ A)
    (obs : ∀ n ∈ [1, 2, 3], g * (a ^ n - b ^ n) = G * (A ^ n - B ^ n)) :
    (a=b ∧ A=B) ∨ (a=A ∧ b=B ∧ g=G) := by
  have l := obs 1 (by decide); simp only [pow_one] at l
  by_cases zero : a=b
  · left; refine ⟨zero,?_⟩; rw [zero,sub_self,mul_zero] at l
    exact sub_eq_zero.mp ((mul_eq_zero.mp l.symm).resolve_left hp.2.ne')
  right
  have d : g*(a-b)≠0 := mul_ne_zero hp.1.ne' (sub_ne_zero.mpr zero)
  have e := obs 2 (by decide); have f := obs 3 (by decide)
  have sum : a+b=A+B := by
    apply mul_left_cancel₀ d; linear_combination e-(A+B)*l
  have h : a^2+a*b+b^2=A^2+A*B+B^2 := by
    apply mul_left_cancel₀ d; linear_combination f-(A^2+A*B+B^2)*l
  have sq : (a-b)^2=(A-B)^2 := by linear_combination 4*h-3*(a+b+A+B)*sum
  have gap : a-b=A-B := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with z|z <;> linarith [ord.1,ord.2]
  have aa : a=A := by linarith only [sum,gap]
  have bb : b=B := by linarith only [sum,gap]
  rw [←aa,←bb] at l; exact ⟨aa,bb,mul_right_cancel₀ (sub_ne_zero.mpr zero) l⟩

/-- **Three avoidance levels recover pair intersections despite arbitrary positive gains.**
Fix a known miss probability strictly between zero and one. On any named bank
pairs compare two natural load and intersection tables, with intersections
bounded by both loads and strictly positive gains in both fits. Levels one,
two and three use the base miss probability, its square and its cube. On a
pair, equality means both intersections vanish, or the intersection, load sum
and gain all agree. Thus load differences cancel along every overlapping edge.
Two levels are insufficient for some interior base probability: loads four and
four with four shared residents can mimic loads three and three with one shared
resident. Even three levels cannot distinguish two single-pair load splits
of the same total with the same intersection and gain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan studies collisions in address tables. This inverse uses occupancy
covariance without a direct load reading or gain calibration. -/
theorem identify {I : Type*} (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (d D : I → ℕ) (k K : I → I → ℕ) (g G : I → I → ℝ)
    (valid : ∀ i j, k i j ≤ min (d i) (d j) ∧ K i j ≤ min (D i) (D j))
    (pos : ∀ i j, 0 < g i j ∧ 0 < G i j) :
    (∀ i j, let s := d i+d j; let S := D i+D j
      (∀ n ∈ [1,2,3],lamp t (g i j) (s-k i j) s n=lamp t (G i j) (S-K i j) S n) ↔
        (k i j=0 ∧ K i j=0) ∨ (s=S ∧ k i j=K i j ∧ g i j=G i j)) ∧
    (∃ r ∈ Set.Ioo (0:ℝ) 1, ∃ gain > 0, ∀ n ∈ [1,2],lamp r 1 4 8 n=lamp r gain 5 6 n) ∧
    (∀ n : ℕ,lamp t 1 (2+4-1) (2+4) n=lamp t 1 (3+3-1) (3+3) n) := by
  have anti : StrictAnti (fun n : ℕ ↦ t^n) := pow_right_strictAnti₀ ht.1 ht.2
  refine ⟨?_,?_,fun _ ↦ rfl⟩
  · intro i j s S; have small := valid i j
    have l : k i j ≤ s := (le_min_iff.mp small.1).1.trans (Nat.le_add_right ..)
    have L : K i j ≤ S := (le_min_iff.mp small.2).1.trans (Nat.le_add_right ..)
    constructor
    · intro obs; have h := three _ _ _ _ _ _ (pos i j)
        ⟨anti.antitone (Nat.sub_le ..),anti.antitone (Nat.sub_le ..)⟩ obs
      rcases h with ⟨a,b⟩|⟨a,b,c⟩
      · left; have e := anti.injective a; have f := anti.injective b; omega
      · right; have e := anti.injective a; have f := anti.injective b; exact ⟨f,by omega,c⟩
    · rintro (⟨a,b⟩|⟨a,b,c⟩) n _
      · simp [lamp,a,b]
      · simp [lamp,a,b,c]
  · let f := fun r : ℝ ↦ r^4+r^8-r^5-r^6
    have cf : Continuous f := by dsimp [f]; fun_prop
    obtain ⟨r,hr,eq⟩ := intermediate_value_Icc' (f:=f)
      (show (3/4:ℝ) ≤ 4/5 by norm_num) cf.continuousOn
      (show 0 ∈ Set.Icc (f (4/5)) (f (3/4)) by norm_num [f])
    have pr : 0<r := by linarith [hr.1]
    have lt : r<1 := by linarith [hr.2]
    have a := pow_right_strictAnti₀ pr lt
    have n : 0<r^4-r^8 := sub_pos.mpr (a (show 4<8 by decide))
    have z : 0<r^5-r^6 := sub_pos.mpr (a (show 5<6 by decide))
    refine ⟨r,⟨pr,lt⟩,(r^4-r^8)/(r^5-r^6),div_pos n z,?_⟩
    intro m hm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · simp [lamp,z.ne']
    · change (1:ℝ)*((r^4)^2-(r^8)^2)=(r^4-r^8)/(r^5-r^6)*((r^5)^2-(r^6)^2)
      have add : r^4+r^8=r^5+r^6 := by dsimp [f] at eq; linarith only [eq]
      rw [one_mul,sq_sub_sq,sq_sub_sq,add]
      have keep := div_mul_cancel₀ (r^4-r^8) z.ne'
      linear_combination -(r^5+r^6)*keep

end MathlibExt.Probability.BlindBucketCovarianceOverlaps
