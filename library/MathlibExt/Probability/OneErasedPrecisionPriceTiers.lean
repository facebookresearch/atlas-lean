/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Price tiers for precision surviving one erased batch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an accurate estimate of an oracle mean.
The batch purchases and single adverse erasure are a separate design problem.
-/

@[expose] public section
namespace MathlibExt.Probability.OneErasedPrecisionPriceTiers
open Finset

/-- **Precision still available after losing the most expensive fault in information units.**
There are finitely many batches, at least one. A purchase $x_i$ is a nonnegative amount of
precision from independent batch $i$. Surviving precision units add once the erasure is revealed.
With any one batch subject to loss, the guaranteed remaining precision is the total less its
largest summand. Prices enter the purchase constraint, not the choice of failed batch.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan considers mean estimation through oracle
samples. This precision-purchase and adverse erasure problem is defined here. -/
noncomputable def survives {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) :=
  (∑ i,x i)-univ.sup' univ_nonempty x

/-- **Marginal price tiers describe every optimal budget allocation.**
For a finite family of at least two batches, a unit budget and positive prices, there is a
positive threshold multiplier $t$ at which the positive parts of $1-tc_i$ sum to one. They give
least-favorable erasure weights. The best guaranteed precision is $t$. All strictly cheap batches
must have the same maximum purchase and all expensive ones must have zero. Cutoff purchases may
range from zero to the common cheap maximum, subject to the unit budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. This exact
price-tier rule concerns independent precision surviving an unknown batch loss. -/
theorem tiers {I : Type*} [Fintype I] [Nonempty I] (c : I → ℝ) (pos : ∀ i, 0 < c i)
    (many : 1 < Fintype.card I) :
    let ok := fun x : I → ℝ ↦ (∀ i,0≤x i) ∧ (∑ i,c i*x i)=1
    ∃ t>0,(∑ i,max 0 (1-t*c i))=1 ∧ IsGreatest {v | ∃ x,ok x ∧ survives x=v} t ∧
      ∀ x,ok x → (survives x=t ↔ ∀ i,(t*c i<1 → x i=univ.sup' univ_nonempty x) ∧
        (1<t*c i → x i=0)) := by
  classical
  intro ok; let mass := fun t : ℝ ↦ ∑ i,max 0 (1-t*c i)
  let U := ∑ i,1/c i
  have bound i : 1/c i≤U := single_le_sum (fun i _ ↦ (one_div_pos.mpr (pos i)).le) (mem_univ i)
  obtain ⟨o⟩ := ‹Nonempty I›; have pU := (one_div_pos.mpr (pos o)).trans_le (bound o)
  have lo : 1<mass 0 := by simpa [mass] using (show (1:ℝ)<Fintype.card I by exact_mod_cast many)
  have hi : mass U=0 := sum_eq_zero fun i _ ↦
    max_eq_left (by linarith only [(div_le_iff₀ (pos i)).mp (bound i)])
  have cont : Continuous mass := by dsimp [mass]; fun_prop
  obtain ⟨t,box,dual⟩ := intermediate_value_Icc' pU.le cont.continuousOn
    (show 1∈Set.Icc (mass U) (mass 0) by rw [hi]; exact ⟨zero_le_one,lo.le⟩)
  have pt := lt_of_le_of_ne box.1 (fun e ↦ by rw [←e] at dual; linarith only [lo,dual])
  let q := fun i ↦ max 0 (1-t*c i); have nn i : 0≤q i := le_max_left ..
  have high i : 0≤t*c i-1+q i := by
    have e := le_max_right 0 (1-t*c i); dsimp only [q]; linarith only [e]
  have compare x (legal : ok x) :
      survives x≤t ∧ (survives x=t ↔
        ∀ i,(t*c i<1 → x i=univ.sup' univ_nonempty x) ∧ (1<t*c i → x i=0)) := by
    let m := univ.sup' univ_nonempty x; let d := fun i ↦ (t*c i-1+q i)*x i+q i*(m-x i)
    have mx i : x i≤m := le_sup' x (mem_univ _)
    have dn i : 0≤d i := add_nonneg (mul_nonneg (high i) (legal.1 i))
      (mul_nonneg (nn i) (sub_nonneg.mpr (mx i)))
    have id : (∑ i,d i)=t-survives x := by
      have each i : d i=t*(c i*x i)-x i+q i*m := by dsimp only [d]; ring
      simp only [sum_congr rfl (fun i _ ↦ each i),sum_add_distrib,sum_sub_distrib,
        ←mul_sum,←sum_mul,legal.2,
        show (∑ i,q i)=1 from dual,mul_one,one_mul]; dsimp only [survives,m]; ring
    have ge := sum_nonneg (s:=(univ : Finset I)) (fun i _ ↦ dn i); rw [id] at ge
    refine ⟨by linarith only [ge],?_⟩; constructor
    · intro h i; rw [h,sub_self] at id
      have z := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ dn i)).mp id i (mem_univ _)
      dsimp only [d,q] at z; constructor
      · intro cheap; rw [max_eq_right (by linarith only [cheap])] at z
        change x i=m; rcases eq_or_lt_of_le (mx i) with e|l
        · exact e
        · nlinarith only [z,mul_pos (sub_pos.mpr cheap) (sub_pos.mpr l)]
      · intro exp; rw [max_eq_left (by linarith only [exp])] at z
        rcases eq_or_lt_of_le (legal.1 i) with e|l
        · exact e.symm
        · nlinarith only [z,mul_pos (sub_pos.mpr exp) l]
    · intro h; have all i : d i=0 := by
        dsimp only [d,q]; rcases lt_trichotomy (t*c i) 1 with l|e|g
        · rw [max_eq_right (sub_nonneg.mpr l.le),(h i).1 l]; change _+_*(m-m)=0; ring
        · rw [e]; norm_num
        · rw [max_eq_left (sub_nonpos.mpr g.le),(h i).2 g]; ring
      simp only [all,sum_const_zero] at id; linarith only [id]
  have existsCheap : ∃ i,t*c i<1 := by
    by_contra! ne; have z : mass t=0 := sum_eq_zero fun i _ ↦ max_eq_left (sub_nonpos.mpr (ne i))
    linarith only [z,dual]
  obtain ⟨j,hj⟩ := existsCheap; let w := fun i ↦ if t*c i<1 then c i else 0
  let W := ∑ i,w i; have pW : 0<W := lt_of_lt_of_le (show 0<w j by simpa [w,hj] using pos j)
    (single_le_sum (fun i _ ↦ by dsimp only [w]; split <;> first | exact (pos _).le | exact le_rfl)
      (mem_univ j))
  let x := fun i ↦ if t*c i<1 then 1/W else 0
  have legal : ok x := by
    constructor
    · intro i; dsimp only [x]; split <;> positivity
    · have eq i : c i*x i=w i/W := by dsimp only [x,w]; split <;> ring
      simp only [eq,←sum_div]; exact div_self pW.ne'
  have mx : univ.sup' univ_nonempty x=1/W := by
    apply le_antisymm (sup'_le _ _ (fun i _ ↦ by
      dsimp only [x]; split <;> first | exact le_rfl | exact (one_div_pos.mpr pW).le))
    have le := le_sup' x (mem_univ j)
    change (if t*c j<1 then 1/W else 0)≤_ at le; rwa [ite_eq_left hj] at le
  have xopt := (compare x legal).2.mpr
    (fun i ↦ ⟨fun l ↦ by rw [mx]; exact ite_eq_left l,fun g ↦ ite_eq_right (not_lt.mpr g.le)⟩)
  exact ⟨t,pt,dual,⟨⟨x,legal,xopt⟩,by rintro z ⟨y,hy,rfl⟩; exact (compare y hy).1⟩,
    fun x h ↦ (compare x h).2⟩

end MathlibExt.Probability.OneErasedPrecisionPriceTiers
