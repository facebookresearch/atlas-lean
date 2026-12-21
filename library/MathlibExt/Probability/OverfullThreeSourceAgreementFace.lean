/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The agreement-loss face for three incompatible marginals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Definition 6.2, p. 169. Vadhan compares finite output laws. The possible allocations of
unavoidable mismatch in a joint sampler are studied here.
-/

@[expose] public section
namespace MathlibExt.Probability.OverfullThreeSourceAgreementFace
open Finset

/-- **Three pairwise agreement masses in a common sampler.**
For a joint mass table on three copies of the same finite alphabet, add the probabilities
of agreement in coordinates one and two, two and three, and three and one. The triple
diagonal contributes to each of the three terms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Definition 6.2, p. 169. Vadhan compares the output laws of finite sources. This score
concerns actual agreements in a single shared sampler, not three separately chosen couplings. -/
noncomputable def score {I : Type*} [Fintype I] (w : I → I → I → ℝ) :=
  ∑ i,∑ j,(w i i j+w j i i+w i j i)

private theorem fill {I : Type*} [Fintype I] (a b : I → ℝ) (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (eq : (∑ i, a i) = ∑ i, b i) :
    ∃ M : I → I → ℝ,(∀ i j,0≤M i j) ∧ (∀ i,(∑ j,M i j)=a i) ∧
      (∀ j,(∑ i,M i j)=b j) ∧ ∀ i,a i*b i=0 → M i i=0 := by
  let t := ∑ i,a i; have nn : 0≤t := sum_nonneg (fun i _ ↦ an i)
  by_cases zero : t=0
  · have A := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ an i)).mp zero
    have B := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ bn i)).mp (eq.symm.trans zero)
    exact ⟨fun _ _ ↦ 0,fun _ _ ↦ le_rfl,fun i ↦ by simp [A i (mem_univ _)],
      fun i ↦ by simp [B i (mem_univ _)],fun _ _ ↦ rfl⟩
  · refine ⟨fun i j ↦ a i*b j/t,fun i j ↦ div_nonneg (mul_nonneg (an i) (bn j)) nn,?_,?_,?_⟩
    · intro i; rw [←sum_div,←mul_sum,←eq]; change a i*t/t=_; field_simp
    · intro j; rw [←sum_div,←sum_mul]; change t*b j/t=_; field_simp
    · intro i h; change a i*b i/t=0; rw [h,zero_div]

/-- **Every full allocation of the residual mass attains optimal agreement in the overfull regime.**
For three nonnegative unit laws $p,q,r$, let $d$ be their coordinatewise minimum. Each
pair has surplus capacity equal to its smaller mass minus $d$. Assume the sums of $d$
and all three surplus capacities together exceed one. Choose any nonnegative allocations
within those separate capacities whose total together with $d$ is one. A joint law
realizes $d$ on the triple diagonal and, for each pair and label, the chosen allocation
plus $d$ as its agreement mass. Such allocations exist. Every one gives total pairwise
agreement $1+2\sum d$, which no coupling of these marginals can exceed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical distance on a finite alphabet. Here a
conflict between separately optimal pairwise agreements is resolved in one joint table. -/
theorem face {I : Type*} [Fintype I] (p q r : I → ℝ)
    (nn : ∀ i, 0 ≤ p i ∧ 0 ≤ q i ∧ 0 ≤ r i) (mp : ∑ i, p i = 1) (mq : ∑ i, q i = 1) (mr : ∑ i,
        r i = 1) :
    let d := fun i ↦ min (p i) (min (q i) (r i)); let L := ∑ i,d i
    let A := fun i ↦ min (p i) (q i)-d i; let B := fun i ↦ min (q i) (r i)-d i
    let C := fun i ↦ min (r i) (p i)-d i
    let ok := fun (a b c : I → ℝ) ↦ (∀ i,0≤a i ∧ a i≤A i ∧ 0≤b i ∧ b i≤B i ∧ 0≤c i ∧ c i≤C i) ∧
      L+(∑ i,a i)+(∑ i,b i)+(∑ i,c i)=1
    let joint := fun (W : I → I → I → ℝ) ↦ (∀ i j k,0≤W i j k) ∧ ∀ i,
      (∑ j,∑ k,W i j k)=p i ∧ (∑ j,∑ k,W j i k)=q i ∧ (∑ j,∑ k,W j k i)=r i
    1<L+(∑ i,A i)+(∑ i,B i)+(∑ i,C i) → (∃ a b c,ok a b c) ∧
      (∀ W,joint W → score W≤1+2*L) ∧ ∀ a b c,ok a b c → ∃ W,joint W ∧ score W=1+2*L ∧
        ∀ i,W i i i=d i ∧ (∑ j,W i i j)=d i+a i ∧ (∑ j,W j i i)=d i+b i ∧ (∑ j,W i j i)=d i+c i
            := by
  classical
  intro d L A B C ok joint overflowBound
  have caps i : 0≤A i ∧ 0≤B i ∧ 0≤C i := by
    dsimp [A,B,C,d]; simp only [min_def]; split_ifs <;> grind only
  have dl i : 0≤d i := le_min (nn i).1 (le_min (nn i).2.1 (nn i).2.2)
  have lt : L≤1 := (sum_le_sum (s:=univ) (fun i _ ↦ min_le_left (p i) (min (q i) (r i)))).trans
      mp.le
  let den := (∑ i,A i)+(∑ i,B i)+(∑ i,C i); let t := (1-L)/den
  have large : 1-L<den := by dsimp [den]; linarith
  have pos : 0<den := lt_of_le_of_lt (sub_nonneg.mpr lt) large
  have rate : 0≤t ∧ t≤1 := ⟨div_nonneg (sub_nonneg.mpr lt) pos.le,(div_le_one pos).mpr large.le⟩
  refine ⟨⟨fun i ↦ t*A i,fun i ↦ t*B i,fun i ↦ t*C i,?_,?_⟩,?_,?_⟩
  · intro i
    have z v (hv : 0≤v) := And.intro (mul_nonneg rate.1 hv) (mul_le_of_le_one_left hv rate.2)
    exact ⟨(z _ (caps i).1).1,(z _ (caps i).1).2,(z _ (caps i).2.1).1,(z _ (caps i).2.1).2,
      z _ (caps i).2.2⟩
  · simp only [←mul_sum]
    have E : t*den=1-L := div_mul_cancel₀ _ pos.ne'
    dsimp [den] at E
    linarith only [E]
  · intro W ⟨non,mar⟩; have diag i : W i i i≤d i := by
      have cell (F : I → I → ℝ) (h : ∀ j k,0≤F j k) : F i i≤∑ j,∑ k,F j k :=
        (single_le_sum (s:=univ) (fun j _ ↦ h i j) (mem_univ i)).trans
          (single_le_sum (s:=univ) (fun j _ ↦ sum_nonneg (fun k _ ↦ h j k)) (mem_univ i))
      exact le_min ((cell _ (non i)).trans (mar i).1.le) (le_min
        ((cell (fun j k ↦ W j i k) (fun j k ↦ non j i k)).trans (mar i).2.1.le)
        ((cell (fun j k ↦ W j k i) (fun j k ↦ non j k i)).trans (mar i).2.2.le))
    have cmp i j k : (if i=j then W i j k else 0)+(if j=k then W i j k else 0)+(if i=k then W i
        j k else 0)≤
        W i j k+(if i=j ∧ j=k then 2*W i j k else 0) := by split_ifs <;> grind [non i j k]
    have all := sum_le_sum (s:=univ) (fun i _ ↦ sum_le_sum (s:=univ) (fun j _ ↦ sum_le_sum
        (s:=univ) (fun k _ ↦ cmp i j k)))
    simp only [sum_add_distrib,ite_and,Finset.sum_ite_irrel,Finset.sum_ite_eq,
      mem_univ,ite_true,sum_const_zero] at all
    dsimp only [score]; simp only [sum_add_distrib];
    have mass : (∑ i,∑ j,∑ k,W i j k)=1 := by simp_rw [fun i ↦ (mar i).1]; exact mp
    have swap : (∑ i,∑ j,W j i i)=∑ i,∑ j,W i j j := sum_comm
    have sd := sum_le_sum (s:=univ) (fun i _ ↦ diag i)
    dsimp only [L] at *
    rw [swap]
    rw [←mul_sum] at all
    linarith only [all,mass,sd]
  · intro a b c ⟨feas,full⟩
    let U := fun i ↦ p i-d i-a i-c i
    let V := fun i ↦ q i-d i-a i-b i
    let Z := fun i ↦ r i-d i-b i-c i
    have left i : (0≤U i ∧ 0≤V i ∧ 0≤Z i) ∧ (a i=0 ∨ Z i=0) ∧ (b i=0 ∨ U i=0) ∧ (c i=0 ∨ V i=0)
        := by
      have h := feas i; dsimp only [U,V,Z,A,B,C,d] at h ⊢
      simp only [min_def] at h ⊢; split_ifs at h ⊢ <;> grind only
    have weights : (∑ i,a i)=∑ i,Z i ∧ (∑ i,b i)=∑ i,U i ∧ (∑ i,c i)=∑ i,V i := by
      simp only [Z,U,V,sum_sub_distrib,mp,mq,mr]; dsimp only [L] at full; grind
    obtain ⟨X,nx,rx,cx,dx⟩ := fill a Z (fun i ↦ (feas i).1) (fun i ↦ (left i).1.2.2) weights.1
    obtain ⟨Y,ny,ry,cy,dy⟩ := fill b U (fun i ↦ (feas i).2.2.1) (fun i ↦ (left i).1.1) weights.2.1
    obtain ⟨T,nt,rt,ct,dt⟩ := fill c V (fun i ↦ (feas i).2.2.2.2.1) (fun i ↦ (left i).1.2.1)
        weights.2.2
    have nox i := dx i (mul_eq_zero.mpr (left i).2.1)
    have noy i := dy i (mul_eq_zero.mpr (left i).2.2.1)
    have not' i := dt i (mul_eq_zero.mpr (left i).2.2.2)
    let W := fun i j k ↦ (if i=j ∧ j=k then d i else 0)+(if i=j then X i k else 0)+
      (if j=k then Y j i else 0)+(if i=k then T i j else 0)
    have non i j k : 0≤W i j k := by
      dsimp only [W]
      split_ifs <;> linarith only [dl i,nx i k,ny j i,nt i j]
    have cert i : W i i i=d i ∧ (∑ j,W i i j)=d i+a i ∧ (∑ j,W j i i)=d i+b i ∧ (∑ j,W i j i)=d
        i+c i := by
      simp [W,nox,noy,not',sum_add_distrib,rx,ry,rt,eq_comm]
    refine ⟨W,⟨non,?_⟩,?_,cert⟩
    · intro i
      simp [W,ite_and,sum_add_distrib,Finset.sum_ite_irrel,rx,ry,rt,cx,cy,ct,U,V,Z,eq_comm]
      ring_nf
      simp
    · dsimp [score]; simp only [sum_add_distrib,fun i ↦ (cert i).2.1,
        fun i ↦ (cert i).2.2.1,fun i ↦ (cert i).2.2.2,sum_add_distrib]
      dsimp only [L] at *
      linarith only [full]

end MathlibExt.Probability.OverfullThreeSourceAgreementFace
