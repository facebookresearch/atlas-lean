/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Direction reversal in a censored address-pair survey

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, independent agreement, p. 180. Vadhan uses collision probabilities of independent samples.
Controlled copying and separate private retention of the two addresses are introduced here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReciprocalCopyCensorCalibration
open Finset

/-- **Unnormalized survey mass when the second nominee sometimes copies the first.**
The sources have probabilities $p,q$, with $q$ strictly positive on every possible donor
label, and private positive address sensitivities $a,b$. Given donor $i$, copy with odds
$t$ independent of $i$; otherwise sample independently from $q$. Conditional on the pair
$i,j$, joint visibility is proportional to $a_i b_j$ with one common positive constant.
This cohort scale is left out because
only the distribution conditional on both addresses being visible is reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, independent agreement, p. 180. Vadhan uses independent draws when comparing addresses for
equality. The directed copy intervention and label-dependent censoring are defined here. -/
noncomputable def panel {I : Type*} [DecidableEq I] (p q a b : I → ℝ) (t : ℝ) (i j : I) :=
  (p i*a i)*(q j*b j)*(1+(if i=j then t/q j else 0))

private theorem recover {I : Type*} [Fintype I] [DecidableEq I] (p q a b P Q A B : I → ℝ)
    (t T z : ℝ) (pos : ∀ i, 0 < p i ∧ 0 < q i ∧ 0 < a i ∧ 0 < b i ∧
      0 < P i ∧ 0 < Q i ∧ 0 < A i ∧ 0 < B i)
    (mass : (∑ i, q i) = 1 ∧ (∑ i, Q i) = 1) (pt : 0 < t)
    (spare : ∀ i : I,∃ j k : I,i≠j ∧ i≠k ∧ j≠k)
    (obs : ∀ i j,panel p q a b t i j=z*panel P Q A B T i j) :
    q=Q ∧ t=T ∧ ∀ i j,(p i*a i)*(q j*b j)=z*((P i*A i)*(Q j*B j)) := by
  let u i := p i*a i; let v i := q i*b i; let U i := P i*A i; let V i := Q i*B i
  have eq i j (ne : i≠j) : u i*v j=z*(U i*V j) := by simpa [panel,ne,u,v,U,V] using obs i j
  have base i j : u i*v j=z*(U i*V j) := by
    by_cases ne : i=j
    · subst j; obtain ⟨l,k,il,ik,lk⟩ := spare i
      have lz : 0<u l := mul_pos (pos l).1 (pos l).2.2.1
      have kz : 0<v k := mul_pos (pos k).2.1 (pos k).2.2.2.1
      apply mul_right_cancel₀ (mul_pos lz kz).ne'
      linear_combination (u l*v i)*(eq i k ik)+z*(U i*V k)*(eq l i (Ne.symm il))-
        z*(U i*V i)*(eq l k lk)
    · exact eq i j ne
  have ratios i : t*Q i=T*q i := by
    have h := obs i i; simp only [panel] at h
    change u i*v i*(1+t/q i)=z*(U i*V i*(1+T/Q i)) at h
    rw [←mul_assoc z (U i*V i),←base i i] at h; have pu := mul_pos (pos i).1 (pos i).2.2.1
    have pv := mul_pos (pos i).2.1 (pos i).2.2.2.1
    have e := mul_left_cancel₀ (mul_pos pu pv).ne' h
    have pq := (pos i).2.1; have pQ := (pos i).2.2.2.2.2.1
    field_simp [pq.ne',pQ.ne'] at e; linear_combination e
  have id := sum_congr (s₁:=Finset.univ) rfl (fun i _ ↦ ratios i)
  rw [←Finset.mul_sum,←Finset.mul_sum,mass.1,mass.2,mul_one,mul_one] at id
  exact ⟨funext fun i ↦ by
    have e := ratios i; rw [←id] at e
    exact (mul_left_cancel₀ pt.ne' e).symm,id,base⟩

/-- **Reversing the direction of copying separates the laws from both censor banks.**
The alphabet is finite with at least three labels; all four candidate source
laws are strictly positive and normalized. All detector sensitivities and both
reference copy odds are positive. Each table is known up to its own positive
multiplier. Agreement in both directions fixes both laws and both copy odds. It determines each
bank of sensitivities up to its own positive factor, $u$ for the first and $v$ for the second.
In one direction alone an arbitrary positive change of donor law can be hidden by the first
bank, even when the receiver law, second bank and copy odds are fixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, independent agreement, p. 180. Vadhan considers independent collision measurements. The
bidirectional inverse after private label-dependent retention is proved here. -/
theorem classify {I : Type*} [Fintype I] [DecidableEq I] (p q a b P Q A B : I → ℝ)
    (t s T S : ℝ) (o l k : I) (ol : o ≠ l) (ok : o ≠ k) (lk : l ≠ k)
    (pos : ∀ i, 0 < p i ∧ 0 < q i ∧ 0 < a i ∧ 0 < b i ∧
      0 < P i ∧ 0 < Q i ∧ 0 < A i ∧ 0 < B i)
    (law : (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧ (∑ i, P i) = 1 ∧ (∑ i, Q i) = 1)
    (odds : 0 < t ∧ 0 < s) :
    let same := fun f g : I → I → ℝ ↦ ∃ c>0,∀ i j,f i j=c*g i j
    ((same (panel p q a b t) (panel P Q A B T) ∧ same (panel q p b a s) (panel Q P B A S)) ↔
      p=P ∧ q=Q ∧ t=T ∧ s=S ∧ ∃ u>0,∃ v>0,(∀ i,a i=u*A i) ∧ ∀ i,b i=v*B i) ∧
      ∀ i j,panel P q (fun i ↦ p i*a i/P i) b t i j=panel p q a b t i j := by
  intro same
  have three (i : I) : ∃ j k : I,i≠j ∧ i≠k ∧ j≠k := by
    by_cases z : i=o
    · subst i; exact ⟨l,k,ol,ok,lk⟩
    by_cases zz : i=l
    · subst i; exact ⟨o,k,z,lk,ok⟩
    exact ⟨o,l,z,zz,ol⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨⟨u,pu,fwd⟩,⟨v,pv,rev⟩⟩
    obtain ⟨rfl,tEq,all⟩ := recover p q a b P Q A B t T u pos ⟨law.2.1,law.2.2.2⟩ odds.1 three fwd
    obtain ⟨eq,sEq,_⟩ := recover q p b a q P B A s S v (fun i ↦ by have := pos i; tauto)
      ⟨law.1,law.2.2.1⟩ odds.2 three rev
    subst P
    have prod i j : a i*b j=u*(A i*B j) := by
      apply mul_right_cancel₀ (mul_pos (pos i).1 (pos j).2.1).ne'; linear_combination all i j
    refine ⟨rfl,rfl,tEq,sEq,u*B o/b o,div_pos (mul_pos pu (pos o).2.2.2.2.2.2.2) (pos o).2.2.2.1,
      u*A o/a o,div_pos (mul_pos pu (pos o).2.2.2.2.2.2.1) (pos o).2.2.1,?_,?_⟩
    · intro i; field_simp [(pos o).2.2.2.1.ne']; linear_combination prod i o
    · intro i; field_simp [(pos o).2.2.1.ne']; linear_combination prod o i
  · rintro ⟨rfl,rfl,rfl,rfl,u,pu,v,pv,fa,fb⟩; constructor <;> refine ⟨u*v,mul_pos pu pv,?_⟩
    all_goals intro i j; simp only [panel,fa,fb]; ring
  · intro i j; dsimp only [panel]
    rw [show P i*(p i*a i/P i)=p i*a i by field_simp [(pos i).2.2.2.2.1.ne']]

end MathlibExt.Probability.ReciprocalCopyCensorCalibration
