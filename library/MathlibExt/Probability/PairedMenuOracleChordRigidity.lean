/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Weighted two-address oracle panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates a mean through queries. These
restricted conditional means and variances instead infer unknown scores and access weights.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedMenuOracleChordRigidity

/-- **Mean and variance after keeping just two named oracle addresses.** The two
scores are $x,y$ and their unnormalized access masses are $p,q≥0$ with $p+q>0$.
No surviving fraction or identity of the returned address is measured. Both registers share
the conditional mean $m$; the variance equals $(x-m)(m-y)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an accurate oracle average. The
two-label conditional observation of an unknown population is defined here. -/
noncomputable def panel (x y p q : ℝ) :=
  let m := (p*x+q*y)/(p+q)
  (m,(x-m)*(m-y))

/-- **An ordered score triangle pins all chords in a connected observation graph.**
Assume strictly positive access masses in both fits and unequal reference scores on
each observed edge. Every label is reachable from the first triangle vertex. On a single
panel both endpoints can change while its two moments stay fixed. Once a triangle
of distinct scores is present, no such change is possible anywhere connected
to it, and the remaining access ambiguity is just a common positive multiplier.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan considers averages of oracle values. This graph
inverse for conditional score moments on two-address menus is derived here. -/
theorem identify {I : Type*} (E : I → I → Prop) (x X p P : I → ℝ) (a b c : I)
    (pos : ∀ i, 0 < p i ∧ 0 < P i) (sep : ∀ i j, E i j → x i ≠ x j)
    (tri : E a b ∧ E b c ∧ E a c) (ord : x a < x b ∧ x b < x c)
    (reach : ∀ i, Relation.ReflTransGen E a i) :
    ((∀ i j,E i j → panel (x i) (x j) (p i) (p j)=panel (X i) (X j) (P i) (P j)) ↔
      X=x ∧ ∃ s>0,∀ i,P i=s*p i) ∧ panel (-1) 1 1 1=panel (-2) (1/2) 1 4 := by
  refine ⟨⟨?_,?_⟩,by norm_num [panel]⟩
  · intro obs; let e := fun i ↦ X i-x i
    have chord i j (ij : E i j) :
        (x i-x j)*(p j*e j-p i*e i)+(p i+p j)*e i*e j=0 := by
      let m := (p i*x i+p j*x j)/(p i+p j)
      have pos' := add_pos (pos i).1 (pos j).1
      have mean := congrArg Prod.fst (obs i j ij); have v := congrArg Prod.snd (obs i j ij)
      change m=(P i*X i+P j*X j)/(P i+P j) at mean; change (x i-m)*(m-x j)=(X i-_)*(_-X j) at v
      rw [←mean] at v; have rel : m*(p i+p j)=p i*x i+p j*x j := div_mul_cancel₀ _ pos'.ne'
      dsimp only [e]; linear_combination (p i+p j)*v+(X i-x i+X j-x j)*rel
    have pass i j (ij : E i j) : e i=0 ↔ e j=0 := by
      have h := chord i j ij; constructor <;> intro z
      · rw [z] at h
        apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr (sep i j ij)) (pos j).1.ne')
        linear_combination h
      · rw [z] at h
        apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr (sep i j ij)) (pos i).1.ne')
        linear_combination -h
    let u := fun i ↦ 1/(p i*e i); let w := fun i ↦ 1/p i
    have diff i j (ij : E i j) (hi : e i ≠ 0) (hj : e j ≠ 0) :
        (u i-u j)*(x j-x i)=w i+w j := by
      dsimp only [u,w]
      field_simp [(pos i).1.ne',(pos j).1.ne',hi,hj]
      linear_combination -(chord i j ij)
    have fixed : e a=0 := by
      by_contra ha; have hb := mt (pass _ _ tri.1).mpr ha; have hc := mt (pass _ _ tri.2.2).mpr ha
      have ab := diff _ _ tri.1 ha hb
      have bc := diff _ _ tri.2.1 hb hc
      have ac := diff _ _ tri.2.2 ha hc
      have pw i : 0<w i := one_div_pos.mpr (pos i).1
      have l : 0<u a-u b := pos_of_mul_pos_left (ab ▸ add_pos (pw a) (pw b)) (sub_pos.mpr ord.1).le
      have r : 0<u b-u c := pos_of_mul_pos_left (bc ▸ add_pos (pw b) (pw c)) (sub_pos.mpr ord.2).le
      nlinarith only [ab,bc,ac,pw b,mul_pos l (sub_pos.mpr ord.2),mul_pos r (sub_pos.mpr ord.1)]
    have same i : e i=0 := by
      induction reach i with
      | refl => exact fixed
      | tail _ ij ih => exact (pass _ _ ij).mp ih
    have law : X=x := funext fun i ↦ sub_eq_zero.mp (same i); subst X
    have odds i j (ij : E i j) : P i/p i=P j/p j := by
      have h := congrArg Prod.fst (obs i j ij); dsimp only [panel] at h
      field_simp [(add_pos (pos i).1 (pos j).1).ne',(add_pos (pos i).2 (pos j).2).ne'] at h
      field_simp [(pos i).1.ne',(pos j).1.ne']
      apply mul_right_cancel₀ (sub_ne_zero.mpr (sep i j ij))
      linear_combination -h
    refine ⟨rfl,P a/p a,div_pos (pos a).2 (pos a).1,?_⟩
    intro i
    apply (div_eq_iff (pos i).1.ne').mp
    induction reach i with
    | refl => rfl
    | tail _ ij ih => exact (odds _ _ ij).symm.trans ih
  · rintro ⟨law,s,ps,scale⟩ i j _; subst X; dsimp only [panel]; rw [scale i,scale j]
    have eq : (s*p i*x i+s*p j*x j)/(s*p i+s*p j)=(p i*x i+p j*x j)/(p i+p j) := by
      rw [←mul_add,show s*p i*x i+s*p j*x j=s*(p i*x i+p j*x j) by ring]; field_simp
    rw [eq]

end MathlibExt.Probability.PairedMenuOracleChordRigidity
