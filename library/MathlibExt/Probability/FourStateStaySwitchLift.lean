/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# A reversible lift of a second-order binary observation rule

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §2.4.2–2.4.3, pp. 36–40. Vadhan analyzes finite walks. The positive hidden
lift for prescribed conditional switching probabilities is constructed here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourStateStaySwitchLift
open Finset

private theorem atoms (l h : ℝ) (hl : 0 < l) (lh : l < h) (hh : h < 1) :
    ∃ u : ℝ, ∃ m r : Bool → ℝ, 0<u ∧ u<1 ∧ (∀ i,0<m i ∧ r i ∈ Set.Ioo 0 1) ∧
      (∑ i,m i)=1 ∧ (∑ i,m i*r i)=u ∧ (∑ i,m i*(r i)^2)=u*h ∧ u-u*h=(1-u)*l := by
  let u := l/(1-h+l)
  have den : 0<1-h+l := by linarith
  have pu : 0<u := div_pos hl den
  have eq : u*(1-h+l)=l := div_mul_cancel₀ _ den.ne'
  have uh : u<h := by
    apply (div_lt_iff₀ den).mpr
    nlinarith only [mul_pos (sub_pos.mpr lh) (sub_pos.mpr hh)]
  let y := (1+h)/2; have hy : h<y := by dsimp [y]; linarith
  have y1 : y<1 := by dsimp [y]; linarith
  let x := u*(y-h)/(y-u)
  have dy := sub_pos.mpr (uh.trans hy)
  have x0 : 0<x := div_pos (mul_pos pu (sub_pos.mpr hy)) dy
  have xu : x<u := (div_lt_iff₀ dy).mpr (by nlinarith only [mul_pos pu (sub_pos.mpr uh)])
  have factor : x*(y-u)=u*(y-h) := div_mul_cancel₀ _ dy.ne'
  let t := (u-x)/(y-x); have gap := sub_pos.mpr (xu.trans (uh.trans hy))
  have pt : 0<t := div_pos (sub_pos.mpr xu) gap
  have t1 : t<1 := (div_lt_one gap).mpr (by linarith)
  have w : t*(y-x)=u-x := div_mul_cancel₀ _ gap.ne'
  let m := fun i : Bool ↦ if i then t else 1-t
  let r := fun i : Bool ↦ if i then y else x
  refine ⟨u,m,r,pu,uh.trans hh,?_,?_,?_,?_,?_⟩
  · intro i; cases i
    · exact ⟨sub_pos.mpr t1,x0,xu.trans (uh.trans hh)⟩
    · exact ⟨pt,pu.trans (uh.trans hy),y1⟩
  · simp [m]
  · simp [m,r]; linarith only [w]
  · simp [m,r]; linear_combination (x+y)*w-factor
  · linear_combination eq

/-- **Two hidden states per color realize independently prescribed stay and switch hazards.**
For each of two colors prescribe numbers $0<l_b<h_b<1$. There is a strictly positive
reversible stochastic kernel on (color, hidden bit), with positive stationary masses.
On moving from color $a$ to $b$, the new hidden bit has law $D_{a,b}$ regardless of
the previous hidden bit. Starting with that law, the probability to switch color next
is $l_b$ when $a=b$ and $h_b$ otherwise. The reset is an identity for each transition,
so the same rule applies after any observed color history of length at least two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §2.4.2–2.4.3, pp. 36–40. Vadhan analyzes random walks with a
fixed transition matrix. Here a four-state reversible kernel is chosen to realize a second-order
observation rule. -/
theorem realize (l h : Bool → ℝ) (rates : ∀ b, 0 < l b ∧ l b < h b ∧ h b < 1) :
    ∃ m : Bool × Bool → ℝ, ∃ K : (Bool × Bool) → (Bool × Bool) → ℝ,
    ∃ D : Bool → Bool → Bool → ℝ,
      (∀ i,0<m i) ∧ (∑ i,m i)=1 ∧ (∀ i j,0<K i j ∧ m i*K i j=m j*K j i) ∧
      (∀ i,(∑ j,K i j)=1) ∧ (∀ j,(∑ i,m i*K i j)=m j) ∧
      (∀ a b,(∀ j,0<D a b j) ∧ (∑ j,D a b j)=1) ∧
      (∀ a i b j,K (a,i) (b,j)=(∑ k,K (a,i) (b,k))*D a b j) ∧
      ∀ a b,(∑ i,D a b i*(∑ j,K (b,i) (!b,j)))=if a=b then l b else h b := by
  classical
  choose u w r pu ub good mass first second rel using fun b ↦
    atoms (l b) (h b) (rates b).1 (rates b).2.1 (rates b).2.2
  let D := fun a b i ↦ if a=b then w b i*(1-r b i)/(1-u b) else w b i*r b i/u b
  let prob := fun a i b ↦ if a=b then 1-r a i else r a i
  let K := fun (x y : Bool × Bool) ↦ prob x.1 x.2 y.1 * D x.1 y.1 y.2
  let W := fun b : Bool ↦ u (!b)/(u false+u true)
  let m := fun x : Bool × Bool ↦ W x.1*w x.1 x.2
  have su := add_pos (pu false) (pu true)
  have sW : (∑ b,W b)=1 := by simp [W]; field_simp [su.ne']
  have admitted a b : (∀ i,0<D a b i) ∧ (∑ i,D a b i)=1 := by
    by_cases e : a=b
    · subst b; refine ⟨fun i ↦ ?_,?_⟩
      · simp only [D,ite_true]
        exact div_pos (mul_pos (good _ _).1 (sub_pos.mpr (good _ _).2.2)) (sub_pos.mpr (ub _))
      · simp only [D,ite_true,←sum_div,mul_sub,mul_one,sum_sub_distrib,mass,first]
        exact div_self (sub_ne_zero.mpr (ub _).ne')
    · refine ⟨fun i ↦ ?_,?_⟩
      · simp only [D,ite_eq_right e]; exact div_pos (mul_pos (good _ _).1 (good _ _).2.1) (pu _)
      · simp only [D,ite_eq_right e,←sum_div,first]; exact div_self (pu _).ne'
  have marginal a i b : (∑ j,K (a,i) (b,j))=prob a i b := by
    dsimp only [K]; rw [←mul_sum,(admitted a b).2,mul_one]
  have row (i : Bool × Bool) : (∑ j,K i j)=1 := by
    obtain ⟨a,i⟩ := i; rw [Fintype.sum_prod_type]; simp_rw [marginal]; cases a <;> simp [prob]
  have balance (i j : Bool × Bool) : m i*K i j=m j*K j i := by
    obtain ⟨a,i⟩ := i; obtain ⟨b,j⟩ := j
    by_cases same : a=b
    · subst b; simp [m,K,D,prob]; ring
    · cases a <;> cases b <;> simp_all only
        [Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true]
      all_goals simp [m,K,D,prob,W]; field_simp [(pu false).ne',(pu true).ne']
  refine ⟨m,K,D,fun i ↦ mul_pos (div_pos (pu _) su) (good _ _).1,?_,?_,row,?_,admitted,?_,?_⟩
  · rw [Fintype.sum_prod_type]; simp only [m,←mul_sum,mass,mul_one,sW]
  · intro i j; refine ⟨mul_pos ?_ ((admitted _ _).1 _),balance i j⟩
    dsimp only [prob]; split <;> first | exact sub_pos.mpr (good _ _).2.2 | exact (good _ _).2.1
  · intro j; simp_rw [fun i ↦ balance i j,←mul_sum,row,mul_one]
  · intro a i b j; rw [marginal]
  · intro a b; simp_rw [marginal]; have ne : b≠ !b := by cases b <;> decide
    simp only [prob,ite_eq_right ne]; by_cases e : a=b
    · subst b; simp only [D,ite_true]; have E i : (w a i*(1-r a i)/(1-u a))*r a i=
          (w a i*r a i-w a i*(r a i)^2)/(1-u a) := by ring
      simp only [E,←sum_div,sum_sub_distrib,first,second]
      rw [rel]
      field_simp [(sub_pos.mpr (ub _)).ne']
    · simp only [D,ite_eq_right e]
      have E i : (w b i*r b i/u b)*r b i=w b i*(r b i)^2/u b := by
        ring
      simp only [E,←sum_div,second]; field_simp [(pu _).ne']

end MathlibExt.Probability.FourStateStaySwitchLift
