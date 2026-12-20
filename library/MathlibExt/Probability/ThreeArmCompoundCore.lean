/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Maximal compound increments behind contaminated batch histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independently repeated experiments. The three-arm
polynomial identification criterion is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ThreeArmCompoundCore
open Polynomial

/-- **Recorded polynomial of one arm in a polynomial batch model.**
With rational coefficients, the record of an arm is the defined polynomial $z+a\circ g$, that
is $z+\sum_j a_j g^j$ when $a=\sum_j a_j X^j$. In this model $g$ stands for one increment,
the coefficients $a_j$ for the weights of the batch sizes $j$, and $z$ for a background
histogram added to every arm; a batch of size $j$ is represented by $g^j$ by definition. The
formula also applies to signed polynomial weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan uses independently repeated samples. The unknown batch design
and shared-background model are defined here. -/
noncomputable def record (z a g : ℚ[X]) := z+a.comp g

private theorem proportional {p q : ℚ[X]} (qp : q ∣ p) (pn : p ≠ 0) (degree : p.natDegree ≤
    q.natDegree) :
    ∃ c : ℚ,p=C c*q := by
  obtain ⟨f,eq⟩ := qp
  have fn : f≠0 := by intro z; simp [eq,z] at pn
  have qn : q≠0 := by intro z; simp [eq,z] at pn
  have d := degree; rw [eq,natDegree_mul qn fn] at d
  have a := eq_C_of_natDegree_eq_zero (show f.natDegree=0 by omega)
  exact ⟨f.coeff 0,by rw [eq,←a,mul_comm]⟩

/-- **Three batch arms isolate the unique largest-degree normalized increment polynomial.**
Use a rational increment polynomial $g$ equal to zero at zero and one at one. All
three arms use the same additive histogram; their unknown outer batch polynomials
are $a,b,c$. Assume the derivatives of $b-a$ and $c-a$ have no common nonconstant
factor. Compare with any other three batch polynomials and any other common background,
using an increment $h$ with the same two normalizations. If all three records
agree, $h'$ divides $g'$, the degree of $h$ is no larger than that of $g$, and equality
of degrees forces $h=g$. No regularity of either derivative contrast is required of
the competitor. Thus, within this polynomial model, $g$ is the unique fit of largest degree
among all normalized increment polynomials that reproduce the three records, whatever the
shared additive background.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan considers independent repeated trials. The comparison of
hidden compound laws using three background-contaminated histograms is local. -/
theorem maximal (a b c A B C' g h z Z : ℚ[X]) (g0 : g.eval 0 = 0) (g1 : g.eval 1 = 1)
    (h0 : h.eval 0 = 0) (h1 : h.eval 1 = 1) (regular : IsCoprime (b - a).derivative (c -
        a).derivative)
    (one : record z a g = record Z A h) (two : record z b g = record Z B h)
    (three : record z c g = record Z C' h) :
    h.derivative ∣ g.derivative ∧ h.natDegree≤g.natDegree ∧ (h.natDegree=g.natDegree → h=g) := by
  have cancel (u v U V : ℚ[X]) (x : record z u g=record Z U h) (y : record z v g=record Z V h) :
      (v-u).comp g=(V-U).comp h := by
    dsimp only [record] at x y; rw [sub_comp,sub_comp]; linear_combination y-x
  have first := congrArg derivative (cancel a b A B one two)
  have second := congrArg derivative (cancel a c A C' one three)
  simp only [derivative_comp] at first second
  have cp : IsCoprime ((b-a).derivative.comp g) ((c-a).derivative.comp g) :=
    regular.map (compRingHom g)
  obtain ⟨u,v,uv⟩ := cp
  have dvd : h.derivative ∣ g.derivative := by
    use u*(B-A).derivative.comp h+v*(C'-A).derivative.comp h
    linear_combination u*first+v*second-g.derivative*uv
  have nonconst (f : ℚ[X]) (zero : f.eval 0=0) (unit : f.eval 1=1) : 0<f.natDegree := by
    by_contra! no; have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero no)
    rw [eq,eval_C] at zero unit; linarith
  have dg := nonconst g g0 g1; have dh := nonconst h h0 h1
  have gn : g.derivative≠0 := fun z ↦ dg.ne' (derivative_eq_zero.mp z)
  have le := natDegree_le_of_dvd dvd gn; rw [natDegree_derivative,natDegree_derivative] at le
  refine ⟨dvd,by omega,fun e ↦ ?_⟩
  obtain ⟨k,prop⟩ := proportional dvd gn (by rw [natDegree_derivative,natDegree_derivative,e])
  let f := g-C k*h; have fd : derivative f=0 := by simp [f,prop]
  have eq := eq_C_of_derivative_eq_zero fd
  have z := congrArg (eval 0) eq
  simp only [f,eval_sub,eval_mul,eval_C,g0,h0,mul_zero,sub_zero] at z
  rw [←z,map_zero] at eq
  have val := congrArg (eval 1) eq
  simp only [f,eval_sub,eval_mul,eval_C,g1,h1,mul_one,eval_zero] at val
  have unitK : k=1 := by linarith
  dsimp [f] at eq; rw [unitK,map_one,one_mul,sub_eq_zero] at eq; exact eq.symm

end MathlibExt.Probability.ThreeArmCompoundCore
