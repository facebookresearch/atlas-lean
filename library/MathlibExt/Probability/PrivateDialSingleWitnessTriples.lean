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
# Private calibration in duplicated-port singleton tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan studies neighbors incident to exactly one edge from a set.
The independent gated ports, duplicated labels and private measuring apparatus are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PrivateDialSingleWitnessTriples
open Finset

/-- **Singleton trace with one donor occupying two independent gated ports.**
For positive $x,y,d$ and a dose $t$ with $dtx,dty\in[0,1]$, take three mutually
independent ports. At dose $t$ the activation probabilities are $dtx,dtx,dty$. The trace is
$f+gP$, where $P$ is the probability of exactly one active port and $f$ and $g$ are the offset and
the gain of a private detector. The expression extends polynomially beyond physical doses; one can
take a sufficiently small common unit so that the four sampled doses are physical. Write
$u=dx,z=y/x$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan considers unique neighbors at a selected set of left
vertices. These three independent gates and the separately calibrated instruments are defined
here. -/
noncomputable def trace (x y d g f t : ℝ) :=
  let u := d*x; let z := y/x
  f+g*(u*(2+z)*t-2*u^2*(1+2*z)*t^2+3*u^3*z*t^3)

private theorem coeff (x y d g f X Y D G F : ℝ)
    (obs : ∀ t ∈ [(0 : ℝ), 1, 2, 3], trace x y d g f t = trace X Y D G F t) :
    let u := d*x; let v := D*X; let z := y/x; let Z := Y/X
    f=F ∧ g*u*(2+z)=G*v*(2+Z) ∧ g*u^2*(1+2*z)=G*v^2*(1+2*Z) ∧ g*u^3*z=G*v^3*Z := by
  intro u v z Z; have a := obs 0 (by simp); have b := obs 1 (by simp)
  have c := obs 2 (by simp); have e := obs 3 (by simp)
  dsimp only [trace] at a b c e; dsimp only [u,v,z,Z]; refine ⟨?_,?_,?_,?_⟩
  · linear_combination a
  · linear_combination (-11*a+18*b-9*c+2*e)/6
  · linear_combination (-2*a+5*b-4*c+e)/4
  · linear_combination (-a+3*b-3*c+e)/18

private theorem alt (u v z Z g G : ℝ) (pu : 0 < u) (pv : 0 < v) (pg : 0 < g) (pG : 0 < G)
    (pz : 0 < z) (pZ : 0 < Z) (a : g * u * (2 + z) = G * v * (2 + Z))
    (b : g * u ^ 2 * (1 + 2 * z) = G * v ^ 2 * (1 + 2 * Z))
    (c : g * u ^ 3 * z = G * v ^ 3 * Z) : z = Z ∨ z + Z + 2 = 4 * z * Z := by
  have ratio (s w b : ℝ) (hs : 0<s) (hw : 0<w) (hb : 0<b) :
      (s*w*(2+b))*(s*w^3*b)/(s*w^2*(1+2*b))^2=b*(2+b)/(1+2*b)^2 := by field_simp
  have e := ratio g u z pg pu pz; rw [a,b,c,ratio G v Z pG pv pZ] at e
  field_simp at e; have zero : (z-Z)*(z+Z+2-4*z*Z)=0 := by linear_combination -e
  exact (mul_eq_zero.mp zero).imp sub_eq_zero.mp sub_eq_zero.mp

/-- **Reversing the duplicated port undoes the fold of a privately measured cubic.**
The donor bank is finite. Every ordered pair has its own positive dose and detector gains and its
own offset. The four exact trace values at doses 0, 1, 2 and 3 at every ordered pair identify both
a positive normalized donor bank and all its calibration parameters. No unequal-donor hypothesis
is needed: at equal rates the folded shape is attained only at the equality point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan studies the incidence of single witnesses. This
reciprocal-panel inverse concerns independent activations, not a graph expansion bound. -/
theorem recover {I : Type*} [Fintype I] (o : I) (x X : I → ℝ) (d D g G f F : I → I → ℝ)
    (live : ∀ i, 0 < x i ∧ 0 < X i)
    (gain : ∀ i j, 0 < d i j ∧ 0 < D i j ∧ 0 < g i j ∧ 0 < G i j)
    (unit : (∑ i, x i) = 1 ∧ (∑ i, X i) = 1) :
    (∀ i j,∀ t∈[(0:ℝ),1,2,3],trace (x i) (x j) (d i j) (g i j) (f i j) t=
      trace (X i) (X j) (D i j) (G i j) (F i j) t) ↔ x=X ∧ d=D ∧ g=G ∧ f=F := by
  classical
  constructor
  · intro obs; have C i j := coeff _ _ _ _ _ _ _ _ _ _ (obs i j)
    have either i j := alt _ _ _ _ _ _ (mul_pos (gain i j).1 (live i).1)
      (mul_pos (gain i j).2.1 (live i).2)
      (gain i j).2.2.1 (gain i j).2.2.2 (div_pos (live j).1 (live i).1)
      (div_pos (live j).2 (live i).2)
      (C i j).2.1 (C i j).2.2.1 (C i j).2.2.2
    have ratio i j : x j/x i=X j/X i := by
      rcases either i j with e|a
      · exact e
      · rcases either j i with e|b
        · exact (div_eq_div_iff (live i).1.ne' (live i).2.ne').mpr (by
            have h := (div_eq_div_iff (live j).1.ne' (live j).2.ne').mp e; linear_combination -h)
        · let z := x j/x i; let Z := X j/X i; change z+Z+2=4*z*Z at a
          have pz : 0<z := div_pos (live j).1 (live i).1
          have pZ : 0<Z := div_pos (live j).2 (live i).2
          have h : 1/z+1/Z+2=4*(1/z)*(1/Z) := by simpa [z,Z,div_div_eq_mul_div] using b
          field_simp at h; have prod : z*Z=1 := by linarith only [a,h]
          change z=Z
          nlinarith only [a,prod,h,sq_nonneg (z-Z),sq_nonneg (z-1),sq_nonneg (Z-1),
            show (z+Z)^2=4 by rw [show z+Z=2 by linarith only [a,prod]]; norm_num]
    have scaled i : x i=(x o/X o)*X i := by
      have e := ratio o i; field_simp [(live o).1.ne',(live o).2.ne'] at e ⊢
      linear_combination e
    have eq := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ scaled i)
    rw [←mul_sum,unit.1,unit.2,mul_one] at eq
    have laws : x=X := funext fun i ↦ by simpa [←eq] using scaled i
    subst X; have pair i j : d i j=D i j ∧ g i j=G i j := by
      let u := d i j*x i; let v := D i j*x i; let z := x j/x i
      have pz : 0<z := div_pos (live j).1 (live i).1
      have a := (C i j).2.1; have b := (C i j).2.2.1
      have l : g i j*u=G i j*v := mul_right_cancel₀ (by positivity : 2+z≠0) a
      have k : g i j*u^2=G i j*v^2 := mul_right_cancel₀ (by positivity : 1+2*z≠0) b
      have e : u=v := by
        apply mul_left_cancel₀ (mul_pos (gain i j).2.2.2 (mul_pos (gain i j).2.1 (live i).1)).ne'
        linear_combination k-u*l
      refine ⟨mul_right_cancel₀ (live i).1.ne' e,?_⟩; rw [e] at l
      exact mul_right_cancel₀ (mul_pos (gain i j).2.1 (live i).1).ne' l
    exact ⟨rfl,funext fun i ↦ funext fun j ↦ (pair i j).1,
      funext fun i ↦ funext fun j ↦ (pair i j).2,funext fun i ↦ funext fun j ↦ (C i j).1⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; intros; rfl

end MathlibExt.Probability.PrivateDialSingleWitnessTriples
