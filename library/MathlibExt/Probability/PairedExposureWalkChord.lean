/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Two independently calibrated lag mixtures on one walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan advances a walk by its transition matrix. The two pooled
horizons and the unknown one-step operator are introduced here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedExposureWalkChord
open Matrix

/-- **Endpoint table at a hidden one- or two-tick lag.** Choose the lag independently of the
walk, taking two ticks with probability $r$ and one tick otherwise. The same finite-state
kernel is used throughout. The formula extends to arbitrary real
matrices and mixing parameters, without stochasticity assumptions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan advances a finite walk by matrix multiplication. The time
mixture and calibration of two exposures are considered here. -/
noncomputable def endpoint {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (r : ℝ) :=
  P+r • (P^2-P)

/-- **Two blind mixtures constrain the kernel to a polynomially obstructed chord.**
On a finite state set the reference exposures have distinct two-tick weights.
The reference one-step and two-step operators differ. In every matching fit
the rival kernel lies on their line, and its own two-step change is a nonzero
multiple of the reference change. The displayed quadratic condition on the
slide parameter and the two affine relations on the exposure weights are also
sufficient. If the three displayed matrix directions are independent, both
rates and the entire kernel are unique. A positive stochastic two-state example
has different interior exposure weights and different kernels with equal data.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan uses powers of a transition operator. Blind calibration
of two separate mixtures and its failure for two-state walks are derived here. -/
theorem fits {I : Type*} [Fintype I] [DecidableEq I] (P Q : Matrix I I ℝ) (r s R S : ℝ)
    (sep : r ≠ s) (live : P ^ 2 - P ≠ 0) :
    let D := P^2-P; let E := P*D+D*P-D
    let obs := endpoint P r=endpoint Q R ∧ endpoint P s=endpoint Q S
    let nonsing := ∀ a b c : ℝ,a • D+b • E+c • (D^2)=0 → a=0 ∧ b=0 ∧ c=0
    (obs ↔ ∃ k u : ℝ,u≠0 ∧ Q=P+k • D ∧ r=k+R*u ∧ s=k+S*u ∧
      (1-u) • D+k • E+k^2 • (D^2)=0) ∧ (nonsing → (obs ↔ P=Q ∧ r=R ∧ s=S)) ∧
      (let K : ℝ → Matrix Bool Bool ℝ := fun x i j ↦ if i=j then 1-x else x
       K (1/4)≠K (3/10) ∧ endpoint (K (1/4)) (3/5)=endpoint (K (3/10)) (5/24) ∧
         endpoint (K (1/4)) (4/5)=endpoint (K (3/10)) (5/12)) := by
  classical
  intro D E obs nonsing
  let C := Q^2-Q
  have point (A : Matrix I I ℝ) (h : A≠0) : ∃ i j,A i j≠0 := by
    by_contra! all; apply h; ext i j; exact all i j
  have expan (k : ℝ) (q : Q=P+k • D) : C=D+k • E+k^2 • (D^2) := by
    dsimp only [C,E]; rw [q]
    simp only [pow_two,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_sub,smul_add]
    dsimp only [D]; simp only [pow_two]; abel
  have charac : obs ↔ ∃ k u : ℝ,u≠0 ∧ Q=P+k • D ∧ r=k+R*u ∧ s=k+S*u ∧
      (1-u) • D+k • E+k^2 • (D^2)=0 := by
    constructor
    · rintro ⟨a,b⟩; change P+r • D=Q+R • C at a; change P+s • D=Q+S • C at b
      have chord : (r-s) • D=(R-S) • C := by
        ext i j; have x := congrFun (congrFun a i) j; have y := congrFun (congrFun b i) j
        change P i j+r*D i j=Q i j+R*C i j at x; change P i j+s*D i j=Q i j+S*C i j at y
        change (r-s)*D i j=(R-S)*C i j; linear_combination x-y
      have ne : R-S≠0 := by
        intro z; rw [z,zero_smul] at chord
        exact live ((smul_eq_zero.mp chord).resolve_left (sub_ne_zero.mpr sep))
      let u := (r-s)/(R-S); have un : u≠0 := div_ne_zero (sub_ne_zero.mpr sep) ne
      have step : C=u • D := by
        dsimp only [u]; rw [div_eq_inv_mul,←smul_smul,chord,smul_smul,inv_mul_cancel₀ ne,one_smul]
      let k := r-R*u
      have q : Q=P+k • D := by
        rw [step,smul_smul] at a; ext i j; have x := congrFun (congrFun a i) j
        change P i j+r*D i j=Q i j+R*u*D i j at x
        change Q i j=P i j+(r-R*u)*D i j; linear_combination -x
      have f := expan k q; rw [step] at f
      refine ⟨k,u,un,q,by dsimp only [k]; ring,?_,?_⟩
      · dsimp only [k,u]; field_simp; ring
      · ext i j; have x := congrFun (congrFun f i) j
        change u*D i j=D i j+k*E i j+k^2*(D^2) i j at x
        change (1-u)*D i j+k*E i j+k^2*(D^2) i j=0; linear_combination -x
    · rintro ⟨k,u,_,q,rs,ss,z⟩; have c := expan k q
      have step : C=u • D := by
        ext i j; have x := congrFun (congrFun c i) j; have y := congrFun (congrFun z i) j
        change C i j=D i j+k*E i j+k^2*(D^2) i j at x
        change (1-u)*D i j+k*E i j+k^2*(D^2) i j=0 at y
        change C i j=u*D i j; linear_combination x+y
      change P+r • D=Q+R • C ∧ P+s • D=Q+S • C
      rw [step,q,rs,ss,add_smul,add_smul,smul_smul,smul_smul]
      constructor <;> abel
  refine ⟨charac,?_,?_⟩
  · intro rigid; refine ⟨?_,by rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩; intro o
    obtain ⟨k,u,_,q,rs,ss,z⟩ := charac.mp o; obtain ⟨one,zero,_⟩ := rigid _ _ _ z
    have eq := sub_eq_zero.mp one; rw [←eq,zero] at rs ss; rw [zero,zero_smul,add_zero] at q
    exact ⟨q.symm,by simpa using rs,by simpa using ss⟩
  · intro K; refine ⟨?_,?_,?_⟩
    · intro eq; have e := congrArg (fun M : Matrix Bool Bool ℝ ↦ M false false) eq
      norm_num [K] at e
    all_goals
      have entry x t i j : (endpoint (K x) t) i j=K x i j+t*((∑ l,K x i l*K x l j)-K x i j) := by
        simp [endpoint,pow_two,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply]
      ext i j; simp only [entry]; cases i <;> cases j <;> norm_num [K,Fintype.sum_bool]

end MathlibExt.Probability.PairedExposureWalkChord
