/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory

private theorem powerMoment (n j : ℕ) :
    (∫ x in (0:ℝ)..1,(n+1:ℝ)*x^n*x^j)=(n+1:ℝ)/(n+j+1:ℝ) := by
  simp_rw [mul_assoc,←pow_add]; rw [intervalIntegral.integral_const_mul,integral_pow]
  simp; ring

/-- **The exact variance price of using the top spacing to debias a uniform endpoint.**
For $N\ge2$ iid uniforms on $[0,\theta]$ with $\theta>0$, use the standard order-statistic
representation:
the maximum divided by $\theta$ and the second-largest divided by the maximum are independent
with respective densities $Nu^{N-1}$ and $(N-1)v^{N-2}$ on $[0,1]$. Write $M$ for the
maximum and $G$ for the gap to its runner-up. A linear estimate $cM+dG$ is unbiased exactly
when $Nc+d=N+1$. Its normalized squared risk then exceeds that of $(1+1/N)M$ by
$d^2(N-1)/(N(N+1)(N+2))$. The usual delete-one jackknife has normalized bias
$-1/(N(N+1))$, whereas adding a whole top spacing is unbiased but strictly less precise.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178 (sufficient maximum for a uniform endpoint).
Proved here: risk penalty for using the runner-up and the residual bias of the jackknife.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem endpoint_top_spacing_penalty (n : ℕ) :
    let N : ℝ := n+2
    let E := fun (f : ℝ → ℝ → ℝ) => ∫ x in (0:ℝ)..1,N*x^(n+1)*
      (∫ y in (0:ℝ)..1,(N-1)*y^n*f x y)
    let T := fun (c d x y : ℝ) => x*(c+d*(1-y))
    let Q := fun c d => E (fun x y => (T c d x y-1)^2)
    (∀ c d : ℝ,E (T c d)=(N*c+d)/(N+1)) ∧
      (∀ c d : ℝ,E (T c d)=1 ↔ N*c+d=N+1) ∧
      (∀ c d : ℝ,E (T c d)=1 → Q c d=1/(N*(N+2))+d^2*(N-1)/(N*(N+1)*(N+2)) ∧
        (Q c d=Q ((N+1)/N) 0 ↔ d=0)) ∧
      E (T 1 ((N-1)/N))-1= -1/(N*(N+1)) ∧ E (T 1 1)=1 ∧ Q ((N+1)/N) 0<Q 1 1 := by
  intro N E T Q
  have zp : 0<N := by dsimp [N]; positivity
  have vp : 0<N-1 := by dsimp [N]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have quad (m : ℕ) (a b c : ℝ) : (∫ x in (0:ℝ)..1,(m+1:ℝ)*x^m*(a+b*x+c*x^2))=
        a+b*(m+1)/(m+2)+c*(m+1)/(m+3) := by
    have row x : (m+1:ℝ)*x^m*(a+b*x+c*x^2)=a*((m+1:ℝ)*x^m*x^0)+
        b*((m+1:ℝ)*x^m*x^1)+c*((m+1:ℝ)*x^m*x^2) := by ring
    simp_rw [row]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp_rw [intervalIntegral.integral_const_mul,powerMoment]; field_simp; ring
  have outer (a b c : ℝ) : (∫ x in (0:ℝ)..1,N*x^(n+1)*(a+b*x+c*x^2))=
      a+b*N/(N+1)+c*N/(N+2) := by
    have e := quad (n+1) a b c; push_cast at e
    convert e using 1 <;> first
      | apply intervalIntegral.integral_congr; intro x _; dsimp [N]; ring
      | dsimp [N]; ring
  have inner (a b c : ℝ) : (∫ y in (0:ℝ)..1,(N-1)*y^n*(a+b*y+c*y^2))=
      a+b*(N-1)/N+c*(N-1)/(N+1) := by
    convert quad n a b c using 1 <;> first
      | apply intervalIntegral.integral_congr; intro x _; dsimp [N]; ring
      | dsimp [N]; ring
  have mean c d : E (T c d)=(N*c+d)/(N+1) := by
    have row x y : T c d x y=x*(c+d)+(-x*d)*y+0*y^2 := by dsimp only [T]; ring
    dsimp only [E]; simp_rw [row,inner]; have pt x : x*(c+d)+ -x*d*(N-1)/N+0*(N-1)/(N+1)=
        0+((c+d)-d*(N-1)/N)*x+0*x^2 := by ring
    simp_rw [pt]; rw [outer]; field_simp; ring
  have eq c d : E (T c d)=1 ↔ N*c+d=N+1 := by rw [mean,div_eq_one_iff_eq (by positivity)]
  have risk c d (h : E (T c d)=1) : Q c d=1/(N*(N+2))+d^2*(N-1)/(N*(N+1)*(N+2)) := by
    have row x y : (T c d x y-1)^2=((c+d)*x-1)^2+(-2*d*x*((c+d)*x-1))*y+(d*x)^2*y^2 := by
      dsimp [T]; ring
    dsimp only [Q,E]; simp_rw [row,inner]; let B := -2*(c+d)+2*d*(N-1)/N
    let C := (c+d)^2-2*d*(c+d)*(N-1)/N+d^2*(N-1)/(N+1)
    have pt x : ((c+d)*x-1)^2+ -2*d*x*((c+d)*x-1)*(N-1)/N+(d*x)^2*(N-1)/(N+1)=
        1+B*x+C*x^2 := by dsimp only [B,C]; ring
    simp_rw [pt]; rw [outer]
    have val : c=(N+1-d)/N := (eq_div_iff zp.ne').mpr (by linarith only [(eq c d).mp h])
    dsimp only [B,C]; rw [val]; field_simp; ring
  have opt := risk ((N+1)/N) 0 ((eq _ _).mpr (by field_simp; ring))
  simp only [zero_pow (by decide : 2≠0),zero_mul,zero_div,add_zero] at opt
  have whole : E (T 1 1)=1 := (eq _ _).mpr (by ring)
  refine ⟨mean,eq,?_,by rw [mean]; field_simp; ring,whole,?_⟩
  · intro c d h; refine ⟨risk _ _ h,?_⟩; rw [risk _ _ h,opt]
    simp [vp.ne',zp.ne',show N+1≠0 by positivity,show N+2≠0 by positivity]
  · rw [risk _ _ whole,opt]; have p : 0<1^2*(N-1)/(N*(N+1)*(N+2)) := by positivity
    linarith only [p]

end InformationTheory
