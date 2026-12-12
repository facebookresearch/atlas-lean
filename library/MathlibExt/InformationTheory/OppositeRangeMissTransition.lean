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

/-- **Comparing reduced beta integrals for opposite range misses.**
Motivation: take $n=k+2$ independent uniform draws on $[0,1]$. Extend their range left and
right by $a,b\ge0$ times its length, respectively, and test separate fresh draws for misses
on opposite sides. In the reduced model, write $J_j=\int_0^1 x^k(1-x)^j\,dx$ and $K=n(n-1)$.
Then $M(z)=KJ_2/[2(1+z)^{n-1}]=1/[(n+1)(1+z)^{n-1}]$ for $z\ge0$, and
$T=KJ_3/[6(1+a+b)^{n-1}]=1/[(n+1)(n+2)(1+a+b)^{n-1}]$.
We have $T>M(a)M(b)$ exactly when $[(1+a)(1+b)/(1+a+b)]^{n-1}>(n+2)/(n+1)$,
with equality on one side exactly when there is equality on the other.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, poses a tail question for sums of independent
uniforms. Given the reduced beta-integral expressions $M$ and $T$ below, we evaluate them
and characterize $T>M(a)M(b)$ and equality. The reduction from the uniform sampling model
is not formalized.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem opposite_range_miss_transition (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let n := (k:ℝ)+2; let K := n*(n-1)
    let J := fun j : ℕ => ∫ x in (0:ℝ)..1,x^k*(1-x)^j
    let M := fun z : ℝ => K*J 2/(2*(1+z)^(k+1))
    let T := K*J 3/(6*(1+a+b)^(k+1)); let H := ((1+a)*(1+b)/(1+a+b))^(k+1)
    (∀ z≥0,M z=1/((n+1)*(1+z)^(k+1))) ∧ T=1/((n+1)*(n+2)*(1+a+b)^(k+1)) ∧
      T/(M a*M b)=(n+1)/(n+2)*H ∧ (M a*M b<T ↔ (n+2)/(n+1)<H) ∧
        (M a*M b=T ↔ (n+2)/(n+1)=H) := by
  intro n K J M T H
  have I (i : ℕ) : (∫ x in (0:ℝ)..1,x^(k+i))=1/((k:ℝ)+i+1) := by
    rw [integral_pow]; push_cast; simp
  have p0 : (∫ x in (0:ℝ)..1,x^k)=1/((k:ℝ)+1) := by
    simpa only [Nat.add_zero,Nat.cast_zero,add_zero] using I 0
  have int (m : ℕ) : IntervalIntegrable (fun x : ℝ => x^m) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => x^m)).intervalIntegrable _ _
  have j₂ : J 2=2/((n-1)*n*(n+1)) := by
    dsimp only [J]
    have row (x : ℝ) : x^k*(1-x)^2=x^k-2*x^(k+1)+x^(k+2) := by simp only [pow_add]; ring
    simp_rw [row]
    rw [intervalIntegral.integral_add ((int k).sub ((int (k+1)).const_mul 2)) (int _),
      intervalIntegral.integral_sub (int _) ((int _).const_mul 2),
      intervalIntegral.integral_const_mul,p0,I,I]
    dsimp only [n]; push_cast; field_simp; ring_nf; field_simp; ring
  have j₃ : J 3=6/((n-1)*n*(n+1)*(n+2)) := by
    dsimp only [J]
    have row (x : ℝ) : x^k*(1-x)^3=x^k-3*x^(k+1)+3*x^(k+2)-x^(k+3) := by
      simp only [pow_add]; ring
    simp_rw [row]
    rw [intervalIntegral.integral_sub
      (((int k).sub ((int _).const_mul 3)).add ((int _).const_mul 3)) (int _),
      intervalIntegral.integral_add ((int k).sub ((int _).const_mul 3)) ((int _ ).const_mul 3),
      intervalIntegral.integral_sub (int _) ((int _ ).const_mul 3),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,p0,I,I,I]
    dsimp only [n]; push_cast; field_simp; ring_nf; field_simp; ring
  have nn : 0<n-1 := by dsimp only [n]; have h : 0≤(k:ℝ) := Nat.cast_nonneg _; linarith only [h]
  have np : 0<n := by linarith only [nn]
  have m z (hz : 0≤z) : M z=1/((n+1)*(1+z)^(k+1)) := by dsimp only [M,K]; rw [j₂]; field_simp
  have joint : T=1/((n+1)*(n+2)*(1+a+b)^(k+1)) := by dsimp only [T,K]; rw [j₃]; field_simp
  have pos : 0<M a*M b := by rw [m a ha,m b hb]; positivity
  have ratio : T/(M a*M b)=(n+1)/(n+2)*H := by
    rw [joint,m a ha,m b hb]; dsimp only [H]; rw [div_pow,mul_pow]; field_simp
  have zz : 0<n+1 := by positivity
  have zz₂ : 0<n+2 := by positivity
  refine ⟨m,joint,ratio,?_,?_⟩
  · rw [←one_lt_div pos,ratio,div_lt_iff₀ zz]; have e : (n+1)/(n+2)*H=H*(n+1)/(n+2) := by ring
    rw [e,lt_div_iff₀ zz₂]; constructor <;> intro s <;> linarith only [s]
  · rw [eq_comm (a:=M a*M b),←div_eq_one_iff_eq pos.ne',ratio,div_eq_iff zz.ne']
    have e : (n+1)/(n+2)*H=H*(n+1)/(n+2) := by ring
    rw [e,div_eq_iff zz₂.ne']; constructor <;> intro s <;> linarith only [s]

end InformationTheory
