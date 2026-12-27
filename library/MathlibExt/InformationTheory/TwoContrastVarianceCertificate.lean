/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Two-contrast variance identity.**
Let $p$ be nonnegative weights on a finite type, and let $u,v$ satisfy
$\sum_i p_i u_i=\sum_i p_i v_i=0$. Write $\mu=\sum_i p_i f_i$, $A=\sum_i p_i u_i^2$,
$B=\sum_i p_i u_i v_i$, $C=\sum_i p_i v_i^2$, $d=\sum_i p_i(1+u_i)f_i-\mu$,
$e=\sum_i p_i(1+v_i)f_i-\mu$, $\Delta=AC-B^2$, $s=(Cd-Be)/\Delta$, $t=(Ae-Bd)/\Delta$,
$V=\sum_i p_i(f_i-\mu)^2$ and $L=(Cd^2-2Bde+Ae^2)/\Delta$. If $\Delta>0$, then
$V=L+\sum_i p_i(f_i-\mu-su_i-tv_i)^2$ and $L\le V$, and $V=L$ if and only if
$f_i-\mu=su_i+tv_i$ for every $i$ with $p_i>0$. Here $d$ and $e$ are the changes in the
$p$-weighted sum of $f$ when each weight $p_i$ is replaced by $p_i(1+u_i)$ or $p_i(1+v_i)$,
and $V$ is the variance of $f$ under $p$ when the weights sum to $1$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §29.1.1, Theorem 29.1, pp. 575–576, uses an alternative law to bound
variance. The simultaneous two-contrast certificate and its equality case are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_contrast_variance_certificate {X : Type*} [Fintype X] (p f u v : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hu : ∑ i, p i * u i = 0) (hv : ∑ i, p i * v i = 0) :
    let μ := ∑ i, p i*f i
    let A := ∑ i, p i*(u i)^2
    let B := ∑ i, p i*(u i*v i)
    let C := ∑ i, p i*(v i)^2
    let d := (∑ i, p i*((1+u i)*f i))-μ
    let e := (∑ i, p i*((1+v i)*f i))-μ
    let Δ := A*C-B^2
    let s := (C*d-B*e)/Δ
    let t := (A*e-B*d)/Δ
    let V := ∑ i, p i*(f i-μ)^2
    let L := (C*d^2-2*B*d*e+A*e^2)/Δ
    0 < Δ → V = L + (∑ i, p i*(f i-μ-s*u i-t*v i)^2) ∧ L ≤ V ∧
      (V = L ↔ ∀ i, 0 < p i → f i-μ = s*u i+t*v i) := by
  intro μ A B C d e Δ s t V L pos
  have cov (z : X → ℝ) (hz : ∑ i, p i*z i = 0) :
      (∑ i, p i*((f i-μ)*z i)) = (∑ i, p i*((1+z i)*f i))-μ := by
    have atom i : p i*((1+z i)*f i) = p i*f i+p i*((f i-μ)*z i)+μ*(p i*z i) := by ring
    simp_rw [atom]; rw [sum_add_distrib,sum_add_distrib,←mul_sum,hz,mul_zero]; dsimp only [μ]; ring
  have ort₁ : s*A+t*B=d := by dsimp only [s,t]; field_simp [pos.ne']; dsimp only [Δ]; ring
  have ort₂ : s*B+t*C=e := by dsimp only [s,t]; field_simp [pos.ne']; dsimp only [Δ]; ring
  have val : s*d+t*e=L := by dsimp only [s,t,L]; ring
  let err := fun i => f i-μ-s*u i-t*v i
  have atom i : p i*(err i)^2 = p i*(f i-μ)^2 - (2*s)*(p i*((f i-μ)*u i)) -
      (2*t)*(p i*((f i-μ)*v i)) + s^2*(p i*(u i)^2) + (2*s*t)*(p i*(u i*v i)) +
      t^2*(p i*(v i)^2) := by dsimp only [err]; ring
  have eq : V = L+∑ i,p i*(err i)^2 := by
    simp_rw [atom]; simp only [sum_add_distrib,sum_sub_distrib,←mul_sum]; rw [cov u hu,cov v hv]
    change V = L+(V-2*s*d-2*t*e+s^2*A+2*s*t*B+t^2*C)
    linear_combination -s*ort₁-t*ort₂+val
  have nn i : 0 ≤ p i*(err i)^2 := mul_nonneg (hp i) (sq_nonneg _)
  refine ⟨eq,by linarith only [eq,sum_nonneg (s:=univ) (fun i _ => nn i)],⟨?_,?_⟩⟩
  · intro h i pi
    have z : ∑ i,p i*(err i)^2 = 0 := by linarith only [eq,h]
    have zi := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp z i (mem_univ _)
    have root := sq_eq_zero_iff.mp ((mul_eq_zero.mp zi).resolve_left pi.ne')
    dsimp only [err] at root; linarith only [root]
  · intro h; rw [eq]; apply add_eq_left.mpr; apply sum_eq_zero; intro i _
    rcases (hp i).eq_or_lt with z|pi
    · simp [←z]
    · have zi : err i=0 := by dsimp only [err]; linarith only [h i pi]
      simp [zi]

end InformationTheory
