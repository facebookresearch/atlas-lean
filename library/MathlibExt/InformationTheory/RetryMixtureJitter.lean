/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Jitter from choosing a retry mode once versus redrawing it on every attempt.**
Take a finite law $w$ with $w_i>0$ on modes $i$ of success probability $0<p_i\le1$. Given
the chosen mode, every trial draws a fresh independent pair of cost and success, also when
the mode is committed. The cost has finite first and second moments $c_i,d_i$, and $u_i$ is
the expected cost times the failure indicator, not conditioned on failure. Redraw a mode
with law $w$ at each independent attempt, or commit at the start with masses proportional
to $w_i p_i$. The two completion times have the same mean. Their variance difference,
committed minus redrawn, is twice the success-weighted covariance between $c_i/p_i$ and
$u_i/p_i$. When these quantities are ordered alike, redrawing reduces jitter strictly
unless every pair of used modes agrees in at least one of the two ratios.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.30, p. 468 (retrying failed transmissions).
Proved here: the matched-mean comparison, exact variance difference and tie criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem retry_mixture_jitter {I : Type*} [Fintype I] (w p c d u : I → ℝ)
    (hw : ∀ i, 0 < w i) (hp : ∀ i, p i ∈ Set.Ioc 0 1) (law : ∑ i, w i = 1) :
    let P := ∑ i,w i*p i
    let a := fun i => w i*p i/P
    let m := fun i => c i/p i
    let f := fun i => u i/p i
    let s := fun i => (d i+2*u i*m i)/p i
    let M := (∑ i,w i*c i)/P
    let C := (∑ i,a i*s i)-M^2
    ∀ V : ℝ,V=(∑ i,w i*d i)+2*(∑ i,w i*u i)*M+(1-P)*V →
      (∑ i,a i)=1 ∧ (∑ i,a i*m i)=M ∧
      C-(V-M^2)=(∑ i,∑ j,a i*a j*((m i-m j)*(f i-f j))) ∧
      ((∀ i j,0≤(m i-m j)*(f i-f j)) → V-M^2≤C ∧
        (C=V-M^2 ↔ ∀ i j,m i=m j ∨ f i=f j)) := by
  intro P a m f s M C V next
  have inhabited : (univ : Finset I).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at law; norm_num at law
  have pos : 0<P := sum_pos (fun i _ => mul_pos (hw i) (hp i).1) inhabited
  have ap i : 0<a i := div_pos (mul_pos (hw i) (hp i).1) pos
  have mass : (∑ i,a i)=1 := by dsimp only [a]; rw [←sum_div]; exact div_self pos.ne'
  have weighted (z : I → ℝ) : (∑ i,a i*(z i/p i))=(∑ i,w i*z i)/P := by
    rw [sum_div]; apply sum_congr rfl; intro i _; dsimp only [a]; field_simp [(hp i).1.ne',pos.ne']
  have mu : (∑ i,a i*m i)=M := weighted c
  let b := ∑ i,a i*f i
  let h := ∑ i,a i*(m i*f i)
  have cov : (∑ i,∑ j,a i*a j*((m i-m j)*(f i-f j)))=2*(h-M*b) := by
    have cell i j : a i*a j*((m i-m j)*(f i-f j))=
        (a i*(m i*f i))*a j-(a i*m i)*(a j*f j)-(a i*f i)*(a j*m j)+a i*(a j*(m j*f j)) := by
      ring
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,←mul_sum,mass,mul_one,mu]
    simp_rw [←sum_mul,mass,one_mul,mu]; dsimp only [h,b]; ring
  have fixed : (∑ i,a i*s i)=(∑ i,w i*d i)/P+2*h := by
    rw [←weighted d]; dsimp only [h]; rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _
    dsimp only [s,f]; field_simp [(hp i).1.ne']
  have redraw : V=(∑ i,w i*d i)/P+2*M*b := by
    dsimp only [b,f]; rw [weighted u]; field_simp [pos.ne']; linarith only [next]
  have id : C-(V-M^2)=(∑ i,∑ j,a i*a j*((m i-m j)*(f i-f j))) := by
    rw [cov,redraw]; dsimp only [C]; rw [fixed]; ring
  refine ⟨mass,mu,id,?_⟩; intro same
  let l := fun i j => a i*a j*((m i-m j)*(f i-f j))
  have nn i j : 0≤l i j := mul_nonneg (mul_pos (ap i) (ap j)).le (same i j)
  have row i := sum_nonneg (s:=univ) fun j _ => nn i j
  change C-(V-M^2)=(∑ i,∑ j,l i j) at id
  refine ⟨sub_nonneg.mp (id ▸ sum_nonneg fun i _ => row i),?_⟩
  rw [←sub_eq_zero,id,sum_eq_zero_iff_of_nonneg (fun i _ => row i)]; constructor
  · intro zero i j
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp (zero i (mem_univ _)) j
      (mem_univ _)
    have pair := (mul_eq_zero.mp z).resolve_left (mul_pos (ap i) (ap j)).ne'
    exact (mul_eq_zero.mp pair).imp sub_eq_zero.mp sub_eq_zero.mp
  · intro tie i _; apply sum_eq_zero; intro j _; dsimp only [l]
    rcases tie i j with e|e <;> simp [e]

end InformationTheory
