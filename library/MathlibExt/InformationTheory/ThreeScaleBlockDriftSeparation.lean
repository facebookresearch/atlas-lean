/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Three scales of adjacent-block differences separate drift and two kinds of noise.**
Take a deterministic linear trend, centred independent random-walk increments of common
finite variance $b$ and centred independent reading errors of common finite variance $c$,
independent of the entire increment sequence. Subtract the mean of a block of $m$ readings
from the mean of the following
block of the same length. A random-walk increment enters this difference with a triangular
weight, while the squared reading coefficients sum to $2/m$. Multiplying the mean squared
difference by $m$ gives a cubic with no linear term. Its values at lengths one, two and
three uniquely determine the squared drift, increment variance and reading variance,
and so predict the mean squared difference at every positive block length. Nonnegative inverse
coefficients are necessary and sufficient for the three observations to fit the model.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear observations and squared risk).
Proved here: the triangular-weight law and three-scale variance-component inverse.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_scale_block_drift_separation :
    let W := fun (a b c : ℝ) (m : ℕ) => a*(m:ℝ)^2+2*c/m+
      b*((∑ j ∈ range m,((j+1:ℝ)/m)^2)+∑ j ∈ range m,((j:ℝ)/m)^2)
    let scaled := fun a b c (m : ℕ) => (m:ℝ)*W a b c m
    (∀ (e : ℕ → ℝ) (m : ℕ),
      (∑ j ∈ range m,((∑ i ∈ range (m+j),e i)-∑ i ∈ range j,e i))=
        (∑ i ∈ range m,((i:ℝ)+1)*e i)+∑ i ∈ range m,((m:ℝ)-1-i)*e (m+i)) ∧
    (∀ (a b c : ℝ) (m : ℕ),0<m → scaled a b c m=
      a*(m:ℝ)^3+(2*b/3)*(m:ℝ)^2+(2*c+b/3)) ∧
    ∀ x y z : ℝ,let A := (3*z-8*y+5*x)/22; let B := (y-x-7*A)/2
      let C := (x-A-B)/2
      (∀ a b c : ℝ,scaled a b c 1=x ∧ scaled a b c 2=y ∧ scaled a b c 3=z ↔
        a=A ∧ b=B ∧ c=C) ∧
      ((∃ a b c : ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ scaled a b c 1=x ∧ scaled a b c 2=y ∧
          scaled a b c 3=z) ↔ 0≤A ∧ 0≤B ∧ 0≤C) := by
  intro W scaled
  have tower (m : ℕ) : (∑ j ∈ range m,((j+1:ℝ)^2+(j:ℝ)^2))=m*(2*(m:ℝ)^2+1)/3 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; push_cast; ring
  have law (a b c : ℝ) (m : ℕ) (pos : 0<m) : scaled a b c m=
      a*(m:ℝ)^3+(2*b/3)*(m:ℝ)^2+(2*c+b/3) := by
    have mp : 0<(m:ℝ) := by exact_mod_cast pos
    dsimp only [scaled,W]; simp_rw [div_pow,←sum_div]; rw [←add_div,←sum_add_distrib,tower]
    field_simp; ring
  have tri (e : ℕ → ℝ) (m : ℕ) : (∑ j ∈ range m,∑ i ∈ range j,e i)=
      ∑ i ∈ range m,((m:ℝ)-1-i)*e i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,sum_range_succ (f:=fun i : ℕ => ((m+1:ℕ)-1-(i:ℝ))*e i)]
      push_cast; rw [←sum_add_distrib]; simp only [add_sub_cancel_right,sub_self,zero_mul,add_zero]
      apply sum_congr rfl; intro i _; ring
  refine ⟨?_,law,?_⟩
  · intro e m
    simp_rw [sum_range_add,sum_sub_distrib,sum_add_distrib,tri]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_sum]
    rw [show (∑ i ∈ range m,(m:ℝ)*e i)+(∑ i ∈ range m,((m:ℝ)-1-i)*e (m+i))-
        (∑ i ∈ range m,((m:ℝ)-1-i)*e i)=(∑ i ∈ range m,(m:ℝ)*e i)-
        (∑ i ∈ range m,((m:ℝ)-1-i)*e i)+(∑ i ∈ range m,((m:ℝ)-1-i)*e (m+i)) by ring]
    rw [←sum_sub_distrib]; congr 1; apply sum_congr rfl; intro i _; ring
  · intro x y z A B C
    have inverse a b c : scaled a b c 1=x ∧ scaled a b c 2=y ∧ scaled a b c 3=z ↔
        a=A ∧ b=B ∧ c=C := by
      rw [law _ _ _ 1 (by decide),law _ _ _ 2 (by decide),law _ _ _ 3 (by decide)]
      dsimp only [A,B,C]; push_cast; constructor
      · rintro ⟨e,f,g⟩; exact ⟨by linarith only [e,f,g],by linarith only [e,f,g],
          by linarith only [e,f,g]⟩
      · rintro ⟨rfl,rfl,rfl⟩; exact ⟨by ring,by ring,by ring⟩
    refine ⟨inverse,⟨?_,?_⟩⟩
    · rintro ⟨a,b,c,aa,bb,cc,fit⟩; obtain ⟨rfl,rfl,rfl⟩ := (inverse _ _ _).mp fit
      exact ⟨aa,bb,cc⟩
    · rintro ⟨aa,bb,cc⟩; exact ⟨A,B,C,aa,bb,cc,(inverse _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩

end InformationTheory
