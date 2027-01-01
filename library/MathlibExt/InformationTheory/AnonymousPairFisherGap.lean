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

/-- **Fisher information lost by forgetting which sample came from which law.**
Draw independently from positive finite laws $p$ and $q$, with local scores $s$ and $t$.
After a hidden swap with a fresh fair coin independent of the draws, the deficit in directional
Fisher information is half the sum of the pairwise squared differences of $s-t$, weighted by the
parallel sums of the two ordered-pair masses. There is no loss exactly when $s_i-t_i$ is constant
across symbols. The formula applies to the score quadratic forms without assuming the scores are
centered.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.46, pp. 184–185 (data processing for Fisher information).
Proved here: the hidden-swap deficit and its equality criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem anonymous_pair_fisher_gap {I : Type*} [Fintype I] (p q s t : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    let w := fun i j => p i*q j
    let u := fun i j => s i+t j
    let A := ∑ i,∑ j,w i j*(u i j)^2
    let B := ∑ i,∑ j,(w i j*u i j+w j i*u j i)^2/(2*(w i j+w j i))
    let d := fun i j => (w i j*w j i)/(w i j+w j i)*((s i-t i)-(s j-t j))^2
    A-B=(∑ i,∑ j,d i j)/2 ∧ B≤A ∧ (B=A ↔ ∀ i j,s i-t i=s j-t j) := by
  intro w u A B d
  have wp i j : 0<w i j := mul_pos (hp i) (hq j)
  have flip : (∑ i,∑ j,w j i*(u j i)^2)=A := by rw [sum_comm]
  have cell i j : w i j*(u i j)^2+w j i*(u j i)^2-
      2*((w i j*u i j+w j i*u j i)^2/(2*(w i j+w j i)))=d i j := by
    dsimp only [d,u]; field_simp [(add_pos (wp i j) (wp j i)).ne']; ring
  have total := sum_congr (rfl : (univ : Finset I)=univ) fun i _ =>
    sum_congr (rfl : (univ : Finset I)=univ) fun j _ => cell i j
  simp_rw [sum_sub_distrib,sum_add_distrib,←mul_sum] at total
  rw [flip] at total; change A+A-2*B=_ at total
  have nn i j : 0≤d i j := mul_nonneg (div_pos (mul_pos (wp i j) (wp j i))
    (add_pos (wp i j) (wp j i))).le (sq_nonneg _)
  have non := sum_nonneg (s:=univ) fun i _ => sum_nonneg (s:=univ) fun j _ => nn i j
  refine ⟨by linarith only [total],by linarith only [total,non],⟨?_,?_⟩⟩
  · intro h i j; have zero : (∑ i,∑ j,d i j)=0 := by linarith only [total,h]
    have row := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nn i j)).mp
      zero i (mem_univ _)
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp row j (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left
      (div_pos (mul_pos (wp i j) (wp j i)) (add_pos (wp i j) (wp j i))).ne'))
  · intro h; have z i j : d i j=0 := by simp [d,h i j]
    simp only [z,sum_const_zero] at total; linarith only [total]

end InformationTheory
