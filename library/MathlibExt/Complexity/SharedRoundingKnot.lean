/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **A shared rounding level hits its two-mean gain ceiling only between the supports.**
Unbiased rounding of a score $x$ to neighboring levels $l,h$ accumulates squared error
$(x-l)(h-x)$ in expectation. Insert $t$ into the unit interval for two finite cohorts of
unit-interval scores with strictly positive weights $p_i,q_j$, where $q$ sums to one.
Let $a$ be the first weighted sum $\sum_i p_i x_i$ and $b$ one minus the second weighted
mean, both positive.
Their smaller improvement is at most $ab/(a+b)$. Equality requires and suffices that
$t=a/(a+b)$, all first-cohort scores lie at or below $t$, and all second-cohort scores
lie at or above $t$. In particular a common interior knot can be best without equaling
any observed score. When $p$ also sums to one and the lower-mean cohort is named first,
the means alone cannot improve the bound: constant scores meet the support conditions.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks for identities relating the variance and
deviations of a binary reading. The two-cohort ceiling for adding one unbiased rounding level is
proved here. -/
theorem shared_rounding_knot {I J : Type*} [Fintype I] [Fintype J] (p x : I → ℝ) (q y : J → ℝ)
    (pp : ∀ i, 0 < p i) (pq : ∀ j, 0 < q j) (sy : ∑ j, q j = 1)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) :
    let a := ∑ i,p i*x i; let b := 1-∑ j,q j*y j
    let G := fun t z : ℝ => z*(1-z)-(if z≤t then z*(t-z) else (z-t)*(1-z))
    let V := fun t => min (∑ i,p i*G t (x i)) (∑ j,q j*G t (y j))
    0<a → 0<b → let c := a/(a+b); let H := a*b/(a+b)
    c∈Ioo (0:ℝ) 1 ∧ ∀ t∈Icc (0:ℝ) 1,0≤V t ∧ V t≤H ∧
      (V t=H ↔ t=c ∧ (∀ i,x i≤t) ∧ ∀ j,t≤y j) := by
  intro a b G V pa pb c H
  have pos := add_pos pa pb
  have ca : (1-c)*a=H := by dsimp only [c,H]; field_simp; ring
  have cb : c*b=H := by dsimp only [c,H]; ring
  refine ⟨⟨div_pos pa pos,(div_lt_one pos).mpr (by linarith only [pb])⟩,fun t ht => ?_⟩
  have form z : G t z=min ((1-t)*z) (t*(1-z)) := by
    dsimp only [G]; by_cases le : z≤t
    · rw [ite_eq_left le,min_eq_left (by linarith only [le])]; ring
    · rw [ite_eq_right le,min_eq_right (by linarith only [lt_of_not_ge le])]; ring
  have non z (hz : z∈Icc (0:ℝ) 1) : 0≤G t z := by
    rw [form,le_min_iff]
    exact ⟨mul_nonneg (sub_nonneg.mpr ht.2) hz.1,mul_nonneg ht.1 (sub_nonneg.mpr hz.2)⟩
  let X := ∑ i,p i*G t (x i); let Y := ∑ j,q j*G t (y j)
  have xo i : G t (x i)≤(1-t)*x i := form _ ▸ min_le_left ..
  have yo j : G t (y j)≤t*(1-y j) := form _ ▸ min_le_right ..
  have ax : (∑ i,p i*((1-t)*x i))=(1-t)*a := by
    dsimp only [a]; simp_rw [mul_left_comm (p _) (1-t),←mul_sum]
  have by' : (∑ j,q j*(t*(1-y j)))=t*b := by
    dsimp only [b]
    simp_rw [mul_left_comm (q _) t,←mul_sum,mul_sub,mul_one,sum_sub_distrib,sy]; ring
  have ex : X≤(1-t)*a := ax ▸ sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (xo i) (pp i).le)
  have ey : Y≤t*b := by' ▸ sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (yo j) (pq j).le)
  have xx : X=(1-t)*a ↔ ∀ i,x i≤t := by
    rw [←ax]; exact ⟨fun eq i => by
      have v := (sum_eq_sum_iff_of_le
        (fun i _ => mul_le_mul_of_nonneg_left (xo i) (pp i).le )).mp eq i (mem_univ _)
      have e := mul_left_cancel₀ (pp i).ne' v; rw [form,min_eq_left_iff] at e; linarith only [e],
      fun le => sum_congr rfl (fun i _ => by rw [form,min_eq_left (by linarith only [le i])])⟩
  have yy : Y=t*b ↔ ∀ j,t≤y j := by
    rw [←by']; exact ⟨fun eq j => by
      have v := (sum_eq_sum_iff_of_le
        (fun j _ => mul_le_mul_of_nonneg_left (yo j) (pq j).le)).mp eq j (mem_univ _)
      have e := mul_left_cancel₀ (pq j).ne' v; rw [form,min_eq_right_iff] at e; linarith only [e],
      fun le => sum_congr rfl (fun j _ => by rw [form,min_eq_right (by linarith only [le j])])⟩
  change 0≤min X Y ∧ min X Y≤H ∧ _
  have nX : 0≤X := sum_nonneg fun i _ => mul_nonneg (pp i).le (non _ (hx i))
  have nY : 0≤Y := sum_nonneg fun j _ => mul_nonneg (pq j).le (non _ (hy j))
  refine ⟨le_min nX nY,?_,?_⟩
  · rcases le_total t c with l|r
    · exact (min_le_right ..).trans (ey.trans (cb ▸ mul_le_mul_of_nonneg_right l pb.le))
    · exact (min_le_left ..).trans (ex.trans (ca ▸
        mul_le_mul_of_nonneg_right (sub_le_sub_left r _) pa.le))
  · constructor
    · intro eq; have lx := (min_le_left X Y); have ly := (min_le_right X Y); change min X Y=H at eq
      rw [eq] at lx ly; have tc : t=c := le_antisymm (by nlinarith only [lx,ex,ca,pa])
        (by nlinarith only [ly,ey,cb,pb])
      refine ⟨tc,xx.mp (le_antisymm ex (by rw [tc,ca]; exact lx)),
        yy.mp (le_antisymm ey (by rw [tc,cb]; exact ly))⟩
    · rintro ⟨rfl,l,r⟩; change min X Y=_; rw [xx.mpr l,yy.mpr r,ca,cb,min_self]

end MathlibExt.Probability
