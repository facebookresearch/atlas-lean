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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **A rectangle witness forces a sharp energy increment under refinement.**
Split a product block by membership in a row subset and in a column subset. Normalize its
mass to one and let $p_j,f_j$ denote the resulting masses and cell means. For the witness
cell $i$ let $u=p_i\in(0,1)$ and let $D=u(f_i-\mu)$, where $\mu$ is the original mean.
The gain in squared prediction energy is $D^2/[u(1-u)]$ plus the weighted within-complement
variance. Thus it is at least $4D^2$; the sharper bound is exact precisely when all other
positive-mass cells have the same mean. The identity allows any finite refinement.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.63, p. 190, uses centered rectangle averages to define regular
blocks. This one-step squared-energy certificate and its equality condition are proved here,
not the exercise's information-theoretic partition-size estimate.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem rectangle_refinement_energy {J : Type*} [Fintype J] [DecidableEq J]
    (p f : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) (i : J)
    (hi : 0 < p i) (hu : p i < 1) :
    let μ := ∑ j, p j * f j
    let m := (μ - p i * f i) / (1 - p i)
    let D := p i * (f i - μ)
    let gain := (∑ j, p j * (f j)^2) - μ^2
    let bound := D^2 / (p i * (1 - p i))
    gain = bound + ∑ j ∈ univ.erase i, p j * (f j - m)^2 ∧ 4 * D^2 ≤ bound ∧
      (gain = bound ↔ ∀ j ≠ i, 0 < p j → f j = m) := by
  classical
  intro μ m D gain bound
  have hm : (1-p i)*m = μ-p i*f i := by dsimp only [m]; field_simp [sub_pos.mpr hu |>.ne']
  have count : ∑ j ∈ univ.erase i, p j = 1-p i := by
    have h := sum_erase_add (s:=univ) p (mem_univ i); rw [ht] at h; linarith only [h]
  have total : ∑ j ∈ univ.erase i, p j*f j = μ-p i*f i := by
    have h := sum_erase_add (s:=univ) (fun j => p j*f j) (mem_univ i); linarith only [h]
  have second := sum_erase_add (s:=univ) (fun j => p j*(f j)^2) (mem_univ i)
  have expand : (∑ j ∈ univ.erase i, p j*(f j-m)^2) =
      (∑ j ∈ univ.erase i, p j*(f j)^2) - 2*m*(μ-p i*f i) + (1-p i)*m^2 := by
    have atom j : p j*(f j-m)^2 = p j*(f j)^2-2*m*(p j*f j)+p j*m^2 := by ring
    simp_rw [atom]; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,total,count]
  have eq : gain = bound + ∑ j ∈ univ.erase i,p j*(f j-m)^2 := by
    rw [expand]; dsimp only [gain,bound,D,m]; rw [←second]
    field_simp [hi.ne',(sub_pos.mpr hu).ne']; ring
  have denom : 0 < p i*(1-p i) := mul_pos hi (sub_pos.mpr hu)
  refine ⟨eq,(le_div_iff₀ denom).mpr ?_,?_⟩
  · have e : 4*(p i*(1-p i)) ≤ 1 := by nlinarith only [sq_nonneg (2*p i-1)]
    nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg D)]
  · rw [eq]; constructor
    · intro h j ne hj
      have z : (∑ j ∈ univ.erase i, p j*(f j-m)^2) = 0 := by linarith only [h]
      have c := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (sq_nonneg _))).mp z j
        (mem_erase.mpr ⟨ne,mem_univ j⟩)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp c).resolve_left hj.ne'))
    · intro h; apply add_eq_left.mpr; apply sum_eq_zero; intro j hj
      rcases (hp j).eq_or_lt with z|pos
      · rw [←z,zero_mul]
      · rw [h j (mem_erase.mp hj).1 pos]; simp

end InformationTheory
