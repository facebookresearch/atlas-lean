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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Optimal binary decisions under a hard abstention budget.**
On a finite set of observations, let $w_i\ge0$ be arbitrary nonnegative weights and
$u_i\in[0,1]$, and put $m_i=\min(u_i,1-u_i)$. Fix a cutoff $t\ge0$ and a tie fraction
$\gamma\in[0,1]$. A randomized rule is a pair $(a,v)$ of functions with values in $[0,1]$: $a_i$
is the rejection fraction and $v_i$ the probability of predicting label one at $i$. Its loss at
$i$ is $L_v(i)=(1-v_i)u_i+v_i(1-u_i)$, its rejected mass is $B(a)=\sum_i w_ia_i$, and its weighted
error mass is $R(a,v)=\sum_i w_i(1-a_i)L_v(i)$; when the weights sum to one and $u_i$ is the
posterior probability of label one, $R$ is the unconditional probability of a wrong answer. Let
$r_i=1$ if $m_i>t$, $r_i=\gamma$ if $m_i=t$, $r_i=0$ otherwise, and let $g_i=0$ if
$u_i\le1-u_i$, $g_i=1$ otherwise. Then $R(r,g)\ge0$; $R(r,g)$ is the least value of $R(a,v)$ over
all randomized rules with $B(a)\le B(r)$; and for every such rule
$$R(a,v)-R(r,g)=\sum_i w_i(1-a_i)(L_v(i)-m_i)+\sum_i w_i(r_i-a_i)(m_i-t)+t\,(B(r)-B(a)).$$

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.1, pp. 276–277, discusses binary decisions and their two errors. The finite
budgeted abstention rule and the three-term certificate are derived here, not a stopping rule.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem budgeted_binary_abstention {X : Type*} [Fintype X] (w u : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (t γ : ℝ) (ht : 0 ≤ t)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    let m := fun i => min (u i) (1-u i)
    let r := fun i => if t < m i then (1:ℝ) else if t = m i then γ else 0
    let g := fun i => if u i ≤ 1-u i then (0:ℝ) else 1
    let L := fun (v : X → ℝ) i => (1-v i)*u i + v i*(1-u i)
    let B := fun a : X → ℝ => ∑ i, w i*a i
    let R := fun a v => ∑ i, w i*(1-a i)*L v i
    let valid := fun a : X → ℝ => ∀ i, a i ∈ Set.Icc 0 1
    0 ≤ R r g ∧ IsLeast {z | ∃ a v, valid a ∧ valid v ∧ B a ≤ B r ∧ R a v = z} (R r g) ∧
      ∀ a v, valid a → valid v → B a ≤ B r → R a v - R r g =
        (∑ i, w i*(1-a i)*(L v i-m i)) + (∑ i, w i*(r i-a i)*(m i-t)) + t*(B r-B a) := by
  classical
  intro m r g L B R valid
  have vr : valid r := by
    intro i; dsimp only [r]; split
    · exact ⟨zero_le_one,le_rfl⟩
    · split <;> first | exact hγ | exact ⟨le_rfl,zero_le_one⟩
  have vg : valid g := by intro i; dsimp only [g]; split <;> norm_num [Set.mem_Icc]
  have best i : L g i = m i := by by_cases h : u i ≤ 1-u i <;> simp [L,g,m,h,min_def]
  have lab (v : X → ℝ) (hv : valid v) i : m i ≤ L v i := by
    have h₁ := min_le_left (u i) (1-u i); have h₂ := min_le_right (u i) (1-u i)
    dsimp only [L,m]; linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hv i).2),
      mul_le_mul_of_nonneg_left h₂ (hv i).1]
  have cut (a : X → ℝ) (ha : valid a) i : 0 ≤ (r i-a i)*(m i-t) := by
    dsimp only [r]; split <;> rename_i e
    · exact mul_nonneg (sub_nonneg.mpr (ha i).2) (sub_nonneg.mpr e.le)
    · split <;> rename_i h
      · simp [h]
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(ha i).1])
          (sub_nonpos.mpr (le_of_not_gt e))
  have eq (a v : X → ℝ) : R a v - R r g =
      (∑ i, w i*(1-a i)*(L v i-m i)) + (∑ i, w i*(r i-a i)*(m i-t)) + t*(B r-B a) := by
    dsimp only [R,B]; simp_rw [best]; rw [←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib,
      mul_sum,←sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have cost : 0 ≤ R r g := by
    dsimp only [R]; simp_rw [best]; exact sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (hw i) (sub_nonneg.mpr (vr i).2)) (le_min (hu i).1 (sub_nonneg.mpr (hu i).2))
  refine ⟨cost,⟨⟨r,g,vr,vg,le_rfl,rfl⟩,?_⟩,fun a v _ _ _ => eq a v⟩
  rintro z ⟨a,v,ha,hv,hb,rfl⟩; apply sub_nonneg.mp; rw [eq]
  exact add_nonneg (add_nonneg (sum_nonneg (fun i _ => mul_nonneg
    (mul_nonneg (hw i) (sub_nonneg.mpr (ha i).2)) (sub_nonneg.mpr (lab v hv i))))
    (sum_nonneg (fun i _ => by rw [mul_assoc]; exact mul_nonneg (hw i) (cut a ha i))))
    (mul_nonneg ht (sub_nonneg.mpr hb))

end InformationTheory
