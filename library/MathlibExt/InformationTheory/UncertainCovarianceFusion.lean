/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Minimax fusion of two unbiased readings with an uncertain error covariance.**
The individual variances are $a\le b$. The covariance lies between $-c$ and $c$,
where $c\ge0$ and $a+b-2c>0$. Among convex combinations of the readings, let $t$ be the
weight of the second. If $c<a$, the best weight is $(a-c)/(a+b-2c)$ and the least worst
risk is $(ab-c^2)/(a+b-2c)$. If $c\ge a$, ignoring the second reading is uniquely optimal.
The result gives the exact excess risk in both regimes. For covariance matrices the
interval is understood to be feasible, in particular $c^2\le ab$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.1, pp. 558–560 (estimation under loss).
Proved here: the covariance-uncertainty optimum and excess risk.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uncertain_covariance_fusion (a b c : ℝ) (hc : 0 ≤ c) (curv : 0 < a + b - 2 * c) :
    let R := fun t z : ℝ => (1-t)^2*a+t^2*b+2*t*(1-t)*z
    let K := a+b-2*c
    let u := if c < a then (a-c)/K else 0
    let V := if c < a then (a*b-c^2)/K else a
    a ≤ b → u ∈ Set.Icc 0 1 ∧ R u c = V ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, IsGreatest (R t '' Set.Icc (-c) c) (R t c) ∧
        R t c - V = K*(t-u)^2+2*t*max 0 (c-a) ∧ V ≤ R t c ∧ (R t c=V ↔ t=u) := by
  intro R K u V ab
  have kpos : 0 < K := curv
  have good : u ∈ Set.Icc (0:ℝ) 1 := by
    dsimp only [u]; split <;> rename_i h
    · exact ⟨div_nonneg (sub_nonneg.mpr h.le) curv.le,(div_le_one curv).mpr (by linarith)⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have eq t : R t c - V = K*(t-u)^2+2*t*max 0 (c-a) := by
    dsimp only [R,u,V]; by_cases h : c < a
    · simp only [ite_eq_left h,max_eq_left (sub_nonpos.mpr h.le),mul_zero,add_zero]
      field_simp [kpos.ne']; dsimp only [K]; ring
    · simp only [ite_eq_right h,max_eq_right (sub_nonneg.mpr (le_of_not_gt h)),sub_zero]
      dsimp only [K]; ring
  have z : u*max 0 (c-a)=0 := by
    dsimp only [u]; split <;> rename_i h
    · rw [max_eq_left (sub_nonpos.mpr h.le),mul_zero]
    · rw [zero_mul]
  have attained : R u c = V := by have h := eq u; rw [sub_self,zero_pow (by decide : 2≠0)] at h
                                  linarith only [h,z]
  refine ⟨good,attained,?_⟩; intro t ht
  have p : 0 ≤ 2*t*max 0 (c-a) := mul_nonneg (by linarith [ht.1]) (le_max_left _ _)
  refine ⟨⟨⟨c,⟨by linarith,le_rfl⟩,rfl⟩,?_⟩,eq t,?_,⟨?_,fun e => e ▸ attained⟩⟩
  · rintro _ ⟨x,hx,rfl⟩; dsimp only [R]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hx.2
      (mul_nonneg (by linarith [ht.1]) (sub_nonneg.mpr ht.2))) _
  · linarith only [eq t,p,mul_nonneg kpos.le (sq_nonneg (t-u))]
  · intro h; by_contra ne; have q := mul_pos kpos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    linarith only [h,eq t,p,q]

end InformationTheory
