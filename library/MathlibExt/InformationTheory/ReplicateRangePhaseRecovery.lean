/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Resolving three-bin measurement noise from replicate ranges.**
An integer reading adds noise on three consecutive levels with probabilities $a,b,c$ in
increasing order, with independent identically distributed errors across replicates,
$a,c>0$, $b\ge0$ and $a+b+c=1$. A fixed unknown offset cancels in the range. Pair replicates
give one-step range probability $2b(1-b)$ and full-range probability $2ac$. The candidate
middle probability $1-b$ (possibly equal to $b$) is feasible for the same pair data exactly
when $b^2\ge4ac$. With a third
replicate the full-range chance is $3ac(1+b)$. The pair and triple full-range fractions
alone now determine the middle mass and the unordered endpoint masses. Reversing the three
levels remains invisible.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (binary event probabilities from repeated trials).
Proved here: identification and reflection ambiguities for a three-level noise law.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem replicate_range_phase_recovery (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (total : a + b + c = 1) :
    let trap := fun (n : ℕ) (x y z : ℝ) => (x+y+z)^n-(x+y)^n-(y+z)^n+y^n
    let near := fun (x y z : ℝ) => 2*x*y+2*y*z
    let p := trap 2 a b c; let q := trap 3 a b c
    p=2*a*c ∧ q=3*a*c*(1+b) ∧ 2*q/(3*p)-1=b ∧
      (∀ x y z : ℝ,x+y+z=1 → ((near x y z=near a b c ∧ trap 2 x y z=p) ↔
        (y=b ∨ y=1-b) ∧ x*z=a*c)) ∧
      ((∃ x z : ℝ,0<x ∧ 0<z ∧ x+(1-b)+z=1 ∧ trap 2 x (1-b) z=p) ↔ 4*a*c≤b^2) ∧
      ∀ x y z : ℝ,x+y+z=1 → ((trap 2 x y z=p ∧ trap 3 x y z=q) ↔
        y=b ∧ ((x=a ∧ z=c) ∨ (x=c ∧ z=a))) := by
  intro trap near p q
  have pair x y z : trap 2 x y z=2*x*z := by dsimp only [trap]; ring
  have triple x y z (tot : x+y+z=1) : trap 3 x y z=3*x*z*(1+y) := by
    dsimp only [trap]; linear_combination 3*x*z*tot
  have ne x y z (tot : x+y+z=1) : near x y z=2*y*(1-y) := by
    dsimp only [near]; linear_combination 2*y*tot
  have ep : p=2*a*c := pair _ _ _; have eq : q=3*a*c*(1+b) := triple _ _ _ total
  have ac := mul_pos ha hc
  refine ⟨ep,eq,by rw [ep,eq]; field_simp; ring,?_,?_,?_⟩
  · intro x y z tot; rw [ne _ _ _ tot,ne _ _ _ total,pair,ep]; constructor
    · rintro ⟨e,h⟩; have zz : (y-b)*(y-(1-b))=0 := by linear_combination -e/2
      exact ⟨(mul_eq_zero.mp zz).imp sub_eq_zero.mp sub_eq_zero.mp,by linarith only [h]⟩
    · rintro ⟨h,prod⟩; constructor
      · rcases h with h|h <;> rw [h]; ring
      · linarith only [prod]
  · constructor
    · rintro ⟨x,z,_,_,sum,e⟩; rw [pair,ep] at e
      have dis : b^2-4*a*c=(x-z)^2 := by linear_combination (b+x+z)*(-sum)+2*e
      linarith only [dis,sq_nonneg (x-z)]
    · intro h; let u := sqrt (b^2-4*a*c); have us : u^2=b^2-4*a*c := sq_sqrt (sub_nonneg.mpr h)
      have up : 0≤u := sqrt_nonneg _
      have lt : u<b := (sq_lt_sq₀ up hb).mp (by linarith only [us,ac])
      refine ⟨(b+u)/2,(b-u)/2,by linarith,by linarith,by ring,?_⟩
      rw [pair,ep]; nlinarith only [us]
  · intro x y z tot; rw [pair,triple _ _ _ tot,ep,eq]; constructor
    · rintro ⟨p',q'⟩; have prod : x*z=a*c := by linarith only [p']
      have middle : y=b := by
        rw [show 3*x*z=3*(x*z) by ring,prod] at q'
        nlinarith only [q',ac, mul_ne_zero ha.ne' hc.ne']
      have zero : (x-a)*(x-c)=0 := by rw [middle] at tot; linear_combination x*(tot-total)-prod
      rcases mul_eq_zero.mp zero with e|e
      · have same := sub_eq_zero.mp e
        exact ⟨middle,Or.inl ⟨same,by linarith only [tot,total,middle,same]⟩⟩
      · have same := sub_eq_zero.mp e
        exact ⟨middle,Or.inr ⟨same,by linarith only [tot,total,middle,same]⟩⟩
    · rintro ⟨rfl,h⟩; rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> ring

end InformationTheory
