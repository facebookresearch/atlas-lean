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

/-- **Balancing switches in a cyclic two-treatment crossover.**
Use each treatment $m\ge2$ times around a cycle and encode them by opposite signs. With
$r$ runs of each sign there are $r$ predecessor pairs of each switching type and $m-r$ of
each staying type. In linear regression with error covariance the identity, using least-squares
design information and after allowing an intercept and an unknown effect of the preceding
treatment, the direct-treatment information is
$8r(m-r)/m$. Its maximizers are exactly the run counts closest to $m/2$. Complete
alternation is not optimal: the current and previous signs then determine each other.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (quadratic risk and the linear design matrix).
Proved here: the residual information and all optimal balanced cyclic run counts.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem balanced_carryover_information (m : ℕ) (hm : 2 ≤ m) :
    let I := fun r : ℕ => 8*r*((m:ℝ)-r)/m
    let k := m/2
    (∀ r : ℕ,1≤r → r≤m → ∃ L : Fin r → ℕ,(∀ i,0<L i) ∧ (∑ i,L i)=m) ∧
      (∀ r : ℕ,r≤m → ∀ a b : ℝ,
        ((m:ℝ)-r)*((1-a-b)^2+(-1-a+b)^2)+r*((1-a+b)^2+(-1-a-b)^2)=
          I r+2*m*(a^2+(b-(1-2*r/m))^2)) ∧
      (1≤k ∧ k≤m ∧ I m=0) ∧ ∀ r : ℕ,1≤r → r≤m →
        I r≤I k ∧ (I r=I k ↔ r=k ∨ r=m-k) := by
  classical
  intro I k
  have mp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have km : k≤m := by dsimp only [k]; omega
  have close : m-k≤k+1 := by dsimp only [k]; omega
  have order : k≤m-k := by dsimp only [k]; omega
  refine ⟨?_,?_,⟨by dsimp only [k]; omega,km,by simp [I]⟩,?_⟩
  · intro r hr rm; let z : Fin r := ⟨0,by omega⟩
    refine ⟨fun i => 1+(if i=z then m-r else 0),fun i => by positivity,?_⟩
    rw [sum_add_distrib]; simp; omega
  · intro r _ a b; dsimp only [I]; field_simp [mp.ne']; ring
  · intro r _ _; let k' := m-k; have co : (k':ℝ)=m-k := by exact Nat.cast_sub km
    have diff : I k-I r=8*((r:ℝ)-k)*((r:ℝ)-k')/m := by dsimp only [I]; rw [co]; ring
    have prod : 0≤((r:ℝ)-k)*((r:ℝ)-k') := by
      rcases le_or_gt r k with left|right
      · apply mul_nonneg_of_nonpos_of_nonpos <;> apply sub_nonpos.mpr
        · exact_mod_cast left
        · exact_mod_cast left.trans order
      · apply mul_nonneg <;> apply sub_nonneg.mpr
        · exact_mod_cast right.le
        · exact_mod_cast (by dsimp [k']; omega : k'≤r)
    have le : I r≤I k := by rw [←sub_nonneg,diff]; exact div_nonneg (by nlinarith only [prod]) mp.le
    refine ⟨le,⟨?_,?_⟩⟩
    · intro e; have zero := sub_eq_zero.mpr e.symm; rw [diff,div_eq_zero_iff] at zero
      have mul := zero.resolve_right mp.ne'; rw [mul_assoc,mul_eq_zero] at mul
      rcases mul.resolve_left (by norm_num) with h
      rcases mul_eq_zero.mp h with h|h
      · exact Or.inl (by exact_mod_cast sub_eq_zero.mp h)
      · exact Or.inr (by exact_mod_cast sub_eq_zero.mp h)
    · rintro (rfl|e)
      · rfl
      · apply Eq.symm; apply sub_eq_zero.mp; rw [diff,show r=k' from e]; ring

end InformationTheory
