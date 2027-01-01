/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **When half the menu is favored, a paired choice cannot calibrate salience.**
Each respondent favors exactly $k$ of $m$ alternatives. Favorites have positive choice
weight $q>1$, the others weight one; renormalize the weights on whichever menu is shown.
Fix two items and compare two populations with the same strictly positive difference in
full-menu shares for those items. The favorite sets can have different distributions and
arbitrary internal dependence. The binary-menu shares of the first item agree exactly
when the saliences agree or $2k=m$. At the same positive full-menu gap, increasing salience
raises the binary share if $2k>m$ and lowers it if $2k<m$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.27(a), p. 336, asks about normalized Gibbs weights.
Proved here: the half-menu blind spot and the sign of the paired-choice response.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem half_menu_favorite_confounding {ι : Type*} [Fintype ι]
    (m k : ℕ) (mp : 0 < m) (q s : ℝ) (hq : 1 < q) (hs : 1 < s)
    (p r : ι → ℝ) (a b c d : ι → Bool) (pn : ∑ i, p i = 1) (rn : ∑ i, r i = 1) :
    let W := fun (u : ℝ) (z : Bool) => if z then u else 1
    let H := fun (u : ℝ) => (m:ℝ)+k*(u-1)
    let gap := fun u (f : ι → ℝ) l j => (∑ i,f i*(W u (l i)-W u (j i)))/H u
    let pair := fun u (f : ι → ℝ) l j => ∑ i,f i*(W u (l i)/(W u (l i)+W u (j i)))
    let X := gap q p a b; let Y := gap s r c d
    0<X → X=Y → (pair q p a b=pair s r c d ↔ q=s ∨ 2*k=m) ∧
      (pair s r c d<pair q p a b ↔ (0<(q-s)*(2*(k:ℝ)-m))) := by
  intro W H gap pair X Y xp eq
  have den u (hu : 1<u) : 0<H u := by
    dsimp only [H]; have a : (0:ℝ)<m := by exact_mod_cast mp
    positivity
  have form u (hu : 1<u) (f : ι → ℝ) (fn : ∑ i,f i=1) (l j : ι → Bool) :
      (2*pair u f l j-1)*(u+1)=gap u f l j*H u := by
    have up : 0<u := zero_lt_one.trans hu
    have bit (x y : Bool) : (2*(W u x/(W u x+W u y))-1)*(u+1)=W u x-W u y := by
      cases x <;> cases y <;> dsimp [W] <;> field_simp <;> ring
    dsimp only [gap,pair]; rw [div_mul_cancel₀ _ (den _ hu).ne',←fn,Finset.mul_sum,
      ←Finset.sum_sub_distrib,Finset.sum_mul]; apply sum_congr rfl; intro i _
    rw [fn]; linear_combination f i*bit (l i) (j i)
  let Q := pair q p a b; let S := pair s r c d
  have v := form q hq p pn a b; change (2*Q-1)*(q+1)=X*H q at v
  have w := form s hs r rn c d; change (2*S-1)*(s+1)=Y*H s at w
  rw [←eq] at w; dsimp only [H] at v w
  have law : (Q-S)*(2*(q+1)*(s+1))=X*((q-s)*(2*(k:ℝ)-m)) := by
    linear_combination (s+1)*v-(q+1)*w
  have z : 0<2*(q+1)*(s+1) := by nlinarith only [hq,hs,mul_pos (sub_pos.mpr hq) (sub_pos.mpr hs)]
  constructor
  · change Q=S ↔ _; constructor
    · intro h; rw [h,sub_self,zero_mul] at law
      have a := (mul_eq_zero.mp law.symm).resolve_left xp.ne'
      rcases mul_eq_zero.mp a with v|v
      · exact Or.inl (sub_eq_zero.mp v)
      · right; exact_mod_cast sub_eq_zero.mp v
    · intro h; apply sub_eq_zero.mp; apply (mul_right_cancel₀ z.ne'); rw [zero_mul,law]
      rcases h with h|h
      · rw [h,sub_self,zero_mul,mul_zero]
      · have h' : 2*(k:ℝ)=m := by exact_mod_cast h
        rw [h',sub_self,mul_zero,mul_zero]
  · change S<Q ↔ _; rw [←sub_pos,←mul_pos_iff_of_pos_right z,law,mul_pos_iff_of_pos_left xp]

end InformationTheory
