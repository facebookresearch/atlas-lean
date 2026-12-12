/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory

/-- **Merging adjacent bins can raise or lower a randomized-rank calibration error.**
Fix an ordinal forecast with every predicted bin of positive width. Conditional on the
label, draw a rank uniformly inside its predicted probability bin.
Its transformed CDF minus the uniform CDF interpolates the cumulative mass errors linearly
across that bin. Merge two adjacent bins of total length $L>0$ whose shared boundary is
at fraction $s$ of that length. Let the outer errors be $a,c$ and let $d$ be the middle
error minus the value interpolated from them. The old integrated squared error minus the
merged one is $Ld[d+(2-s)a+(1+s)c]/3$. Thus equality need not mean the two CDFs agree
inside the merged cell, and coarsening is not monotone for this calibration score. The best
feasible internal discrepancy is a clipped affine function of the two outer discrepancies.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (uniform randomization).
Proved here: exact rank-calibration change, its second equality case and both possible signs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem randomized_rank_bin_merge (L s a b c : ℝ) (lp : 0 < L) :
    let cell := fun (w u v : ℝ) => w*(∫ t in (0:ℝ)..1,((1-t)*u+t*v)^2)
    let F := fun (u v z : ℝ) => cell (L*s) u v+cell (L*(1-s)) v z-cell L u z
    let d := b-((1-s)*a+s*c); let B := (2-s)*a+(1+s)*c
    (∀ w u v : ℝ,cell w u v=w*(u^2+u*v+v^2)/3) ∧
      F a b c=L*d*(d+B)/3 ∧ (F a b c=0 ↔ d=0 ∨ d= -B) ∧
      (F a b c<0 ↔ min 0 (-B)<d ∧ d<max 0 (-B)) ∧
      (∀ e>0,F e 0 e<0 ∧ 0<F 0 e 0) ∧
      (∀ l u : ℝ,l≤u → let target := (1-s)*a+s*c-B/2
        let best := max l (min u target)
        best∈Set.Icc l u ∧ ∀ z∈Set.Icc l u,F a best c≤F a z c ∧
          (F a best c=F a z c ↔ z=best)) ∧
      ∀ (q p m n : ℝ),0<m → 0<n → let P := m+n; let b' := a+q-m
        let c' := b'+p-n; let l := m/P
        (cell m a b'+cell n b' c'-cell P a c'=
          P*(q-l*(p+q))*((q-l*(p+q))+(2-l)*a+(1+l)*c')/3) := by
  intro cell F d B
  have formula w u v : cell w u v=w*(u^2+u*v+v^2)/3 := by
    dsimp only [cell]
    have row t : ((1-t)*u+t*v)^2=u^2+(2*u*(v-u))*t+(v-u)^2*t^2 := by ring
    simp_rw [row]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,
      intervalIntegral.integral_const_mul,integral_pow]; simp; ring
  have gap u v z : F u v z=L*(v-((1-s)*u+s*z))*((v-((1-s)*u+s*z))+(2-s)*u+(1+s)*z)/3 := by
    dsimp only [F]; rw [formula,formula,formula]; ring
  have eq : F a b c=L*d*(d+B)/3 := by rw [gap]; dsimp only [d,B]; ring
  refine ⟨formula,eq,?_,?_,?_,?_,?_⟩
  · rw [eq]; simp [lp.ne',add_eq_zero_iff_eq_neg,or_comm]
  · have sign : F a b c<0 ↔ d*(d+B)<0 := by
      rw [eq,div_lt_iff₀ (by norm_num : (0:ℝ)<3),zero_mul,mul_assoc]
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ lp : L*(d*(d+B))<L*0 ↔ _)
    rw [sign]
    by_cases h : 0≤B
    · rw [min_eq_right (by linarith),max_eq_left (by linarith),mul_neg_iff]; constructor
      · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> linarith
      · rintro ⟨l,r⟩; exact Or.inr ⟨r,by linarith⟩
    · rw [min_eq_left (by linarith),max_eq_right (by linarith),mul_neg_iff]; constructor
      · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> linarith
      · rintro ⟨l,r⟩; exact Or.inl ⟨l,by linarith⟩
  · intro e ep; rw [gap,gap]; have neg : F e 0 e= -(2*L*e^2)/3 := by rw [gap]; ring
    have pos : F 0 e 0=L*e^2/3 := by rw [gap]; ring
    rw [←gap,←gap,neg,pos]; constructor <;> nlinarith only [mul_pos lp (sq_pos_of_pos ep)]
  · intro l u lu target best
    have bl : l≤best := le_max_left _ _
    have bu : best≤u := max_le lu (min_le_left _ _)
    refine ⟨⟨bl,bu⟩,?_⟩; intro z hz
    have projection : 0≤(best-target)*(z-best) := by
      rcases le_or_gt target l with below|above
      · have e : best=l := max_eq_left ((min_le_right _ _).trans below)
        rw [e]; exact mul_nonneg (sub_nonneg.mpr below) (sub_nonneg.mpr hz.1)
      · rcases le_or_gt target u with inside|outside
        · have e : best=target := by
            dsimp only [best]; rw [min_eq_right inside,max_eq_right above.le]
          rw [e,sub_self,zero_mul]
        · have e : best=u := by dsimp only [best]; rw [min_eq_left outside.le,max_eq_right lu]
          rw [e]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr outside.le)
            (sub_nonpos.mpr hz.2)
    have diff : (F a z c-F a best c)*3=L*((z-best)^2+2*((best-target)*(z-best))) := by
      rw [gap,gap]; dsimp only [target,B]; ring
    have n := mul_nonneg lp.le projection; have j := mul_nonneg lp.le (sq_nonneg (z-best))
    refine ⟨by nlinarith only [diff,n,j],⟨?_,?_⟩⟩
    · intro equal; by_contra ne
      nlinarith only [diff, n, equal, mul_pos lp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro rfl; rfl
  · intro q p m n mp np P b' c' l; dsimp only [b',c',l,P]; rw [formula,formula,formula]
    field_simp; ring

end InformationTheory
