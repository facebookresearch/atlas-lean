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

/-- **Robust crossover scheduling mixes two visit orders, with an interior least favorable lag.**
At four equally spaced visits use each of two treatments twice and take the signed sum of
responses. Up to interchanging the treatments there are three orders: alternate, group the
like treatments, or put the like treatments on the two middle visits. Conditional on each
chosen order, assume centred additive errors with unit variance and lag-$j$ covariance $r^j$
for unknown $r$ in the closed unit interval. Let $d$ be the square of the linear trend per visit,
with $0<d<4/27$. Relative to
the middle-pair order and in units of four squared-error units, the alternate and grouped
risks are $A,G$ below.
Use a lottery with probabilities $x,y$ on alternate and grouped orders, respectively,
and the remaining mass on the middle pair. Against the best order at each $r$, the unique
minimax lottery never groups and alternates with probability $1-27d/4$. Its worst excess
is attained at both zero correlation and one third, not just at the two endpoints.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.26, p. 467, uses a Gaussian Markov noise model.
Proved here: the oracle-regret lottery for two balanced treatments under linear time drift.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem crossover_correlation_regret (d : ℝ) (drift : d ∈ Set.Ioo (0 : ℝ) (4 / 27)) :
    let A := fun r : ℝ => d-r*(1-r)^2
    let G := fun r : ℝ => 4*d+r*(1-r^2)
    let R := fun x y r : ℝ => x*A r+y*G r-min 0 (min (A r) (G r))
    let p := 1-27*d/4; let V := p*d
    (∀ x y : ℝ,0≤x → 0≤y → x+y≤1 → ((∀ r∈Set.Icc (0:ℝ) 1,R x y r≤V) ↔ x=p ∧ y=0)) ∧
      (∀ r∈Set.Icc (0:ℝ) 1,R p 0 r≤V) ∧ R p 0 0=V ∧ R p 0 (1/3)=V := by
  intro A G R p V; obtain ⟨dp,du⟩ := drift
  have pp : 0<p := by dsimp only [p]; linarith
  have pu : p<1 := by dsimp only [p]; linarith
  have best r (ri : r∈Set.Icc (0:ℝ) 1) : R p 0 r≤V := by
    have z : 0≤r*(1-r)^2 := mul_nonneg ri.1 (sq_nonneg _)
    have cap : r*(1-r)^2≤4/27 := by
      nlinarith only [mul_nonneg (sq_nonneg (r-1/3)) (by linarith [ri.2] : 0≤4/3-r)]
    have rr : 0≤1-r^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ri.2) (by linarith [ri.1] : 0≤1+r)]
    have gp : 0<G r := by dsimp only [G]; nlinarith only [dp,mul_nonneg ri.1 rr]
    dsimp only [R,V]
    rw [←min_assoc,min_eq_left (by exact (min_le_left ..).trans gp.le),zero_mul,add_zero]
    by_cases h : 0≤A r
    · rw [min_eq_left h,sub_zero]; exact mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) pp.le
    · rw [min_eq_right (le_of_not_ge h)]; dsimp only [A]
      have prod := mul_nonneg (sub_nonneg.mpr cap) (sub_pos.mpr pu).le
      dsimp only [p] at prod ⊢; nlinarith only [prod]
  have at0 x y : R x y 0=d*x+4*d*y := by
    dsimp only [R,A,G]; norm_num [min_eq_left dp.le,min_eq_left (by linarith : d≤4*d)]; ring
  have at3 x y : R x y (1/3)=(4/27-d)*(1-x)+(4*d+8/27)*y := by
    dsimp only [R,A,G]; norm_num [min_def]; split_ifs <;> nlinarith
  refine ⟨?_,best,?_,?_⟩
  · intro x y _ yp _; constructor
    · intro all; have l := all 0 ⟨le_rfl,by norm_num⟩
      have h := all (1/3) (by constructor <;> norm_num)
      rw [at0] at l; rw [at3] at h
      have cap : x+4*y≤p := (mul_le_mul_iff_right₀ dp).mp (by
        dsimp only [V] at l; linarith only [l])
      have v3 : (4/27-d)*(1-p)=V := by dsimp only [V,p]; ring
      have low : p≤x := by
        by_contra! wrong; nlinarith only [h,v3,mul_pos (sub_pos.mpr du) (sub_pos.mpr wrong),
          mul_nonneg (by linarith : 0≤4*d+8/27) yp]
      exact ⟨by linarith only [low,cap,yp],by linarith only [low,cap,yp]⟩
    · rintro ⟨rfl,rfl⟩; exact best
  · rw [at0]; dsimp only [V]; ring
  · rw [at3]; dsimp only [V,p]; ring

end InformationTheory
