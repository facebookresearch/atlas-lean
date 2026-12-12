/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **A minimax affine predictor for the uninspected part of an even binary population.**
Let $p$ be the fraction of ones among $N=2k$ binary entries, and let $0<n<N$. Given a sample
fraction $X$ with mean $p$ and variance $(N-n)p(1-p)/(n(N-1))$, predict the proportion of
positives among the remaining entries from $X$. The sampling moments are inputs.
Write $c=n/(N-n)$ and $s=\sqrt{(N-n)/(n(N-1))}$. The unique minimax affine predictor gives
the sample weight $w=(1-sc)/(1+s)$ and intercept $(1-w)/2$. Its squared risk is
$(1-w)^2/4$ for every population count. Only the counts zero, $k$, and $N$ are needed to
certify uniqueness among affine predictors, even with unrestricted coefficients. If one
entry remains, the optimal slope vanishes.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662, poses minimax squared-loss estimation of an iid
coin bias. Proved here: the affine holdout equalizer under the stated moment assumptions.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finite_holdout_prevalence_equalizer (k n : ℕ) (np : 0 < n) (nk : n < 2 * k) :
    let N := ((2*k:ℕ):ℝ); let c := (n:ℝ)/(N-n); let d := (N-n)/(n*(N-1))
    let s := sqrt d; let w := (1-s*c)/(1+s); let a := (1-w)/2; let V := a^2
    let R := fun (u b p : ℝ) => (b-(1-u)*p)^2+d*(u+c)^2*p*(1-p)
    (∀ p,R w a p=V) ∧ (0≤w ∧ w<1) ∧ (w=0 ↔ n+1=2*k) ∧
      (∀ u b : ℝ,(∀ j : ℕ,j≤2*k → R u b (j/N)≤V) ↔ u=w ∧ b=a) ∧
      ∀ {ι : Type} [Fintype ι] (v X : ι → ℝ) (p u b : ℝ),
        (∑ i,v i)=1 → (∑ i,v i*(X i-p))=0 → (∑ i,v i*(X i-p)^2)=d*p*(1-p) →
        (∑ i,v i*(b+u*X i-(N*p-n*X i)/(N-n))^2)=R u b p := by
  intro N c d s w a V R
  have kp : 0<k := by omega
  have nP : 0<(n:ℝ) := by exact_mod_cast np
  have N₀ : N=2*(k:ℝ) := by dsimp only [N]; push_cast; rfl
  have Np : 0<N := by rw [N₀]; positivity
  have rem : (n:ℝ)+1≤N := by dsimp only [N]; exact_mod_cast nk
  have h₁ : 0<N-1 := by linarith only [nP,rem]
  have rn : 0<N-n := by linarith only [rem]
  have dp : 0<d := div_pos rn (mul_pos nP h₁)
  have sp : 0<s := sqrt_pos.mpr dp; have cp : 0<c := div_pos nP rn
  have ss : s^2=d := sq_sqrt dp.le
  have id : (s*c)^2=n/((N-n)*(N-1)) := by rw [mul_pow,ss]; dsimp only [d,c]; field_simp
  have diff : (N-n)*(N-1)-n=N*(N-n-1) := by ring
  have le : s*c≤1 := by
    have sqle : (s*c)^2≤1 := by
      rw [id,div_le_one (mul_pos rn h₁)]
      nlinarith only [diff,mul_nonneg Np.le (by linarith only [rem] : 0≤N-n-1)]
    nlinarith only [sqle,sq_nonneg (s*c-1)]
  have wn : 0≤w := div_nonneg (sub_nonneg.mpr le) (by positivity)
  have wl : w<1 := (div_lt_one (by positivity)).mpr (by linarith only [sp,mul_pos sp cp])
  have scale : 1-w=s*(w+c) := by dsimp only [w]; field_simp; ring
  have balance : (1-w)^2=d*(w+c)^2 := by rw [scale,mul_pow,ss]
  have eq p : R w a p=V := by dsimp only [R,V,a]; rw [←balance]; ring
  refine ⟨eq,⟨wn,wl⟩,?_,?_,?_⟩
  · have sc : s*c=1 ↔ (s*c)^2=1 := by
      constructor
      · intro e; rw [e]; norm_num
      · intro e; nlinarith only [e,mul_pos sp cp,sq_nonneg (s*c-1)]
    have z : w=0 ↔ s*c=1 := by
      dsimp only [w]; rw [div_eq_zero_iff,or_iff_left (by positivity : 1+s≠0),sub_eq_zero,eq_comm]
    rw [z,sc,id,div_eq_one_iff_eq (mul_pos rn h₁).ne']; constructor
    · intro e; have h : N*(N-n-1)=0 := by linarith only [diff,e]
      have r := (mul_eq_zero.mp h).resolve_left Np.ne'; dsimp only [N] at r
      exact_mod_cast (by linarith only [r] : (n:ℝ)+1=((2*k:ℕ):ℝ))
    · intro e; have r : (n:ℝ)+1=N := by dsimp only [N]; exact_mod_cast e
      rw [←r]; ring
  · intro u b; constructor
    · intro all; have z₀ := all 0 (by omega); have z₁ := all (2*k) le_rfl
      have z₂ := all k (by omega)
      change R u b (N/N)≤V at z₁; rw [div_self Np.ne'] at z₁
      have mid : (k:ℝ)/N=1/2 := by
        rw [N₀]; have h : 0<(k:ℝ) := by exact_mod_cast kp
        field_simp
      rw [mid] at z₂; norm_num [R,V,a] at z₀ z₁ z₂
      have uu : u=w := by
        rcases lt_trichotomy u w with l|e|h
        · have more : (1-w)^2<(1-u)^2 :=
            (sq_lt_sq₀ (sub_nonneg.mpr wl.le) (sub_nonneg.mpr (l.trans wl).le)).mpr
              (by linarith only [l])
          nlinarith only [more,z₀,z₁,sq_nonneg (b-(1-u)/2)]
        · exact e
        · have big := mul_lt_mul_of_pos_left
            ((sq_lt_sq₀ (by linarith only [wn,cp] : 0≤w+c)
              (by linarith only [h,wn,cp] : 0≤u+c)).mpr (by linarith only [h])) dp
          nlinarith only [big,z₂,balance,sq_nonneg (b-(1-u)/2)]
      subst u; refine ⟨rfl,?_⟩; dsimp only [a]; nlinarith only [z₂,balance,sq_nonneg (b-(1-w)/2)]
    · rintro ⟨rfl,rfl⟩ j _; rw [eq]
  · intro ι _ v X p u b unit center var
    have decomp i : b+u*X i-(N*p-n*X i)/(N-n)=(b-(1-u)*p)+(u+c)*(X i-p) := by
      dsimp only [c]; field_simp; ring
    have row i : v i*(b+u*X i-(N*p-n*X i)/(N-n))^2=(b-(1-u)*p)^2*v i+
        (2*(b-(1-u)*p)*(u+c))*(v i*(X i-p))+(u+c)^2*(v i*(X i-p)^2) := by rw [decomp]; ring
    simp_rw [row,sum_add_distrib,←mul_sum]; rw [unit,center,var]; dsimp only [R]; ring

end InformationTheory
