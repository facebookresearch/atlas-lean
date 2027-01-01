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

/-- **How splitting replicate readings changes holdout prediction risk.**
Conditional on each observed training count $k$, the subject effect and all replicate noises
are centred and mutually uncorrelated, with respective variances $t>0$ and $s>0$. Predict a
held-out reading from the sum of $k$ other readings of the same subject. One optimal linear
coefficient is $t/(s+kt)$, unique for $k>0$; at $k=0$ all coefficients tie. The minimum risk
is $R(k)=s+ts/(s+kt)$. A subject-disjoint test costs $s+t$. Compare the average risk across
training counts to $R$ evaluated at the mean count. The penalty vanishes only when the count
is constant wherever the fold-count distribution has positive mass.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (quadratic prediction risk in a linear model).
Proved here: the replicate-holdout gain and the fold-count variability penalty.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem replicate_holdout_risk_gap (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    let B := fun k : ℝ => t/(s+k*t)
    let R := fun k : ℝ => s+t*s/(s+k*t)
    (∀ {I : Type} [Fintype I] (p Y S : I → ℝ) (k : ℕ),
      (∑ i,p i*Y i^2)=s+t → (∑ i,p i*Y i*S i)=k*t → (∑ i,p i*S i^2)=k*(s+k*t) →
        ∀ b : ℝ,(∑ i,p i*(Y i-b*S i)^2)=R k+k*(s+k*t)*(b-B k)^2) ∧
      ∀ {I : Type} [Fintype I] (p : I → ℝ) (k : I → ℕ),(∀ i,0≤p i) → (∑ i,p i)=1 →
      let μ := ∑ i,p i*(k i:ℝ)
      let F := ∑ i,p i*R (k i)
      (s+t)-F=∑ i,p i*(k i:ℝ)*t^2/(s+k i*t) ∧
      F-R μ=t^3*s/(s+μ*t)^2*∑ i,p i*((k i:ℝ)-μ)^2/(s+k i*t) ∧
      (F≤R μ ↔ ∀ i,0<p i → (k i:ℝ)=μ) := by
  intro B R
  have den k (hk : 0≤k) : 0<s+k*t := add_pos_of_pos_of_nonneg hs (mul_nonneg hk ht.le)
  refine ⟨?_,?_⟩
  · intro I _ p Y S k y2 ys ss b
    have eq i : p i*(Y i-b*S i)^2=p i*Y i^2-2*b*(p i*Y i*S i)+b^2*(p i*S i^2) := by ring
    simp_rw [eq,sum_add_distrib,sum_sub_distrib,←mul_sum,y2,ys,ss]
    dsimp only [B,R]; field_simp [(den k (Nat.cast_nonneg _)).ne']; ring
  · intro I _ p k pn mass μ F
    have mu0 : 0≤μ := sum_nonneg fun i _ => mul_nonneg (pn i) (Nat.cast_nonneg _)
    have dp i := den (k i) (Nat.cast_nonneg _); have dm := den μ mu0
    have const (c : ℝ) : (∑ i,p i*c)=c := by rw [←sum_mul,mass,one_mul]
    have zero : (∑ i,p i*((k i:ℝ)-μ))=0 := by
      simp_rw [mul_sub,sum_sub_distrib,const]; exact sub_self _
    have gain i : p i*((s+t)-R (k i))=p i*(k i:ℝ)*t^2/(s+k i*t) := by
      dsimp only [R]; field_simp [(dp i).ne']; ring
    let g := t^3*s/(s+μ*t)^2
    let f := fun i => p i*((k i:ℝ)-μ)^2/(s+k i*t)
    have gg : 0<g := div_pos (mul_pos (pow_pos ht _) hs) (sq_pos_of_pos dm)
    have fp i : 0≤f i := div_nonneg (mul_nonneg (pn i) (sq_nonneg _)) (dp i).le
    have id i : p i*(R (k i)-R μ)=g*f i-(t^2*s/(s+μ*t)^2)*(p i*(k i-μ)) := by
      dsimp only [g,f,R]; field_simp [(dp i).ne',dm.ne']; ring
    have gap : F-R μ=g*∑ i,f i := by
      rw [←const (R μ)]; dsimp only [F]; rw [←sum_sub_distrib]
      simp_rw [←mul_sub,id,sum_sub_distrib,←mul_sum,zero,mul_zero,sub_zero]
    refine ⟨?_,gap,?_⟩
    · rw [←const (s+t)]; dsimp only [F]; rw [←sum_sub_distrib]; simp_rw [←mul_sub,gain]
    · rw [←sub_nonpos,gap]; constructor
      · intro h i pi; have neg := nonpos_of_mul_nonpos_right h gg
        have e := (sum_eq_zero_iff_of_nonneg (fun i _ => fp i)).mp
          (le_antisymm neg (sum_nonneg fun i _ => fp i)) i (mem_univ _)
        have z := (div_eq_zero_iff.mp e).resolve_right (dp i).ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left pi.ne'))
      · intro all; have z i : f i=0 := by
                       dsimp only [f]; rcases (pn i).eq_or_lt with e|e
                       · rw [←e]; ring
                       · rw [all i e]; ring
        simp [z]

end InformationTheory
