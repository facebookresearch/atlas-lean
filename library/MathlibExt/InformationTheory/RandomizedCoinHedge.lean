/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Set
open scoped unitInterval

/-- **Optimal random hedging between a coin frequency and one half.**
From $n>0$ independent tosses with unknown head probability $p$, use the empirical frequency
with probability $d\in[0,1]$ and otherwise report $1/2$, choosing independently of the tosses.
The quadratic risk at $p$ is $dp(1-p)/n+(1-d)(p-1/2)^2$. Its largest value over $p$ is
$\max(d/(4n),(1-d)/4)$, attained at a fair coin or an endpoint. Among these randomized rules
the minimum worst risk is $1/[4(n+1)]$, attained only for $d=n/(n+1)$. This does not optimize
over all possible estimators.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.7(d), (VI.12), p. 663. The exercise asks to optimize
the random choice between the sample frequency and one half and displays a minimax upper
bound. The exact risk curve, its worst value and the unique optimal mixing probability within
this family are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem randomized_coin_hedge (n : ℕ) (hn : 0 < n) :
    let R := fun (d : ℝ) (p : I) => d * (∫ x : ℝ, (x / n - p) ^ 2 ∂Bin(ℝ, n, p)) +
      (1 - d) * (1 / 2 - (p : ℝ)) ^ 2
    let W := fun d : ℝ => max (d / (4 * n)) ((1 - d) / 4)
    let opt := (n : ℝ) / (n + 1)
    (∀ d ∈ Icc (0 : ℝ) 1, (∀ p : I, R d p = d * (p : ℝ) * (1 - p) / n +
      (1 - d) * ((p : ℝ) - 1 / 2) ^ 2) ∧ IsGreatest (Set.range (R d)) (W d)) ∧
      opt ∈ Icc 0 1 ∧ W opt = 1 / (4 * (n + 1)) ∧
      ∀ d ∈ Icc (0 : ℝ) 1, W opt ≤ W d ∧ (W d = W opt ↔ d = opt) := by
  intro R W opt
  have n0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have den : 0<(n:ℝ)+1 := by positivity
  have f d (p : I) : R d p = d*(p:ℝ)*(1-p)/n+(1-d)*((p:ℝ)-1/2)^2 := by
    have row x : (x/n-(p:ℝ))^2 = x^2/(n:ℝ)^2 + ((-2*(p:ℝ))/n)*x + (p:ℝ)^2 := by ring
    have m : ∫ x : ℝ,x ∂Bin(ℝ,n,p)=(p:ℝ)*n := integral_of_hasLaw_binomial HasLaw.id
    dsimp only [R]; simp_rw [row]; rw [integral_add (integrable_map_cast_binomial _)
      (integrable_const _),integral_add (integrable_map_cast_binomial _)
      (integrable_map_cast_binomial _),
      integral_div,integral_const_mul,integral_const,integral_sq_map_cast_binomial,m]
    simp only [probReal_univ,one_smul]; field_simp [n0.ne']; ring
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  have fm d : R d m = d/(4*n) := by rw [f]; dsimp [m]; ring
  have f0 d : R d 0 = (1-d)/4 := by rw [f]; norm_num; ring
  have eq : opt/(4*n)=(1-opt)/4 := by dsimp [opt]; field_simp; ring
  have value : W opt=1/(4*(n+1)) := by
    rw [show W opt=max _ _ from rfl,eq,max_self]; dsimp [opt]; field_simp; ring
  refine ⟨fun d hd => ⟨f d,?_,?_⟩,⟨(div_pos n0 den).le,(div_le_one den).mpr (by linarith)⟩,value,?_⟩
  · dsimp only [W]; rcases le_total (d/(4*n)) ((1-d)/4) with h|h
    · exact ⟨0,(f0 d).trans (max_eq_right h).symm⟩
    · exact ⟨m,(fm d).trans (max_eq_left h).symm⟩
  · rintro _ ⟨p,rfl⟩; rw [f]
    have z : 0 ≤ (p:ℝ)*(1-p) := mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)
    have l := le_max_left (d/(4*n)) ((1-d)/4); have r := le_max_right (d/(4*n)) ((1-d)/4)
    let v := 4*(p:ℝ)*(1-p)
    have vv : 0≤1-v := by dsimp [v]; nlinarith [sq_nonneg ((p:ℝ)-1/2)]
    have en := add_le_add (mul_le_mul_of_nonneg_left l (show 0≤v by dsimp [v]; nlinarith [z]))
      (mul_le_mul_of_nonneg_left r vv)
    dsimp [v,W] at en ⊢; linarith [show d*(p:ℝ)*(1-p)/n+(1-d)*((p:ℝ)-1/2)^2 =
      4*(p:ℝ)*(1-p)*(d/(4*n))+(1-4*(p:ℝ)*(1-p))*((1-d)/4) by ring]
  · intro d _; by_cases h : d=opt
    · subst d; simp
    · have lt : W opt<W d := by
        rcases lt_or_gt_of_ne h with lt|gt
        · change max _ _ < max _ _; rw [eq,max_self]
          exact (by linarith : (1-opt)/4 < (1-d)/4).trans_le (le_max_right _ _)
        · change max _ _ < max _ _; rw [← eq,max_self]
          exact (div_lt_div_of_pos_right gt (by positivity : (0:ℝ)<4*n)).trans_le (le_max_left _ _)
      exact ⟨lt.le,by simp [lt.ne',h]⟩

end InformationTheory
