/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter Topology Set
open scoped BigOperators

/-- **The geometrically capped logarithmic prefix has finite second moment at equality.**
For $0<p,r<1$, each step independently draws two independent Bernoulli trials of
rates $p$ and $r$; both must succeed to continue. Thus the retained length has
geometric ratio $pr$.
For length $n$ sum the corrections $1/(jr^j)$ for $1\le j\le n$ (below, in reverse
order). These correspond to the positive logarithmic series with coefficients $1/j$.
The stopped score has a finite second moment exactly for $p\le r$, with the critical
case included despite failure at every larger success chance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite product sampling. The
second-moment threshold for a geometrically capped logarithmic series score is proved here. -/
theorem random_cap_log_score (p r : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    let term := fun (k : ℕ) => 1/((k:ℝ)*r^k)
    let score := fun n => ∑ i∈range n,term (n-i)
    let mass := fun n : ℕ => (1-p*r)*(p*r)^n
    Summable (fun n => mass n*(score n)^2) ↔ p≤r := by
  intro term score mass
  have pr := hr.1; have pp := hp.1
  have stay : 0<1-p*r := by nlinarith only [mul_lt_mul_of_pos_left hr.2 pp,hp.2]
  let B := 1/(1-r)^2; have pB : 0<B := div_pos one_pos (sq_pos_of_pos (sub_pos.mpr hr.2))
  have geom : HasSum (fun j : ℕ => ((j:ℝ)+1)*r^j) B := by
    have h := hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := r)
      (by simpa [Real.norm_eq_abs,abs_of_pos pr] using hr.2)
    simpa [B] using h
  have nn k : 0≤term k := by dsimp only [term]; positivity
  have bounds n (pn : 0<n) : term n≤score n ∧ score n≤term n*B := by
    have mem := mem_range.mpr pn
    refine ⟨?_,?_⟩
    · have h := single_le_sum (f := fun i => term (n-i)) (fun i _ => nn _) mem
      simpa using h
    · calc score n ≤ ∑ i∈range n,term n*(((i:ℝ)+1)*r^i) := by
             apply sum_le_sum; intro i hi; have lt := mem_range.mp hi
             have ni : 0<n-i := Nat.sub_pos_of_lt lt
             have power : r^n=r^(n-i)*r^i := by rw [←pow_add,Nat.sub_add_cancel lt.le]
             have denom : 0<((n-i:ℕ):ℝ) := by exact_mod_cast ni
             have nreal : 0<(n:ℝ) := by exact_mod_cast pn
             dsimp only [term]; rw [power]; field_simp
             have id : ((n-i:ℕ):ℝ)=(n:ℝ)-i := Nat.cast_sub lt.le
             have le : (i:ℝ)+1≤n := by exact_mod_cast (show i+1≤n by omega)
             rw [id]; nlinarith only [mul_nonneg (show 0≤(n:ℝ)-i-1 by linarith only [le])
               (show 0≤(i:ℝ) by positivity)]
           _ = term n*(∑ i∈range n,((i:ℝ)+1)*r^i) := (mul_sum ..).symm
           _ ≤ term n*B := by
             apply mul_le_mul_of_nonneg_left _ (nn _); rw [←geom.tsum_eq]
             exact geom.summable.sum_le_tsum _ (fun _ _ => by positivity)
  let D := fun n : ℕ => (p/r)^n/(n:ℝ)^2
  have cancel n : mass n*(term n)^2=(1-p*r)*D n := by
    simp only [mass,term,D,mul_pow,div_pow]
    have rp := pow_ne_zero n pr.ne'; generalize r^n=R at rp ⊢
    by_cases z : n=0
    · subst n; simp
    · have nz : (n:ℝ)≠0 := by exact_mod_cast z
      field_simp [nz,rp]
  have low n : (1-p*r)*D n≤mass n*(score n)^2 := by
    rw [←cancel]; cases n with
    | zero => simp [term,score]
    | succ n =>
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn _) (bounds _ (by omega)).1 _)
        (by dsimp only [mass]; positivity)
  constructor
  · intro finite; by_contra! greater
    have sm := Summable.of_nonneg_of_le
      (fun n : ℕ => show 0≤(1-p*r)*D n by dsimp only [D]; positivity) low finite
    have ratio := (one_lt_div pr).mpr greater
    have dec := tendsto_pow_const_div_const_pow_of_one_lt 2 ratio
    have zero := sm.tendsto_atTop_zero.mul dec
    have const : (fun n : ℕ => (1-p*r)*D n*((n:ℝ)^2/(p/r)^n)) =ᶠ[atTop] fun _ => 1-p*r := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      dsimp only [D]; field_simp
    have lim := zero.congr' const
    have eq := tendsto_nhds_unique lim tendsto_const_nhds; linarith only [eq,stay]
  · intro below
    have major := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left ((1-p*r)*B^2)
    apply Summable.of_nonneg_of_le (fun i => by dsimp only [mass]; positivity) _ major
    intro n; cases n with
    | zero => simp [mass,score]
    | succ n =>
      have v := (bounds (n+1) (by omega)).2
      have pos : 0≤score (n+1) := sum_nonneg (fun _ _ => nn _)
      have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos v 2)
        (show 0≤mass (n+1) by dsimp [mass]; positivity)
      rw [mul_pow,←mul_assoc,cancel] at w; apply w.trans
      have le : (p/r)^(n+1)≤1 := pow_le_one₀ (div_nonneg pp.le pr.le) ((div_le_one pr).mpr below)
      have l : D (n+1)≤1/((n+1:ℕ):ℝ)^2 := div_le_div_of_nonneg_right le (sq_nonneg _)
      calc (1-p*r)*D (n+1)*B^2 ≤ (1-p*r)*(1/((n+1:ℕ):ℝ)^2)*B^2 :=
             mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l stay.le) (sq_nonneg _)
           _ = _ := by ring

end MathlibExt.Probability
