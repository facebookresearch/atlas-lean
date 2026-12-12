/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Exit thresholds in a many-reading minimax pool with unknown common-shock signs.**
Assume $0<r<1$. All readings estimate the same mean without bias. The private shocks and the
common shock are centered, have unit variance and are pairwise uncorrelated. Every loading-sign
pattern is allowed. Reading $i$ has positive precision $u_i$ (inverse noise standard deviation).
Write
$y_i$ for its linear weight times its noise standard deviation, so unbiasedness is
$\sum u_i y_i=1$. A private unit-variance component contributes fraction $1-r$ of each
variance; a common component contributes fraction $r$, with unknown loading signs.
The unique minimax standardized weights are proportional to $(u_i-z)_+$, where
$(1-r)z=r\sum_i(u_i-z)_+$. Reading $i$ is used exactly below the explicit correlation
threshold $u_i/(u_i+\sum_j(u_j-u_i)_+)$. Signed candidate weights are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
coordinatewise exit levels and optimal weights of a many-reading pool under a common correlation
bound is proved here. -/
theorem correlation_pool_exit_levels (n : ℕ) (u : Fin (n + 3) → ℝ) (pu : ∀ i, 0 < u i)
    (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
    let g := fun z i => max 0 (u i-z)
    let F := fun y : Fin (n+3) → ℝ => (1-r)*(∑ i,(y i)^2)+r*(∑ i,|y i|)^2
    let pay := fun (y : Fin (n+3) → ℝ) (s : Fin (n+3) → Bool) =>
      (1-r)*(∑ i,(y i)^2)+r*(∑ i,if s i then y i else -y i)^2
    ∃ z>0,(1-r)*z=r*(∑ i,g z i) ∧
      let D := ∑ i,u i*g z i; let Y := fun i => g z i/D
      (∑ i,u i*Y i)=1 ∧ (∀ i,0<Y i ↔ r<u i/(u i+∑ j,g (u i) j)) ∧
        (∀ y,IsGreatest (Set.range (pay y)) (F y)) ∧
        ∀ y,(∑ i,u i*y i)=1 → F Y≤F y ∧ (F Y=F y ↔ y=Y) := by
  classical
  intro g F pay; have q := sub_pos.mpr hr.2
  let B := fun z => (1-r)*z-r*∑ i,g z i
  have strict : StrictMono B := by
    intro x y xy; have l := sum_le_sum (s := univ) (fun i _ =>
      max_le_max (le_rfl (a := (0:ℝ))) (sub_le_sub_left xy.le (u i)))
    dsimp only [B,g]
    linarith only [mul_lt_mul_of_pos_left xy q,mul_le_mul_of_nonneg_left l hr.1.le]
  let H := ∑ i,u i; have ph : 0<H := sum_pos (fun i _ => pu _) univ_nonempty
  have end0 : B 0<0 := by
    dsimp only [B,g]; simp only [sub_zero,max_eq_right (pu _).le,mul_zero,zero_sub,neg_neg_iff_pos]
    exact mul_pos hr.1 ph
  have upper i : u i≤H := single_le_sum (fun i _ => (pu i).le) (mem_univ i)
  have endH : 0<B H := by
    dsimp only [B,g]
    simp_rw [max_eq_left (sub_nonpos.mpr (upper _)),sum_const_zero,mul_zero,sub_zero]
    exact mul_pos q ph
  obtain ⟨z,hz,zero⟩ := intermediate_value_Icc ph.le (f := B) (by dsimp only [B,g]; fun_prop)
    ⟨end0.le,endH.le⟩
  have pz : 0<z := hz.1.lt_of_ne (by rintro rfl; linarith only [end0,zero])
  have bal : (1-r)*z=r*∑ i,g z i := sub_eq_zero.mp zero
  refine ⟨z,pz,bal,?_⟩; intro D Y
  have nn v i : 0≤g v i := le_max_left ..
  have cell i : u i*g z i=(g z i)^2+z*g z i := by dsimp only [g]; rw [max_def]; split_ifs <;> ring
  have norm : D=(∑ i,(g z i)^2)+z*(∑ i,g z i) := by
    dsimp only [D]; simp_rw [cell,sum_add_distrib,←mul_sum]
  have gs : 0<∑ i,g z i := pos_of_mul_pos_right (bal ▸ mul_pos q pz) hr.1.le
  have pd : 0<D := norm ▸ add_pos_of_nonneg_of_pos (sum_nonneg (fun i _ => sq_nonneg _))
    (mul_pos pz gs)
  have normY : (∑ i,u i*Y i)=1 := by
    dsimp only [Y]; simp_rw [←mul_div_assoc,←sum_div]; exact div_self pd.ne'
  have sy : (∑ i,|Y i|)=(∑ i,g z i)/D := by
    dsimp only [Y]; simp_rw [abs_of_nonneg (div_nonneg (nn _ _) pd.le),←sum_div]
  have den i : 0<u i+∑ j,g (u i) j :=
    add_pos_of_pos_of_nonneg (pu i) (sum_nonneg (fun j _ => nn _ _))
  refine ⟨normY,fun i => ?_,fun y => ?_,?_⟩
  · rw [lt_div_iff₀ (den i)]; have eq : 0<B (u i) ↔ z<u i := by rw [←zero,strict.lt_iff_lt]
    dsimp only [Y,g]
    rw [div_pos_iff_of_pos_right pd,lt_max_iff,lt_self_iff_false,false_or,sub_pos,←eq]
    dsimp only [B]; constructor <;> intro h <;> linarith only [h]
  · let s := fun i => decide (0≤y i); refine ⟨⟨s,?_⟩,?_⟩
    · have p i : (if s i then y i else -y i)=|y i| := by
        by_cases h : 0≤y i; · simp [s,h,abs_of_nonneg h]
        simp [s,h,abs_of_neg (lt_of_not_ge h)]
      dsimp only [pay,F]; simp_rw [p]
    · rintro _ ⟨s,rfl⟩; let v := fun i => if s i then y i else -y i
      have a i : |v i|=|y i| := by dsimp only [v]; split_ifs <;> simp
      have bound := Finset.abs_sum_le_sum_abs v univ; simp_rw [a] at bound
      change (1-r)*(∑ i,y i^2)+r*(∑ i,v i)^2≤(1-r)*(∑ i,y i^2)+r*(∑ i,|y i|)^2
      have s2 : (∑ i,v i)^2≤(∑ i,|y i|)^2 := sq_le_sq.mpr (by
        rwa [abs_of_nonneg (sum_nonneg (fun i _ => abs_nonneg (y i)))])
      exact add_le_add_right (mul_le_mul_of_nonneg_left s2 hr.1.le) _
  · intro y unit
    let A := ∑ i,|y i|; let a := ∑ i,|Y i|
    have e0 : r*a=(1-r)*z/D := by dsimp only [a]; rw [sy,bal]; ring
    have dual i : u i*y i≤g z i*y i+z*|y i| := by
      dsimp only [g]; by_cases h : z≤u i
      · rw [max_eq_right (sub_nonneg.mpr h)]
        linarith only [mul_le_mul_of_nonneg_left (le_abs_self (y i)) pz.le]
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),zero_mul,zero_add];
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (pu i).le).trans
          (mul_le_mul_of_nonneg_right (le_of_not_ge h) (abs_nonneg _))
    have dualSum := sum_le_sum (s := univ) (fun i _ => dual i)
    rw [unit,sum_add_distrib,←mul_sum] at dualSum
    have dot : (∑ i,g z i*Y i)+z*a=1 := by
      have term i : g z i*Y i=(g z i)^2/D := by dsimp only [Y]; ring
      simp_rw [term,←sum_div]; dsimp only [a]; rw [sy,←mul_div_assoc,←add_div,←norm,div_self pd.ne']
    have resid := sum_nonneg (s := univ) (fun i _ => sq_nonneg (y i-Y i))
    have expand : (∑ i,(y i)^2)-(∑ i,(Y i)^2)=(∑ i,(y i-Y i)^2)+
        (2/D)*((∑ i,g z i*y i)-(∑ i,g z i*Y i)) := by
      have term i : y i^2-Y i^2=(y i-Y i)^2+(2/D)*(g z i*y i-g z i*Y i) := by
        dsimp only [Y]; ring
      rw [←sum_sub_distrib]; simp_rw [term,sum_add_distrib,←mul_sum,sum_sub_distrib]
    have linear : 0≤(1-r)*((∑ i,g z i*y i)-(∑ i,g z i*Y i))/D+r*a*(A-a) := by
      rw [e0]; have h := mul_nonneg (div_nonneg q.le pd.le)
        (show 0≤(∑ i,g z i*y i)+z*A-((∑ i,g z i*Y i)+z*a) by linarith only [dualSum,dot])
      convert h using 1; ring
    have gap : (1-r)*(∑ i,(y i-Y i)^2)≤F y-F Y := by
      dsimp only [F]; change _≤(1-r)*_+r*A^2-((1-r)*_+r*a^2)
      have eq := congrArg ((1-r)*·) expand
      simp only [div_eq_mul_inv] at eq linear
      linarith only [eq,mul_nonneg hr.1.le (sq_nonneg (A-a)),linear]
    have lower := (mul_nonneg q.le resid).trans gap
    refine ⟨sub_nonneg.mp lower,⟨fun e => ?_,fun e => e ▸ rfl⟩⟩
    rw [←e,sub_self] at gap; have zeroS := le_antisymm (nonpos_of_mul_nonpos_right gap q) resid
    funext i
    have v := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i-Y i))).mp zeroS i (mem_univ i)
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp v)

end MathlibExt.Probability
