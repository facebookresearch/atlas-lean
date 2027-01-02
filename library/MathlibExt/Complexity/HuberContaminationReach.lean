/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Attainable clipped-score locations under point contamination.**
Nominal locations lie in $[l,h]$ and have nonnegative weights summing to one. A Huber
location solves the zero-score equation with residuals clipped to $[-d,d]$ with $d>0$.
Replace a fraction $e\in(0,1)$ of the law by an atom at any location. The resulting set of
possible score roots is exactly the band $|(1-e)S(t)|\le ed$ for the nominal score
$S$. Each point of the band has an explicit realizing atom. Below half contamination
the band is a nonempty closed bounded interval; at or above half every point is possible.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23, pp. 37–38, asks about distances between probability
densities on the binary cube. The attainable set of clipped-score location estimates under
arbitrary point contamination is proved here. -/
theorem huber_contamination_reach {I : Type*} [Fintype I] (p y : I → ℝ)
    (nn : ∀ i, 0 ≤ p i) (unit : (∑ i, p i) = 1) (l h : ℝ) (lh : l ≤ h)
    (data : ∀ i, y i ∈ Set.Icc l h) (d e : ℝ) (pd : 0 < d) (pe : e ∈ Set.Ioo 0 1) :
    let C := fun x : ℝ => max (-d) (min d x)
    let S := fun t => ∑ i,p i*C (t-y i)
    let fit := fun (z t : ℝ) => (1-e)*S t+e*C (t-z)=0
    let R := {t | ∃ z,fit z t}
    (∀ t,t∈R ↔ |(1-e)*S t|≤e*d) ∧ (∀ t∈R,fit (t+(1-e)*S t/e) t) ∧
      (e<1/2 → ∃ a b,l-d≤a ∧ a≤b ∧ b≤h+d ∧ R=Set.Icc a b) ∧
      (R=Set.univ ↔ 1/2≤e) := by
  classical
  intro C S fit R
  have rem := sub_pos.mpr pe.2
  have cb x : C x∈Icc (-d) d := ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have fixed x (hx : x∈Icc (-d) d) : C x=x := by
    dsimp only [C]; rw [min_eq_right hx.2,max_eq_right hx.1]
  have witness t (v : |(1-e)*S t|≤e*d) : fit (t+(1-e)*S t/e) t := by
    have m := abs_le.mp v; have inB : -((1-e)*S t)/e∈Icc (-d) d :=
      ⟨(le_div_iff₀ pe.1).mpr (by linarith only [m.2]),
        (div_le_iff₀ pe.1).mpr (by linarith only [m.1])⟩
    dsimp only [fit]; rw [show t-(t+(1-e)*S t/e)= -((1-e)*S t)/e by ring,fixed _ inB]
    field_simp [pe.1.ne']; ring
  have band t : t∈R ↔ |(1-e)*S t|≤e*d := by
    refine ⟨fun ⟨z,f⟩ => ?_,fun h => ⟨_,witness _ h⟩⟩; dsimp only [fit] at f
    rw [abs_le]; have m := cb (t-z); constructor <;>
      linarith only [f,mul_le_mul_of_nonneg_left m.1 pe.1.le,mul_le_mul_of_nonneg_left m.2 pe.1.le]
  have co (x : ℝ) : (∑ i,p i*x)=x := by rw [←sum_mul,unit,one_mul]
  have sb t : S t∈Icc (-d) d := by
    constructor
    · rw [←co (-d)]; exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cb _).1 (nn i))
    · rw [←co d]; exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cb _).2 (nn i))
  have mono : Monotone S := fun u v uv => sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right uv _))) (nn i))
  have sc : Continuous S := by dsimp only [S,C]; fun_prop
  have neg t (low : t≤l-d) : S t= -d := by
    dsimp only [S,C]; convert co (-d) using 1; apply sum_congr rfl; intro i _
    rw [max_eq_left (le_trans (min_le_right ..) (by linarith only [low,(data i).1]))]
  have pos t (high : h+d≤t) : S t=d := by
    dsimp only [S,C]; convert co d using 1; apply sum_congr rfl; intro i _
    rw [min_eq_left (by linarith only [high,(data i).2]),max_eq_right (by linarith)]
  have bounded (small : e<1/2) : R⊆Icc (l-d) (h+d) := by
    intro t ht; have v := abs_le.mp ((band t).mp ht); constructor
    · by_contra! low; rw [neg t low.le] at v
      nlinarith only [v.1,mul_pos (show 0<1-2*e by linarith) pd]
    · by_contra! high; rw [pos t high.le] at v
      nlinarith only [v.2,mul_pos (show 0<1-2*e by linarith) pd]
  have interval (small : e<1/2) : ∃ a b,l-d≤a ∧ a≤b ∧ b≤h+d ∧ R=Icc a b := by
    have z := intermediate_value_Icc (by linarith : l-d≤h+d) sc.continuousOn
    obtain ⟨t,_,zero⟩ := z (show (0:ℝ)∈Icc (S (l-d)) (S (h+d)) by
      rw [neg _ le_rfl,pos _ le_rfl]; constructor <;> linarith)
    have non : R.Nonempty := ⟨t,(band _).mpr (by
      rw [zero,mul_zero,abs_zero]; exact mul_nonneg pe.1.le pd.le)⟩
    have re : R={t | |(1-e)*S t|≤e*d} := Set.ext band
    have closed : IsClosed R := by
      rw [re]; exact isClosed_le ((sc.const_mul _).abs) continuous_const
    have compact := isCompact_Icc.of_isClosed_subset closed (bounded small)
    obtain ⟨a,ha⟩ := compact.exists_isLeast non; obtain ⟨b,hb⟩ := compact.exists_isGreatest non
    refine ⟨a,b,(bounded small ha.1).1,ha.2 hb.1,(bounded small hb.1).2,Set.ext fun u => ?_⟩
    refine ⟨fun hu => ⟨ha.2 hu,hb.2 hu⟩,fun hu => (band u).mpr (abs_le.mpr ⟨?_,?_⟩)⟩
    · exact (abs_le.mp ((band _).mp ha.1)).1.trans (mul_le_mul_of_nonneg_left (mono hu.1) rem.le)
    · exact (mul_le_mul_of_nonneg_left (mono hu.2) rem.le).trans (abs_le.mp ((band _).mp hb.1)).2
  refine ⟨band,fun t h => witness t ((band t).mp h),interval,⟨?_,?_⟩⟩
  · intro full; by_contra! small
    have v := bounded small (show h+d+1∈R by rw [full]; exact Set.mem_univ _); linarith only [v.2]
  · intro big; apply Set.eq_univ_of_forall; intro t; apply (band t).mpr
    rw [abs_mul,abs_of_pos rem]; have k := mul_le_mul_of_nonneg_left (abs_le.mpr (sb t)) rem.le
    nlinarith only [k,mul_nonneg (show 0≤2*e-1 by linarith) pd.le]

end MathlibExt.Probability
