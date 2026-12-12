/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **The price of uniform Brier improvement is weighted squared distance to coherent forecasts.**
Given a finite nonempty outcome space, forecast finitely many event indicators with strictly
positive scoring weights. A coherent report gives the event marginals of a probability law on those
outcomes. There is a unique coherent report $b$ nearest to the original vector $a$ in the weighted
squared distance. It is also the unique report, coherent or not, maximizing the least weighted
squared-loss improvement over all outcomes. That improvement is the weighted squared distance from
$a$ to $b$. A law realizing $b$ is supported on outcomes attaining the minimum, and any competing
repair forfeits at least its weighted squared distance from $b$ in guaranteed gain.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks about centered squared errors. The sharp
uniform improvement and the closest coherent event forecast are proved here. -/
theorem forecast_dominance_price {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω]
    (E : I → Ω → Bool) (w a : I → ℝ) (pw : ∀ i, 0 < w i) :
    let bit := fun o i => if E i o then (1:ℝ) else 0
    let law := fun p : Ω → ℝ => (∀ o,0≤p o) ∧ (∑ o,p o)=1
    let ave := fun (p : Ω → ℝ) i => ∑ o,p o*bit o i
    let dist := fun (x y : I → ℝ) => ∑ i,w i*(x i-y i)^2
    let gain := fun z o => dist a (bit o)-dist z (bit o)
    let G := fun z => univ.inf' univ_nonempty (gain z)
    ∃ p,law p ∧ let b := ave p
      G b=dist a b ∧ (∀ z,G z+dist z b≤G b ∧ (G z=G b ↔ z=b)) ∧
      (∀ q,law q → dist a b+dist b (ave q)≤dist a (ave q)) ∧
      (∀ o,0<p o → gain b o=G b) ∧ (0<G b ↔ ¬∃ q,law q ∧ ave q=a) := by
  classical
  intro bit law ave dist gain G
  let S := Set.Icc (0 : Ω → ℝ) (fun _ => 1) ∩ {p | (∑ o,p o)=1}
  have mem p : p∈S ↔ law p := by
    constructor
    · rintro ⟨⟨a,_⟩,b⟩; exact ⟨a,b⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨a,fun i => (single_le_sum (s := univ) (fun j _ => a j) (mem_univ i)).trans_eq b⟩,b⟩
  let delta := fun o z : Ω => if z=o then (1:ℝ) else 0
  have okD o : law (delta o) := ⟨fun z => by dsimp only [delta]; split <;> norm_num,by simp [delta]⟩
  have avD o : ave (delta o)=bit o := by funext i; simp [ave,delta,ite_mul]
  have comp : IsCompact S := isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _ (fun i
    _ => continuous_apply i)) continuous_const)
  obtain ⟨p,mp,optimal⟩ := comp.exists_isMinOn ⟨_,(mem _).mpr (okD (Classical.arbitrary Ω))⟩
    (show Continuous (fun q => dist a (ave q)) by dsimp only [dist,ave]; fun_prop).continuousOn
  have lp := (mem p).mp mp; refine ⟨p,lp,?_⟩; intro b
  let cross := fun z : I → ℝ => ∑ i,w i*(b i-a i)*(z i-b i)
  have non x y : 0≤dist x y := sum_nonneg fun i _ => mul_nonneg (pw i).le (sq_nonneg _)
  have zero x y : dist x y=0 ↔ x=y := by
    constructor
    · intro h; funext i
      have e := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (pw j).le (sq_nonneg (x j-y
        j)))).mp h i (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (pw i).ne'))
    · rintro rfl; simp [dist]
  have dir q (lq : law q) : 0≤cross (ave q) := by
    let z := ave q; let H := dist z b; let c := cross z
    by_contra! neg; change c<0 at neg
    let t := min 1 (-c/(H+1)); have den : 0<H+1 := by linarith only [non z b]
    have pt : 0<t := lt_min zero_lt_one (div_pos (neg_pos.mpr neg) den)
    let r := fun o => (1-t)*p o+t*q o
    have lr : law r := ⟨fun o => add_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left ..)) (lp.1 o))
      (mul_nonneg pt.le (lq.1 o)),by
      dsimp only [r]; simp_rw [sum_add_distrib,←mul_sum,lp.2,lq.2]; ring⟩
    have av i : ave r i=b i+t*(z i-b i) := by
      dsimp only [ave,r,b,z]; simp_rw [add_mul,sum_add_distrib,mul_assoc,←mul_sum]; ring
    have term i : w i*(a i-ave r i)^2=w i*(a i-b i)^2+t*(2*(w i*(b i-a i)*(z i-b i)))+t^2*(w i*(z
      i-b i)^2) := by rw [av]; ring
    have f : dist a (ave r)=dist a b+t*(2*c)+t^2*H := by
      dsimp only [dist,c,H,cross]; simp_rw [term,sum_add_distrib,←mul_sum]
    have bd := (le_div_iff₀ den).mp (show t≤ -c/(H+1) from min_le_right ..)
    have h := optimal ((mem _).mpr lr); change dist a b≤dist a (ave r) at h
    nlinarith only [f,h,mul_pos pt (show 0< -(2*c+t*H) by linarith only [bd,neg,pt])]
  have formula z : dist a z=dist a b+dist b z+2*cross z := by
    dsimp only [dist,cross]; simp_rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _
    ring
  have better o : dist a b≤gain b o := by
    have h := dir _ (okD o); rw [avD] at h; dsimp only [gain]; linarith only [formula (bit o),h]
  have avg z : (∑ o,p o*gain z o)=dist a b-dist z b := by
    have term o i : w i*(a i-bit o i)^2-w i*(z i-bit o i)^2=
        w i*(a i-b i)^2-w i*(z i-b i)^2+2*w i*(z i-a i)*(bit o i-b i) := by ring
    dsimp only [gain,dist]; simp_rw [←sum_sub_distrib,term,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro i _
    let d := w i*(a i-b i)^2-w i*(z i-b i)^2; let K := 2*w i*(z i-a i)
    have split o : p o*(d+K*(bit o i-b i))=p o*d+K*(p o*bit o i)-p o*(K*b i) := by ring
    change (∑ o,p o*(d+K*(bit o i-b i)))=d
    simp_rw [split,sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,lp.2,one_mul]
    change d+K*b i-K*b i=d; ring
  have price z : G z≤dist a b-dist z b := by
    rw [←avg]
    have h := sum_le_sum (s := univ) (fun o _ => mul_le_mul_of_nonneg_left (inf'_le (gain z)
      (mem_univ o)) (lp.1 o))
    change (∑ i,p i*G z)≤_ at h; rw [←sum_mul,lp.2,one_mul] at h; exact h
  have value : G b=dist a b := by
    have le := price b; rw [(zero b b).mpr rfl,sub_zero] at le
    exact le_antisymm le (le_inf' _ _ (fun o _ => better o))
  refine ⟨value,fun z => ⟨by linarith only [price z,value],⟨?_,fun h => h ▸ rfl⟩⟩,?_,?_,?_⟩
  · intro h; apply (zero z b).mp; linarith only [price z,value,h,non z b]
  · intro q lq; linarith only [formula (ave q),dir q lq]
  · intro o po; have h := avg b; rw [(zero b b).mpr rfl,sub_zero,←value] at h
    have e := (sum_eq_sum_iff_of_le (s := univ) (fun o _ => mul_le_mul_of_nonneg_left (inf'_le
      (gain b) (mem_univ o)) (lp.1 o))).mp
      (show (∑ o,p o*G b)=∑ o,p o*gain b o by rw [←sum_mul,lp.2,one_mul,h]) o (mem_univ o)
    exact (mul_left_cancel₀ po.ne' e).symm
  · rw [value]; constructor
    · rintro h ⟨q,lq,hit⟩; have u := optimal ((mem _).mpr lq); change dist a b≤dist a (ave q) at u
      rw [hit,(zero a a).mpr rfl] at u; exact h.not_ge u
    · intro no; exact lt_of_le_of_ne (non a b) (fun e => no ⟨p,lp,((zero a b).mp e.symm).symm⟩)

end MathlibExt.Probability
