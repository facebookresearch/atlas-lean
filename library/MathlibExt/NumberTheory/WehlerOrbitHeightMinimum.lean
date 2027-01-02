/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.Order.Round
public import MathlibExt.NumberTheory.DiophantineApproximation.DistToNearestInt
import Mathlib.Tactic

namespace MetaMathlibExt
namespace WehlerHeight
noncomputable section
public def alpha : ℝ := 2+Real.sqrt 3
private lemma gt : 1<alpha := by unfold alpha; linarith [Real.sqrt_nonneg 3]
private lemma pos : 0<alpha := zero_lt_one.trans gt
private lemma rel : alpha^2-4*alpha+1=0 := by
  unfold alpha; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
/-- The first reflection of the two height components. -/
public def S (p : ℝ × ℝ) := (p.2 / alpha, alpha * p.1)
/-- The second reflection of the two height components. -/
public def T (p : ℝ × ℝ) := (alpha * p.2, p.1 / alpha)
/-- Applying the two reflections successively any finite number of times. -/
public inductive Reach (p : ℝ × ℝ) : ℝ × ℝ → Prop
  | start : Reach p p
  | first {q} : Reach p q → Reach p (S q)
  | second {q} : Reach p q → Reach p (T q)
private def atIndex (u v : ℝ) (k : ℤ) := if Even k then (u*alpha^k,v/alpha^k) else (v/alpha^k,
    u*alpha^k)
private lemma neighbors (u v : ℝ) (k : ℤ) :
    (S (atIndex u v k)=atIndex u v (k+1) ∧ T (atIndex u v k)=atIndex u v (k-1)) ∨
    (T (atIndex u v k)=atIndex u v (k+1) ∧ S (atIndex u v k)=atIndex u v (k-1)) := by
  by_cases e : Even k
  · left; have a : ¬Even (k+1) := by simpa [Int.even_add] using e
    have b : ¬Even (k-1) := by simpa [Int.even_sub] using e
    dsimp only [S,T]; simp only [atIndex,e,a,b,ite_true,ite_false,Prod.mk.injEq]
    simp only [zpow_add₀ pos.ne',zpow_sub₀ pos.ne',zpow_one]
    constructor <;> constructor <;> field_simp [pos.ne']
  · right; have a : Even (k+1) := by simpa [Int.even_add] using e
    have b : Even (k-1) := by simpa [Int.even_sub] using e
    dsimp only [S,T]; simp only [atIndex,e,a,b,ite_true,ite_false,Prod.mk.injEq]
    simp only [zpow_add₀ pos.ne',zpow_sub₀ pos.ne',zpow_one]
    constructor <;> constructor <;> field_simp [pos.ne']
private lemma reach (u v : ℝ) (q : ℝ × ℝ) : Reach (u, v) q ↔ ∃ k : ℤ, q = atIndex u v k := by
  constructor
  · intro h; induction h with
    | start => exact ⟨0,by simp [atIndex]⟩
    | first h ih =>
      obtain ⟨k,rfl⟩ := ih; rcases neighbors u v k with p|p
      · exact ⟨_,p.1⟩
      · exact ⟨_,p.2⟩
    | second h ih =>
      obtain ⟨k,rfl⟩ := ih; rcases neighbors u v k with p|p
      · exact ⟨_,p.2⟩
      · exact ⟨_,p.1⟩
  · rintro ⟨k,rfl⟩; induction k using Int.induction_on with
    | zero => simpa [atIndex] using Reach.start (p:=(u,v))
    | succ k ih =>
      rcases neighbors u v k with p|p
      · rw [←p.1]; exact ih.first
      · rw [←p.1]; exact ih.second
    | pred k ih =>
      rcases neighbors u v (-(k:ℤ)) with p|p
      · rw [←p.2]; exact ih.second
      · rw [←p.2]; exact ih.first
/-- Center of the height progression, in units of log α. -/
public def center (u v : ℝ) := Real.logb alpha (u/Real.sqrt (u*v))
public abbrev distance (r : ℝ) := MetaMathlibExt.distToNearestInt r
/-- Sum of two reciprocal real powers of α. -/
public def wave (z : ℝ) := alpha^z+alpha^(-z)
private lemma wave_eq (z : ℝ) : wave z=2*Real.cosh (Real.log alpha*z) := by
  rw [wave,Real.cosh_eq,Real.rpow_def_of_pos pos,Real.rpow_def_of_pos pos]; ring_nf
private lemma cmp (z w : ℝ) : wave z≤wave w ↔ |z|≤|w| := by
  rw [wave_eq,wave_eq,mul_le_mul_iff_right₀ (by norm_num : 0<(2:ℝ)),Real.cosh_le_cosh,abs_mul,
    abs_mul]
  exact mul_le_mul_iff_right₀ (abs_pos.mpr (Real.log_pos gt).ne')
private lemma sum (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (k : ℤ) :
    (atIndex u v k).1+(atIndex u v k).2=Real.sqrt (u*v)*wave (center u v+k) := by
  let b := Real.sqrt (u*v); have bp : 0<b := Real.sqrt_pos.2 (mul_pos hu hv)
  have bs : b^2=u*v := Real.sq_sqrt (mul_nonneg hu.le hv.le)
  have e : alpha^(center u v)=u/b := Real.rpow_logb pos (ne_of_gt gt) (div_pos hu bp)
  have h : v=b*(b/u) := by field_simp; nlinarith
  unfold wave; rw [Real.rpow_neg pos.le,Real.rpow_add pos,e,Real.rpow_intCast]
  change _=b*_; unfold atIndex
  split_ifs <;> dsimp <;> field_simp [bp.ne',hu.ne',zpow_ne_zero _ pos.ne'] <;> nlinarith [bs]
private lemma half : wave (1/2)=Real.sqrt 6 := by
  have hp : 0<alpha^(1/2:ℝ) := Real.rpow_pos_of_pos pos _
  have e : (alpha^(1/2:ℝ))^2=alpha := by rw [←Real.rpow_natCast,←Real.rpow_mul pos.le]; norm_num
  have he : alpha+alpha⁻¹=4 := by field_simp [pos.ne']; nlinarith [rel]
  rw [wave,Real.rpow_neg pos.le]; apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]; field_simp [hp.ne']; nlinarith [rel,e]
private lemma minimum (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    IsLeast {z : ℝ | ∃ q,Reach (u,v) q ∧ z=q.1+q.2} (Real.sqrt (u*v)*wave (distance
      (center u v))) := by
  let r := center u v; let k := -(round r)
  have w : wave (distance r)=wave (r+(k:ℝ)) := by
    apply le_antisymm <;> apply (cmp ..).mpr <;> simp [k,distance,distToNearestInt,sub_eq_add_neg]
  constructor
  · refine ⟨atIndex u v k,(reach ..).mpr ⟨k,rfl⟩,?_⟩; rw [sum u v hu hv]; rw [w]
  · rintro z ⟨q,h,rfl⟩; obtain ⟨j,rfl⟩ := (reach ..).mp h; rw [sum u v hu hv]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _); apply (cmp ..).mpr
    simpa [distance,distToNearestInt,sub_eq_add_neg] using round_le r (-j)
private lemma bounds (r : ℝ) : 2≤wave (distance r) ∧ wave (distance r)≤Real.sqrt 6 := by
  have w : wave 0=2 := by norm_num [wave]
  constructor
  · rw [←w,cmp]; simp
  · rw [←half,cmp]; simpa [distance,distToNearestInt] using abs_sub_round r
/-- The height pairs on the orbit of (1,1), indexed without repetition. -/
public def hpair (k : ℤ) : ℝ×ℝ := (alpha^k,(alpha^k)⁻¹)
private lemma unitOrbit (q : ℝ × ℝ) : Reach (1, 1) q ↔ ∃ k, q = hpair k := by
  rw [reach]; constructor
  · rintro ⟨k,rfl⟩; by_cases e : Even k
    · exact ⟨k,by simp [atIndex,hpair,e]⟩
    · exact ⟨-k,by simp [atIndex,hpair,e]⟩
  · rintro ⟨k,rfl⟩; by_cases e : Even k
    · exact ⟨k,by simp [atIndex,hpair,e]⟩
    · exact ⟨-k,by simp [atIndex,hpair,e]⟩
private lemma wfour : wave 4=194 := by
  have z : alpha+alpha⁻¹=4 := by field_simp [pos.ne']; nlinarith [rel]
  rw [wave,Real.rpow_neg pos.le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp [pos.ne']; nlinarith only [rel,congrArg (fun x => x^2) rel,congrArg (fun x => x^4) rel]
private lemma finiteCount : {q : ℝ×ℝ | Reach (1,1) q ∧ q.1+q.2≤194}=hpair '' (Finset.Icc
    (-4:ℤ) 4:Set ℤ) := by
  ext q; constructor
  · rintro ⟨h,b⟩; obtain ⟨k,rfl⟩ := (unitOrbit _).mp h; refine ⟨k,?_,rfl⟩
    change alpha^k+(alpha^k)⁻¹≤194 at b; rw [←wfour,←Real.rpow_intCast,←Real.rpow_neg pos.le] at b
    change wave (k:ℝ)≤wave 4 at b; rw [cmp,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_le] at b
    apply Finset.mem_Icc.mpr; exact_mod_cast b
  · rintro ⟨k,h,rfl⟩; refine ⟨(unitOrbit _).mpr ⟨k,rfl⟩,?_⟩
    have b : -4≤k ∧ k≤4 := Finset.mem_Icc.mp h
    have w : wave (k:ℝ)≤wave 4 := by
      apply (cmp ..).mpr; rw [abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_le]; exact_mod_cast b
    simpa [wave,hpair,Real.rpow_neg pos.le,wfour] using w.trans_eq wfour
private lemma endpoints : wave (distance (center 1 1))=2 ∧ wave (distance
    (center alpha 1))=Real.sqrt 6 := by
  have rt : alpha / Real.sqrt alpha=Real.sqrt alpha := by
    apply (div_eq_iff (Real.sqrt_pos.mpr pos).ne').mpr; rw [←sq,Real.sq_sqrt pos.le]
  have cent : center alpha 1=1/2 := by
    unfold center; rw [mul_one,rt,Real.sqrt_eq_rpow,Real.logb_rpow pos gt.ne']
  rw [cent]; constructor
  · norm_num [wave,distance,distToNearestInt,center]
  · rw [←half]; congr 1; norm_num [distance,distToNearestInt,round_eq]
private lemma sums : (Finset.Icc (-4:ℤ) 4).image (fun k => (hpair k).1+(hpair k).2)={2,4,14,
    52,194} := by
  have recurrence (k : ℕ) : wave ((k:ℝ)+2)=4*wave ((k:ℝ)+1)-wave (k:ℝ) := by
    have h : alpha+alpha⁻¹=4 := by field_simp [pos.ne']; nlinarith [rel]
    rw [←h]; simp only [wave,Real.rpow_neg pos.le,Real.rpow_add pos,Real.rpow_two,
      Real.rpow_one,Real.rpow_natCast]; field_simp [pos.ne']; ring
  have h0 : wave 0=2 := by norm_num [wave]
  have h1 : wave 1=4 := by
    rw [wave,Real.rpow_neg pos.le,Real.rpow_one]; field_simp [pos.ne']; nlinarith [rel]
  have h2 := recurrence 0; have h3 := recurrence 1; have h4 := wfour
  norm_num [h0,h1] at h2; norm_num [h1,h2] at h3
  have ev (k : ℤ) : (hpair k).1+(hpair k).2=wave |(k:ℝ)| := by
    have a : wave (k:ℝ)=wave |(k:ℝ)| := le_antisymm ((cmp ..).mpr (by simp)) ((cmp ..).mpr
      (by simp))
    rw [←a]; simp [hpair,wave,Real.rpow_neg pos.le]
  have all : Finset.Icc (-4:ℤ) 4={-4,-3,-2,-1,0,1,2,3,4} := by decide
  simp only [all,Finset.image_insert,Finset.image_singleton,ev]; norm_num [h0,h1,h2,h3,h4]
end
end WehlerHeight
open WehlerHeight

/-- **The sharp minimum and a finite count for the two Wehler height transformations.**
Let α=2+√3, and put S(u,v)=(v/α,αu) and T(u,v)=(αv,u/α) for positive u,v. Set
r=log_α(u/√(uv)) and let d be its distance to the nearest integer. In the orbit generated by S
and T the minimum of the sum of the components is √(uv)(αᵈ+α⁻ᵈ). After division by √(uv),
the minimum lies between 2 and √6. The endpoints occur for (1,1) and (α,1), respectively,
as positive pairs; there is no assertion that these are the heights of points on a K3 surface.

Starting at (1,1), the pairs are (αᵏ,α⁻ᵏ) for integer k. Exactly nine have sum at most 194:
the exponents run from −4 through 4. Their five distinct sums are 2,4,14,52,194.

Source: J. H. Silverman, *Dynamics and Canonical Heights on K3 Surfaces with Noncommuting
Involutions*, [slides 8, 11 and 16](https://www.math.brown.edu/johsilve/Presentations/K3TalkBanff08.pdf#page=18).
The transformation laws for geometric heights are inputs; the positive-pair calculation is exact. -/
public theorem the_sharp_minimum_and_a_finite_count_for_the_two_wehler_height_transformations :
    (∀ u v : ℝ,0<u → 0<v → IsLeast {z : ℝ | ∃ q,Reach (u,v) q ∧ z=q.1+q.2} (Real.sqrt
      (u*v)*wave (distance (center u v)))) ∧
    (∀ r,2≤wave (distance r) ∧ wave (distance r)≤Real.sqrt 6) ∧
    {q : ℝ×ℝ | Reach (1,1) q ∧ q.1+q.2≤194}=hpair '' (Finset.Icc (-4:ℤ) 4:Set ℤ) ∧
    {q : ℝ×ℝ | Reach (1,1) q ∧ q.1+q.2≤194}.ncard=9 ∧
    (wave (distance (center 1 1))=2 ∧ wave (distance (center alpha 1))=Real.sqrt 6) ∧
    (Finset.Icc (-4:ℤ) 4).image (fun k => (hpair k).1+(hpair k).2)={2,4,14,52,194} := by
  classical
  refine ⟨minimum,bounds,finiteCount,?_,endpoints,sums⟩
  rw [finiteCount,←Finset.coe_image,Set.ncard_coe_finset,Finset.card_image_of_injective]
  · decide
  · intro a b h; have eq := congrArg Prod.fst h; change alpha^a=alpha^b at eq
    exact (zpow_right_injective₀ pos gt.ne') eq
end MetaMathlibExt
