/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **One noisy report admits a sharp uniform oracle regret of $1/27$.**
The unknown Bernoulli bias is $p$. One randomized-response bit has positive chance
$1/2+k(p-1/2)$ with unknown reliability $k\in[0,1]$. A report rule returns $x$ or $y$.
Compare its quadratic risk with the known-reliability minimax baseline $O(k)$ below. The
unique rule within $1/27$ of that baseline at every reliability uses reports $1/2\pm d$,
where $d=1/(3\sqrt3)$. No smaller uniform regret is possible. The tight comparison includes
an interior reliability, not merely the clean and fully randomized channels.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662, poses minimax quadratic estimation of a coin bias.
Proved here: the sharp adaptation regret when the response reliability is not supplied.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem blind_single_report_oracle_regret :
    let I := Icc (0:ℝ) 1; let d := Real.sqrt 3/9
    let O := fun k : ℝ => if 2*k^2≤1 then (1-k^2)/4 else 1/(16*k^2)
    let R := fun (x y k p : ℝ) => let q := 1/2+k*(p-1/2); (1-q)*(x-p)^2+q*(y-p)^2
    let ok := fun x y C => ∀ k∈I,∀ p∈I,R x y k p≤O k+C
    IsLeast {C | ∃ x y : ℝ,ok x y C} (1/27) ∧
      ∀ x y : ℝ,ok x y (1/27) ↔ x=1/2-d ∧ y=1/2+d := by
  intro I d O R ok; let s := Real.sqrt 3/2
  have root := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have dp : 0<d := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have ds : d^2=1/27 := by dsimp only [d]; linear_combination root/81
  have sq : s^2=3/4 := by dsimp only [s]; linear_combination root/4
  have sd : s*d=1/6 := by dsimp only [s,d]; linear_combination root/18
  have sp : 0<s := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have su : s<1 := by nlinarith only [sq,sq_nonneg (s-1)]
  have du : 4*d<1 := by nlinarith only [ds,sq_nonneg (4*d-1)]
  have attain : ok (1/2-d) (1/2+d) (1/27) := by
    intro k ki p pi; have coeff : 0≤1-4*k*d := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ki.2) dp.le,du]
    have moment : (p-1/2)^2≤1/4 := by nlinarith only [mul_nonneg pi.1 (sub_nonneg.mpr pi.2)]
    have e : R (1/2-d) (1/2+d) k p=d^2+(1-4*k*d)*(p-1/2)^2 := by dsimp only [R]; ring
    rw [e,ds]; have l := mul_le_mul_of_nonneg_left moment coeff
    dsimp only [O]; split_ifs with small
    · have low : k≤4*d := (sq_le_sq₀ ki.1 (by positivity)).mp (by nlinarith only [ds,small])
      nlinarith only [l,mul_nonneg ki.1 (sub_nonneg.mpr low)]
    · have kp : 0<k := by
        by_contra! no; have z := le_antisymm no ki.1; rw [z] at small; norm_num at small
      have factor : 16*d*k^3-4*k^2+1=16*d*(k-s)^2*(k+s/2) := by
        linear_combination 24*k^2*sd-8*s^2*sd-4*sq/3
      have num : 0≤16*d*k^3-4*k^2+1 := factor ▸ by positivity
      have h : 1/4-k*d≤1/(16*k^2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [num])
      linarith only [l,h]
  have unique x y (good : ok x y (1/27)) : x=1/2-d ∧ y=1/2+d := by
    let z := (x+y)/2-1/2; let a := (y-x)/2
    have avg k : (R x y k 0+R x y k 1)/2=z^2+a^2+1/4-k*a := by dsimp only [R,z,a]; ring
    have atK k (ki : k∈I) : z^2+a^2+1/4-k*a≤O k+1/27 := by
      linarith only [avg k,good k ki 0 ⟨le_rfl,zero_le_one⟩,good k ki 1 ⟨zero_le_one,le_rfl⟩]
    have low := atK 0 ⟨le_rfl,zero_le_one⟩; norm_num [O] at low
    have high := atK s ⟨sp.le,su.le⟩
    rw [show O s=1/12 by dsimp only [O]; rw [sq]; norm_num] at high
    have ad : a≤d := by
      by_contra! gt
      nlinarith only [low,ds,sq_nonneg z,mul_pos (sub_pos.mpr gt)
        (show 0<a+d by linarith only [gt,dp])]
    have big : 2*d<s := by
      dsimp only [d,s]; linarith only [Real.sqrt_pos.mpr (by norm_num : 0<(3:ℝ))]
    have eq : a=d := by
      by_contra! ne; have gt := lt_of_le_of_ne ad ne
      nlinarith only [high,ds,sd,sq_nonneg z,mul_pos (sub_pos.mpr gt)
        (show 0<s-d-a by linarith only [big,ad])]
    have zero : z=0 := by rw [eq,ds] at low; nlinarith only [low,sq_nonneg z]
    dsimp only [a,z] at eq zero; constructor <;> linarith only [eq,zero]
  constructor
  · refine ⟨⟨_,_,attain⟩,?_⟩; rintro C ⟨x,y,good⟩; by_contra! less
    obtain ⟨rfl,rfl⟩ := unique x y (fun k ki p pi =>
      (good k ki p pi).trans (by linarith only [less]))
    have bad := good 0 ⟨le_rfl,zero_le_one⟩ 0 ⟨le_rfl,zero_le_one⟩
    norm_num [R,O] at bad; nlinarith only [bad,ds,less]
  · intro x y; exact ⟨unique x y,by rintro ⟨rfl,rfl⟩; exact attain⟩

end InformationTheory
