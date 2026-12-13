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

/-- **Three cell contrasts constrain an asynchronous common-shock rate to a point or a ray.**
On a pair of inspection clocks the log survival table has arbitrary additive row and column
terms and the common-shock term $-r\max(i,d+sj)$, where $r,s>0$. The second clock starts
at $0<d<1$ and after its first tick lies strictly between one and two. Read the positive
mixed forward differences $x,y,z$ on the cells starting at $(0,0),(1,0),(1,1)$, respectively.
A proposed intensity $r$ fits precisely when $r>x$ and either $z<x+y$ and $r=y+z$, or
$z=x+y$ and $r\ge y+z$. Thus in the saturated case there is no finite upper bound on the
rate, even without measurement error. The nuisance row and column terms need not be known.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, poses testing between exponential rates.
Proved here: feasible intensities from adjacent mixed log-survival differences on skew clocks.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem clock_skew_common_shock_cells (x y z r : ℝ) (xp : 0 < x) (yp : 0 < y)
    (zp : 0 < z) (A B : ℝ → ℝ) :
    let L := fun d s i j : ℝ => A i+B j-r*max i (d+s*j)
    let C := fun d s i j : ℝ => L d s (i+1) (j+1)-L d s (i+1) j-L d s i (j+1)+L d s i j
    (∃ d s : ℝ,0<r ∧ d∈Set.Ioo (0:ℝ) 1 ∧ 0<s ∧ d+s∈Set.Ioo (1:ℝ) 2 ∧
      C d s 0 0=x ∧ C d s 1 0=y ∧ C d s 1 1=z) ↔
      x<r ∧ ((z<x+y ∧ r=y+z) ∨ (z=x+y ∧ y+z≤r)) := by
  intro L C
  have form d s (di : d∈Set.Ioo (0:ℝ) 1) (sp : 0<s) (sk : d+s∈Set.Ioo (1:ℝ) 2) :
      C d s 0 0=r*(1-d) ∧ C d s 1 0=r*(d+s-1) ∧ C d s 1 1=r*min s (2-d-s) := by
    dsimp only [L,C]; norm_num only [zero_add,one_add_one_eq_two,mul_zero,mul_one,add_zero]
    rw [max_eq_right di.1.le,max_eq_left di.2.le,max_eq_right (by linarith only [sk.1] : 0≤d+s),
      max_eq_right sk.1.le,max_eq_left sk.2.le,max_eq_left (by linarith only [di.2] : d≤2),
      max_eq_right (by linarith only [sk.1,sp] : 1≤d+s*2)]
    rcases le_total (d+s*2) 2 with lo|hi
    · rw [max_eq_left lo,min_eq_left (by linarith only [lo])]; refine ⟨?_,?_,?_⟩ <;> ring
    · rw [max_eq_right hi,min_eq_right (by linarith only [hi])]; refine ⟨?_,?_,?_⟩ <;> ring
  constructor
  · rintro ⟨d,s,rp,di,sp,sk,one,two,three⟩; obtain ⟨f,g,h⟩ := form d s di sp sk
    rw [f] at one; rw [g] at two; rw [h] at three
    have sum : r*s=x+y := by linarith only [one,two]
    have other : r*(2-d-s)=r-y := by linarith only [two]
    refine ⟨by nlinarith only [one,mul_pos rp di.1],?_⟩
    rcases lt_or_ge (2-d-s) s with lt|ge
    · rw [min_eq_right lt.le,other] at three
      left; refine ⟨?_,by linarith only [three]⟩
      nlinarith only [three,sum,other,mul_lt_mul_of_pos_left lt rp]
    · rw [min_eq_left ge,sum] at three
      right
      exact ⟨three.symm,by nlinarith only [three,sum,other,mul_le_mul_of_nonneg_left ge rp.le]⟩
  · rintro ⟨xr,cases₁⟩; have rp := xp.trans xr
    let d := 1-x/r; let s := (x+y)/r
    have dr : d*r=r-x := by dsimp only [d]; field_simp
    have sr : s*r=x+y := div_mul_cancel₀ _ rp.ne'
    have yr : y<r := by rcases cases₁ with h|h <;> linarith only [h.2,zp]
    have di : d∈Set.Ioo (0:ℝ) 1 := by
      dsimp only [d]; exact ⟨sub_pos.mpr ((div_lt_one rp).mpr xr),sub_lt_self _ (div_pos xp rp)⟩
    have sp : 0<s := div_pos (add_pos xp yp) rp
    have sk : d+s=1+y/r := by dsimp only [d,s]; ring
    have dk : d+s∈Set.Ioo (1:ℝ) 2 := by
      rw [sk]; constructor <;> linarith only [div_pos yp rp,(div_lt_one rp).mpr yr]
    obtain ⟨one,two,three⟩ := form d s di sp dk
    refine ⟨d,s,rp,di,sp,dk,by rw [one]; linarith only [dr],by rw [two]; linarith only [dr,sr],?_⟩
    rcases cases₁ with ⟨lt,eq⟩|⟨eq,ge⟩
    · have h : 2-d-s≤s := (mul_le_mul_iff_left₀ rp).mp (by linarith only [lt.le,eq,dr,sr])
      rw [three,min_eq_right h]; linarith only [dr,sr,eq]
    · have h : s≤2-d-s := (mul_le_mul_iff_left₀ rp).mp (by linarith only [eq,ge,dr,sr])
      rw [three,min_eq_left h]; linarith only [eq,sr]

end InformationTheory
