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
open Set

/-- **Hiding the sibling pair can make the lone dissenting broadcast leaf decisive.**
For the probabilistic interpretation, broadcast a fair root sign through binary symmetric
channels: multiply by mutually independent signs, independent of the root, with the indicated
means ($c,e\le1$). Responses are conditional means in $[-1,1]$; correlation means expected product.
Two of the three reported signs pass through a common parent: the first
edge has correlation $c>0$ and its independent child edges have correlation $d\in(0,1)$. The
remaining leaf uses an independent branch of net correlation $e>0$. The decoder does not know which
leaf is on that branch. On the all-plus pattern let its signed response be $z$, and on the
three possible single-minus patterns write $x,y,w$. Responses on the negated patterns are
negated; for an arbitrary rule take half the difference on each opposite pair instead.
The three values of $K$ are four times the root-response correlation for each sibling choice.
The sharp worst value is $U+|H|$, where $H=2cd+e(1-3d^2)$. All optimal rules on the four
contrasts use $z=1$ and a common response on the single-minus patterns: majority if $H>0$,
minority if $H<0$, and any common response if $H=0$. At the threshold the three responses
cannot be chosen independently.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.22, p. 670, poses root reconstruction on a binary-noise tree.
Proved here: the sharp decision transition and its equality cases for a hidden sibling pair.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hidden_sibling_minority_frontier (c d e : ℝ) (cp : 0 < c)
    (di : d ∈ Ioo (0 : ℝ) 1) (ep : 0 < e) :
    let U := 2*c*d+e*(1+d^2); let A := 2*c*d-e*(1+d^2); let B := e*(1-d^2)
    let H := A+2*B; let K := fun z x y w : ℝ => U*z+A*x+B*(y+w)
    let W := fun z x y w => min (K z x y w) (min (K z y w x) (K z w x y))
    let I := Icc (-1:ℝ) 1
    IsGreatest {v | ∃ z∈I,∃ x∈I,∃ y∈I,∃ w∈I,W z x y w=v} (U+|H|) ∧
      ∀ z∈I,∀ x∈I,∀ y∈I,∀ w∈I,W z x y w=U+|H| ↔
        z=1 ∧ x=y ∧ y=w ∧ H*x=|H| := by
  intro U A B H K W I
  have up : 0<U := add_pos (mul_pos (by positivity) di.1) (mul_pos ep (by positivity))
  have bp : 0<B := mul_pos ep (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one d).mpr
    (by rw [abs_of_pos di.1]; exact di.2)))
  have bound v (vi : v∈I) : H*v≤|H| := by
    rcases le_total 0 H with h|h
    · rw [abs_of_nonneg h]; linarith only [mul_nonneg h (sub_nonneg.mpr vi.2)]
    · rw [abs_of_nonpos h]; nlinarith only [mul_nonpos_of_nonpos_of_nonneg h
        (show 0≤v+1 by linarith only [vi.1])]
  have sum z x y w : K z x y w+K z y w x+K z w x y=3*(U*z)+H*x+H*y+H*w := by
    dsimp only [K,H]; ring
  have low z x y w : W z x y w≤K z x y w ∧ W z x y w≤K z y w x ∧ W z x y w≤K z w x y :=
    ⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans (min_le_right ..)⟩
  have lim z (zi : z∈I) x (xi : x∈I) y (yi : y∈I) w (wi : w∈I) : W z x y w≤U+|H| := by
    obtain ⟨a,b,c⟩ := low z x y w
    linarith only [a,b,c,sum z x y w,bound x xi,bound y yi,bound w wi,
      mul_nonneg up.le (sub_nonneg.mpr zi.2)]
  have wins v (h : H*v=|H|) : W 1 v v v=U+|H| := by
    dsimp only [W]; rw [min_self,min_self]; dsimp only [K,H] at h ⊢; linear_combination h
  constructor
  · constructor
    · by_cases h : 0≤H
      · refine ⟨1,by constructor <;> norm_num,1,by constructor <;> norm_num,
          1,by constructor <;> norm_num,1,by constructor <;> norm_num,wins _ ?_⟩
        rw [mul_one,abs_of_nonneg h]
      · refine ⟨1,by constructor <;> norm_num,-1,by constructor <;> norm_num,
          -1,by constructor <;> norm_num,-1,by constructor <;> norm_num,wins _ ?_⟩
        rw [mul_neg_one,abs_of_nonpos (le_of_not_ge h)]
    · rintro _ ⟨z,zi,x,xi,y,yi,w,wi,rfl⟩; exact lim z zi x xi y yi w wi
  · intro z zi x xi y yi w wi; constructor
    · intro eq; obtain ⟨a,b,c⟩ := low z x y w; rw [eq] at a b c
      have bz := mul_nonneg up.le (sub_nonneg.mpr zi.2)
      have bx := bound x xi; have by' := bound y yi; have bw := bound w wi
      have su := sum z x y w
      have uz : U*z=U*1 := by linarith only [a,b,c,bz,bx,by',bw,su]
      have ex : H*x=|H| := by linarith only [a,b,c,bz,bx,by',bw,su]
      have ey : H*y=|H| := by linarith only [a,b,c,bz,bx,by',bw,su]
      have ew : H*w=|H| := by linarith only [a,b,c,bz,bx,by',bw,su]
      refine ⟨mul_left_cancel₀ up.ne' uz,?_,?_,ex⟩
      all_goals by_cases h : H=0
      · have t : A≠B := by dsimp only [H] at h; linarith only [h,bp]
        apply mul_left_cancel₀ (sub_ne_zero.mpr t)
        have j : K z x y w=K z y w x := by linarith only [a,b,c,bz,bx,by',bw,su]
        dsimp only [K] at j; linear_combination j
      · exact mul_left_cancel₀ h (ex.trans ey.symm)
      · have t : A≠B := by dsimp only [H] at h; linarith only [h,bp]
        apply mul_left_cancel₀ (sub_ne_zero.mpr t)
        have j : K z y w x=K z w x y := by linarith only [a,b,c,bz,bx,by',bw,su]
        dsimp only [K] at j; linear_combination j
      · exact mul_left_cancel₀ h (ey.trans ew.symm)
    · rintro ⟨rfl,rfl,rfl,h⟩; exact wins _ h

end InformationTheory
