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

/-- **The second symbol in a five-letter prefix code can lose and then regain a short word.**
Each transmitted bit survives independently with probability $r$ strictly between zero and
one. Five symbols have strictly decreasing positive relative frequencies. Rank shorter
words before longer ones in a complete binary prefix code. Its intact-message score is the
sum of the frequencies times $r$ to the corresponding lengths, up to common normalization.
The sorted full-tree profiles are $(1,2,3,4,4)$, $(1,3,3,3,3)$ and $(2,2,2,3,3)$.
Prescribe two switch points $0<s<t<1$. There are frequencies for which these three profiles
win successively, uniquely on the open bands and tied at adjacent switch points, exactly
when $s>1/2$. Thus both ends of a temporary length penalty for rank two can be designed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.10, p. 267, considers compression for a discrete source.
Proved here: the realizable switch-point pairs for intact delivery on a five-symbol tree.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem five_letter_middle_depth_detour (s t : ℝ) (hs : 0 < s) (st : s < t) (ht : t < 1) :
    let X := fun a b c d e r : ℝ => a*r+b*r^2+c*r^3+(d+e)*r^4
    let Y := fun a b c d e r : ℝ => a*r+(b+c+d+e)*r^3
    let Z := fun a b c d e r : ℝ => (a+b+c)*r^2+(d+e)*r^3
    (∃ a b c d e : ℝ,0<e ∧ e<d ∧ d<c ∧ c<b ∧ b<a ∧
      let x := X a b c d e; let y := Y a b c d e; let z := Z a b c d e
      x s=y s ∧ y t=z t ∧ (∀ r∈Set.Ioo 0 s,z r<y r ∧ y r<x r) ∧
        (∀ r∈Set.Ioo s t,x r<y r ∧ z r<y r) ∧ (∀ r∈Set.Ioo t 1,x r<y r ∧ y r<z r)) ↔
      1/2<s := by
  intro X Y Z
  have first a b c d e r : X a b c d e r-Y a b c d e r=r^2*(1-r)*(b-(d+e)*r) := by
    dsimp only [X,Y]; ring
  have second a b c d e r : Y a b c d e r-Z a b c d e r=r*(1-r)*(a-(b+c)*r) := by
    dsimp only [Y,Z]; ring
  constructor
  · rintro ⟨a,b,c,d,e,ep,ed,dc,cb,_,eq,_⟩
    have prod : s^2*(1-s)*(b-(d+e)*s)=0 := by linarith only [first a b c d e s,eq]
    have non : 0<s^2*(1-s) := mul_pos (sq_pos_of_pos hs) (by linarith)
    have hit := (mul_eq_zero.mp prod).resolve_left non.ne'
    by_contra! le; have pos : 0<d+e := by linarith
    nlinarith only [hit,mul_nonneg pos.le (show 0≤1/2-s by linarith),ed,dc,cb]
  · intro half; have tp := hs.trans st; let lower := max (1/2:ℝ) (s*(1-t)/t)
    have lo : lower<s := max_lt half ((div_lt_iff₀ tp).mpr (by
      nlinarith only [mul_pos hs (show 0<2*t-1 by linarith)]))
    let c := (lower+s)/2; have cs : c<s := by dsimp only [c]; linarith
    have ch : 1/2<c := by dsimp only [c]; linarith only [le_max_left (1/2:ℝ) (s*(1-t)/t),lo]
    have cx : s*(1-t)/t<c := by dsimp only [c]; linarith only [le_max_right (1/2:ℝ) (s*(1-t)/t),lo]
    have sc : s<t*(s+c) := by nlinarith only [(div_lt_iff₀ tp).mp cx]
    let d := (c+1/2)/2; have dc : d<c := by dsimp only [d]; linarith
    have dh : 1/2<d := by dsimp only [d]; linarith
    let a := t*(s+c); let e := 1-d; have add : d+e=1 := by dsimp only [e]; ring
    let x := X a s c d e; let y := Y a s c d e; let z := Z a s c d e
    have xy r : x r-y r=r^2*(1-r)*(s-r) := by rw [first,add,one_mul]
    have yz r : y r-z r=r*(1-r)*(s+c)*(t-r) := by rw [second]; dsimp only [a]; ring
    refine ⟨a,s,c,d,e,by dsimp only [e]; linarith,by dsimp only [e]; linarith,
      dc,cs,sc,?_,?_,?_,?_,?_⟩
    · exact sub_eq_zero.mp (by rw [xy,sub_self,mul_zero])
    · exact sub_eq_zero.mp (by rw [yz,sub_self,mul_zero])
    · intro r h; obtain ⟨rp,rs⟩ := h; have ru : 0<1-r := by linarith
      constructor
      · apply sub_pos.mp; rw [yz]
        exact mul_pos (mul_pos (mul_pos rp ru) (by linarith)) (by linarith)
      · apply sub_pos.mp; rw [xy]; exact mul_pos (mul_pos (sq_pos_of_pos rp) ru) (sub_pos.mpr rs)
    · intro r h; obtain ⟨sr,rt⟩ := h; have rp := hs.trans sr; have ru : 0<1-r := by linarith
      constructor
      · apply sub_neg.mp; rw [xy]; exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos rp) ru)
          (sub_neg.mpr sr)
      · apply sub_pos.mp; rw [yz]
        exact mul_pos (mul_pos (mul_pos rp ru) (by linarith)) (sub_pos.mpr rt)
    · intro r h; obtain ⟨tr,ru⟩ := h; have rp := tp.trans tr; have gap := sub_pos.mpr ru
      constructor
      · apply sub_neg.mp; rw [xy]; exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos rp) gap)
          (by linarith)
      · apply sub_neg.mp; rw [yz]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos rp gap) (by linarith))
          (sub_neg.mpr tr)

end InformationTheory
