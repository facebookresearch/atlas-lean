/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Five adjacent survivor pairs have an optimal flat SNR allocation exactly under
five noise-balance tests.**
Five Gaussian tones lie on a ring, with strictly positive noise powers $A_i$. Only an
unknown adjacent pair will survive. For one-plus-SNR levels $x_i\ge1$, require every
surviving product $x_ix_{i+1}$ to be at least $m^2$, where $m>1$. The flat choice $x_i=m$
minimizes total power $\sum_i A_i(x_i-1)$ exactly when each pair of nonadjacent tones has
no more combined noise power than the other three. If any test fails, the same outage
requirement can be met with strictly less power than the flat allocation.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.9, p. 176, asks about Gaussian power allocation with a known map.
Proved here: the noise-balance criterion when only neighboring tones survive.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem five_tone_survivor_balance (A : Fin 5 → ℝ) (ap : ∀ i, 0 < A i) (m : ℝ)
    (hm : 1 < m) :
    let ok := fun x : Fin 5 → ℝ => (∀ i,1≤x i) ∧ ∀ i,m^2≤x i*x (i+1)
    let P := fun x : Fin 5 → ℝ => ∑ i,A i*(x i-1)
    (∀ x,ok x → P (fun _ => m)≤P x) ↔
      ∀ i : Fin 5,A (i+2)+A (i+4)≤A i+A (i+1)+A (i+3) := by
  intro ok P; let w := fun i : Fin 5 => A i+A (i+1)-A (i+2)+A (i+3)-A (i+4)
  have mp := zero_lt_one.trans hm
  constructor
  · intro flat i; by_contra! bad
    let H := A (i+2)+A (i+4); let L := A i+A (i+1)+A (i+3)
    have lp : 0<L := add_pos (add_pos (ap _) (ap _)) (ap _)
    have rat : 1<H/L := (one_lt_div lp).mpr bad
    obtain ⟨t,lt,ht⟩ := exists_between (lt_min hm rat)
    have tm := ht.trans_le (min_le_left _ _); have tL := (lt_div_iff₀ lp).mp
      (ht.trans_le (min_le_right _ _)); have tp := zero_lt_one.trans lt
    let low := fun j : Fin 5 => j=i+2 ∨ j=i+4
    let x := fun j : Fin 5 => if low j then m/t else m*t
    have apart j : low j → ¬low (j+1) := by dsimp only [low]; fin_cases i <;> fin_cases j <;> decide
    have v : ok x := by
      constructor
      · intro j; dsimp only [x]; split
        · exact (one_le_div tp).mpr tm.le
        · nlinarith only [hm,lt,mul_pos (sub_pos.mpr hm) (sub_pos.mpr lt)]
      · intro j; dsimp only [x]; split_ifs with a b b
        · exact (apart j a b).elim
        · apply le_of_eq; field_simp
        · apply le_of_eq; field_simp
        · nlinarith only [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr ((sq_le_sq₀
            zero_le_one tp.le).mpr lt.le))]
    have power : (P x-P (fun _ => m))*t=m*(t-1)*(t*L-H) := by
      dsimp only [P,x,L,H,low]; fin_cases i <;> simp [Fin.sum_univ_succ] <;> field_simp <;> ring
    have neg := mul_neg_of_pos_of_neg (mul_pos mp (sub_pos.mpr lt)) (sub_neg.mpr tL)
    linarith only [power,neg,mul_nonneg (sub_nonneg.mpr (flat x v)) tp.le]
  · intro test x hx
    have wt i : 0≤w i := by dsimp only [w]; linarith only [test i]
    have pair i : 0≤x i+x (i+1)-2*m := by
      have xi := hx.1 i; have xp := hx.1 (i+1); have h := hx.2 i
      by_contra! low
      have v := mul_pos (sub_pos.mpr low) (by linarith only [xi,xp,hm] : 0<2*m+x i+x (i+1))
      nlinarith only [v,sq_nonneg (x i-x (i+1)),h]
    have s := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (wt i) (pair i))
    dsimp only [P]; change 0≤∑ i : Fin 5,w i*(x i+x (i+1)-2*m) at s
    dsimp only [w] at s; simp [Fin.sum_univ_succ] at s ⊢; linarith only [s]

end InformationTheory
