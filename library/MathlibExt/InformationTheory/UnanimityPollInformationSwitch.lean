/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Triple or quartet: the information-optimal size of a unanimity-only coin poll switches.**
Draw $k$ independent signs with positive imbalance $d\in(0,1)$, meaning plus probability
$(1+d)/2$. Record only whether all signs agree; the unanimous sign is not observed. When
the cost is the number of draws, a triple is strictly more informative per draw than a
pair. Among pairs, triples and quartets the quartet is uniquely best if
$d^2<\sqrt5-2$, the triple is uniquely best if $d^2>\sqrt5-2$, and precisely the latter
two tie at equality. Information is local Fisher information for $d$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, studies repeated binary readings with a common
success probability. Proved here: the per-draw information switch for unanimity-only reports.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unanimity_poll_information_switch (d : ℝ) (hd : d ∈ Ioo (0 : ℝ) 1) :
    let P := fun (k : ℕ) (x : ℝ) => ((1+x)/2)^k+((1-x)/2)^k
    let J := fun k : ℕ => (deriv (P k) d)^2/((k:ℝ)*P k d*(1-P k d))
    J 2<J 3 ∧ (J 3<J 4 ↔ d^2<sqrt 5-2) ∧ (J 3=J 4 ↔ d^2=sqrt 5-2) ∧
      (J 4<J 3 ↔ sqrt 5-2<d^2) := by
  intro P J; have dp := hd.1; have du := hd.2
  have df (k : ℕ) : deriv (P k) d=(k:ℝ)/2*(((1+d)/2)^(k-1)-((1-d)/2)^(k-1)) := by
    have a := (((hasDerivAt_id d).const_add 1).div_const 2).pow k
    have b := (((hasDerivAt_id d).const_sub 1).div_const 2).pow k
    convert (a.add b).deriv using 1 <;> first | rfl | simp; ring
  let t := d^2; have tp : 0<t := sq_pos_of_pos dp
  have tm : 0<1-t := by
    dsimp only [t]; nlinarith only [mul_pos (sub_pos.mpr du) (by linarith only [dp] : 0<1+d)]
  have p₂ : P 2 d=(1+t)/2 := by dsimp only [P,t]; ring
  have p₃ : P 3 d=(1+3*t)/4 := by dsimp only [P,t]; ring
  have p₄ : P 4 d=(1+6*t+t^2)/8 := by dsimp only [P,t]; ring
  have j₂ : J 2=2*t/((1-t)*(1+t)) := by
    dsimp only [J]; rw [df,p₂,show 1-(1+t)/2=(1-t)/2 by ring]
    norm_num; field_simp [tm.ne']; dsimp only [t]; ring
  have j₃ : J 3=4*t/((1-t)*(1+3*t)) := by
    dsimp only [J]; rw [df,p₃,show 1-(1+3*t)/4=3*(1-t)/4 by ring]
    norm_num; field_simp [tm.ne']; dsimp only [t]; ring
  have j₄ : J 4=4*t*(3+t)^2/((1-t)*(7+t)*(1+6*t+t^2)) := by
    dsimp only [J]; rw [df,p₄]; norm_num
    have plus : 0<1+6*t+t^2 := by positivity
    rw [show 1-(1+6*t+t^2)/8=(1-t)*(7+t)/8 by ring]; field_simp; dsimp only [t]; ring
  have sq := sq_sqrt (by norm_num : (0:ℝ)≤5); have root := sqrt_pos.mpr (by norm_num : (0:ℝ)<5)
  let D := (1+3*t)*(7+t)*(1+6*t+t^2); let H := 8*t*(t+2+sqrt 5)/D
  have Dp : 0<D := by dsimp only [D]; positivity
  have pos : 0<H := by dsimp only [H]; positivity
  have gap : J 4-J 3=H*(sqrt 5-2-t) := by
    rw [j₄,j₃]; dsimp only [H,D]; field_simp [tm.ne']; ring_nf; rw [sq]; ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [j₂,j₃,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_pos tp (sq_pos_of_pos tm)]
  · rw [←sub_pos (a:=J 4) (b:=J 3),gap,mul_pos_iff_of_pos_left pos,sub_pos]
  · rw [eq_comm (a:=J 3),←sub_eq_zero,gap,mul_eq_zero,or_iff_right pos.ne',sub_eq_zero,eq_comm]
  · rw [←sub_neg (a:=J 4) (b:=J 3),gap]; constructor
    · intro e; exact sub_neg.mp (neg_of_mul_neg_right e pos.le)
    · intro e; exact mul_neg_of_pos_of_neg pos (sub_neg.mpr e)

end InformationTheory
