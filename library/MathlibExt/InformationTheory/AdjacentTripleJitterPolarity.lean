/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A cubic in the middle-bin mass decides which triple timing lag is uniformly better.**
Three independent timestamps use masses $(a,b,c)$ on consecutive ticks. At lag one retain
only configurations where the first two times agree and the third lies one tick later, or
the reverse ordering of that assignment; their probabilities are $b(a^2+bc)$ and
$b(ab+c^2)$. At lag two the analogous masses are $a^2c,ac^2$. Reversing the three-bin law
interchanges the two outcomes at either lag. Measure orientation sensitivity by squared
difference divided by total retained mass. For fixed $0<b<1$, lag one dominates for every
unequal split with $a,c>0$ and $a+c=1-b$ exactly when $31b^3-31b^2+9b-1\ge0$. Below this boundary
both strict rankings occur among positive splits if $b\ne1/2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.50, p. 186, compares draws made with and without replacement.
Proved here: the uniform lag-choice criterion and the two opposite strict rankings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem adjacent_triple_jitter_polarity (b : ℝ) (bi : b ∈ Ioo (0 : ℝ) 1) :
    let s := 1-b; let I := Ioo (0:ℝ) (s/2); let score := fun h j : ℝ => (h-j)^2/(h+j)
    let A := fun a : ℝ => let c := s-a; score (b*(a^2+b*c)) (b*(a*b+c^2))
    let B := fun a : ℝ => let c := s-a; score (a^2*c) (a*c^2)
    let g := 31*b^3-31*b^2+9*b-1
    ((∀ a∈I,B a≤A a) ↔ 0≤g) ∧ (g<0 → b≠1/2 → (∃ a∈I,A a<B a) ∧ ∃ a∈I,B a<A a) := by
  intro s I score A B g; have sp := sub_pos.mpr bi.2; change 0<s at sp
  let P := fun a : ℝ => a*(s-a); let h := fun a : ℝ => b*s*(1-2*b)^2-P a*(s-2*P a)
  have cont : Continuous h := by dsimp only [h,P]; fun_prop
  have sign a (ai : a∈I) : (B a≤A a ↔ 0≤h a) ∧ (B a<A a ↔ 0<h a) := by
    let c := s-a; have aa := ai.1; change 0<a at aa
    have ac : a<c := by dsimp only [c]; linarith only [ai.2]
    have cp := ai.1.trans ac; have bp := bi.1; have p := mul_pos ai.1 cp
    have dd : s-2*P a=a^2+c^2+b*(a+c) := by dsimp only [c,P,s]; ring
    have den : 0<s-2*P a := dd ▸ by positivity
    have z : 0<(a-c)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ac.ne)
    have ea : A a=b*(a-c)^2*(1-2*b)^2/(s-2*P a) := by
      change (b*(a^2+b*c)-b*(a*b+c^2))^2/(b*(a^2+b*c)+b*(a*b+c^2))=_
      apply (div_eq_div_iff (by positivity) den.ne').mpr
      dsimp only [P,c,s]; ring
    have eb : B a=P a*(a-c)^2/s := by
      change (a^2*c-a*c^2)^2/(a^2*c+a*c^2)=_
      apply (div_eq_div_iff (by positivity) sp.ne').mpr
      dsimp only [P,c,s]; ring
    rw [ea,eb,div_le_div_iff₀ sp den,div_lt_div_iff₀ sp den]
    have diff : b*(a-c)^2*(1-2*b)^2*s-P a*(a-c)^2*(s-2*P a)=(a-c)^2*h a := by dsimp only [h]; ring
    constructor
    · rw [←sub_nonneg,diff,mul_nonneg_iff_of_pos_left z]
    · rw [←sub_pos,diff,mul_pos_iff_of_pos_left z]
  have edge : 8*h (s/2)=s*g := by dsimp only [h,P,s,g]; ring
  have bound a (ai : a∈I) : h (s/2)≤h a := by
    have mx : P a≤s^2/4 := by dsimp only [P]; nlinarith only [sq_nonneg (a-s/2)]
    have e : s*b=s-s^2 := by dsimp only [s]; ring
    have pos : 0≤s-2*(s^2/4+P a) := by nlinarith only [mx,mul_nonneg sp.le bi.1.le,e]
    dsimp only [h]; have v : P (s/2)=s^2/4 := by dsimp only [P]; ring
    rw [v]; nlinarith only [mul_nonneg (sub_nonneg.mpr mx) pos]
  have close {q : ℝ → Prop} (closed : IsClosed {a | q a}) (v : ∀ a∈I,q a) :
      q 0 ∧ q (s/2) := by
    have e := closure_minimal (show Ioo (0:ℝ) (s/2) ⊆ {a | q a} from fun a ha => v a ha) closed
    have p : 0<s/2 := by positivity
    rw [closure_Ioo p.ne] at e; exact ⟨e (left_mem_Icc.mpr p.le),e (right_mem_Icc.mpr p.le)⟩
  have universal : (∀ a∈I,B a≤A a) ↔ 0≤g := by
    constructor
    · intro all; have t := (close (isClosed_le continuous_const cont)
        (fun a ai => (sign a ai).1.mp (all a ai))).2
      apply nonneg_of_mul_nonneg_right _ sp; linarith only [edge,t]
    · intro gp a ai; apply (sign a ai).1.mpr; apply le_trans _ (bound a ai)
      linarith only [edge,mul_nonneg sp.le gp]
  refine ⟨universal,?_⟩; intro gn ne; constructor
  · by_contra! no; exact gn.not_ge (universal.mp no)
  · by_contra! no
    have low := (close (isClosed_le cont continuous_const) (fun a ai => le_of_not_gt
      (fun h => (no a ai).not_gt ((sign a ai).2.mpr h)))).1
    have nz : 1-2*b≠0 := by intro eq; apply ne; linarith only [eq]
    dsimp only [h,P] at low
    nlinarith only [low,mul_pos (mul_pos bi.1 sp) (sq_pos_of_ne_zero nz)]

end InformationTheory
