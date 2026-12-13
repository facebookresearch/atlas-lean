/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Testing two laws after a common one-atom tilt

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical distance using event probabilities.
This problem permits changing a common boost before testing, so the two normalizers move
differently.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleBoostTestingBudget

/-- **Signed test advantage after scaling one label in both sources.**
The named label has odds $a,b$ against all other labels in the two priors.
The common positive boost multiplies those odds; zero means deleting the
label. A test wholly in the remaining labels has conditional masses $P,Q$.
The reading is its second-source probability less its first-source probability.
Complementing the test reverses the sign. If both odds are strictly positive, the reading
tends to zero as the boost tends to infinity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines distinguishing distance through differences of
event masses. Here the probe can reweight the same label in the two priors before testing. -/
noncomputable def advantage (a b P Q t : ℝ) := Q/(1+b*t)-P/(1+a*t)

/-- **Two square-root comparisons locate the best common boost for a rest event.**
Fix strictly positive odds $a>b$ and positive square-root coordinates $x,y$:
the conditional event masses are $P=x^2/a$ and $Q=y^2/b$, each at most one
in the probability interpretation. Optimize over every nonnegative boost and
the limiting all-boosted response zero. If $x\le y$ the unique finite maximum
is at zero. If $ay\le bx$, every finite reading is strictly negative. Otherwise
the unique best boost is $(x-y)/(ay-bx)$, with the displayed squared-gap
advantage. The explicit two-rest-label example has a proper test beating the
best boost of the entire rest class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan compares event probabilities at fixed laws. The optimizing
scale and event comparison concern two separately renormalized laws. -/
theorem optimize (a b x y : ℝ) (order : 0 < b ∧ b < a) (active : 0 < x ∧ 0 < y) :
    let P := x^2/a; let Q := y^2/b; let F := advantage a b P Q
    let gap := a*y-b*x; let peak := gap^2/(a*b*(a-b)); let t0 := (x-y)/gap
    (x≤y → (∀ t>0,F t<F 0) ∧ 0<F 0) ∧
    (gap≤0 → ∀ t≥0,F t<0) ∧
    (y<x → 0<gap → 0<t0 ∧ F t0=peak ∧ ∀ t≥0,F t≤peak ∧ (F t=peak ↔ t=t0)) ∧
    (∀ t≥0,advantage 4 1 1 1 t < advantage 4 1 (1/4) (16/25) (1/11)) := by
  intro P Q F gap peak t0; have pb := order.1; have ab := order.2; have pa := pb.trans ab
  have px := active.1; have py := active.2; have diff := sub_pos.mpr ab
  have id (t : ℝ) (h : 0≤t) : (peak-F t)*((a-b)*(1+a*t)*(1+b*t))=(x*(1+b*t)-y*(1+a*t))^2 := by
    have d1 : 0<1+a*t := by positivity
    have d2 : 0<1+b*t := by positivity
    dsimp [peak,gap,F,advantage,P,Q]; field_simp [pa.ne',pb.ne',diff.ne',d1.ne',d2.ne']; ring
  refine ⟨?_,?_,?_,?_⟩
  · intro xy; have sq := mul_nonneg (sub_nonneg.mpr xy) (add_pos py px).le
    constructor
    · intro t pt; have d1 : 0<1+a*t := by positivity
      have d2 : 0<1+b*t := by positivity
      have identity : (F 0-F t)*((1+a*t)*(1+b*t))=t*(y^2*(1+a*t)-x^2*(1+b*t)) := by
        dsimp [F,advantage,P,Q]; field_simp [pa.ne',pb.ne',d1.ne',d2.ne']; ring
      have right : 0<y^2*(1+a*t)-x^2*(1+b*t) := by
        nlinarith only [mul_nonneg sq d1.le,mul_pos (sq_pos_of_pos px) (mul_pos diff pt)]
      apply sub_pos.mp; apply pos_of_mul_pos_left (b:=(1+a*t)*(1+b*t)) _ (mul_pos d1 d2).le
      rw [identity]; exact mul_pos pt right
    · dsimp [F,advantage,P,Q]; norm_num; apply (div_lt_div_iff₀ pa pb).mpr
      nlinarith only [mul_nonneg sq pa.le,mul_pos (sq_pos_of_pos px) diff]
  · intro neg t ht; have le : a*y≤b*x := by dsimp [gap] at neg; linarith only [neg]
    have low : y<x := by
      by_contra! h
      nlinarith only [le,mul_le_mul_of_nonneg_left h pb.le,mul_pos diff py]
    have d1 : 0<1+a*t := by positivity
    have d2 : 0<1+b*t := by positivity
    have small : a*y^2 < b*x^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right le py.le,mul_pos (mul_pos pb px) (sub_pos.mpr low)]
    have small' := mul_nonneg (sub_nonneg.mpr le) (add_pos (mul_pos pb px) (mul_pos pa py)).le
    dsimp [F,advantage,P,Q]
    apply sub_neg.mpr
    rw [div_div,div_div]
    apply (div_lt_div_iff₀ (mul_pos pb d2) (mul_pos pa d1)).mpr
    nlinarith only [small,mul_nonneg ht small']
  · intro hi pos; have pt : 0<t0 := div_pos (sub_pos.mpr hi) pos
    have all (t : ℝ) (ht : 0≤t) : F t≤peak ∧ (F t=peak ↔ t=t0) := by
      have d : 0<(a-b)*(1+a*t)*(1+b*t) := by positivity
      have eq := id t ht
      constructor
      · apply sub_nonneg.mp
        apply nonneg_of_mul_nonneg_left (b:=(a-b)*(1+a*t)*(1+b*t)) _ d
        rw [eq]
        exact sq_nonneg _
      · constructor
        · intro z
          rw [z,sub_self,zero_mul] at eq
          have s : x*(1+b*t)-y*(1+a*t)=0 := by
            nlinarith only [eq,sq_nonneg (x*(1+b*t)-y*(1+a*t))]
          apply (eq_div_iff pos.ne').mpr; dsimp [gap]; linear_combination -s
        · intro z; have c : t*gap=x-y := (eq_div_iff pos.ne').mp z; dsimp [gap] at c
          have s : x*(1+b*t)-y*(1+a*t)=0 := by linear_combination -c
          rw [s,zero_pow (by decide)] at eq
          exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right d.ne')).symm
    exact ⟨pt,(all t0 pt.le).2.mpr rfl,all⟩
  · intro t ht; norm_num [advantage]; have d : 0<1+4*t := by linarith
    have e : 0<1+t := by linarith
    field_simp [d,e]; nlinarith only [sq_nonneg (2*t-1),ht,sq_nonneg t]

end MathlibExt.Probability.SingleBoostTestingBudget
