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
# Cyclic inspection preferences at a fixed elapsed time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan studies repeated independent trials. Here
successful inspections stop a search and a quadratic terminal-time charge determines the local
order preference.
-/

@[expose] public section
namespace MathlibExt.Probability.QuadraticDeadlineSwapCycle

/-- **Advantage of inspecting the first arm before the second, up to positive length factors.**
At this prefix the elapsed time is $t$, the inspection lengths $a,b$ are positive, and the
two success indicators have the same joint law in either order. Write $x,y$ for success
probability per unit length. A success stops the search and incurs the squared elapsed time.
On two failures both orders have the same continuation. Bills are expected costs.
The bill of the opposite order less this order's bill, divided by $ab$,
is the displayed expression.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan uses independently repeated trials. Here the
trials have different durations and the bill depends on when the first success is found. -/
noncomputable def prefer (t a b x y : ℝ) := x*(2*t+2*a+b)-y*(2*t+2*b+a)

/-- **Exactly one cyclic orientation can occur for three ordered inspection lengths.**
At any nonnegative elapsed time fix strictly positive lengths $a<b<c$.
It is impossible to strictly prefer $a$ before $b$, $b$ before $c$, and
$c$ before $a$. The reverse three-cycle is possible even with all three
success probabilities strictly between zero and any prescribed positive
cap at most one. Comparisons are local, with the same prefix time for all
three; they are not three adjacent swaps along one completed schedule.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan repeats randomized decisions independently. At
fixed prefix time these local orders need not be induced by a priority ranking. -/
theorem cycle (t a b c : ℝ) (time : 0 ≤ t) (order : 0 < a ∧ a < b ∧ b < c) :
    (¬∃ x y z : ℝ,0<x ∧ 0<y ∧ 0<z ∧ 0<prefer t a b x y ∧ 0<prefer t b c y z ∧ 0<prefer t c a z x) ∧
      ∀ ε∈Set.Ioc (0:ℝ) 1,∃ x y z : ℝ,0<x*a ∧ x*a<ε ∧ 0<y*b ∧ y*b<ε ∧ 0<z*c ∧ z*c<ε ∧
        0<prefer t b a y x ∧ 0<prefer t c b z y ∧ 0<prefer t a c x z := by
  obtain ⟨pa,ab,bc⟩ := order; have pb := pa.trans ab; have pc := pb.trans bc
  let A := 2*t+2*a+b; let B := 2*t+2*b+a; let C := 2*t+2*b+c; let D := 2*t+2*c+b
  let E := 2*t+2*c+a; let F := 2*t+2*a+c
  have a0 : 0<A := by dsimp [A]; positivity
  have b0 : 0<B := by dsimp [B]; positivity
  have c0 : 0<C := by dsimp [C]; positivity
  have d0 : 0<D := by dsimp [D]; positivity
  have e0 : 0<E := by dsimp [E]; positivity
  have f0 : 0<F := by dsimp [F]; positivity
  have strict : A*C*E<B*D*F := by
    have det : B*D*F-A*C*E=2*(b-a)*(c-b)*(c-a) := by dsimp [A,B,C,D,E,F]; ring
    linarith only [det,mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr ab))
        (sub_pos.mpr bc)) (sub_pos.mpr (ab.trans bc))]
  constructor
  · rintro ⟨x,y,z,px,py,pz,l,m,n⟩
    change 0<x*A-y*B at l; change 0<y*C-z*D at m; change 0<z*E-x*F at n
    have lm := mul_lt_mul_of_pos_right (sub_pos.mp l) (mul_pos c0 e0)
    have mn := mul_lt_mul_of_pos_right (sub_pos.mp m) (mul_pos b0 e0)
    have nl := mul_lt_mul_of_pos_right (sub_pos.mp n) (mul_pos d0 b0)
    nlinarith only [lm,mn,nl,mul_lt_mul_of_pos_left strict px]
  · intro ε pe
    have room : A/B<D*F/(C*E) := (div_lt_div_iff₀ b0 (mul_pos c0 e0)).mpr (by linarith only
        [strict])
    obtain ⟨y,ly,yh⟩ := exists_between room
    have py : 0<y := (div_pos a0 b0).trans ly
    have space : y*C/D<F/E := by
      apply (div_lt_div_iff₀ d0 e0).mpr
      have h := (lt_div_iff₀ (mul_pos c0 e0)).mp yh
      linarith only [h]
    obtain ⟨z,lz,zh⟩ := exists_between space
    have pz : 0<z := (div_pos (mul_pos py c0) d0).trans lz
    let L := a+y*b+z*c+1; have pL : 0<L := by dsimp [L]; positivity
    let s := ε/L; have ps : 0<s := div_pos pe.1 pL; have cap : s*L=ε := div_mul_cancel₀ _ pL.ne'
    have small (v : ℝ) (vL : v<L) : s*v<ε := cap ▸ mul_lt_mul_of_pos_left vL ps
    refine ⟨s,s*y,s*z,mul_pos ps pa,small _ (by dsimp [L]; linarith [mul_pos py pb,mul_pos pz pc]),
      mul_pos (mul_pos ps py) pb,?_,mul_pos (mul_pos ps pz) pc,?_,?_,?_,?_⟩
    · rw [mul_assoc]; apply small; dsimp [L]; linarith only [pa,mul_pos pz pc]
    · rw [mul_assoc]; apply small; dsimp [L]; linarith only [pa,mul_pos py pb]
    · change 0<s*y*B-s*A; nlinarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ b0).mp ly) ps]
    · change 0<s*z*D-s*y*C; nlinarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ d0).mp lz) ps]
    · change 0<s*F-s*z*E; nlinarith only [mul_lt_mul_of_pos_left ((lt_div_iff₀ e0).mp zh) ps]

end MathlibExt.Probability.QuadraticDeadlineSwapCycle
