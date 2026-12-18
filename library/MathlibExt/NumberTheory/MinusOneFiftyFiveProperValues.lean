/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first proper values of a form of discriminant minus 155

## References

* F. Lemmermeyer,
  [*Algebraic Number Theory*, Midterm 2](http://www.fen.bilkent.edu.tr/~franz/ant06/am2a.pdf),
  problem 3, pp. 1–2.
-/

namespace MetaMathlibExt

/-- **The three smallest properly represented values at discriminant minus 155.**
The integral form $Q(x,y)=13x^2+27xy+17y^2$ represents exactly $3,13,15$ in $[1,15]$ by
coprime integer coordinates. The substitution $(x,y)=(u+v,-u)$ is unimodular with determinant
one and takes $Q$ to $3u^2-uv+13v^2$.

Source: F. Lemmermeyer,
[*Algebraic Number Theory*, Midterm 2](http://www.fen.bilkent.edu.tr/~franz/ant06/am2a.pdf),
problem 3, pp. 1–2. -/
public theorem discriminant_minus_155_smallest_proper_values :
    let Q (x y : ℤ) := 13*x^2+27*x*y+17*y^2
    (∀ u v, Q (u+v) (-u) = 3*u^2-u*v+13*v^2) ∧
      ∀ n : ℤ, 1 ≤ n → n ≤ 15 → ((∃ x y, IsCoprime x y ∧ Q x y=n) ↔ n=3 ∨ n=13 ∨ n=15) := by
  dsimp only; refine ⟨fun u v ↦ by ring,?_⟩
  intro n hlo hhi; constructor
  · rintro ⟨x,y,⟨a,b,hab⟩,he⟩
    let u := -y; let v := x+y
    have hn : 3*u^2-u*v+13*v^2=n := by dsimp [u,v]; linear_combination he
    have hb : 5*u^2+25*v^2 ≤ 30 := by nlinarith [sq_nonneg (u-v)]
    have hu : -2 ≤ u ∧ u ≤ 2 := by
      constructor <;> by_contra! h
      · have H : u ≤ -3 := by omega
        nlinarith [sq_nonneg v, mul_nonneg (by omega : 0 ≤ -u-3) (by omega : 0 ≤ -u+3)]
      · have H : 3 ≤ u := by omega
        nlinarith [sq_nonneg v, mul_nonneg (by omega : 0 ≤ u-3) (by omega : 0 ≤ u+3)]
    have hv : -1 ≤ v ∧ v ≤ 1 := by
      constructor <;> by_contra! h
      · nlinarith [sq_nonneg u, mul_nonneg (by omega : 0 ≤ -v-2) (by omega : 0 ≤ -v+2)]
      · nlinarith [sq_nonneg u, mul_nonneg (by omega : 0 ≤ v-2) (by omega : 0 ≤ v+2)]
    have hcop : (a-b)*u+a*v=1 := by dsimp [u,v]; linear_combination hab
    obtain ⟨ul,ur⟩ := hu; obtain ⟨vl,vr⟩ := hv
    clear_value u v
    interval_cases u <;> interval_cases v <;> norm_num at hn <;> norm_num at hcop <;> omega
  · rintro (rfl|rfl|rfl)
    · exact ⟨1,-1,isCoprime_one_left,by decide⟩
    · exact ⟨1,0,isCoprime_one_left,by decide⟩
    · exact ⟨2,-1,⟨0,-1,by decide⟩,by decide⟩

end MetaMathlibExt
