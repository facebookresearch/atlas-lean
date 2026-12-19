/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Seven square approximation problems in the p-adic norm

## References

* K. Buzzard, [*L-functions*, Problem Sheet 1](https://www.ma.imperial.ac.uk/~buzzard/maths/teaching/08Aut/Tate/exsht1.pdf),
  24 October 2008, problem 8, p. 1.
-/

namespace MetaMathlibExt

private lemma criterion {p : ℕ} [Fact p.Prime] (m : ℕ) (r x : ℤ) :
    padicNorm p ((r:ℚ)-x^2) ≤ (p:ℚ)^(-(m:ℤ)) ↔ (x:ZMod (p^m))^2=r := by
  rw [← show (((r-x^2 : ℤ):ℚ))=(r:ℚ)-x^2 by push_cast; rfl,← padicNorm.dvd_iff_norm_le,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.trans eq_comm

/-- **Integer solutions of seven p-adic square approximation problems.**
For an integer $x$, write $B_p(r,m)$ for $|r-x^2|_p\le p^{-m}$, where $r$ is rational.
The solutions are $x\equiv\pm22\pmod{81}$ for $B_3(-2,4)$, none for $B_5(10,3)$,
$x\equiv\pm478\pmod{2197}$ for $B_{13}(-4,3)$, and $x\equiv\pm11,\pm21\pmod{64}$ for
$B_2(-7,6)$. There are no solutions for $B_7(-14,4)$. For $B_5(-25,4)$ the answer is
$x\equiv\pm35\pmod{125}$, and for $B_5(2/3,3)$ it is $x\equiv\pm47\pmod{125}$.

Source: posed as an exercise in K. Buzzard, [*L-functions*, Problem Sheet 1](https://www.ma.imperial.ac.uk/~buzzard/maths/teaching/08Aut/Tate/exsht1.pdf),
problem 8(i–vii), p. 1; the complete residue sets are derived here. -/
public theorem padic_square_approximation_residue_table (x : ℤ) :
    let B (p : ℕ) (r : ℚ) (m : ℕ) := padicNorm p (r-x^2) ≤ (p:ℚ)^(-(m:ℤ))
    (B 3 (-2) 4 ↔ (x:ZMod 81)=22 ∨ (x:ZMod 81)= -22) ∧ ¬B 5 10 3 ∧
    (B 13 (-4) 3 ↔ (x:ZMod 2197)=478 ∨ (x:ZMod 2197)= -478) ∧
    (B 2 (-7) 6 ↔ (x:ZMod 64)=11 ∨ (x:ZMod 64)= -11 ∨ (x:ZMod 64)=21 ∨ (x:ZMod 64)= -21) ∧
    ¬B 7 (-14) 4 ∧ (B 5 (-25) 4 ↔ (x:ZMod 125)=35 ∨ (x:ZMod 125)= -35) ∧
    (B 5 (2/3) 3 ↔ (x:ZMod 125)=47 ∨ (x:ZMod 125)= -47) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩; let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let φ := ZMod.castHom (by decide : 125 ∣ 625) (ZMod 125)
  have hφ : φ (x:ZMod 625)=(x:ZMod 125) := map_intCast φ x
  have H {p : ℕ} [Fact p.Prime] (r : ℤ) (m : ℕ) := criterion (p := p) m r x
  dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (H (-2) 4).trans ((show ∀ t : ZMod 81, t^2= -2 ↔ t=22 ∨ t= -22 by decide +kernel) x)
  · intro h; exact (show ∀ t : ZMod 125, t^2≠10 by decide +kernel) x ((H 10 3).mp h)
  · exact (H (-4) 3).trans ((show ∀ t : ZMod 2197, t^2= -4 ↔ t=478 ∨ t= -478 by decide +kernel) x)
  · exact (H (-7) 6).trans ((show ∀ t : ZMod 64, t^2= -7 ↔
      t=11 ∨ t= -11 ∨ t=21 ∨ t= -21 by decide +kernel) x)
  · intro h; exact (show ∀ t : ZMod 2401, t^2≠ -14 by decide +kernel) x ((H (-14) 4).mp h)
  · have hh : ∀ t : ZMod 625, t^2= -25 ↔ φ t=35 ∨ φ t= -35 := by decide +kernel
    rw [← hφ]; exact (H (p := 5) (-25) 4).trans (hh x)
  · have h3 : padicNorm 5 3=1 := by
      norm_num [padicNorm,padicValRat,padicValInt.eq_zero_of_not_dvd (by decide : ¬(5:ℤ) ∣ 3)]
    have hq : (2/3:ℚ)-x^2 = (((2-3*x^2:ℤ):ℚ))/3 := by push_cast; ring
    rw [hq,padicNorm.div,h3,div_one,← padicNorm.dvd_iff_norm_le,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; exact (show ∀ t : ZMod 125, 2-3*t^2=0 ↔ t=47 ∨ t= -47 by decide +kernel) x

end MetaMathlibExt
