/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

namespace MetaMathlibExt

private def qhat (a : ℕ) := a*81000002/10000000000000000
private lemma split (a : ℕ) : qhat a = a/123456789 +
    (155913578*(a/123456789)+81000002*(a%123456789))/10000000000000000 := by
  have qr := Nat.mod_add_div a 123456789
  have identity : a*81000002=
      (155913578*(a/123456789)+81000002*(a%123456789))+10000000000000000*(a/123456789) := by omega
  rw [qhat,identity,Nat.add_mul_div_left _ _ (by decide : 0<10000000000000000),Nat.add_comm]
private lemma cutoffOne (a : ℕ) (h : a < 123456788) : qhat a=a/123456789 := by
  have e : a/123456789=0 := Nat.div_eq_of_lt (by omega)
  have f : a*81000002<10000000000000000 := by omega
  rw [qhat,e,Nat.div_eq_of_lt f]
private lemma cutoffTwo (a : ℕ) (h : a < 7918283508190531) : qhat a ≤ a/123456789+1 := by
  have R := Nat.mod_lt a (by decide : 0<123456789); have E := Nat.mod_add_div a 123456789
  rw [split]; suffices (155913578*(a/123456789)+81000002*(a%123456789))/10000000000000000<2 by omega
  apply (Nat.div_lt_iff_lt_mul (by decide : 0<10000000000000000)).mpr
  by_cases low : a/123456789 < 64138096
  · omega
  · have q : a/123456789=64138096 := by omega
    omega

/-- **Sharp correction thresholds for the decimal reciprocal of 123456789.**
Approximate $1/123456789$ by $0.0000000081000002=81000002/10^{16}$, and for a nonnegative integer
$a$ put $\hat q(a)=\lfloor81000002\,a/10^{16}\rfloor$. Then $\hat q(a)\ge\lfloor
a/123456789\rfloor$ for every such $a$. Among these integers the first overshoot is at 123456788;
the first overshoot by two is at 7918283508190531. Up to ten to the fifteenth, one comparison $\hat
q(a)\cdot123456789>a$ and, if needed, one decrement recover the exact quotient and remainder.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 4, §4.1,
worked reciprocal example, pp. 1–2, <https://math.mit.edu/classes/18.783/2019/LectureNotes4.pdf#page=1>.
The decimal is from the notes. The exact excess, least thresholds, and correction guarantee
are derived. -/
public theorem decimal_newton_reciprocal_quotient_correction_thresholds :
    let est (a : ℕ) := a*81000002/10^16
    (∀ a : ℕ, est a = a/123456789 +
      (155913578*(a/123456789)+81000002*(a%123456789))/10^16) ∧
    IsLeast {a : ℕ | a/123456789 < est a} 123456788 ∧
    IsLeast {a : ℕ | a/123456789+2 ≤ est a} 7918283508190531 ∧
    ∀ a : ℕ, a≤10^15 → let q := if est a * 123456789 > a then est a-1 else est a
      a/123456789≤est a ∧ est a≤a/123456789+1 ∧ q=a/123456789 ∧ a-q*123456789=a%123456789 := by
  refine ⟨split,⟨by decide,?_⟩,⟨by decide,?_⟩,?_⟩
  · intro a h; change a/123456789<qhat a at h; by_contra! lt; rw [cutoffOne _ lt] at h; omega
  · intro a h; change a/123456789+2≤qhat a at h; by_contra! lt; have := cutoffTwo a lt; omega
  · intro a ha; have lb : a/123456789≤qhat a := by rw [split]; omega
    have ub := cutoffTwo a (by omega); have e := Nat.mod_add_div a 123456789
    have l := Nat.mod_lt a (by decide : 0<123456789)
    let z := if qhat a*123456789>a then qhat a-1 else qhat a
    have q : z=a/123456789 := by dsimp only [z]; split_ifs <;> omega
    refine ⟨lb,ub,q,?_⟩; change a-z*123456789=_; rw [q,Nat.mul_comm]; omega

end MetaMathlibExt
