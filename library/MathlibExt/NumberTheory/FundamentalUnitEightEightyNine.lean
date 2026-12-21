/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The fundamental unit at discriminant 889

A finite continued-fraction certificate uses two boundary vectors of determinant one.
It discards the half-cone on which the Pell norm cannot be one, then replaces a boundary
vector by the sum of the two. All comparisons in the certificate are on ordinary integers.

## References

* A. Sutherland, MIT 18.785, Fall 2021, Lecture 15, Example 15.15, p. 9,
  <https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec15.pdf>.
-/

namespace MathlibExt.NumberTheory

private abbrev X₀ : ℤ := 13231974717803657215
private abbrev Y₀ : ℤ := 443786188413453504
private def q (x y : ℤ) := x*x-889*y*y
private def cert : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, _, _, _ => false
  | n+1, a,b,c,d =>
    if X₀ ≤ a+c then true else
    let e := a+c; let f := b+d
    if 1 < q e f then decide (0 ≤ a*e-889*b*f ∧ 0 ≤ q a b) && cert n e f c d
    else decide (q e f < 0 ∧ c*e-889*d*f ≤ 0 ∧ q c d ≤ 0) && cert n a b e f

private lemma sound (n : ℕ) (a b c d : ℤ) (h : cert n a b c d = true)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (u v : ℤ) (hu : 0 < u) (hv : 0 < v)
    (H : q (a * u + c * v) (b * u + d * v) = 1) : X₀ ≤ a * u + c * v := by
  induction n generalizing a b c d u v with
  | zero => contradiction
  | succ n ih =>
    unfold cert at h; split at h
    · have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) ha
      have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) hc
      omega
    · dsimp only at h; split at h
      · rename_i hq; rw [Bool.and_eq_true,decide_eq_true_eq] at h
        by_cases huv : u < v
        · have ee : (a+c)*u+c*(v-u) = a*u+c*v := by ring
          rw [← ee]; apply ih _ _ _ _ h.2 (by omega) hc u (v-u) hu (by omega)
          rwa [ee,show (b+d)*u+d*(v-u) = b*u+d*v by ring]
        · exfalso
          have key : q (a*u+c*v) (b*u+d*v) = q (a+c) (b+d)*v^2 +
              q a b*(u-v)^2 + 2*(a*(a+c)-889*b*(b+d))*(u-v)*v := by dsimp [q]; ring
          have hpos : 1 ≤ v^2 := by
            nlinarith [mul_nonneg (show 0 ≤ v-1 by omega) (show 0 ≤ v+1 by omega)]
          nlinarith [mul_le_mul_of_nonneg_left hpos (show 0 ≤ q (a+c) (b+d) by omega),
            mul_nonneg h.1.2 (sq_nonneg (u-v)),
            mul_nonneg (mul_nonneg h.1.1 (show 0 ≤ u-v by omega)) hv.le]
      · rw [Bool.and_eq_true,decide_eq_true_eq] at h
        by_cases hvu : v < u
        · have ee : a*(u-v)+(a+c)*v = a*u+c*v := by ring
          rw [← ee]; apply ih _ _ _ _ h.2 ha (by omega) (u-v) v (by omega) hv
          rwa [ee,show b*(u-v)+(b+d)*v = b*u+d*v by ring]
        · exfalso
          have key : q (a*u+c*v) (b*u+d*v) = q (a+c) (b+d)*u^2 +
              q c d*(v-u)^2 + 2*(c*(a+c)-889*d*(b+d))*(v-u)*u := by dsimp [q]; ring
          nlinarith [mul_nonpos_of_nonpos_of_nonneg h.1.1.le (sq_nonneg u),
            mul_nonpos_of_nonpos_of_nonneg h.1.2.2 (sq_nonneg (v-u)),
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h.1.2.1
              (show 0 ≤ v-u by omega)) hu.le]

private lemma least {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hq : q a b = 1) : X₀ ≤ a := by
  simpa using sound 174 1 0 0 1 (by decide +kernel) (by decide) (by decide) a b ha hb (by simpa)

/-- **The least positive Pell unit at discriminant 889.** For positive integers $x,y$ with
$x^2-889y^2=\pm4$, put $u=(x+y\sqrt{889})/2$. Its smallest possible value is
$(26463949435607314430+887572376826907008\sqrt{889})/2$, whose norm is one. These are the norm-one
or norm-minus-one units greater than one in the real quadratic order of discriminant $889$, written
in its half-integral coordinates.

Source: A. Sutherland, MIT 18.785, Fall 2021, Lecture 15, Example 15.15, p. 9,
<https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec15.pdf>.
The minimum certificate is derived here. -/
public theorem fundamental_unit_discriminant_889 :
    let x₀ : ℤ := 26463949435607314430; let y₀ : ℤ := 887572376826907008
    x₀^2-889*y₀^2 = 4 ∧ ∀ x y : ℤ, 0 < x → 0 < y →
      (x^2-889*y^2 = 4 ∨ x^2-889*y^2 = -4) →
      x₀ ≤ x ∧ ((x₀:ℝ)+y₀*Real.sqrt 889)/2 ≤ ((x:ℝ)+y*Real.sqrt 889)/2 := by
  intro x₀ y₀; refine ⟨by decide +kernel,?_⟩; intro x y hx hy h
  have hc : x ^ 2 - 889*y^2 = 4 := h.resolve_right fun he ↦ by
    have ht := congrArg (Int.castRingHom (ZMod 7)) he
    exact (by decide +kernel : ∀ r t : ZMod 7, r^2-889*t^2 ≠ -4) x y (by simpa using ht)
  have he : Even x ∧ Even y := by
    have H := congrArg (Int.castRingHom (ZMod 8)) hc
    have HH : ∀ r t : ZMod 8, r^2-889*t^2=4 → r.val%2=0 ∧ t.val%2=0 := by decide +kernel
    specialize HH x y (by simpa using H)
    have hxv := ZMod.val_intCast (n := 8) x
    have hyv := ZMod.val_intCast (n := 8) y
    rw [Int.even_iff,Int.even_iff]; omega
  obtain ⟨⟨a,rfl⟩,b,rfl⟩ := he
  have hq : q a b = 1 := by dsimp [q]; nlinarith
  have hle := least (by omega : 0 < a) (by omega : 0 < b) hq
  have hl : y₀ ≤ b+b := by
    dsimp [q] at hq; dsimp [y₀]
    nlinarith [sq_nonneg (a-X₀),mul_self_le_mul_self (by decide : 0 ≤ X₀) hle]
  have hx' : x₀ ≤ a+a := by dsimp [x₀]; dsimp [X₀] at hle; omega
  exact ⟨hx',by gcongr⟩

end MathlibExt.NumberTheory
