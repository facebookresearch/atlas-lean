/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Pell
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# All integer solutions of $x^2-6y^2=3$

## References

* K. Conrad, [*Pell’s Equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
  §4, Example 4.1, p. 8.
-/

namespace MetaMathlibExt

private abbrev gen : Pell.Solution₁ 6 := Pell.Solution₁.mk 5 2 (by decide)

private theorem fundamental : Pell.IsFundamental gen := by
  refine ⟨by decide, by decide, ?_⟩
  intro u hx
  change 5 ≤ u.x
  by_contra! H
  have eqn := u.prop
  rcases (by omega : u.x = 2 ∨ u.x = 3 ∨ u.x = 4) with h | h | h <;> rw [h] at eqn <;>
    norm_num at eqn <;> omega

private def signedPower (p : Bool × ℤ) : Pell.Solution₁ 6 := if p.1 then -(gen ^ p.2) else gen ^ p.2

private theorem signedPower_injective : Function.Injective signedPower := by
  have hinj {a b : ℤ} (h : gen ^ a = gen ^ b) : a = b :=
    fundamental.y_strictMono.injective (congrArg Pell.Solution₁.y h)
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  cases b <;> cases c <;> simp only [signedPower, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact congrArg (Prod.mk false) (hinj h)
  · exact False.elim (fundamental.zpow_ne_neg_zpow h)
  · exact False.elim (fundamental.zpow_ne_neg_zpow h.symm)
  · exact congrArg (Prod.mk true) (hinj (neg_inj.mp h))

/-- **The signed orbits for norm three in $\mathbb Z[\sqrt6]$.** For a sign flag $b$ and
integer $k$, take the two integer coefficients of $(-1)^b(3+\sqrt6)(5+2\sqrt6)^k$; the
flag `true` denotes the minus sign.

Source: K. Conrad, [*Pell’s Equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
§4, Example 4.1, p. 8. -/
@[expose] public def pellSixNormThreePoint (p : Bool × ℤ) : ℤ × ℤ :=
  let ε : Pell.Solution₁ 6 := Pell.Solution₁.mk 5 2 (by decide)
  let u := if p.1 then -(ε ^ p.2) else ε ^ p.2
  (3 * u.x + 6 * u.y, u.x + 3 * u.y)

private lemma point_def (p : Bool × ℤ) : pellSixNormThreePoint p =
    (3 * (signedPower p).x + 6 * (signedPower p).y,
      (signedPower p).x + 3 * (signedPower p).y) := rfl

private lemma point_injective : Function.Injective pellSixNormThreePoint := by
  intro p q h
  apply signedPower_injective
  have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
  simp only [point_def] at hx hy
  apply Pell.Solution₁.ext <;> omega

/-- **Integral solutions of $x^2-6y^2=3$.** An integer pair $(x,y)$ satisfies the equation
if and only if $x+y\sqrt6=\pm(3+\sqrt6)(5+2\sqrt6)^k$ for a unique choice of sign and
integer exponent $k$.

Source: K. Conrad, [*Pell’s Equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
§4, Example 4.1, p. 8. -/
public theorem pell_six_norm_three_iff (x y : ℤ) : x ^ 2 - 6 * y ^ 2 = 3 ↔
    ∃! p : Bool × ℤ, pellSixNormThreePoint p = (x,y) := by
  constructor
  · intro h
    have hx3 : (3:ℤ) ∣ x := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp
      have he := congrArg (Int.castRingHom (ZMod 3)) h
      have hh : (x : ZMod 3) ^ 2 = 0 := by
        simpa [show (6 : ZMod 3) = 0 by decide, show (3 : ZMod 3) = 0 by decide] using he
      exact (show ∀ a : ZMod 3, a ^ 2 = 0 → a = 0 by decide) _ hh
    obtain ⟨m,rfl⟩ := hx3
    let u : Pell.Solution₁ 6 := Pell.Solution₁.mk (3*m-2*y) (y-m) (by nlinarith only [h])
    obtain ⟨k,hk⟩ := fundamental.eq_zpow_or_neg_zpow u
    obtain ⟨p,hp⟩ : ∃ p, signedPower p = u := by
      rcases hk with hk | hk
      · exact ⟨(false,k),hk.symm⟩
      · exact ⟨(true,k),hk.symm⟩
    have he : pellSixNormThreePoint p = (3*m,y) := by
      simp only [point_def,hp,u,Pell.Solution₁.x_mk,Pell.Solution₁.y_mk]
      congr 1 <;> ring
    exact ⟨p,he,fun q hq ↦ point_injective (hq.trans he.symm)⟩
  · rintro ⟨p,he,_⟩
    have hx := congrArg Prod.fst he; have hy := congrArg Prod.snd he
    simp only [point_def] at hx hy
    rw [← hx,← hy]; linear_combination 3 * (signedPower p).prop

end MetaMathlibExt
