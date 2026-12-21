/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Unequal factorization lengths in the order of discriminant −68

## References

* R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 3](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter3.pdf),
  §3.3, Problem 4, p. 7; [solutions](https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 4.
-/

namespace MetaMathlibExt

private abbrev R := Zsqrtd (-17)
private lemma small_norm (z : R) (hz : 0 < z.norm) (hu : ¬IsUnit z) : 4 ≤ z.norm := by
  by_contra! h
  have he : z.norm = z.re*z.re + 17*(z.im*z.im) := by rw [Zsqrtd.norm_def]; ring
  have hi : z.im = 0 := by
    by_contra hn
    have hm : 1 ≤ z.im*z.im := by nlinarith [mul_self_pos.mpr hn]
    nlinarith [sq_nonneg z.re]
  rw [hi] at he; have ht : z.re = -1 ∨ z.re = 1 := by
    have h₁ : -2 < z.re := by
      by_contra! H
      have hle : z.re+2 ≤ 0 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hle (show z.re-2 ≤ 0 by omega)]
    have h₂ : z.re < 2 := by
      by_contra! H
      nlinarith [mul_nonneg (show 0 ≤ z.re+2 by omega) (show 0 ≤ z.re-2 by omega)]
    by_cases hh : z.re = 0
    · rw [hh] at he; norm_num at he; omega
    · omega
  apply hu; apply (Zsqrtd.norm_eq_one_iff' (by decide) _).mp
  rcases ht with h|h <;> rw [h] at he <;> nlinarith

private lemma irr (x : R) (h : x.norm = 4 ∨ x.norm = 9 ∨ x.norm = 18) : Irreducible x := by
  have hgt : 1 < x.norm := by omega
  refine ⟨fun hu ↦ (by have := (Zsqrtd.norm_eq_one_iff' (by decide) _).mpr hu; omega),?_⟩
  intro a b he
  have hn := congrArg Zsqrtd.norm he; rw [Zsqrtd.norm_mul] at hn
  by_contra! H
  have ha := Zsqrtd.norm_nonneg (by decide : (-17:ℤ) ≤ 0) a
  have hb := Zsqrtd.norm_nonneg (by decide : (-17:ℤ) ≤ 0) b
  have hp : 0 < a.norm*b.norm := by omega
  have h₁ := small_norm a (pos_of_mul_pos_left hp hb) H.1
  have h₂ := small_norm b (pos_of_mul_pos_right hp ha) H.2
  have H₁ : a.norm = 4 := by
    by_contra! hh
    have he' := mul_le_mul_of_nonneg_right (show 5 ≤ a.norm by omega) hb
    nlinarith [show x.norm ≤ 18 by omega]
  rw [H₁] at hn; omega

/-- **Unequal irreducible factorization lengths at minus seventeen.** In $\mathbb Z[\sqrt{-17}]$,
$18$ is both $(1+\sqrt{-17})(1-\sqrt{-17})$ and $2\cdot3\cdot3$, and every displayed factor
is irreducible. In particular these factorizations cannot agree up to permutation and units.

Source: R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 3](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter3.pdf),
§3.3, Problem 4, p. 7 and [solution](https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 4. -/
public theorem minus_seventeen_unequal_factorizations :
    let u : Zsqrtd (-17) := ⟨1,1⟩
    let v : Zsqrtd (-17) := ⟨1,-1⟩
    u*v = 18 ∧ (2:Zsqrtd (-17))*3*3 = 18 ∧
      Irreducible u ∧ Irreducible v ∧ Irreducible (2:Zsqrtd (-17)) ∧
      Irreducible (3:Zsqrtd (-17)) := by
  exact ⟨by decide,by decide,irr _ (by decide),irr _ (by decide),
    irr _ (by decide),irr _ (by decide)⟩

/-- **An irreducible nonprime above two.** In $\mathbb Z[\sqrt{-17}]$, two is irreducible but
not prime: it divides the product of the conjugates $1\pm\sqrt{-17}$ but neither factor.

Source: R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 3](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter3.pdf),
§3.3, Problem 4 and its solution; the nonprimality witness is derived here from the same product. -/
public theorem minus_seventeen_two_irreducible_not_prime :
    Irreducible (2 : Zsqrtd (-17)) ∧ ¬ Prime (2 : Zsqrtd (-17)) := by
  refine ⟨minus_seventeen_unequal_factorizations.2.2.2.2.1,fun hp ↦ ?_⟩
  have hd : (2:R) ∣ (⟨1,1⟩ : R)*(⟨1,-1⟩ : R) := ⟨9,by decide⟩
  rcases hp.dvd_mul.mp hd with ⟨z,h⟩|⟨z,h⟩ <;> have he := congrArg Zsqrtd.re h <;>
    change 1 = 2*z.re + (-17)*0*z.im at he <;> omega

end MetaMathlibExt
