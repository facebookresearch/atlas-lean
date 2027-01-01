/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.ConjugacyClassOrbit
import MathlibExt.GroupTheory.KourovkaNotebookShared
import Mathlib.Tactic.Ring

/-!
# Tests for polynomial maps on groups

Degrees of constant maps, homomorphisms and squares, and the derivation of the conjugacy
separability of free groups of finite rank from the results on polynomial class functions.
-/

namespace MathlibExtTest.GroupTheory.FreeGroup.ConjugacyClassOrbit

open Group Multiplicative
open MathlibExt.GroupTheory.KourovkaNotebookShared (IsConjugacySeparable)

-- A constant map has degree less than one.
example {G : Type} [Group G] (c : ℤ) : IsPolynomialMap 1 fun _ : G => c :=
  fun _ => funext fun _ => sub_self c

-- A homomorphism to the integers has degree less than two.
example {G : Type} [Group G] (χ : G →* Multiplicative ℤ) :
    IsPolynomialMap 2 fun x => toAdd (χ x) :=
  fun _ _ => funext fun _ => by simp

-- The square of an integer has degree less than three, and not less than two.
example : IsPolynomialMap 3 fun x : Multiplicative ℤ => toAdd x ^ 2 :=
  fun a b c => funext fun x => by
    simp only [toAdd_mul, Pi.zero_apply]
    ring

example : ¬ IsPolynomialMap 2 fun x : Multiplicative ℤ => toAdd x ^ 2 := fun h => by
  have := congrFun (h (ofAdd 1) (ofAdd 1)) 1
  simp at this

-- Translates, multiples, differences and pullbacks of polynomial maps are polynomial.
example {G H : Type} [Group G] [Group H] {d : ℕ} {f g : G → ℤ} (hf : IsPolynomialMap d f)
    (hg : IsPolynomialMap d g) (φ : H →* G) (a : G) :
    IsPolynomialMap d fun x => f (a * φ x) - 2 * g (φ x) :=
  ((hf.comp_mul_left a).sub (hg.map (AddMonoidHom.mulLeft 2))).comp φ

-- Separation and visibility in finite quotients give conjugacy separability in finite rank.
example {ι : Type} [Finite ι] : IsConjugacySeparable (FreeGroup ι) := by
  intro x y h
  by_contra hne
  obtain ⟨d, f, hf, hc, hxy⟩ := FreeGroup.exists_isPolynomialMap_ne hne
  obtain ⟨N, hN, hi, hd⟩ :=
    FreeGroup.exists_normal_dvd_sub hf hc (n := |f x - f y| + 1) (by positivity)
  obtain ⟨g, hg⟩ := h N hN hi
  have := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hxy)) ((dvd_abs _ _).mpr (hd x y g hg))
  omega

end MathlibExtTest.GroupTheory.FreeGroup.ConjugacyClassOrbit
