/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Binary rank-one steps

Over the binary field the nonzero vector and nonzero functional in a rank-one factorization
are unique: there is no nonidentity scalar by which one can rescale the factors.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap

local notation "𝔽₂" => ZMod 2
local notation "Vec" n:arg => (Fin n → 𝔽₂)

variable {ℓ m : ℕ}

private lemma one_of_ne_zero {a : 𝔽₂} (h : a ≠ 0) : a = 1 :=
  (by decide : ∀ z : 𝔽₂, z ≠ 0 → z = 1) a h

private lemma factors_unique {a c : Vec ℓ →ₗ[𝔽₂] 𝔽₂} {b d : Vec m}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a.smulRight b = c.smulRight d) : a = c ∧ b = d := by
  obtain ⟨x, hx⟩ := (surjective_iff_ne_zero.mpr ha) 1
  have he (y : Vec ℓ) : a y • b = c y • d := LinearMap.congr_fun h y
  have hbd := he x
  rw [hx, one_smul] at hbd
  have hc : c x ≠ 0 := fun hc ↦ hb (by simpa [hc] using hbd)
  rw [one_of_ne_zero hc, one_smul] at hbd
  subst d
  refine ⟨LinearMap.ext fun y ↦ ?_, rfl⟩
  exact (ker_eq_bot.mp (ker_toSpanSingleton 𝔽₂ hb)) (he y)

private lemma exists_factors {H : Vec ℓ →ₗ[𝔽₂] Vec m} (h : finrank 𝔽₂ (range H) = 1) :
    ∃ (a : Vec ℓ →ₗ[𝔽₂] 𝔽₂) (b : Vec m), a ≠ 0 ∧ b ≠ 0 ∧ a.smulRight b = H := by
  let j := LinearEquiv.ofFinrankEq (R := 𝔽₂) (range H) 𝔽₂ (by simpa using h)
  let a := j.toLinearMap.comp H.rangeRestrict
  let b : range H := j.symm 1
  refine ⟨a, b.val, ?_, ?_, ?_⟩
  · exact surjective_iff_ne_zero.mp (j.surjective.comp H.surjective_rangeRestrict)
  · intro hz
    have hz' : b = 0 := Subtype.ext hz
    have he := congrArg j hz'
    simp [b] at he
  · apply LinearMap.ext
    intro x
    change (a x) • b.val = H x
    have he : (a x) • b = H.rangeRestrict x := j.injective (by simp [a, b])
    exact congrArg Subtype.val he

/-- **Factorization of binary rank-one moves.** The pairs consisting of a nonzero functional
$a$ on $\mathbb F_2^\ell$ and a nonzero vector $b$ in $\mathbb F_2^m$ are in bijection with
the rank-one maps from $\mathbb F_2^\ell$ to $\mathbb F_2^m$, by $(a,b)\mapsto(x\mapsto a(x)b)$.
Both sides are empty if either dimension is zero.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemma 3.3; uniqueness derived here)][barak2018shortcode]. -/
noncomputable def rankOneFactorsEquiv (ℓ m : ℕ) :
    ({a : Vec ℓ →ₗ[𝔽₂] 𝔽₂ // a ≠ 0} × {b : Vec m // b ≠ 0}) ≃
      {H : Vec ℓ →ₗ[𝔽₂] Vec m // finrank 𝔽₂ (range H) = 1} :=
  Equiv.ofBijective (fun p ↦ ⟨p.1.val.smulRight p.2.val, by
    rw [range_smulRight_apply p.1.property, finrank_span_singleton p.2.property]⟩) (by
    constructor
    · intro p q he
      obtain ⟨ha, hb⟩ := factors_unique p.1.property p.2.property (congrArg Subtype.val he)
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · intro H
      obtain ⟨a, b, ha, hb, he⟩ := exists_factors H.property
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext he⟩)

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
