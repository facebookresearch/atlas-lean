/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Global dimension of a ring

A commutative ring `R` has finite global dimension if there is a natural number `n`
such that every `R`-module has a projective resolution of length at most `n`; the least
such `n` is the global dimension of `R`, and otherwise the global dimension is `∞`.

`HasGlobalDimensionLE R n` records the finite bound: every `R`-module (in the same
universe as `R`) has `projectiveDimension` at most `n`. For a nonzero module this bound
is the least length of a projective resolution (`projectiveDimension_le_iff`, and
`ObjectProperty.hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE` in a category
with enough projectives); the zero module has projective dimension `⊥`, below every `n`.

`globalDimension R` is the infimum in `ℕ∞` of the bounds `n` with
`HasGlobalDimensionLE R n`; the empty infimum is `⊤ = ∞`, so this is the least finite
bound when one exists and `∞` otherwise. `globalDimension_le_iff` proves this
characterization: `globalDimension R ≤ n` exactly when `n` is such a bound.

For nonzero `R`, the global dimension is equivalently the supremum of the projective
dimensions of all `R`-modules, and it suffices to take the supremum over the cyclic
modules `R ⧸ I` (Stacks Lemma 10.109.12).

## References

* The Stacks Project, Section 10.109 (Rings of finite global dimension, Tag 00O2),
  Definition 10.109.10 and Lemma 10.109.12.
  https://stacks.math.columbia.edu/tag/00O2
-/

@[expose] public noncomputable section

namespace MathlibExt.RingTheory.GlobalDimension

universe u

/-- **Global dimension at most `n`.** A commutative ring has global dimension at most `n`
when every module over it has projective dimension at most `n`. -/
public def HasGlobalDimensionLE (R : Type u) [CommRing R] (n : ℕ) : Prop :=
  ∀ M : ModuleCat.{u} R, CategoryTheory.projectiveDimension M ≤ n

/-- **Global dimension of a ring.** The global dimension of a commutative ring `R`: the
least natural number `n` with `HasGlobalDimensionLE R n`, or `∞` if there is no such `n`
(the empty infimum in `ℕ∞` is `⊤`).
Source: The Stacks Project, Section 10.109 (Tag 00O2), Definition 10.109.10. -/
public def globalDimension (R : Type u) [CommRing R] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasGlobalDimensionLE R n), (n : ℕ∞)

/-- **Monotonicity of global dimension bounds.** If a commutative ring has global dimension
at most `m` and `m ≤ n`, then it has global dimension at most `n`. -/
public theorem HasGlobalDimensionLE.mono {R : Type u} [CommRing R] {m n : ℕ} (hmn : m ≤ n)
    (h : HasGlobalDimensionLE R m) : HasGlobalDimensionLE R n := fun M =>
  (h M).trans (by exact_mod_cast hmn)

/-- **Global dimension bounds.** The global dimension of `R` is at most `n` exactly when
every `R`-module has projective dimension at most `n`; hence it is the least such bound
when one exists, and `∞` otherwise.
Source: The Stacks Project, Section 10.109 (Tag 00O2), Definition 10.109.10. -/
public theorem globalDimension_le_iff (R : Type u) [CommRing R] (n : ℕ) :
    globalDimension R ≤ (n : ℕ∞) ↔ HasGlobalDimensionLE R n := by
  refine ⟨fun h => ?_, fun h => iInf₂_le n h⟩
  by_contra hn
  have hlower : ((n + 1 : ℕ) : ℕ∞) ≤ globalDimension R := by
    refine le_iInf₂ fun m hm => ?_
    have hnm : n < m := by
      by_contra hle
      exact hn (hm.mono (Nat.le_of_not_lt hle))
    exact_mod_cast hnm
  have := hlower.trans h
  norm_cast at this
  omega

end MathlibExt.RingTheory.GlobalDimension
