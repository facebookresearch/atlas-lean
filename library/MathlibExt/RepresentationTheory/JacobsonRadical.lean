/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Module.ULift

/-!
# The radical consists of the elements annihilating every simple module

This module proves
`WantedExt.RepresentationTheory.JacobsonRadical.mem_jacobson_iff_forall_smul_eq_zero`:
an element of a ring lies in every maximal left ideal if and only if it annihilates
every simple left module (with carriers in `Type (max u v)`).

The forward direction uses that for a nonzero vector `x` of a simple module `S`, the
orbit map `r ↦ r • x` is surjective, so its kernel is a maximal left ideal. The reverse
direction applies the hypothesis to a universe lift of the simple module `A ⧸ I`.

Source: Peter Webb, *A Course in Finite Group Representation Theory*, author's
prepublication version of 23 February 2016, §6.3, Proposition 6.3.2(1), p. 91.
-/

@[expose] public section

universe u v

namespace WantedExt.RepresentationTheory.JacobsonRadical

section Helpers

variable {A : Type*} [Ring A]

/-- An element lying in every maximal left ideal kills every vector of a simple module. -/
private theorem smul_eq_zero_of_forall_isMaximal {a : A}
    (ha : ∀ I : Ideal A, I.IsMaximal → a ∈ I) {S : Type*} [AddCommGroup S] [Module A S]
    [IsSimpleModule A S] (x : S) : a • x = 0 := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have hspan : Submodule.span A {x} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top (Submodule.span A {x})).resolve_left
      (by simpa [Submodule.span_singleton_eq_bot] using hx)
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton A S x) := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range, hspan]
  have hmax : Ideal.IsMaximal (LinearMap.ker (LinearMap.toSpanSingleton A S x)) :=
    ⟨LinearMap.isCoatom_ker_of_surjective hsurj⟩
  simpa using ha _ hmax

/-- If `a` kills the class of `1` in `A ⧸ I`, then `a ∈ I`. -/
private theorem mem_of_smul_one_eq_zero {a : A} {I : Ideal A}
    (h : a • (Submodule.Quotient.mk (p := I) (1 : A)) = 0) : a ∈ I := by
  rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h

end Helpers

/-- **The radical consists of the elements annihilating every simple module.**
Let `A` be a ring with identity and `a : A`. Then `a` belongs to every maximal left
ideal of `A` if and only if `a • x = 0` for every simple left `A`-module `S` and
every `x : S`. Thus membership in the Jacobson radical is expressed as membership
in the intersection of the maximal left ideals, as in
`Ring.jacobson_eq_sInf_isMaximal`.
The module carriers range over `Type (max u v)`, where `A : Type u` and `v` is arbitrary.

Source: Peter Webb, *A Course in Finite Group Representation Theory*, author's
prepublication version of 23 February 2016, §6.3, Proposition 6.3.2(1), p. 91,
https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf. -/
public theorem mem_jacobson_iff_forall_smul_eq_zero
    (A : Type u) [Ring A] (a : A) :
    (∀ I : Ideal A, I.IsMaximal → a ∈ I) ↔
      ∀ (S : Type (max u v)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        ∀ x : S, a • x = 0 := by
  refine ⟨fun ha S _ _ _ x => smul_eq_zero_of_forall_isMaximal ha x, fun h I hI => ?_⟩
  have : IsSimpleModule A (A ⧸ I) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨I, hI, ⟨LinearEquiv.refl A _⟩⟩
  have : IsSimpleModule A (ULift.{max u v} (A ⧸ I)) :=
    IsSimpleModule.congr (ULift.moduleEquiv (R := A) (M := A ⧸ I))
  have h1 := h (ULift.{max u v} (A ⧸ I)) (ULift.up (Submodule.Quotient.mk (p := I) (1 : A)))
  apply mem_of_smul_one_eq_zero
  have h2 := congrArg ULift.down h1
  simpa using h2

end WantedExt.RepresentationTheory.JacobsonRadical
