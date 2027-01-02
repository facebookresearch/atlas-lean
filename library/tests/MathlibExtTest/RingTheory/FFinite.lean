/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.FFinite
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section

-- With `CharP R p`, the Frobenius morphism in `IsFFinite` is Mathlib's `frobenius R p`.
example (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    IsFFinite R p (CharP.cast_eq_zero R p) ↔ (frobenius R p).Finite :=
  Iff.rfl

-- A positive example: on the field `ZMod p` with `p` elements the Frobenius morphism is the
-- identity (Fermat's little theorem), hence surjective and so finite.
example (p : ℕ) [Fact p.Prime] : IsFFinite (ZMod p) p (ZMod.natCast_self p) :=
  RingHom.Finite.of_surjective _ fun x => ⟨x, ZMod.pow_card x⟩

-- The zero ring satisfies `p * 1 = 0` and is F-finite.
example (p : ℕ) [Fact p.Prime] : IsFFinite PUnit p (Subsingleton.elim _ _) :=
  RingHom.Finite.of_surjective _ fun x => ⟨x, Subsingleton.elim _ _⟩
