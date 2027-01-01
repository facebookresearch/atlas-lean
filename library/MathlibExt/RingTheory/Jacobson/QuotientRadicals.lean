/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# Jacobson rings and the two radicals of their quotients

A commutative ring is a Jacobson ring exactly when, in each of its quotient rings, the radical of
the zero ideal (the nilradical) equals the Jacobson radical.
-/

public section

universe u

/-- **The nilradical and Jacobson radical test on quotient rings.** Let $R$ be a commutative ring
with identity. For a commutative ring $B$ with identity, write $\operatorname{Nil}(B)$ for the
radical of its zero ideal, which is its ideal of nilpotent elements, and $J(B)$ for its Jacobson
radical, the intersection of its maximal ideals. Then $R$ is a Jacobson ring if and only if
$\operatorname{Nil}(R/I) = J(R/I)$ for every ideal $I \subseteq R$. In particular,
$\operatorname{Nil}(R) = J(R)$ when $R$ is a Jacobson ring. The ideals $I$ include $I = R$, whose
quotient is the zero ring, where both radicals are the whole ring.

Source: Derived here from the repository page
[The nilradical and Jacobson radical test on quotient rings](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/RingTheory/commutative-rings/jacobson-rings/quotients-and-the-two-radicals.md),
which credits [Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013
((15.20), p. 93, immediately after (15.20.1); (3.1), p. 11 and (3.22), p. 14, for the two
radicals)][altmanKleiman2013term] (not read; unverified). -/
theorem isJacobsonRing_iff_forall_radical_bot_quotient_eq_ringJacobson (R : Type u)
    [CommRing R] :
    (IsJacobsonRing R ↔
      ∀ I : Ideal R, Ideal.radical (⊥ : Ideal (R ⧸ I)) = Ring.jacobson (R ⧸ I)) ∧
      (IsJacobsonRing R → Ideal.radical (⊥ : Ideal R) = Ring.jacobson R) := by
  -- In a Jacobson ring the radical ideal `radical ⊥` is the intersection of the maximal ideals
  -- containing it, which is the Jacobson radical.
  have key : ∀ (B : Type u) [CommRing B], IsJacobsonRing B →
      Ideal.radical (⊥ : Ideal B) = Ring.jacobson B := by
    intro B _ hB
    rw [← Ideal.jacobson_bot, ← Ideal.jacobson_radical_eq_jacobson]
    exact (hB.out (Ideal.radical_isRadical ⊥)).symm
  refine ⟨⟨fun hR I => key (R ⧸ I) inferInstance, fun h => ?_⟩, key R⟩
  -- For a radical ideal `I`, the test on `R ⧸ I` gives `radical I = jacobson I`.
  refine isJacobsonRing_iff.2 fun I hI => ?_
  have h' := (Ideal.radical_eq_jacobson_iff_radical_quotient_eq_ringJacobson (I := I)).2 (h I)
  rw [← h', hI.radical]
