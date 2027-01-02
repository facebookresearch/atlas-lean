/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.RegularLocalRing.Defs
import MathlibExt.RingTheory.Regular.DimLeOne

/-!
# Discrete valuation rings as Noetherian local rings of dimension one

`IsDiscreteValuationRing.tfae_ringKrullDim_eq_one`: a commutative ring is a discrete valuation
ring if and only if it is a Noetherian local ring of Krull dimension one whose maximal ideal is
principal, if and only if it is a regular local ring of Krull dimension one. That the ring is a
domain is part of the conclusion, not a hypothesis.
-/

@[expose] public section

open IsLocalRing

/-- For a commutative ring `R` with identity, the following are equivalent:

1. `R` is Noetherian and local, has Krull dimension one, and its maximal ideal is principal;
2. `R` is a regular local ring of Krull dimension one;
3. `R` is an integral domain and a discrete valuation ring, that is, a local principal ideal
   domain whose maximal ideal is nonzero.

No condition assumes that `R` is a domain except the last, and fields satisfy none of them.
A generator of the maximal ideal of such a ring is called a *uniformizer*.

Source: [The Stacks Project Authors, *The Stacks Project* (version a04446e, Section 10.160, proof of
Lemma 10.160.6, Tag 0323)][StacksProject-a04446e5] for the identification of the regular local rings
of dimension one with the discrete valuation rings. -/
theorem IsDiscreteValuationRing.tfae_ringKrullDim_eq_one (R : Type*) [CommRing R] :
    List.TFAE [
      IsNoetherianRing R ∧
        ∃ _ : IsLocalRing R, ringKrullDim R = 1 ∧ (maximalIdeal R).IsPrincipal,
      IsRegularLocalRing R ∧ ringKrullDim R = 1,
      ∃ _ : IsDomain R, IsDiscreteValuationRing R] := by
  tfae_have 1 → 2 := by
    rintro ⟨_, _, hdim, hprin⟩
    refine ⟨.of_spanFinrank_maximalIdeal_le R ?_, hdim⟩
    rw [hdim]
    obtain ⟨π, hπ⟩ := hprin
    rw [hπ]
    exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton π)).trans
      (Set.ncard_singleton π).le
  tfae_have 2 → 3 := by
    rintro ⟨_, hdim⟩
    have hdom :=
      (IsRegularLocalRing.isDomain_and_isIntegrallyClosed_of_ringKrullDim_le_one R hdim.le).1
    refine ⟨hdom, finrank_CotangentSpace_eq_one_iff.mp ?_⟩
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [hdim] at h
    exact_mod_cast h
  tfae_have 3 → 1 := by
    rintro ⟨_, _⟩
    exact ⟨inferInstance, inferInstance, ringKrullDim_eq_one R, IsPrincipalIdealRing.principal _⟩
  tfae_finish
