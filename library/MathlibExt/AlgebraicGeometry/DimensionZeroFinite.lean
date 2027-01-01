/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Schemes of finite type over a field of dimension zero

A scheme of dimension zero that is locally of finite type over a field $k$ is the disjoint union of
the spectra of local Artinian $k$-algebras of finite dimension; when it is of finite type over $k$,
it is affine and finite over $k$.

## Main results

* `AlgebraicGeometry.exists_iso_sigma_spec_and_isFinite_of_topologicalKrullDim_eq_zero`: both
  statements.

## Implementation notes

The proof uses Mathlib's locally Artinian schemes and quasi-finite morphisms
(`AlgebraicGeometry.IsLocallyArtinian.of_topologicalKrullDim_le_zero`,
`AlgebraicGeometry.IsFinite.of_locallyQuasiFinite`).

## References

* [The Stacks project authors, *The Stacks Project* (Tag 06LH, Lemma 33.20.2, with Tag 06LG,
  Definition 33.20.1) (not read; unverified)][stacks-project]
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- **Schemes of finite type over a field of dimension zero are finite.** Let $k$ be a field and
$X$ a scheme over $k$, with structure morphism $f : X \to \operatorname{Spec} k$, of dimension $0$
(`topologicalKrullDim X = 0`), such that $f$ is locally of finite type. Then
$X = \coprod_i \operatorname{Spec} A_i$, where each $A_i$ is a local Artinian $k$-algebra of finite
dimension as a $k$-vector space: there are commutative rings $A_i$ with ring homomorphisms
$\varphi_i : k \to A_i$, each $A_i$ local, Artinian and of finite dimension over $k$ through
$\varphi_i$, and an isomorphism $e$ from the disjoint union of the schemes $\operatorname{Spec} A_i$
to $X$ over $k$, that is, the inclusion of $\operatorname{Spec} A_i$ followed by $e$ and $f$ is
$\operatorname{Spec} \varphi_i$. If the structure morphism is of finite type, that is, also
quasi-compact, then $X$ is affine and finite over $k$.

Source: [The Stacks project authors, *The Stacks Project* (Tag 06LH, Lemma 33.20.2, with Tag 06LG,
Definition 33.20.1) (not read; unverified)][stacks-project]. -/
theorem exists_iso_sigma_spec_and_isFinite_of_topologicalKrullDim_eq_zero
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (hX : topologicalKrullDim X = 0) :
    (∃ (ι : Type u) (A : ι → CommRingCat.{u}) (φ : ∀ i, CommRingCat.of k ⟶ A i)
        (e : (∐ fun i => Spec (A i)) ≅ X),
        (∀ i, IsLocalRing (A i) ∧ IsArtinianRing (A i) ∧ (φ i).hom.Finite) ∧
        ∀ i, Sigma.ι (fun i => Spec (A i)) i ≫ e.hom ≫ f = Spec.map (φ i)) ∧
      (QuasiCompact f → IsAffine X ∧ IsFinite f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hX.le
  -- The structure morphism has discrete fibres, so it is locally quasi-finite.
  have : LocallyQuasiFinite f :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun _ =>
      isDiscrete_iff_discreteTopology.mpr inferInstance
  refine ⟨?_, fun _ => ?_⟩
  · -- Every point is an affine open; its spectrum is a summand of `X`.
    let U : X → X.Opens := fun x => ⟨{x}, isOpen_discrete _⟩
    have hU : ∀ x, IsAffineOpen (U x) := fun _ => .of_subsingleton Set.subsingleton_singleton
    let α : ∀ x, Spec Γ(X, U x) ⟶ X := fun x => (hU x).fromSpec
    have hα : ∀ x, Set.range (α x) = {x} := fun x => (hU x).range_fromSpec
    have hdisj : Pairwise (Function.onFun Disjoint fun x => Set.range (α x)) := by
      intro x y hxy
      simp only [Function.onFun, hα]
      exact Set.disjoint_singleton.mpr hxy
    have : IsOpenImmersion (Sigma.desc α) := isOpenImmersion_sigmaDesc _ α hdisj
    -- Each point `x` is the image of a point of `Spec Γ(X, U x)`.
    have hpt : ∀ x, ∃ y, α x y = x := fun x => by
      have hx : x ∈ Set.range (α x) := by rw [hα]; rfl
      exact hx
    have : IsIso (Sigma.desc α) := by
      apply isIso_of_isOpenImmersion_of_opensRange_eq_top
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, hy⟩ := hpt x
      use Sigma.ι (fun x => Spec Γ(X, U x)) x y
      rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hy]
    refine ⟨X, fun x => Γ(X, U x), fun x => Spec.preimage (α x ≫ f), asIso (Sigma.desc α),
      fun x => ⟨?_, IsLocallyArtinian.isArtinianRing_presheaf_obj ⟨U x, hU x⟩, ?_⟩, fun x => ?_⟩
    · -- The spectrum of `Γ(X, U x)` has exactly one point, so the ring is local.
      have hsub : Subsingleton (PrimeSpectrum Γ(X, U x)) := ⟨fun p q => by
        refine (α x).isOpenEmbedding.injective ?_
        have hp : α x p ∈ Set.range (α x) := ⟨p, rfl⟩
        have hq : α x q ∈ Set.range (α x) := ⟨q, rfl⟩
        rw [hα] at hp hq
        exact hp.trans hq.symm⟩
      obtain ⟨y, -⟩ := hpt x
      have : Nonempty (PrimeSpectrum Γ(X, U x)) := ⟨y⟩
      have : Nontrivial Γ(X, U x) := PrimeSpectrum.nonempty_iff_nontrivial.mp this
      have : Subsingleton (MaximalSpectrum Γ(X, U x)) :=
        MaximalSpectrum.toPrimeSpectrum_injective.subsingleton
      exact IsLocalRing.of_singleton_maximalSpectrum
    · -- The morphism `Spec Γ(X, U x) ⟶ Spec k` is locally quasi-finite and quasi-compact.
      rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
      exact IsFinite.of_locallyQuasiFinite _
    · simp [α]
  · have : IsFinite f := IsFinite.of_locallyQuasiFinite f
    exact ⟨isAffine_of_isAffineHom f, this⟩

end AlgebraicGeometry
