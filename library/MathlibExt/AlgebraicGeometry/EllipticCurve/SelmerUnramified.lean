/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTopRep
public import MathlibExt.RingTheory.Valuation.InertiaSubgroupIn
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Galois cohomology classes of torsion points unramified outside a set of places

For a Weierstrass curve over a number field, a natural number $n$ and a set $S$ of finite places,
the classes in the first Galois cohomology of the $n$-torsion points whose restriction to every
inertia group at a finite place outside $S$ is trivial form a subgroup.
-/

public section

open CategoryTheory IsDedekindDomain NumberField

universe u

namespace WeierstrassCurve

variable {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
  (W : WeierstrassCurve K)

/-- **Classes unramified outside a set of places.** Let $E$ be a Weierstrass curve over a number
field $K$, let $\bar K$ be an algebraic closure of $K$ and $G_K = \operatorname{Gal}(\bar K / K)$
its absolute Galois group, let $n$ be a natural number, let $E[n]$ be the group of $n$-torsion
points of $E(\bar K)$, and let $S$ be a set of finite places of $K$. Then
$H^1(G_K, E[n]; S)$ is the subgroup of the continuous cohomology group $H^1(G_K, E[n])$ of the
classes whose restriction to the inertia group $I_v$ is trivial for every finite place $v \notin S$.

Reading $S$ as a set of finite places of $K$, so that only the finite places $v \notin S$ are
tested, is introduced here; the page's $S$ also contains the archimedean places, which impose no
condition. For a finite place $v$, let $K_v$ be the completion of $K$ at $v$ and $G_{K_v}$ its
absolute Galois group. Reading the inertia group $I_v \subseteq G_{K_v}$ at $v$ as the inertia
subgroup in $G_K$ of a valuation subring of $\bar K$ lying over $v$, that is, whose intersection
with $K$ is the valuation ring of $v$, with the restriction required to be trivial for every such
valuation subring, is introduced here. The definition does not require the page's assumptions that
$E$ is an elliptic curve, that $n \ge 1$, and that $S$ is finite and contains the places of bad
reduction of $E$ and the places dividing $n$.

Source: as defined on the repository page `graph/roadmap/NumberTheory/arithmetic-geometry/`
`birch-and-swinnerton-dyer-conjecture/mordell-weil-and-descent/`
`unramified-selmer-inclusion.md`,
which credits [Joseph H. Silverman, *The Arithmetic of Elliptic Curves* (Chapter X, Lemma X.4.3
(p. 333) for $H^1(G_K, E[n]; S)$ and Corollary X.4.4 (p. 334))][silverman2009elliptic] (not read;
unverified). -/
noncomputable def unramifiedOutside (n : ℕ) (S : Set (HeightOneSpectrum (𝓞 K))) :
    AddSubgroup (continuousCohomology 1 (W.galoisTorsion n)).toModuleCat :=
  ⨅ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ S) (A : ValuationSubring (AlgebraicClosure K))
    (_ : A.comap (algebraMap K (AlgebraicClosure K)) = (v.valuation K).valuationSubring),
    (ContinuousCohomology.map (X := W.galoisTorsion n)
      ({ (A.inertiaSubgroupIn K : Subgroup (Field.absoluteGaloisGroup K)).subtype with
          continuous_toFun := continuous_subtype_val } :
        A.inertiaSubgroupIn K →ₜ* Field.absoluteGaloisGroup K) (𝟙 _) 1).hom.toAddMonoidHom.ker

-- Membership in the subgroup of classes unramified outside `S`, for use outside this module.
theorem mem_unramifiedOutside_iff (n : ℕ) (S : Set (HeightOneSpectrum (𝓞 K)))
    (c : (continuousCohomology 1 (W.galoisTorsion n)).toModuleCat) :
    c ∈ W.unramifiedOutside n S ↔ ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∀ A : ValuationSubring (AlgebraicClosure K),
        A.comap (algebraMap K (AlgebraicClosure K)) = (v.valuation K).valuationSubring →
        (ContinuousCohomology.map (X := W.galoisTorsion n)
          ({ (A.inertiaSubgroupIn K : Subgroup (Field.absoluteGaloisGroup K)).subtype with
              continuous_toFun := continuous_subtype_val } :
            A.inertiaSubgroupIn K →ₜ* Field.absoluteGaloisGroup K) (𝟙 _) 1).hom c = 0 := by
  rw [unramifiedOutside]
  simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  rfl

end WeierstrassCurve
