/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomCochainComplexQuasiIso
public import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral

/-!
# Excision for relative singular cohomology

The relative integral singular chain groups are free on the singular simplices not coming
from the subspace. Integral homology equivalences of pairs therefore induce equivalences
on cohomology with any abelian coefficients. For excision the resulting isomorphism is
pullback along the inclusion of pairs, in the direction from the original to the smaller pair.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Theorem 2.20, p. 119; §3.1, Corollary 3.4, p. 196, and pp. 199–202 (relative cochains,
  coefficient groups, and excision). Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex Set

universe u

namespace AlgebraicTopology

private abbrev simplices (T : TopCat.{u}) (n : ℕ) :=
  (TopCat.toSSet.obj T).obj (op (SimplexCategory.mk n))

/-- **Singular simplices outside a subspace.** For a pair $(X,A)$ and $n\geq0$, these are the
singular $n$-simplices of $X$ which do not factor through $A$. A simplex need not avoid $A$:
it suffices that its entire image does not lie in $A$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 199, for the description of relative chains and cochains. -/
@[expose] def relativeSimplexIndex (P : TopPair.{u}) (n : ℕ) :=
  {σ : (TopCat.toSSet.obj P.fst).obj (op (SimplexCategory.mk n)) //
    σ ∉ range ((TopCat.toSSet.map P.map).app (op (SimplexCategory.mk n)))}

variable (P : TopPair.{u}) (R : AddCommGrpCat.{u}) (n : ℕ)

private abbrev seq := ((singularPairShortComplexFunctor _ R).obj P).map
  (eval _ _ n)

private abbrev ambientLeg (σ : simplices P.fst n) : R ⟶ (seq P R n).X₂ :=
  (TopCat.toSSet.obj P.fst).ιChainComplex σ

private abbrev relativeLeg (σ : relativeSimplexIndex P n) : R ⟶ (seq P R n).X₃ :=
  ambientLeg P R n σ.val ≫ (seq P R n).g

private def projLeg (σ : simplices P.fst n) : R ⟶ ∐ fun _ : relativeSimplexIndex P n => R := by
  classical
  exact if h : σ ∈ range ((TopCat.toSSet.map P.map).app (op (SimplexCategory.mk n))) then 0
    else Sigma.ι (fun _ : relativeSimplexIndex P n => R) ⟨σ, h⟩

private theorem comp_projection : (seq P R n).f ≫ Sigma.desc (projLeg P R n) = 0 := by
  apply (TopCat.toSSet.obj P.snd).chainComplex_hom_ext
  intro σ
  let i := (TopCat.toSSet.map P.map).app (op (SimplexCategory.mk n))
  have h : (TopCat.toSSet.obj P.snd).ιChainComplex σ ≫ (seq P R n).f = ambientLeg P R n (i σ) :=
    SSet.ι_chainComplexMap_f _ _ _ _ _
  erw [← Category.assoc, h, comp_zero]
  exact (Sigma.ι_comp_desc (projLeg P R n) (i σ)).trans (dite_eq_left (mem_range_self σ))

private def complementIso : (∐ fun _ : relativeSimplexIndex P n => R) ≅ (seq P R n).X₃ := by
  classical
  let S := seq P R n
  have hs : S.ShortExact := (singularPairShortComplex_shortExact _ R P).map_of_exact (eval _ _ n)
  have : Epi S.g := hs.epi_g
  let d := Sigma.desc (projLeg P R n)
  let e := hs.exact.desc d (comp_projection P R n)
  have he : S.g ≫ e = d := hs.exact.g_desc _ _
  let a := Sigma.desc (relativeLeg P R n)
  refine ⟨a, e, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro σ
    rw [← Category.assoc, show Sigma.ι _ σ ≫ a = relativeLeg P R n σ from Sigma.ι_comp_desc _ _]
    change (ambientLeg P R n σ.val ≫ S.g) ≫ e = _
    rw [Category.assoc, he, Category.comp_id]
    exact (Sigma.ι_comp_desc _ _).trans (dite_eq_right σ.property)
  · apply (cancel_epi S.g).mp
    rw [← Category.assoc, he, Category.comp_id]
    apply (TopCat.toSSet.obj P.fst).chainComplex_hom_ext
    intro σ
    change ambientLeg P R n σ ≫ d ≫ a = ambientLeg P R n σ ≫ S.g
    erw [← Category.assoc, show ambientLeg P R n σ ≫ d = projLeg P R n σ from Sigma.ι_comp_desc _ _]
    by_cases h : σ ∈ range ((TopCat.toSSet.map P.map).app (op (SimplexCategory.mk n)))
    · obtain ⟨τ, rfl⟩ := h
      rw [show projLeg P R n _ = 0 from dite_eq_left (mem_range_self τ), zero_comp]
      have hτ := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj P.snd) (TopCat.toSSet.obj P.fst)
        (TopCat.toSSet.map P.map) R τ
      exact ((congrArg (· ≫ S.g) hτ.symm).trans ((Category.assoc _ S.f S.g).trans
        ((congrArg (_ ≫ ·) S.zero).trans comp_zero))).symm
    · rw [show projLeg P R n σ = Sigma.ι (fun _ : relativeSimplexIndex P n => R) ⟨σ, h⟩ from
        dite_eq_right h]
      exact Sigma.ι_comp_desc (relativeLeg P R n) _

/-- **Relative chains have one summand for each simplex not in the subspace.** For a pair
$(X,A)$, an abelian group $R$ and $n\geq0$, the direct sum of copies of $R$ indexed by the
singular $n$-simplices of $X$ not factoring through $A$ is isomorphic to $C_n(X,A;R)$.
Each summand maps to the class of its simplex.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 199, for integral relative chains, and §2.2, p. 153 for coefficients. -/
def relativeSingularChainComplementIso : (∐ fun _ : relativeSimplexIndex P n => R) ≅
    ((relativeSingularChainFunctor _ R).obj P).X n := complementIso P R n

@[reassoc (attr := simp)]
theorem relativeSingularChainComplementIso_ι (σ : relativeSimplexIndex P n) :
    Sigma.ι _ σ ≫ (relativeSingularChainComplementIso P R n).hom =
      (TopCat.toSSet.obj P.fst).ιChainComplex σ.val ≫ (relativeSingularChainQuotient _ R P).f n :=
  Sigma.ι_comp_desc (relativeLeg P R n) σ

private theorem relativeProjective (n : ℕ) :
    Projective (((relativeSingularChainFunctor _ singularIntegralCoefficients.{u}).obj P).X n) :=
  Projective.of_iso (relativeSingularChainComplementIso P singularIntegralCoefficients n)
    inferInstance

/-- **Integral homology equivalences of pairs preserve cohomology with any coefficients.**
If a map of pairs induces isomorphisms in integral relative singular homology in every
nonnegative degree, then pullback induces isomorphisms on relative singular cohomology in
every nonnegative degree with any abelian coefficient group.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Corollary 3.4, p. 196, and p. 201 (relative naturality and excision). -/
theorem isIso_relativeCohomologyPullback_of_integralHomology {P Q : TopPair.{u}} (f : P ⟶ Q)
    (hf : ∀ k : ℕ,
      IsIso ((relativeSingularHomologyFunctor _ singularIntegralCoefficients.{u} k).map f))
    (G : AddCommGrpCat.{u}) (n : ℕ) :
    let K := relativeSingularChainFunctor _ singularIntegralCoefficients.{u}
    IsIso (homologyMap ((homCochainComplexFunctor _ G).map (K.map f).op) n) := by
  intro K
  have : ∀ k, Projective ((K.obj P).X k) := relativeProjective P
  have : ∀ k, Projective ((K.obj Q).X k) := relativeProjective Q
  have : QuasiIso (K.map f) := (quasiIso_iff _).mpr fun k =>
    (quasiIsoAt_iff_isIso_homologyMap _ k).mpr (hf k)
  have := homCochainComplexFunctor_map_quasiIso_of_projective (K.map f) G
  infer_instance

/-- **Excision in relative singular cohomology.** Let $A,B$ be subspaces of $X$ whose
interiors cover $X$. Restriction along $(B,A\cap B)\to(X,A)$ induces an isomorphism
$H^n(X,A;G)\to H^n(B,A\cap B;G)$ for every abelian group $G$ and $n\geq0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 201–202 (cohomology), and §2.1, Theorem 2.20, p. 119. -/
theorem isIso_relativeSingularCohomology_excision (X : TopCat.{u}) (A B : Set X)
    (h : univ ⊆ interior A ∪ interior B) (G : AddCommGrpCat.{u}) (n : ℕ) :
    let K := relativeSingularChainFunctor _ singularIntegralCoefficients.{u}
    IsIso (homologyMap
      ((homCochainComplexFunctor _ G).map (K.map (excisionTopPairHom X A B)).op) n) :=
  isIso_relativeCohomologyPullback_of_integralHomology (excisionTopPairHom X A B)
    (fun k => isIso_excisionHomologyMap X A B singularIntegralCoefficients h k) G n

/-- **Deleting a subset inside the relative subspace preserves cohomology.** If $Z\subseteq X$
has closure in the interior of $A\subseteq X$, restriction along the inclusion induces an
isomorphism $H^n(X,A;G)\to H^n(X\setminus Z,A\setminus Z;G)$ for every abelian group $G$
and $n\geq0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 201 (“Excision”), and §2.1, Theorem 2.20, p. 119. -/
theorem isIso_relativeSingularCohomology_excision_compl (X : TopCat.{u}) (A Z : Set X)
    (h : closure Z ⊆ interior A) (G : AddCommGrpCat.{u}) (n : ℕ) :
    let K := relativeSingularChainFunctor _ singularIntegralCoefficients.{u}
    IsIso (homologyMap
      ((homCochainComplexFunctor _ G).map (K.map (excisionTopPairHom X A Zᶜ)).op) n) :=
  isIso_relativeCohomologyPullback_of_integralHomology (excisionTopPairHom X A Zᶜ)
    (fun k => isIso_excisionHomologyMap_of_closure_subset_interior X A Z
      singularIntegralCoefficients h k) G n

/-- **Cohomological excision is natural in coefficients.** For subspaces $A,B$ whose interiors
cover $X$, restriction $H^n(X,A;G)\to H^n(B,A\cap B;G)$ gives a natural isomorphism of
functors of the abelian group $G$, for every $n\geq0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 201–202, for the excision map. The natural isomorphism here also
records its compatibility with postcomposition by coefficient homomorphisms. -/
def relativeSingularCohomologyExcisionNatIso (X : TopCat.{u}) (A B : Set X)
    (h : univ ⊆ interior A ∪ interior B) (n : ℕ) :
    let K := relativeSingularChainFunctor _ singularIntegralCoefficients.{u}
    homCochainComplexHomologyFunctor _ (K.obj (excisionTargetPair X A)) n ≅
      homCochainComplexHomologyFunctor _ (K.obj (excisionSourcePair X A B)) n := by
  intro K
  have : ∀ k, Projective ((K.obj (excisionSourcePair X A B)).X k) := relativeProjective _
  have : ∀ k, Projective ((K.obj (excisionTargetPair X A)).X k) := relativeProjective _
  have : QuasiIso (K.map (excisionTopPairHom X A B)) :=
    excisionMap_quasiIso X A B singularIntegralCoefficients h
  exact homCochainComplexHomologyNatIsoOfProjectiveQuasiIso (K.map (excisionTopPairHom X A B)) n

@[simp]
theorem relativeSingularCohomologyExcisionNatIso_hom_app (X : TopCat.{u}) (A B : Set X)
    (h : univ ⊆ interior A ∪ interior B) (n : ℕ) (G : AddCommGrpCat.{u}) :
    let K := relativeSingularChainFunctor _ singularIntegralCoefficients.{u}
    (relativeSingularCohomologyExcisionNatIso X A B h n).hom.app G =
      homologyMap ((homCochainComplexFunctor _ G).map (K.map (excisionTopPairHom X A B)).op) n := by
  intro K
  let f := K.map (excisionTopPairHom X A B)
  have : ∀ k, Projective ((K.obj (excisionSourcePair X A B)).X k) := relativeProjective _
  have : ∀ k, Projective ((K.obj (excisionTargetPair X A)).X k) := relativeProjective _
  have : QuasiIso f := excisionMap_quasiIso X A B singularIntegralCoefficients h
  exact homCochainComplexHomologyNatIsoOfProjectiveQuasiIso_hom_app f n G

end AlgebraicTopology
