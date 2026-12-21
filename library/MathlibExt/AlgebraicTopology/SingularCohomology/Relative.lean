/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.LinearHomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology

/-!
# Relative singular cohomology

Dualizing the integral relative singular chains with values in an arbitrary abelian group
gives a cochain complex contravariant in pairs. Pullback along the chain quotient identifies
its cochains with the kernel of restriction to the subspace.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1,
  pp. 199–200 (relative groups) and p. 201 (induced maps and the empty subspace).
  Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicTopology

/-- **Relative singular cochains.** For a topological pair $(X,A)$ and an abelian group $G$,
the degree-$n$ cochains for $n\ge 0$ are the homomorphisms $C_n(X,A;\mathbb Z)\to G$.
Their coboundary precomposes with the relative boundary, and a map of pairs acts by pullback.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–200 (relative groups) and p. 201 (maps of pairs). -/
def relativeSingularCochainFunctor (G : AddCommGrpCat.{u}) :
    TopPair.{u}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  (relativeSingularChainFunctor AddCommGrpCat.{u} singularIntegralCoefficients).op ⋙
    HomologicalComplex.linearHomCochainComplexFunctor ℤ AddCommGrpCat G ⋙
    (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)

@[simp]
lemma relativeSingularCochainFunctor_d_apply (G : AddCommGrpCat.{u}) (P : TopPair.{u}) (n : ℕ)
    (φ : ((relativeSingularChainFunctor.{u} _ singularIntegralCoefficients.{u}).obj P).X n ⟶ G) :
    ((relativeSingularCochainFunctor G).obj (op P)).d n (n + 1) φ =
      ((relativeSingularChainFunctor.{u} _ singularIntegralCoefficients.{u}).obj P).d (n + 1) n ≫
        φ := rfl

@[simp]
lemma relativeSingularCochainFunctor_map_apply (G : AddCommGrpCat.{u}) {P Q : TopPair.{u}}
    (f : P ⟶ Q) (n : ℕ)
    (φ : ((relativeSingularChainFunctor.{u} _ singularIntegralCoefficients.{u}).obj Q).X n ⟶ G) :
    ((relativeSingularCochainFunctor G).map f.op).f n φ =
      ((relativeSingularChainFunctor.{u} _ singularIntegralCoefficients.{u}).map f).f n ≫ φ := rfl

/-- **Relative singular cohomology.** For a topological pair $(X,A)$, an abelian group $G$,
and $n\ge 0$, the group $H^n(X,A;G)$ is the cohomology in degree $n$ of the $G$-valued
relative singular cochains. It is contravariant in maps of pairs.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–200 and p. 201. -/
def relativeSingularCohomologyFunctor (G : AddCommGrpCat.{u}) (n : ℕ) :
    TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  relativeSingularCochainFunctor G ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- **Relative cochains are the kernel of restriction.** For $n\ge 0$ and an abelian group
$G$, pullback along $C_n(X;\mathbb Z)\to C_n(X,A;\mathbb Z)$ identifies $C^n(X,A;G)$ with
the subgroup of $G$-valued cochains on $X$ whose restriction to $A$ vanishes.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–200. -/
def relativeSingularCochainKernelIso (G : AddCommGrpCat.{u}) (P : TopPair.{u}) (n : ℕ) :
    ((relativeSingularCochainFunctor G).obj (op P)).X n ≅ AddCommGrpCat.of
      (((preadditiveYoneda.obj G).map
        ((singularIntegralChainFunctor.map P.map).f n).op).hom.ker) := by
  let S := ((singularPairShortComplexFunctor AddCommGrpCat.{u} singularIntegralCoefficients).obj
    P).map (HomologicalComplex.eval _ _ n)
  have hs : S.ShortExact := (singularPairShortComplex_shortExact _ singularIntegralCoefficients
    P).map_of_exact (HomologicalComplex.eval _ _ n)
  have : Epi S.g := hs.epi_g
  change AddCommGrpCat.of (S.X₃ ⟶ G) ≅ AddCommGrpCat.of
    (((preadditiveYoneda.obj G).map S.f.op).hom.ker)
  refine AddEquiv.toAddCommGrpIso { toFun := fun φ => ⟨S.g ≫ φ, ?_⟩
                                    invFun := fun ψ => hs.exact.desc ψ.val ψ.2
                                    left_inv := ?_, right_inv := ?_, map_add' := ?_ }
  · change S.f ≫ S.g ≫ φ = 0
    rw [← Category.assoc, S.zero, zero_comp]
  · intro φ
    apply (cancel_epi S.g).mp
    exact hs.exact.g_desc _ _
  · intro ψ
    exact Subtype.ext (hs.exact.g_desc _ _)
  · intro φ ψ
    exact Subtype.ext (Preadditive.comp_add ..)

@[simp]
lemma relativeSingularCochainKernelIso_hom_val (G : AddCommGrpCat.{u}) (P : TopPair.{u}) (n : ℕ)
    (φ : ((relativeSingularChainFunctor.{u} _ singularIntegralCoefficients.{u}).obj P).X n ⟶ G) :
    ((relativeSingularCochainKernelIso G P n).hom φ).val =
      (relativeSingularChainQuotient _ singularIntegralCoefficients P).f n ≫ φ := rfl

open Simplicial in
/-- **Testing relative cochains on singular simplices.** Let $(X,A)$ be a topological pair,
$G$ an abelian group, $n$ a nonnegative integer, and $\varphi:C_n(X;\mathbb Z)\to G$ a cochain.
Its restriction to $C_n(A;\mathbb Z)$ is zero if and only if $\varphi$ sends the image in $X$
of each singular $n$-simplex of $A$ to zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 199. -/
lemma singularCochain_restriction_zero_iff (G : AddCommGrpCat.{u}) (P : TopPair.{u}) (n : ℕ)
    (φ : (singularIntegralChainFunctor.obj P.fst).X n ⟶ G) :
    (singularIntegralChainFunctor.map P.map).f n ≫ φ = 0 ↔
      ∀ σ : (TopCat.toSSet.obj P.snd).obj (op (SimplexCategory.mk n)),
        (TopCat.toSSet.obj P.fst).ιChainComplex (R := singularIntegralCoefficients)
          ((TopCat.toSSet.map P.map).app _ σ) ≫ φ = 0 := by
  let i := TopCat.toSSet.map P.map
  change ((TopCat.toSSet.obj P.fst).chainComplex singularIntegralCoefficients).X n ⟶ G at φ
  change (SSet.chainComplexMap i singularIntegralCoefficients).f n ≫ φ = 0 ↔ _
  constructor
  · intro hz σ
    erw [← SSet.ι_chainComplexMap_f_assoc _ _ i singularIntegralCoefficients σ φ, hz, comp_zero]
  · intro h
    apply SSet.chainComplex_hom_ext
    intro σ
    erw [SSet.ι_chainComplexMap_f_assoc _ _ i singularIntegralCoefficients σ φ, comp_zero]
    exact h σ

/-- **Relative cohomology with empty subspace is absolute cohomology.** If $A$ is empty,
then $H^n(X,A;G)\cong H^n(X;G)$ for every $n\ge 0$ and abelian group $G$. The comparison
is induced by precomposing cochains with the quotient from absolute to relative chains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–200 (relative cochains) and p. 201 (empty subspaces). -/
def relativeSingularCohomologyEmptyIso (G : AddCommGrpCat.{u}) (n : ℕ) (P : TopPair.{u})
    [IsEmpty P.snd] : (relativeSingularCohomologyFunctor G n).obj (op P) ≅
      ((HomologicalComplex.linearHomCochainComplexFunctor ℤ AddCommGrpCat G ⋙
        (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
        (op (singularIntegralChainFunctor.obj P.fst))).homology n := by
  let D := HomologicalComplex.linearHomCochainComplexFunctor ℤ AddCommGrpCat.{u} G ⋙
    (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)
  exact HomologicalComplex.homologyMapIso (D.mapIso
    (asIso ((singularPairShortComplexFunctor.{u} _ singularIntegralCoefficients.{u}).obj P).g).op) n

end AlgebraicTopology
