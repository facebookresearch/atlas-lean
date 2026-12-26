/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import MathlibExt.AlgebraicTopology.SingularHomology.Subspace.Basic
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Finite-support coordinates for maps on relative singular chains

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  pp. 111, 115 and 118, §2.2, pp. 153–154, and §3.A, p. 261.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial

namespace AlgebraicTopology.RelativeSimplexCoordinates

universe u

variable {X Y : TopCat.{u}} (A : Set X) (G : AddCommGrpCat.{u}) (n : ℕ)

abbrev Outside := {σ : (TopCat.toSSet.obj X) _⦋n⦌ // ¬ Set.range (X.toSSetObjEquiv _ σ) ⊆ A}

private abbrev seq := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj (TopPair.ofSubset A)

private abbrev leg (σ : (TopCat.toSSet.obj X) _⦋n⦌) : G ⟶ (seq A G).X₃.X n :=
  (TopCat.toSSet.obj X).ιChainComplex σ ≫ (seq A G).g.f n

private abbrev inc := (TopCat.toSSet.map (subspaceIncl A)).app (op ⦋n⦌)

private abbrev fchain :=
  ((singularChainComplexFunctor AddCommGrpCat.{u}).obj G).map (subspaceIncl A)

private lemma mem_inc_range (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    σ ∈ Set.range (inc A n) ↔ Set.range (X.toSSetObjEquiv _ σ) ⊆ A := by
  change σ ∈ (SSet.Subcomplex.range (TopCat.toSSet.map (subspaceIncl A))).obj _ ↔
    σ ∈ (subordinateSet A).obj _
  rw [range_subspaceIncl_eq_subordinateSet]

private def outsideEquiv : ((Set.range (inc A n))ᶜ : Set _) ≃ Outside A n :=
  Equiv.subtypeEquivRight (fun σ => not_congr (mem_inc_range A n σ))

-- Use the colimit cofan of finitely supported functions in integer modules.
private abbrev sumIsColimit (I : Type u) :=
  let F := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat
  (Cofan.isColimitMapCoconeEquiv F _ (ModuleCat.finsuppCocone ℤ G I))
    (isColimitOfPreserves F (ModuleCat.finsuppCoconeIsColimit ℤ G I))

private def sumIso (I : Type u) : (∐ fun _ : I => G) ≅ AddCommGrpCat.of (I →₀ G) :=
  (coproductIsCoproduct (fun _ : I => G)).coconePointUniqueUpToIso (sumIsColimit G I)

private lemma sumIso_leg (I : Type u) (i : I) :
    Sigma.ι (fun _ : I => G) i ≫ (sumIso G I).hom = AddCommGrpCat.ofHom (Finsupp.singleAddHom i) :=
  (coproductIsCoproduct (fun _ : I => G)).comp_coconePointUniqueUpToIso_hom (sumIsColimit G I) ⟨i⟩

private def complementIso : ((relativeSingularChainFunctor _ G).obj (TopPair.ofSubset A)).X n ≅
    ∐ (fun _ : ((Set.range (inc A n))ᶜ : Set _) => G) :=
  PreservesCokernel.iso (eval _ _ n) (fchain A G) ≪≫
    (cokernelIsCokernel ((fchain A G).f n)).coconePointUniqueUpToIso
      (isColimitSigmaConstCokernelCofork G (inc A n))

private lemma quotient_complementIso : (seq A G).g.f n ≫ (complementIso A G n).hom =
    (sigmaConstCokernelCofork G (inc A n)).π := by
  let E := eval AddCommGrpCat.{u} (.down ℕ) n
  let c := PreservesCokernel.iso E (fchain A G)
  have hc : (seq A G).g.f n ≫ c.hom = cokernel.π ((fchain A G).f n) :=
    PreservesCokernel.π_iso_hom E (fchain A G)
  change _ ≫ c.hom ≫ _ = _
  erw [← Category.assoc ((seq A G).g.f n) c.hom, hc]
  exact (cokernelIsCokernel ((fchain A G).f n)).comp_coconePointUniqueUpToIso_hom
    (isColimitSigmaConstCokernelCofork G (inc A n)) WalkingParallelPair.one

/-- **Relative chains as finite sums of singular simplices not contained in the subspace.**
For a space $X$, a subspace $A$, an abelian group $G$, and $n\geq 0$, the relative singular
chain group $C_n(X,A;G)$ is isomorphic to the group of finitely supported $G$-valued functions
on the singular $n$-simplices of $X$ whose images are not contained in $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.A, p. 261. -/
def coordinates : ((relativeSingularChainFunctor _ G).obj (TopPair.ofSubset A)).X n ≅
    AddCommGrpCat.of (Outside A n →₀ G) :=
  complementIso A G n ≪≫ sumIso G ((Set.range (inc A n))ᶜ : Set _) ≪≫
    (Finsupp.domCongr (M := G) (outsideEquiv A n)).toAddCommGrpIso

private def term (σ : (TopCat.toSSet.obj X) _⦋n⦌) : G ⟶ AddCommGrpCat.of (Outside A n →₀ G) := by
  classical
  exact if h : Set.range (X.toSSetObjEquiv _ σ) ⊆ A then 0 else
    AddCommGrpCat.ofHom (Finsupp.singleAddHom ⟨σ, h⟩)

private lemma leg_coordinates (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    leg A G n σ ≫ (coordinates A G n).hom = term A G n σ := by
  classical
  let I := ((Set.range (inc A n))ᶜ : Set _)
  let e := outsideEquiv A n
  let r : AddCommGrpCat.of (I →₀ G) ≅ AddCommGrpCat.of (Outside A n →₀ G) :=
    (Finsupp.domCongr (M := G) e).toAddCommGrpIso
  let ι := (TopCat.toSSet.obj X).ιChainComplex (R := G) σ
  change (ι ≫ (seq A G).g.f n) ≫ (complementIso A G n).hom ≫ (sumIso G I).hom ≫ r.hom = _
  erw [Category.assoc ι, ← Category.assoc ((seq A G).g.f n), quotient_complementIso,
    ← Category.assoc ι]
  by_cases h : Set.range (X.toSSetObjEquiv _ σ) ⊆ A
  · obtain ⟨τ, hτ⟩ := (mem_inc_range A n σ).2 h
    have hz : ι ≫ (sigmaConstCokernelCofork G (inc A n)).π = 0 := by
      change Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => G) σ ≫ _ = 0
      rw [← hτ]
      exact ι_sigmaConstCokernelCofork_π_eq_zero G (inc A n) τ
    rw [hz, zero_comp, term, dite_eq_left h]
  · let i : I := ⟨σ, fun hi => h ((mem_inc_range A n σ).1 hi)⟩
    have hi : ι ≫ (sigmaConstCokernelCofork G (inc A n)).π = Sigma.ι (fun _ : I => G) i :=
      ι_sigmaConstCokernelCofork_π G (inc A n) σ i.property
    rw [hi, ← Category.assoc, sumIso_leg, term, dite_eq_right h]
    apply ConcreteCategory.ext_apply
    exact fun g => Finsupp.equivMapDomain_single e i g

lemma coordinates_inv_single (σ : Outside A n) (g : G) :
    (coordinates A G n).inv (Finsupp.single σ g) =
      (relativeSingularChainQuotient _ G (TopPair.ofSubset A)).f n
        ((TopCat.toSSet.obj X).ιChainComplex (R := G) σ.val g) := by
  apply (ConcreteCategory.bijective_of_isIso (coordinates A G n).hom).injective
  have h := ConcreteCategory.congr_hom (leg_coordinates A G n σ.val) g
  rw [term, dite_eq_right σ.property] at h
  exact (ConcreteCategory.congr_hom (coordinates A G n).inv_hom_id _).trans h.symm

variable (B : Set Y)

/-- **Pushforward of relative simplex coefficients.**
For subspaces $A\subseteq X$ and $B\subseteq Y$, let $f:X\to Y$ be continuous.
On finite sums indexed by singular $n$-simplices outside $A$ (those not contained in $A$),
postcompose each simplex with $f$, add coefficients of equal image simplices, and discard
simplices contained in $B$. This defines an additive map for any abelian coefficient group $G$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 118, §2.2, p. 153 and §3.A, p. 261, for maps of pairs. The formula
on these coordinate groups does not itself require $f(A)\subseteq B$. -/
@[expose] def push (f : X ⟶ Y) : (Outside A n →₀ G) →+ (Outside B n →₀ G) := by
  classical
  exact Finsupp.subtypeDomainAddMonoidHom.comp (Finsupp.mapDomain.addMonoidHom
    (fun σ : Outside A n => (TopCat.toSSet.map f).app _ σ.val))

open scoped Classical in
lemma push_apply (f : X ⟶ Y) (c : Outside A n →₀ G) (τ : Outside B n) :
    push A G n B f c τ = ∑ σ ∈ c.support with (TopCat.toSSet.map f).app _ σ.val = τ.val, c σ := by
  change Finsupp.mapDomain _ c τ.val = _
  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite, eq_comm]

private lemma restrict_single (τ : (TopCat.toSSet.obj Y) _⦋n⦌) (g : G) :
    Finsupp.subtypeDomain (fun σ => ¬ Set.range (Y.toSSetObjEquiv _ σ) ⊆ B)
      (Finsupp.single τ g) = term B G n τ g := by
  classical
  by_cases h : Set.range (Y.toSSetObjEquiv _ τ) ⊆ B
  · rw [term, dite_eq_left h]
    ext σ
    change Finsupp.single τ g σ.val = 0
    exact Finsupp.single_eq_of_ne (fun he => σ.property (he ▸ h))
  · rw [term, dite_eq_right h]
    ext σ
    change Finsupp.single τ g σ.val = Finsupp.single (⟨τ, h⟩ : Outside B n) g σ
    simp only [Finsupp.single_apply, Subtype.ext_iff]

private lemma leg_map {f : X ⟶ Y} (hf : Set.MapsTo f A B) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    let φ : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
      TopPair.ofHom f (subspaceMap f hf) (subspaceMap_comp_subspaceIncl f hf)
    leg A G n σ ≫ ((relativeSingularChainFunctor _ G).map φ).f n =
      leg B G n ((TopCat.toSSet.map f).app _ σ) := by
  intro φ
  have h := congrArg (fun m => HomologicalComplex.Hom.f m n)
    (relativeSingularChainQuotient_naturality _ G φ)
  change (seq A G).g.f n ≫ _ = (SSet.chainComplexMap (TopCat.toSSet.map f) G).f n ≫
    (seq B G).g.f n at h
  dsimp only [leg]
  erw [Category.assoc, h, ← Category.assoc, SSet.ι_chainComplexMap_f]
  rfl

lemma coordinate_push {f : X ⟶ Y} (hf : Set.MapsTo f A B) :
    let φ : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
      TopPair.ofHom f (subspaceMap f hf) (subspaceMap_comp_subspaceIncl f hf)
    (coordinates A G n).inv ≫ ((relativeSingularChainFunctor _ G).map φ).f n ≫
        (coordinates B G n).hom = AddCommGrpCat.ofHom (push A G n B f) := by
  intro φ
  apply AddCommGrpCat.hom_ext
  apply Finsupp.addHom_ext
  intro σ g
  let τ := (TopCat.toSSet.map f).app _ σ.val
  change (coordinates B G n).hom (((relativeSingularChainFunctor _ G).map φ).f n
      ((coordinates A G n).inv (Finsupp.single σ g))) = (push A G n B f) (Finsupp.single σ g)
  rw [coordinates_inv_single]
  have he := ConcreteCategory.congr_hom (leg_map A G n B hf σ.val) g
  change ((relativeSingularChainFunctor _ G).map φ).f n (leg A G n σ.val g) = leg B G n τ g at he
  change (coordinates B G n).hom (((relativeSingularChainFunctor _ G).map φ).f n
    (leg A G n σ.val g)) = _
  rw [he]
  have ht := ConcreteCategory.congr_hom (leg_coordinates B G n τ) g
  refine ht.trans ?_
  change term B G n τ g = Finsupp.subtypeDomain _ (Finsupp.mapDomain _ (Finsupp.single σ g))
  rw [Finsupp.mapDomain_single]
  exact (restrict_single G n B τ g).symm

/-- **Induced homomorphism on relative singular homology.**
Let $G$ be an abelian group, $A\subseteq X$ and $B\subseteq Y$ subspaces, and $f:X\to Y$ a
continuous map with $f(A)\subseteq B$. In degree $n\geq0$ the induced homomorphism from
$H_n(X,A;G)$ to $H_n(Y,B;G)$ is the map on homology of the relative chain map that sends
a finite sum $\sum_i g_i\sigma_i$ to $\sum_i g_i(f\circ\sigma_i)$ modulo the chains of $B$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Proposition 2.9, p. 111 and the discussion before Proposition 2.19,
p. 118; §2.2, pp. 153–154, for coefficients in an abelian group. -/
abbrev inducedMap (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    (relativeSingularHomologyFunctor _ G n).obj (TopPair.ofSubset A) ⟶
      (relativeSingularHomologyFunctor _ G n).obj (TopPair.ofSubset B) :=
  (relativeSingularHomologyFunctor _ G n).map
    (TopPair.ofHom f (subspaceMap f hf) (subspaceMap_comp_subspaceIncl f hf))

lemma inducedMap_eq (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    let φ : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
      TopPair.ofHom f (subspaceMap f hf) (subspaceMap_comp_subspaceIncl f hf)
    inducedMap A G n B f hf = (relativeSingularHomologyFunctor _ G n).map φ :=
  rfl

end AlgebraicTopology.RelativeSimplexCoordinates
