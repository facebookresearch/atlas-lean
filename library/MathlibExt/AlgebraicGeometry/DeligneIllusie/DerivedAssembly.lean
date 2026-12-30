/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.FlagQuasiIsomorphisms

/-!
# The Deligne–Illusie decomposition over `F_p`

Let `X` be a smooth scheme of pure relative dimension `d < p` over `F_p` which lifts to a smooth
scheme over `W₂(F_p)`. Deligne and Illusie proved that the de Rham complex `F_* Ω^•_{X/F_p}` is
decomposable: it is isomorphic, in the derived category of `𝒪_X`-modules, to the direct sum of
its cohomology sheaves `Ω^i_{X/F_p}` (by the Cartier isomorphism) placed in degrees `i`.

Over `F_p` the Frobenius twist `X'` of `X` is `X` itself and the relative Frobenius is the
absolute Frobenius, so `F_*` restricts scalars along `a ↦ a^p` (see
`MathlibExt.AlgebraicGeometry.PrimeFieldDeRham`). The lift is a smooth scheme `Y` over
`W₂(F_p)` whose special fibre, along the reduction `W₂(F_p) → F_p`, is `X`.

## Passage to the derived category

Forms above the relative dimension vanish after sheafification, as can
be checked on the coordinate charts. Use the inclusions and projections
in the remaining degrees to exhibit a finite biproduct, then extend by
zero and apply the localization functor.

## References

* P. Deligne, L. Illusie, *Relèvements modulo p² et décomposition du complexe de de Rham*,
  Invent. Math. 89 (1987), 247–270, Théorème 2.1 and Corollaire 2.2.
* P. Achinger, J. Suh, *Some refinements of the Deligne–Illusie theorem*, Algebra Number Theory 17
  (2023), §1A, https://msp.org/ant/2023/17-2/ant-v17-n2-p06-p.pdf
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open _root_.AlgebraicGeometry PrimeFieldDeRham Opposite

attribute [local instance] HasDerivedCategory.standard

section

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℕ)
    (hK : ∀ i j, K.d i j = 0) (d : ℕ)

private abbrev summands (i : Fin (d + 1)) :=
  (single C (ComplexShape.up ℕ) i.val).obj (K.X i.val)

private def components : Limits.Bicone (summands K d) where
  pt := K
  π i := mkHomToSingle (j := i.val) (𝟙 _) (fun j _ => by rw [hK, zero_comp])
  ι i := mkHomFromSingle (j := i.val) (𝟙 _) (fun j _ => by rw [hK, comp_zero])
  ι_π i j := by
    by_cases h : i = j
    · subst j
      rw [dite_eq_left rfl, eqToHom_refl]
      apply HomologicalComplex.hom_ext
      intro k
      by_cases e : k = i.val
      · subst k
        rw [HomologicalComplex.comp_f, mkHomFromSingle_f, mkHomToSingle_f]
        simp
      · exact (isZero_single_obj_X _ _ _ _ e).eq_of_src _ _
    · rw [dite_eq_right h]
      apply HomologicalComplex.hom_ext
      intro k
      by_cases e : k = i.val
      · exact (isZero_single_obj_X _ _ _ _ (show k ≠ j.val from
          fun a => h (Fin.ext (e.symm.trans a)))).eq_of_tgt _ _
      · exact (isZero_single_obj_X _ _ _ _ e).eq_of_src _ _

private def decompose (hz : ∀ n, d < n → IsZero (K.X n)) :
    (components K hK d).IsBilimit := by
  let b := components K hK d
  refine isBilimitOfTotal b ?_
  apply HomologicalComplex.hom_ext
  intro n
  by_cases h : d < n
  · exact (hz n h).eq_of_src _ _
  let j : Fin (d + 1) := ⟨n, by omega⟩
  let E := eval C (ComplexShape.up ℕ) n
  change E.map (∑ i, b.π i ≫ b.ι i) = E.map (𝟙 _)
  rw [CategoryTheory.Functor.map_sum, Finset.sum_eq_single j]
  · change ((b.π j).f n ≫ (b.ι j).f n) = 𝟙 _
    simp [b, components, j]
  · intro i _ hi
    change (b.π i).f n ≫ (b.ι i).f n = 0
    have hni : n ≠ i.val := fun e => hi (Fin.ext e.symm)
    rw [(isZero_single_obj_X _ _ _ _ hni).eq_zero_of_tgt ((b.π i).f n), zero_comp]
  · simp

private def mapped {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (F : CochainComplex C ℕ ⥤ D) [F.Additive] (hz : ∀ n, d < n → IsZero (K.X n)) :
    F.obj K ≅ ∐ fun i => F.obj (summands K d i) := by
  let H := decompose K hK d hz
  letI : HasBiproduct (summands K d) := HasBiproduct.mk ⟨_, H⟩
  exact F.mapIso (biproduct.uniqueUpToIso _ H) ≪≫
    F.mapBiproduct (summands K d) ≪≫ biproduct.isoCoproduct _

end

variable {p d : ℕ} [Fact p.Prime] {X : PrimeFieldScheme p} (S : LiftedBasis p X)

attribute [local instance] sectionAlgebra

include S in
private theorem high_forms [SmoothOfRelativeDimension d X.hom] (n : ℕ) (h : d < n) :
    IsZero (forms p X n) := by
  let F := PresheafOfModules.sheafification.{0} (𝟙 X.left.ringCatSheaf.obj)
  have e : IsIso (F.map (0 : formsPresheaf p X n ⟶ formsPresheaf p X n)) := by
    apply sheafify_iso _ (S.chart_basis d)
    intro U hU
    obtain ⟨_, _, g, hg⟩ := hU
    have z : (0 : formsPresheaf p X n ⟶ formsPresheaf p X n).app (op U) = 𝟙 _ := by
      ext x
      exact (vanish g hg h x).symm
    rw [z]
    infer_instance
  rw [CategoryTheory.Functor.map_zero] at e
  have : IsIso (0 : forms p X n ⟶ forms p X n) := e
  exact IsZero.of_epi_zero (forms p X n) (forms p X n)

omit [Fact p.Prime] in
private theorem ordinary_zero (i j : ℕ) : ((onSheaves X).obj (ordinary X)).d i j = 0 := by
  let F := PresheafOfModules.sheafification.{0} (𝟙 X.left.ringCatSheaf.obj)
  change F.map (CochainComplex.of.d (formsPresheaf p X) (fun _ => 0) i j) = 0
  by_cases h : i + 1 = j
  · subst j; rw [CochainComplex.of_d, CategoryTheory.Functor.map_zero]
  · rw [CochainComplex.of_d_ne _ _ h, CategoryTheory.Functor.map_zero]

private abbrev localize (X : PrimeFieldScheme p) :=
  ComplexShape.embeddingUpNat.extendFunctor X.left.Modules ⋙ DerivedCategory.Q

private def derivedIso {K L : CochainComplex X.left.Modules ℕ} (f : K ⟶ L) (hf : QuasiIso f) :
    (localize X).obj K ≅ (localize X).obj L := by
  have : IsIso (DerivedCategory.Q.map (extendMap f ComplexShape.embeddingUpNat)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_extendMap_iff _ _).mpr hf)
  exact @asIso _ _ _ _ _ this

private def comparison [SmoothOfRelativeDimension d X.hom] (hd : d < p) :
    (Differential.deRham p X).derived ≅ ∐ fun i : Fin (d + 1) =>
      (DerivedCategory.singleFunctor X.left.Modules (i : ℤ)).obj (forms p X i) := by
  let K : CochainComplex X.left.Modules ℕ := (onSheaves X).obj (ordinary X)
  let F := localize X
  letI : F.Additive := by unfold F localize; infer_instance
  refine derivedIso ((onSheaves X).map (augmentation S)) (augmentation_quasiIso S) ≪≫
    (derivedIso ((onSheaves X).map (splitting S)) (splitting_quasiIso S hd)).symm ≪≫
    mapped K ordinary_zero d F (high_forms S) ≪≫ Sigma.mapIso ?_
  intro i
  exact DerivedCategory.Q.mapIso (extendSingleIso ComplexShape.embeddingUpNat
    (forms p X i) i.val (i.val : ℤ) rfl) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ X.left.Modules (i : ℤ)).app (forms p X i)).symm

end MathlibExt.AlgebraicGeometry.DeligneIllusie

namespace WantedExt.AlgebraicGeometry.DeligneIllusie

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PrimeFieldDeRham

attribute [local instance] HasDerivedCategory.standard

/-- **Deligne–Illusie** over $\mathbb{F}_p$: let $p$ be a prime and $X$ an $\mathbb{F}_p$-scheme
that is smooth of relative dimension $d < p$, with a smooth $W_2(\mathbb{F}_p)$-scheme $Y$ and a
morphism $j : X \to Y$ exhibiting $X$ as the special fibre
$Y \times_{W_2(\mathbb{F}_p)} \mathbb{F}_p$. Then there is an isomorphism
$F_* \Omega^\bullet_{X/\mathbb{F}_p} \cong \bigoplus_{i=0}^{d} \Omega^i_{X/\mathbb{F}_p}[-i]$ in the
derived category of $\mathcal{O}_X$-modules. -/
public theorem deligneIllusie
    (p : ℕ) [Fact p.Prime] (X : PrimeFieldScheme p) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (hd : d < p)
    (Y : Over (Spec (CommRingCat.of.{0}
      (TruncatedWittVector p 2 (ZMod p)))))
    [Smooth Y.hom]
    (j : X.left ⟶ Y.left)
    (hfibre : IsPullback j X.hom Y.hom
      (Spec.map (CommRingCat.ofHom (wittReduction p)))) :
    Nonempty ((Differential.deRham p X).derived ≅ ∐ fun i : Fin (d + 1) =>
      (DerivedCategory.singleFunctor X.left.Modules (i : ℤ)).obj
        (forms p X i)) := by
  obtain ⟨S⟩ := MathlibExt.AlgebraicGeometry.DeligneIllusie.LiftedBasis.exists_basis j hfibre
  exact ⟨MathlibExt.AlgebraicGeometry.DeligneIllusie.comparison S hd⟩

end WantedExt.AlgebraicGeometry.DeligneIllusie
