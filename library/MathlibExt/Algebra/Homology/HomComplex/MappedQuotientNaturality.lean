/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.MappedCohomologyQuotient
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCoefficientMaps

/-!
# Native quotient naturality for mapped cocycles

The earned degreewise cohomology map commutes with original source and target
complex morphisms. Any natural transformation between additive functors gives a
coefficient rectangle, including noninvertible transformations. Identity and
composition use the actual native comparison isomorphisms between mapped complexes.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex.CohomologyClass

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  (Φ : C ⥤ D) [Φ.Additive] {K K' L L' : CochainComplex C ℤ} {n : ℤ}

/-- **The original quotient map is natural in its source complex.**
Fix preadditive $C,D$ with independent Hom worlds, additive $\Phi:C\to D$,
integer complexes $K',K,L$, $n\in\mathbb Z$, $a:K'\to K$ and
$x\in H^n\operatorname{Hom}(K,L)$. Then
$H^n_\Phi(a^*x)=(\Phi a)^*(H^n_\Phi x)$, using the original mapped complex morphism.

Source: derived here. -/
lemma mapFunctorAddHom_precomp (a : K' ⟶ K) (x : CohomologyClass K L n) :
    mapFunctorAddHom Φ (precompAddHom a x) =
      precompAddHom ((Φ.mapHomologicalComplex (.up ℤ)).map a) (mapFunctorAddHom Φ x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [precompAddHom_mk, mapFunctorAddHom_mk]
  exact congrArg CohomologyClass.mk (Cocycle.mapFunctor_precomp Φ z a)

/-- **The original quotient map is natural in its target complex.**
For preadditive $C,D$ with independent worlds, additive $\Phi:C\to D$,
integer complexes $K,L,L'$, $n\in\mathbb Z$, $b:L\to L'$ and
$x\in H^n\operatorname{Hom}(K,L)$, one has
$H^n_\Phi(b_*x)=(\Phi b)_*(H^n_\Phi x)$ with the original target morphism.

Source: derived here. -/
lemma mapFunctorAddHom_postcomp (b : L ⟶ L') (x : CohomologyClass K L n) :
    mapFunctorAddHom Φ (postcompAddHom b x) =
      postcompAddHom ((Φ.mapHomologicalComplex (.up ℤ)).map b) (mapFunctorAddHom Φ x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [postcompAddHom_mk, mapFunctorAddHom_mk]
  exact congrArg CohomologyClass.mk (Cocycle.mapFunctor_postcomp Φ z b)

/-- **The mapped quotient retains the original source-target coefficient rectangle.**
Fix preadditive $C,D$, additive $\Phi:C\to D$, integer complexes $K',K,L,L'$
and $n\in\mathbb Z$. For $a:K'\to K$, $b:L\to L'$ and a native class $x$,
$H^n_\Phi(b_*(a^*x))=(\Phi b)_*((\Phi a)^*(H^n_\Phi x))$.

Source: derived here. -/
lemma mapFunctorAddHom_source_target_rectangle (a : K' ⟶ K) (b : L ⟶ L')
    (x : CohomologyClass K L n) :
    mapFunctorAddHom Φ (postcompAddHom b (precompAddHom a x)) =
      postcompAddHom ((Φ.mapHomologicalComplex (.up ℤ)).map b)
        (precompAddHom ((Φ.mapHomologicalComplex (.up ℤ)).map a) (mapFunctorAddHom Φ x)) := by
  rw [mapFunctorAddHom_postcomp, mapFunctorAddHom_precomp]

/-- **An arbitrary additive-functor coefficient gives the actual quotient rectangle.**
Fix preadditive $C,D$ with independent Hom worlds, additive $\Phi,\Psi:C\to D$
and any $\tau:\Phi\to\Psi$. For integer complexes $K,L$, $n\in\mathbb Z$ and
$x\in H^n\operatorname{Hom}(K,L)$, the actual induced complex components satisfy
$(\tau_L)_*(H^n_\Phi x)=(\tau_K)^*(H^n_\Psi x)$. No invertibility or exactness
of the coefficient transformation is required.

Source: derived here. -/
lemma mapFunctorAddHom_natTrans {Ψ : C ⥤ D} [Ψ.Additive] (τ : Φ ⟶ Ψ)
    (x : CohomologyClass K L n) :
    postcompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app L) (mapFunctorAddHom Φ x) =
      precompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app K) (mapFunctorAddHom Ψ x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [mapFunctorAddHom_mk, postcompAddHom_mk, precompAddHom_mk]
  exact congrArg CohomologyClass.mk (Cocycle.mapFunctor_natTrans Φ τ z)

/-- **The identity functor uses its actual mapped-complex comparison on the quotient.**
Fix preadditive $C$ with Hom world $v_C$, integer complexes $K,L$,
$n\in\mathbb Z$ and $x\in H^n\operatorname{Hom}(K,L)$. Let
$e:(\mathrm{id}_C)_{\mathrm{HC}}\cong\mathrm{id}_{\mathrm{HC}}$ be the native
complex comparison. Then $(e_L)_*(H^n_{\mathrm{id}}x)=(e_K)^*x$.

Source: derived here. -/
lemma mapFunctorAddHom_identity_comparison (x : CohomologyClass K L n) :
    postcompAddHom ((Functor.mapHomologicalComplexIdIso C (.up ℤ)).hom.app L)
        (mapFunctorAddHom (𝟭 C) x) =
      precompAddHom ((Functor.mapHomologicalComplexIdIso C (.up ℤ)).hom.app K) x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  rw [postcompAddHom_mk, mapFunctorAddHom_mk, precompAddHom_mk,
    toHom_mk, toHom_mk, Cocycle.equivHomShift_symm_postcomp,
    Cocycle.equivHomShift_symm_precomp, ← Cocycle.mapFunctor_equivHomShift (𝟭 C) z]
  have h := ShiftedHom.map_naturality (Cocycle.equivHomShift.symm z)
    (Functor.mapHomologicalComplexIdIso C (.up ℤ)).hom
  simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.id_map] at h
  exact congrArg (HomotopyCategory.quotient C (.up ℤ)).map h

/-- **Composition of quotient maps uses the actual native complex-composition comparison.**
Fix preadditive $C,D,E$ with independent Hom worlds, additive $\Phi:C\to D$
and $\Psi:D\to E$, integer complexes $K,L$, $n\in\mathbb Z$ and a native class $x$.
Let $e:\Phi_{\mathrm{HC}};\Psi_{\mathrm{HC}}\cong(\Phi;\Psi)_{\mathrm{HC}}$
be the actual native comparison. Then
$(e_L)_*(H^n_\Psi(H^n_\Phi x))=(e_K)^*(H^n_{\Phi;\Psi}x)$.

Source: derived here. -/
lemma mapFunctorAddHom_composition_comparison (Ψ : D ⥤ E) [Ψ.Additive]
    (x : CohomologyClass K L n) :
    postcompAddHom
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (Φ ⋙ Ψ)) (.up ℤ)).hom.app L)
        (mapFunctorAddHom Ψ (mapFunctorAddHom Φ x)) =
      precompAddHom
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (Φ ⋙ Ψ)) (.up ℤ)).hom.app K)
        (mapFunctorAddHom (Φ ⋙ Ψ) x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  simp only [mapFunctorAddHom_mk, postcompAddHom_mk, precompAddHom_mk, toHom_mk,
    Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp]
  rw [← Cocycle.mapFunctor_equivHomShift Ψ (Cocycle.mapFunctor Φ z),
    ← Cocycle.mapFunctor_equivHomShift Φ z,
    ← Cocycle.mapFunctor_equivHomShift (Φ ⋙ Ψ) z]
  have h := ShiftedHom.map_naturality (Cocycle.equivHomShift.symm z)
    (Functor.mapHomologicalComplexCompIso (Iso.refl (Φ ⋙ Ψ)) (.up ℤ)).hom
  simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map] at h
  exact congrArg (HomotopyCategory.quotient E (.up ℤ)).map h

end CochainComplex.HomComplex.CohomologyClass
