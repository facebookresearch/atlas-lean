/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.RelativeSubmoduleQuotientSequence

/-!
# Naturality of the concrete relative quotient sequence

Filtration-preserving semilinear maps induce the native maps between relative
quotients. They commute with the earned kernel equivalence and the original
inclusions. The same coefficient map commutes with the existing third
isomorphism theorem; no new first or third isomorphism factory is defined.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS v w

namespace Submodule

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]
  {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module S N]
  {P Q : Submodule R M} {P' Q' : Submodule S N} {σ : R →+* S}

/-- **A coefficient map preserving `P,Q` induces the native relative quotient map.**
The restricted map `Q → Q'` preserves the smaller restricted submodules by
the original `P` containment, so native `mapQ` applies directly.

Source: derived here.
-/
def relativeQuotientMap (f : M →ₛₗ[σ] N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    (Q ⧸ P.comap Q.subtype) →ₛₗ[σ] Q' ⧸ P'.comap Q'.subtype :=
  (P.comap Q.subtype).mapQ (P'.comap Q'.subtype)
    (f.restrict (fun _ hx => hQ hx)) (fun _ hx => hP hx)

/-- **The relative quotient map reads the original restricted coefficient value.**
It sends the class of `q` to the class of the actual element `f(q) ∈ Q'`.

Source: derived here.
-/
@[simp]
theorem relativeQuotientMap_mk (f : M →ₛₗ[σ] N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) (q : Q) :
    relativeQuotientMap f hP hQ ((P.comap Q.subtype).mkQ q) =
      (P'.comap Q'.subtype).mkQ ⟨f (q : M), hQ q.property⟩ :=
  rfl

/-- **The actual relative-kernel equivalence is natural for coefficient maps.**
After the original kernel inclusion both sides have the literal quotient
value `[f(q)]`; native quotient extensionality proves the complete square.

Source: derived here.
-/
theorem relativeQuotientKernelEquiv_naturality (h : P ≤ Q) (h' : P' ≤ Q')
    (f : M →ₛₗ[σ] N) (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    (relativeQuotientKernelEquiv h').toLinearMap.comp (relativeQuotientMap f hP hQ) =
      (factorKernelMap h h' f hP hQ).comp (relativeQuotientKernelEquiv h).toLinearMap := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  rfl

/-- **The relative inclusion commutes with the original middle quotient map.**
This is the same concrete coefficient square before any derived reader.

Source: derived here.
-/
theorem relativeQuotientInclusion_naturality (h : P ≤ Q) (h' : P' ≤ Q')
    (f : M →ₛₗ[σ] N) (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    (relativeQuotientInclusion h').comp (relativeQuotientMap f hP hQ) =
      (P.mapQ P' f hP).comp (relativeQuotientInclusion h) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro q
  rfl

/-- **A filtration-preserving coefficient map preserves the image of `Q` modulo `P`.**
This earns the containment required by the second native quotient map in
the third isomorphism theorem's naturality square.

Source: derived here.
-/
theorem mapQ_factor_image_containment (f : M →ₛₗ[σ] N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    Q.map P.mkQ ≤ (Q'.map P'.mkQ).comap (P.mapQ P' f hP) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨f q, hQ hq, rfl⟩

/-- **The native third isomorphism theorem commutes with the same coefficient map.**
Both nested-quotient representatives are sent to the original class of
`f(m)` modulo `Q'`. The equivalences are the existing native ones.

Source: derived here.
-/
theorem quotientQuotientEquivQuotient_naturality (h : P ≤ Q) (h' : P' ≤ Q')
    (f : M →ₛₗ[σ] N) (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    (Submodule.quotientQuotientEquivQuotient P' Q' h').toLinearMap.comp
        ((Q.map P.mkQ).mapQ (Q'.map P'.mkQ) (P.mapQ P' f hP)
          (mapQ_factor_image_containment f hP hQ)) =
      (Q.mapQ Q' f hQ).comp
        (Submodule.quotientQuotientEquivQuotient P Q h).toLinearMap := by
  apply Submodule.linearMap_qext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro m
  rfl

end Submodule

namespace CategoryTheory.ShortComplex

variable {R : Type uR} [Ring R]
  {M N O : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
  [Module R M] [Module R N] [Module R O]
  {P Q : Submodule R M} {P' Q' : Submodule R N} {P'' Q'' : Submodule R O}

/-- **A filtration-preserving coefficient map induces the concrete relative row morphism.**
The first component is native relative `mapQ`, and the remaining components
are the original quotient maps. Both required squares have been proved.

Source: derived here.
-/
def relativeSubmoduleRowMap (h : P ≤ Q) (h' : P' ≤ Q') (f : M →ₗ[R] N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    relativeSubmoduleRow h ⟶ relativeSubmoduleRow h' where
  τ₁ := ModuleCat.ofHom (Submodule.relativeQuotientMap f hP hQ)
  τ₂ := ModuleCat.ofHom (P.mapQ P' f hP)
  τ₃ := ModuleCat.ofHom (Q.mapQ Q' f hQ)
  comm₁₂ := ModuleCat.hom_ext
    (Submodule.relativeQuotientInclusion_naturality h h' f hP hQ)
  comm₂₃ := ModuleCat.hom_ext (Submodule.mapQ_factor_comm h h' f hP hQ)

/-- **The concrete relative row respects coefficient identities.**
Original representatives prove the first component; the other components
are the native `mapQ_id` equations.

Source: derived here.
-/
theorem relativeSubmoduleRowMap_id (h : P ≤ Q) :
    relativeSubmoduleRowMap h h LinearMap.id (fun _ hm => hm) (fun _ hm => hm) =
      𝟙 (relativeSubmoduleRow h) := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro q
    rfl
  · exact ModuleCat.hom_ext (Submodule.mapQ_id P)
  · exact ModuleCat.hom_ext (Submodule.mapQ_id Q)

/-- **The concrete relative row respects coefficient composition.**
The first native quotient map evaluates to the actual composite restricted
coefficient map; the other two use native quotient composition.

Source: derived here.
-/
theorem relativeSubmoduleRowMap_comp (h : P ≤ Q) (h' : P' ≤ Q') (h'' : P'' ≤ Q'')
    (f : M →ₗ[R] N) (g : N →ₗ[R] O)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f)
    (gP : P' ≤ P''.comap g) (gQ : Q' ≤ Q''.comap g) :
    relativeSubmoduleRowMap h h'' (g.comp f) (fun _ hm => gP (hP hm))
        (fun _ hm => gQ (hQ hm)) =
      relativeSubmoduleRowMap h h' f hP hQ ≫ relativeSubmoduleRowMap h' h'' g gP gQ := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro q
    rfl
  · exact ModuleCat.hom_ext (Submodule.mapQ_comp P P' P'' f g hP gP)
  · exact ModuleCat.hom_ext (Submodule.mapQ_comp Q Q' Q'' f g hQ gQ)

/-- **The concrete/native kernel-row comparison commutes with coefficient maps.**
The earned first equivalence is natural, while both original quotient
objects are preserved by identity comparison components.

Source: derived here.
-/
theorem relativeSubmoduleRowIso_naturality (h : P ≤ Q) (h' : P' ≤ Q')
    (f : M →ₗ[R] N) (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    relativeSubmoduleRowMap h h' f hP hQ ≫ (relativeSubmoduleRowIso h').hom =
      (relativeSubmoduleRowIso h).hom ≫ submoduleFactorRowMap h h' f hP hQ := by
  apply ShortComplex.hom_ext
  · exact ModuleCat.hom_ext
      (Submodule.relativeQuotientKernelEquiv_naturality h h' f hP hQ)
  · simp only [ShortComplex.comp_τ₂, relativeSubmoduleRowIso,
      Category.comp_id, Category.id_comp]
  · simp only [ShortComplex.comp_τ₃, relativeSubmoduleRowIso,
      Category.comp_id, Category.id_comp]

end CategoryTheory.ShortComplex
