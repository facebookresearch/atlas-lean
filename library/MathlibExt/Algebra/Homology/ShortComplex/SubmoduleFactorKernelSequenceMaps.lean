/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SubmoduleFactorKernelSequence

/-!
# Maps of actual nested-submodule kernel sequences

A semilinear map preserving both submodules gives the native quotient square
and a restriction between its actual kernels. The linear specialization is
a morphism of the original short exact rows. The semilinear calculations keep
the ring and module universes independent.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uT v w x

namespace Submodule

variable {R : Type uR} {S : Type uS} {T : Type uT}
  [Ring R] [Ring S] [Ring T]
  {M : Type v} {N : Type w} {O : Type x}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
  [Module R M] [Module S N] [Module T O]
  {P Q : Submodule R M} {P' Q' : Submodule S N} {P'' Q'' : Submodule T O}
  {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}

/-- **A map preserving both submodules commutes with their native quotient factors.**
The two composites agree on every original element of `M`. The square is a
conclusion, not an additional coefficient-map hypothesis.

Source: derived here.
-/
theorem mapQ_factor_comm (h : P ≤ Q) (h' : P' ≤ Q') (f : M →ₛₗ[σ] N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    (Submodule.factor h').comp (P.mapQ P' f hP) =
      (Q.mapQ Q' f hQ).comp (Submodule.factor h) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro m
  rfl

/-- **The native middle quotient map restricts to the actual factor kernels.**
Its containment follows from the proved quotient square. This is native
`LinearMap.restrict`, with no independent kernel-map factory.

Source: derived here.
-/
def factorKernelMap (h : P ≤ Q) (h' : P' ≤ Q') (f : M →ₛₗ[σ] N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    factorKernel h →ₛₗ[σ] factorKernel h' :=
  (P.mapQ P' f hP).restrict fun m hm => by
    change Submodule.factor h' ((P.mapQ P' f hP) m) = 0
    change Submodule.factor h m = 0 at hm
    simpa only [LinearMap.comp_apply, hm, map_zero] using
      LinearMap.congr_fun (mapQ_factor_comm h h' f hP hQ) m

/-- **The restricted kernel map retains the original native quotient value.**
This is the concrete reader for the first component of the row morphism.

Source: derived here.
-/
@[simp]
theorem factorKernelMap_coe (h : P ≤ Q) (h' : P' ≤ Q') (f : M →ₛₗ[σ] N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) (m : factorKernel h) :
    (factorKernelMap h h' f hP hQ m : N ⧸ P') =
      P.mapQ P' f hP (m : M ⧸ P) :=
  rfl

/-- **Restriction to factor kernels preserves the identity coefficient map.**
The identity equation is earned from native `mapQ_id`.

Source: derived here.
-/
theorem factorKernelMap_id (h : P ≤ Q) :
    factorKernelMap h h LinearMap.id (fun _ hm => hm) (fun _ hm => hm) =
      LinearMap.id := by
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  exact LinearMap.congr_fun (Submodule.mapQ_id P) (m : M ⧸ P)

/-- **The actual factor-kernel maps preserve semilinear composition.**
The two containments compose on original elements. The required ring-hom
composition dictionary is exactly the native semilinear one.

Source: derived here.
-/
theorem factorKernelMap_comp [RingHomCompTriple σ τ ρ]
    (h : P ≤ Q) (h' : P' ≤ Q') (h'' : P'' ≤ Q'')
    (f : M →ₛₗ[σ] N) (g : N →ₛₗ[τ] O)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f)
    (gP : P' ≤ P''.comap g) (gQ : Q' ≤ Q''.comap g) :
    factorKernelMap h h'' (g.comp f) (fun _ hm => gP (hP hm))
        (fun _ hm => gQ (hQ hm)) =
      (factorKernelMap h' h'' g gP gQ).comp (factorKernelMap h h' f hP hQ) := by
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  exact LinearMap.congr_fun (Submodule.mapQ_comp P P' P'' f g hP gP)
    (m : M ⧸ P)

end Submodule

namespace CategoryTheory.ShortComplex

open CategoryTheory.Limits

variable {R : Type uR} [Ring R]
  {M N O : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
  [Module R M] [Module R N] [Module R O]
  {P Q : Submodule R M} {P' Q' : Submodule R N} {P'' Q'' : Submodule R O}

/-- **A linear coefficient map gives a morphism of the original factor rows.**
Both submodule containments are structural. The first square follows from
native restriction and the second from the proved quotient-factor square.

Source: derived here.
-/
def submoduleFactorRowMap (h : P ≤ Q) (h' : P' ≤ Q') (f : M →ₗ[R] N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    submoduleFactorRow h ⟶ submoduleFactorRow h' where
  τ₁ := ModuleCat.ofHom (Submodule.factorKernelMap h h' f hP hQ)
  τ₂ := ModuleCat.ofHom (P.mapQ P' f hP)
  τ₃ := ModuleCat.ofHom (Q.mapQ Q' f hQ)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl
  comm₂₃ := ModuleCat.hom_ext (Submodule.mapQ_factor_comm h h' f hP hQ)

/-- **The factor-row morphism preserves the original identity.**
The two quotient components use their native identity laws.

Source: derived here.
-/
theorem submoduleFactorRowMap_id (h : P ≤ Q) :
    submoduleFactorRowMap h h LinearMap.id (fun _ hm => hm) (fun _ hm => hm) =
      𝟙 (submoduleFactorRow h) := by
  apply ShortComplex.hom_ext
  · exact ModuleCat.hom_ext (Submodule.factorKernelMap_id h)
  · exact ModuleCat.hom_ext (Submodule.mapQ_id P)
  · exact ModuleCat.hom_ext (Submodule.mapQ_id Q)

/-- **The actual factor-row morphisms preserve coefficient composition.**
All three maps are the maps already induced on the original quotients.

Source: derived here.
-/
theorem submoduleFactorRowMap_comp (h : P ≤ Q) (h' : P' ≤ Q') (h'' : P'' ≤ Q'')
    (f : M →ₗ[R] N) (g : N →ₗ[R] O)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f)
    (gP : P' ≤ P''.comap g) (gQ : Q' ≤ Q''.comap g) :
    submoduleFactorRowMap h h'' (g.comp f) (fun _ hm => gP (hP hm))
        (fun _ hm => gQ (hQ hm)) =
      submoduleFactorRowMap h h' f hP hQ ≫ submoduleFactorRowMap h' h'' g gP gQ := by
  apply ShortComplex.hom_ext
  · exact ModuleCat.hom_ext (Submodule.factorKernelMap_comp h h' h'' f g hP hQ gP gQ)
  · exact ModuleCat.hom_ext (Submodule.mapQ_comp P P' P'' f g hP gP)
  · exact ModuleCat.hom_ext (Submodule.mapQ_comp Q Q' Q'' f g hQ gQ)

section Square

variable {M' N' : Type v} [AddCommGroup M'] [AddCommGroup N']
  [Module R M'] [Module R N']
  {P₀ Q₀ : Submodule R M'} {P₁ Q₁ : Submodule R N'}

/-- **An original coefficient square induces the same square of native factor rows.**
The hypotheses concern only the ambient linear maps and their submodule
containments. Composition of the already constructed row maps proves the
kernel and quotient squares simultaneously.

Source: derived here.
-/
theorem submoduleFactorRowMap_square
    (h : P ≤ Q) (h' : P' ≤ Q') (h₀ : P₀ ≤ Q₀) (h₁ : P₁ ≤ Q₁)
    (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (a : M →ₗ[R] M') (b : N →ₗ[R] N')
    (fP : P ≤ P'.comap f) (fQ : Q ≤ Q'.comap f)
    (gP : P₀ ≤ P₁.comap g) (gQ : Q₀ ≤ Q₁.comap g)
    (aP : P ≤ P₀.comap a) (aQ : Q ≤ Q₀.comap a)
    (bP : P' ≤ P₁.comap b) (bQ : Q' ≤ Q₁.comap b)
    (hab : b.comp f = g.comp a) :
    submoduleFactorRowMap h h' f fP fQ ≫ submoduleFactorRowMap h' h₁ b bP bQ =
      submoduleFactorRowMap h h₀ a aP aQ ≫ submoduleFactorRowMap h₀ h₁ g gP gQ := by
  rw [← submoduleFactorRowMap_comp h h' h₁ f b fP fQ bP bQ,
    ← submoduleFactorRowMap_comp h h₀ h₁ a g aP aQ gP gQ]
  rw [hab]

end Square

end CategoryTheory.ShortComplex
