/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelCoefficients

/-!
# Coefficient-linear maps of composition cokernels

A filtered row square intertwining the three primitive coefficient actions
also intertwines their actions on the chosen comparison cokernels. The proof
uses equality of the two original coefficient squares and functoriality of
the native cokernel maps. It applies to noninvertible coefficient and row maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uB uM uN uP

namespace LinearMap.FilteredCompositionSquare

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
  {M M' : Type uM} [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']
  {N N' : Type uN} [AddCommGroup N] [AddCommGroup N'] [Module R N] [Module R N']
  {P P' : Type uP} [AddCommGroup P] [AddCommGroup P'] [Module R P] [Module R P']
  {f : M →ₗ[R] N} {g : N →ₗ[R] P}
  {F : Submodule R M} {G : Submodule R N} {H : Submodule R P}
  {f' : M' →ₗ[R] N'} {g' : N' →ₗ[R] P'}
  {F' : Submodule R M'} {G' : Submodule R N'} {H' : Submodule R P'}
  (S : FilteredCompositionSquare f g F G H f' g' F' G' H')
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (θP : B →+* Module.End R P)
  (θM' : B →+* Module.End R M') (θN' : B →+* Module.End R N')
  (θP' : B →+* Module.End R P')
  (hθf : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hθg : ∀ b, g.comp (θN b) = (θP b).comp g)
  (hθf' : ∀ b, f'.comp (θM' b) = (θN' b).comp f')
  (hθg' : ∀ b, g'.comp (θN' b) = (θP' b).comp g')
  (hF : ∀ b, F ≤ F.comap (θM b))
  (hG : ∀ b, G ≤ G.comap (θN b))
  (hH : ∀ b, H ≤ H.comap (θP b))
  (hF' : ∀ b, F' ≤ F'.comap (θM' b))
  (hG' : ∀ b, G' ≤ G'.comap (θN' b))
  (hH' : ∀ b, H' ≤ H'.comap (θP' b))
  (hsource : F ≤ G.comap f) (htarget : G ≤ H.comap g)
  (hsource' : F' ≤ G'.comap f') (htarget' : G' ≤ H'.comap g')
  (hM : ∀ b, S.source.comp (θM b) = (θM' b).comp S.source)
  (hN : ∀ b, S.middle.comp (θN b) = (θN' b).comp S.middle)
  (hP : ∀ b, S.target.comp (θP b) = (θP' b).comp S.target)

/-- The induced cokernel map intertwines the original coefficient systems. -/
@[reassoc]
theorem cokernelMap_coefficient (b : B) :
    ModuleCat.ofHom
        (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
          hθf hθg hF hG hH hsource htarget b) ≫ S.cokernelMap htarget htarget' =
      S.cokernelMap htarget htarget' ≫
        ModuleCat.ofHom
          (f'.compositionCokernelCoefficientRepresentation g' F' G' H' θM' θN' θP'
            hθf' hθg' hF' hG' hH' hsource' htarget' b) := by
  rw [compositionCokernelCoefficientRepresentation_eq_map,
    compositionCokernelCoefficientRepresentation_eq_map]
  let U := f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b
  let V := f'.compositionCoefficientSquare g' F' G' H' θM' θN' θP'
    hθf' hθg' hF' hG' hH' b
  have hs : U.comp S = S.comp V := by
    apply FilteredCompositionSquare.ext
    · change S.source.comp (θM b) = (θM' b).comp S.source
      exact hM b
    · change S.middle.comp (θN b) = (θN' b).comp S.middle
      exact hN b
    · change S.target.comp (θP b) = (θP' b).comp S.target
      exact hP b
  have h := congrArg
    (fun Q : FilteredCompositionSquare f g F G H f' g' F' G' H' =>
      Q.cokernelMap htarget htarget') hs
  rw [cokernelMap_comp, cokernelMap_comp] at h
  exact h

/-- The same coefficient relation holds on every chosen cokernel point. -/
theorem cokernelMap_coefficient_apply (b : B)
    (x : cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H htarget))) :
    S.cokernelMap htarget htarget'
        (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
          hθf hθg hF hG hH hsource htarget b x) =
      f'.compositionCokernelCoefficientRepresentation g' F' G' H' θM' θN' θP'
        hθf' hθg' hF' hG' hH' hsource' htarget' b
          (S.cokernelMap htarget htarget' x) :=
  congrArg (fun k => k x)
    (S.cokernelMap_coefficient θM θN θP θM' θN' θP' hθf hθg hθf' hθg'
      hF hG hH hF' hG' hH' hsource htarget hsource' htarget' hM hN hP b)

end LinearMap.FilteredCompositionSquare
