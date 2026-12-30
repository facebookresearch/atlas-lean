/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafDerivedProperImageModels
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedTensorSource
import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Resolutions
import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Preservation
import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Universal

/-!
# Total right derivation of the proper image on Ind-sheaves

Let `k` be a field and `f : X ⟶ Y` a continuous map of spaces with compact sheaf sources
over `k`. Given a compact pushforward source for `f`, the pushforward on compactly supported
sheaves preserves finite limits. Given also an Ind pushforward source, assume the resulting
left Kan extension is additive. It preserves quasi-isomorphisms between complexes adapted to
represented objects. Monic replacements by such complexes give a total right derived functor
on unbounded cochain complexes.

## References

Background on the bounded setting and the proper image of Ind-sheaves. The unbounded
derivation is proved here.

* Andrea D'Agnolo and Masaki Kashiwara, *Riemann-Hilbert correspondence for holonomic
  D-modules*, Publications Mathématiques de l'IHÉS 123 (2016), §2.2 (not read; unverified).
* Masaki Kashiwara and Pierre Schapira, *Ind-sheaves*, Astérisque 271 (2001), §4.3, p. 66
  (not read; unverified).
* Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Springer (2006), Chapter 6
  (not read; unverified).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafPushforwardModels
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels

attribute [local instance] sourceAbelianPreadditive

attribute [local instance] HasDerivedCategory.standard

/-- Total right derivation refers to the prescribed compact-generator proper image. -/
theorem actual_derived_ind_proper_image_source (k : Type) [Field k] (X Y : TopCat.{0})
    [CompactSheafSource k X] [CompactSheafSource k Y]
    (f : X ⟶ Y) (P : CompactPushforwardSource k f) (D : IndPushforwardSource k f P)
    [(indProperImage k f P D).Additive] : DerivedIndPushforwardSource k f P D := by
  have : Limits.PreservesFiniteLimits (compactPushforward k f P) := by
    have := (MathlibExt.AlgebraicGeometry.IndSheafResolutions.compact_exact k X).1
    have : Limits.PreservesFiniteLimits
        (compactPushforward k f P ⋙ (IsCompactSupported k Y).ι) := by
      change Limits.PreservesFiniteLimits
        ((IsCompactSupported k X).ι ⋙ TopCat.Sheaf.pushforward (ModuleCat.{0} k) f)
      infer_instance
    exact Limits.preservesFiniteLimits_of_reflects_of_preserves _ (IsCompactSupported k Y).ι
  have := D.hasKan
  have : (indProperImage k f P D).IsLeftKanExtension (compactPushforwardUnit k f P D) := by
    unfold indProperImage compactPushforwardUnit
    infer_instance
  exact ⟨MathlibExt.AlgebraicGeometry.IndSheafResolutions.has_right_derived
    (indProperImage k f P D) _
    (MathlibExt.AlgebraicGeometry.IndSheafResolutions.ind_replacement k X)
    (MathlibExt.AlgebraicGeometry.IndSheafResolutions.preserves_adapted
      (indProperImage k f P D) (compactPushforwardUnit k f P D))⟩

end WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests
