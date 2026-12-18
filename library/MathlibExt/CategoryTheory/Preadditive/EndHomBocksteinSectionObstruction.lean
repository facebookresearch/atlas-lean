/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerBoundaryCoordinates

/-!
# Actual Bockstein obstruction to a right section of the graded layer

An actual right section of the original graded short exact sequence gives
a middle lift of every right scalar-kernel element. Integer linearity makes
that lift scalar-killed, so the original native boundary has left value zero.
Its actual coordinate and native maps therefore vanish.

A proved nonzero original boundary consequently obstructs a right section.
This is a statement about the existing native sequence and its connecting
map; it introduces no duplicate endomorphism complex or splitting factory.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.EndHom

universe uE vE

namespace MathlibExt.EndHomLayerBockstein

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **An actual right section kills the original coordinate Bockstein.**
If \(s:S_n.X_3\to S_n.X_2\) satisfies \(s\gg g=1\), then
\(\partial_{n,z}=0\) for the actual integer-scalar endomorphism.

**Context.** The section's original integer-linear map lifts a right
scalar-kernel element to a scalar-killed middle element. The native lift
formula gives left value zero, without a desired-boundary-zero premise.

Source: derived here. -/
theorem connectingCoordinates_zero_of_rightSection (e : End Y) (n : ℕ) (z : ℤ)
    (s : (kernelLayerRangeSequence X e n).X₃ ⟶ (kernelLayerRangeSequence X e n).X₂)
    (hs : s ≫ (kernelLayerRangeSequence X e n).g = 𝟙 _) :
    connectingCoordinates X e n z = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  have hy := y.property
  change z • (y : (kernelLayerRangeSequence X e n).X₃) = 0 at hy
  have hm := congrArg (fun f : (kernelLayerRangeSequence X e n).X₃ ⟶
    (kernelLayerRangeSequence X e n).X₃ => f (y : _)) hs
  change (kernelLayerRangeSequence X e n).g (s (y : _)) = (y : _) at hm
  have ha : (kernelLayerRangeSequence X e n).f 0 =
      (layerScalarEndomorphism X e n z).τ₂ (s (y : _)) := by
    change (kernelLayerRangeSequence X e n).f 0 = z • s (y : _)
    rw [(kernelLayerRangeSequence X e n).f.hom.map_zero, ← s.hom.map_smul, hy, s.hom.map_zero]
  exact connectingCoordinates_apply_of_lift e n z y (s (y : _)) 0 hm ha

/-- **An actual right section kills the original native connecting map itself.**
Under the original right-section equation, \(\delta_{n,z}=0\).

**Context.** The actual coordinate charts are isomorphisms, so the
proved coordinate zero reflects the original native boundary without an expected comparison.

Source: derived here. -/
theorem nativeConnecting_zero_of_rightSection (e : End Y) (n : ℕ) (z : ℤ)
    (s : (kernelLayerRangeSequence X e n).X₃ ⟶ (kernelLayerRangeSequence X e n).X₂)
    (hs : s ≫ (kernelLayerRangeSequence X e n).g = 𝟙 _) : nativeConnecting X e n z = 0 :=
  (connectingCoordinates_zero_iff e n z).mp
    (connectingCoordinates_zero_of_rightSection e n z s hs)

/-- **A proved actual nonzero Bockstein obstructs a right section.**
If \(\delta_{n,z}\ne0\), the original graded short exact sequence
has no right section of its last map.

**Context.** The input is the actual nonzero native boundary; concrete
clients prove that value from original lifts, rather than assuming nonsplitting.

Source: derived here. -/
theorem no_rightSection_of_native_boundary_nonzero (e : End Y) (n : ℕ) (z : ℤ)
    (hδ : nativeConnecting X e n z ≠ 0) :
    ¬ ∃ s : (kernelLayerRangeSequence X e n).X₃ ⟶ (kernelLayerRangeSequence X e n).X₂,
      s ≫ (kernelLayerRangeSequence X e n).g = 𝟙 _ := by
  rintro ⟨s, hs⟩
  exact hδ (nativeConnecting_zero_of_rightSection e n z s hs)

end MathlibExt.EndHomLayerBockstein
