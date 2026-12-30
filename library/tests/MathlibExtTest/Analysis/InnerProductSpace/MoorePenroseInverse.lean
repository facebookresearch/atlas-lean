/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.MoorePenroseInverse

@[expose] public section

noncomputable section

open Set

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

example (T : E →L[𝕜] F) :
    T.moorePenroseInverse.domain =
      LinearMap.range T.toLinearMap ⊔ (LinearMap.range T.toLinearMap)ᗮ :=
  T.moorePenroseInverse_domain

example (T : E →L[𝕜] F) (y₁ : LinearMap.range T.toLinearMap)
    (y₂ : (LinearMap.range T.toLinearMap)ᗮ) :
    T.moorePenroseInverse
      ⟨(y₁ : F) + (y₂ : F), by
        rw [T.moorePenroseInverse_domain]
        exact Submodule.add_mem_sup y₁.2 y₂.2⟩ =
      ((T.moorePenroseRestrictedEquiv).symm y₁ : E) :=
  T.moorePenroseInverse_apply_add y₁ y₂

end ContinuousLinearMap
