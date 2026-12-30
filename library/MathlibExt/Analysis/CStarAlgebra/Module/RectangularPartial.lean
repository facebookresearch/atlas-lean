/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Dense rectangular partial operators with right coefficient actions

The operator has its original dense complex submodule as domain and an
actual complex-linear map from that domain to the independent codomain.
The domain is stable under the given right actions, and the partial map
intertwines them; coefficient module laws and a coefficient unit are not imposed.
This carrier uses only additive groups, complex modules, a topology on the source
(for density) and right actions; no norm is needed. The adjoint construction supplies
the normed C-star-module context, where these structures are the ones induced by the norms.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped RightActions

namespace CStarModule

universe uB uE uF

/-- **Dense partial map intertwining two right actions.**

For a coefficient type B, complex modules E,F and a topology on E (no norms are
required; normed E,F are the special case), a complex-linear partial map T has a
dense domain D⊆E stable under the given right action.
It satisfies T(x<•b)=T(x)<•b for x∈D and b∈B. The two given actions are not required
by this carrier to satisfy coefficient module laws.
-/
structure DenselyDefinedRightPartialOperator
    (B : Type uB) (E : Type uE) (F : Type uF)
    [AddCommGroup E] [TopologicalSpace E] [Module ℂ E] [SMul Bᵐᵒᵖ E]
    [AddCommGroup F] [Module ℂ F] [SMul Bᵐᵒᵖ F] where
  /-- The original rectangular complex-linear partial map. -/
  toPartial : E →ₗ.[ℂ] F
  /-- Its actual domain is dense in the given source topology. -/
  dense_domain : Dense (toPartial.domain : Set E)
  /-- The domain is stable under the original right coefficient action. -/
  domain_right_smul : ∀ (x : E), x ∈ toPartial.domain → ∀ b : B,
    x <• b ∈ toPartial.domain
  /-- The actual partial map preserves that right coefficient action. -/
  map_right_smul : ∀ (x : toPartial.domain) (b : B),
    toPartial ⟨(x : E) <• b, domain_right_smul (x : E) x.property b⟩ =
      toPartial x <• b

namespace DenselyDefinedRightPartialOperator

variable {B : Type uB} {E : Type uE} {F : Type uF}
variable [AddCommGroup E] [TopologicalSpace E] [Module ℂ E] [SMul Bᵐᵒᵖ E]
variable [AddCommGroup F] [Module ℂ F] [SMul Bᵐᵒᵖ F]

/-- Dense right-linear operators are determined by their genuine partial maps. -/
@[ext]
theorem ext {T S : DenselyDefinedRightPartialOperator B E F}
    (h : T.toPartial = S.toPartial) : T = S := by
  cases T
  cases S
  cases h
  rfl

end DenselyDefinedRightPartialOperator

end CStarModule
