/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Separation

/-! Check the product rule and the bound on an injective linear fiber. -/

open MetaMathlibExt.SpecialLinearGrowth

variable {K : Type*} [Field K]

example : Variation K Unit 2 (fun t => t () * t ())
    (fun t => t () • LinearMap.proj () + t () • LinearMap.proj ()) :=
  (Variation.coord ()).mul (Variation.coord ())

example {Z : Type*} [Fintype Z] (p : Z → Unit → K) (hp : Function.Injective p)
    (h : ∀ a b, p a () = p b ()) : Fintype.card Z ≤ 2 := by
  have le := fiber_bound p hp (fun i : Unit => (Variation.coord (K := K) i))
    (fun a b _ => h a b) (fun _ => fun _ _ e => funext (fun i => congrFun e i))
  simpa using le
