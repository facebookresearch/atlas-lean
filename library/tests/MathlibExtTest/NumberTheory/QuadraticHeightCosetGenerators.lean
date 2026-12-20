/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticHeightCosetGenerators

open MetaMathlibExt

example {A : Type*} [AddCommGroup A] (h : QuadraticMap ℤ A ℝ)
    (hf : ∀ t : ℝ, Set.Finite {x | h x ≤ t})
    (C : Finset A) (hne : C.Nonempty) (hr : Function.Bijective
      (fun y : C ↦ QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) 2).range y.val)) (x : A) :
    x ∈ AddSubgroup.closure {z | h z ≤ C.sup' hne h} := by
  rw [quadratic_height_generators_from_coset_representatives h hf 2 (by decide) C hne hr]
  trivial
