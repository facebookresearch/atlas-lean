/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.CombinatoryLogic.PartialCombinatoryAlgebra

/-!
# Tests for partial combinatory algebras

* The one-element set, with the application that is always defined, is a pca.
* An application expression with an undefined subexpression is undefined.
* In every pca, `k · a` and `s · a` are defined, and `s · k · k` is an identity:
  `s · k · k · a = a`.
* On an inhabited set, no pca has an application that is nowhere defined.
-/

namespace CSLibExtTest.Languages.CombinatoryLogic.PartialCombinatoryAlgebra

open Cslib.Languages.CombinatoryLogic

-- The one-element set is a pca, with the application that is always defined.
example : PartialCombinatoryAlgebra Unit where
  app _ _ := Part.some ()
  k := ()
  s := ()
  k_app_app _ _ := by simp
  dom_s_app_app _ _ := by simp
  s_app_app_app _ _ _ := by simp

variable {A : Type*} (P : PartialCombinatoryAlgebra A)

-- An expression `(a · b) · c` whose subexpression `a · b` is undefined is undefined.
example (a b c : A) (h : P.app a b = Part.none) :
    ¬ ((P.app a b).bind fun f => P.app f c).Dom := by
  simp [h]

-- `k · a` is defined.
example (a : A) : (P.app P.k a).Dom := by
  have h := congrArg Part.Dom (P.k_app_app a a)
  simp only [Part.some_dom, eq_iff_iff, iff_true] at h
  exact (Part.bind_dom.mp h).1

-- `s · a` is defined.
example (a b : A) : (P.app P.s a).Dom := (Part.bind_dom.mp (P.dom_s_app_app a b)).1

-- `s · k · k` is an identity: `s · k · k · a = a`.
example (a : A) :
    ((P.app P.s P.k).bind fun f => P.app f P.k).bind (fun i => P.app i a) = Part.some a := by
  rw [P.s_app_app_app]
  have hka : (P.app P.k a).Dom := by
    have h := congrArg Part.Dom (P.k_app_app a a)
    simp only [Part.some_dom, eq_iff_iff, iff_true] at h
    exact (Part.bind_dom.mp h).1
  obtain ⟨v, hsome⟩ : ∃ v, P.app P.k a = Part.some v := ⟨_, (Part.some_get hka).symm⟩
  have hk := P.k_app_app a v
  rw [hsome, Part.bind_some] at hk
  rw [hsome, Part.bind_some, Part.bind_some]
  exact hk

-- No pca has an application that is nowhere defined.
example : ¬ ∀ a b : A, P.app a b = Part.none := by
  intro h
  have := congrArg Part.Dom (P.k_app_app P.k P.k)
  simp [h] at this

end CSLibExtTest.Languages.CombinatoryLogic.PartialCombinatoryAlgebra
