/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Configuration.Evaluation

noncomputable section

open scoped unitInterval

-- The identity induces the identity of `C₃(X)`.
example {X : Type*} [TopologicalSpace X] (x : ConfigurationSpace (Fin 3) X) :
    ConfigurationSpace.map (ContinuousMap.id X) Function.injective_id x = x := by
  simp

-- Evaluating along a constant isotopy agrees with the induced map at every time.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : Function.Injective f) (z : I × ConfigurationSpace (Fin 3) X) :
    (ConfigurationSpace.homotopy hf hf (.refl f) (fun _ ↦ hf) z : Fin 3 → Y) =
      f ∘ (z.2 : Fin 3 → X) :=
  rfl

-- Functoriality of the induced maps.
example {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (hf : Function.Injective f) (g : C(Y, Z)) (hg : Function.Injective g) :
    ConfigurationSpace.map (ι := Fin 2) (g.comp f) (hg.comp hf) =
      (ConfigurationSpace.map g hg).comp (ConfigurationSpace.map f hf) :=
  ConfigurationSpace.map_comp g hg f hf
