/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.LocallySemifreeResolution

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules

noncomputable section

variable {X : Scheme.{0}} (x : X) (M : X.Modules)

example : Epi ((stalkFunctor x).map ((freeCover X).app M)) := inferInstance

example : (stalkFunctor x).obj ((freeOnPresheaf X).obj ((underlyingSets X).obj M)) ≅
    (ModuleCat.free (X.presheaf.stalk x)).obj (((underlyingSets X).obj M).stalk x) :=
  (freeOnPresheafStalkIso x).app _

example {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) :
    (locallySemifree X).map g ≫ (locallySemifreeπ X).app L = (locallySemifreeπ X).app K ≫ g :=
  (locallySemifreeπ X).naturality g

example (K : CochainComplex X.Modules ℤ) :
    QuasiIso (((stalkFunctor x).mapHomologicalComplex (.up ℤ)).map
      ((locallySemifreeπ X).app K)) := by
  have := quasiIso_locallySemifreeπ X K
  infer_instance

example (K : CochainComplex X.Modules ℤ) {L : CochainComplex
    (ModuleCat.{0} (X.presheaf.stalk x)) ℤ} (h : L.Acyclic)
    (g : ((stalkFunctor x).mapHomologicalComplex (.up ℤ)).obj ((locallySemifree X).obj K) ⟶ L) :
    Homotopy g 0 := by
  have := stalkwiseKProjective_locallySemifree K x
  exact CochainComplex.IsKProjective.homotopyZero g h

open CochainComplex.SemiFree in
example (K : CochainComplex X.Modules ℤ) (q : ∀ A : X.Modules, Σ T : X.Modules, T ⟶ A) :
    colimit.ι (sequence q K) 1 ≫ augmentation q K = (stage q K 1).2 := ι_augmentation q K 1
