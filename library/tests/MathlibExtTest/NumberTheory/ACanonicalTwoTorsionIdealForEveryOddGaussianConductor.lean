/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ACanonicalTwoTorsionIdealForEveryOddGaussianConductor

open MetaMathlibExt Ideal

example : ¬(span {(2 : Zsqrtd (-9)),(⟨3,1⟩ : Zsqrtd (-9))}).IsPrincipal := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ :=
    a_canonical_two_torsion_ideal_for_every_odd_gaussian_conductor 3 (by decide) (by decide)
  exact h
