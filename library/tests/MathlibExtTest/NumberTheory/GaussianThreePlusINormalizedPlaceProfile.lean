/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianThreePlusINormalizedPlaceProfile

open MetaMathlibExt Ideal

example : (span {(⟨1,2⟩:GaussianInt)} : Ideal GaussianInt) ≠ span {(⟨1,-2⟩:GaussianInt)} :=
  gaussian_three_plus_i_normalized_place_profile.2.2.2.1
