/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OrderComaximalityNormalizationLocalization

open MetaMathlibExt Ideal

example (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] (d : ringKrullDim R = 1)
    (I J : Ideal R) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (P : Ideal R) [P.IsPrime] (h : J ≤ P)
    (hu : I ⊔ J = ⊤) : I.map (algebraMap R (Localization.AtPrime P)) = ⊤ :=
  (order_comaximality_normalization_localization R d I J hI hJ).2.mp hu P h
