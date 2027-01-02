/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.EqualSizeFrontierTollComponents
public meta import CSLibExt.Computability.Languages.EqualSizeFrontierTollComponents

import Mathlib.Tactic
open FrontierContrast Finset
-- Under subset precedence the two singleton forks are incomparable.
example (w v : Finset (Fin 2) → ℤ)
    (obs : ∀ S T : Finset (Finset (Fin 2)),
      IsLowerSet (↑S : Set (Finset (Fin 2))) → IsLowerSet (↑T : Set (Finset (Fin 2))) →
      S.card=T.card →
      (∑ i ∈ S,w i)-(∑ i ∈ T,w i)=(∑ i ∈ S,v i)-(∑ i ∈ T,v i)) :
    w {0}-v {0}=w {1}-v {1} := ((invisible w v).1.mp obs) {0} {1} (by decide)
