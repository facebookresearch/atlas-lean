/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.StabilizerCoordinates

open MathlibExt.OrbitSeries MvPolynomial

-- In the absence of translations the normal coordinate alone suffices.
example {p n : ℕ} [Fact p.Prime] {W : Plane p n} {G : Subgroup (GL (Fin n) (ZMod p))}
    (D : W.Grid G) (hd : Module.finrank (ZMod p) D.space = 0) (i : Option D.Directions) :
    D.coord i = W.equation := by
  cases i with
  | none => rfl
  | some i =>
    have h : i.val < Module.finrank (ZMod p) D.space := i.isLt
    omega
