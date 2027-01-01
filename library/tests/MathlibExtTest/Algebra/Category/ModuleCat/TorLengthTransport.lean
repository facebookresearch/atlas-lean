/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.ModuleCat.TorLengthTransport

open CategoryTheory ModuleCat

-- Restricting both arguments preserves the degree-zero length even without a finiteness bound.
example {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (X Y : ModuleCat.{0} S) :
    Module.length R (((Tor (ModuleCat.{0} R) 0).obj ((restrictScalars e.toRingHom).obj X)).obj
      ((restrictScalars e.toRingHom).obj Y)) =
    Module.length S (((Tor (ModuleCat.{0} S) 0).obj X).obj Y) :=
  length_tor_of_ringEquiv e (Iso.refl _) (Iso.refl _) 0
