/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IsotropicLinesInPlanesOfTheE8LatticeModuloTwo

import Mathlib

open Finset MetaMathlibExt

example : ((univ : Finset (BitVec 8)).filter (fun x ↦
    let q := (x.getLsbD 0).toNat + (x.getLsbD 1).toNat + (x.getLsbD 2).toNat +
      (x.getLsbD 3).toNat + (x.getLsbD 4).toNat + (x.getLsbD 5).toNat +
      (x.getLsbD 6).toNat + (x.getLsbD 7).toNat + (x.getLsbD 0 && x.getLsbD 1).toNat +
      (x.getLsbD 1 && x.getLsbD 2).toNat + (x.getLsbD 2 && x.getLsbD 3).toNat +
      (x.getLsbD 2 && x.getLsbD 4).toNat + (x.getLsbD 4 && x.getLsbD 5).toNat +
      (x.getLsbD 5 && x.getLsbD 6).toNat + (x.getLsbD 6 && x.getLsbD 7).toNat
    q % 2 = 1)).card = 120 :=
  isotropic_lines_in_planes_of_the_e8_lattice_modulo_two.2.1
