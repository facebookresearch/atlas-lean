/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AsymmetricLocalFibersForTheCatalanSignatureElevenFive

import Mathlib

open Finset MetaMathlibExt

example : ((range 1331).filter (fun u ↦ u ^ 5 % 1331 = 0)).card = 121 := by
  exact (asymmetric_local_fibers_for_the_catalan_signature_eleven_five.2.1 0 (by decide)).trans
    (by decide)
