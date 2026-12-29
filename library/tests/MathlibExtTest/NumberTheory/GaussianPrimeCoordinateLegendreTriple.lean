/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianPrimeCoordinateLegendreTriple

open MetaMathlibExt

example [Fact (Nat.Prime 13)] : legendreSym 13 (3 + 2) = jacobiSym 2 5 :=
  (gaussian_prime_coordinate_legendre_triple 13 3 2 (by decide) (by decide) (by decide)
    (by decide) (by decide)).2.2
