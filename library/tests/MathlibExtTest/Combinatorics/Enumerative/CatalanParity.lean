/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CatalanParity

open MetaMathlibExt

example : ¬ 4 ∣ (16 : ℕ).centralBinom :=
  (four_not_dvd_central_binom_iff (n := 16) (by decide)).mpr ⟨4,rfl⟩

-- Two different residues with valuation one: adjacent and separated binary ones.
example : catalan 5 % 8 = 2 :=
  (catalan_mod_eight (n := 5) (a := 1) (b := 1) rfl).trans (by decide)
example : catalan 9 % 8 = 6 :=
  (catalan_mod_eight (n := 9) (a := 1) (b := 2) rfl).trans (by decide +kernel)

example : catalan 7 % 8 = 5 :=
  (catalan_mod_eight (n := 7) (a := 3) (b := 0) rfl).trans (by decide)
