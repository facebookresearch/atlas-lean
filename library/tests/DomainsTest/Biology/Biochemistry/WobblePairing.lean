/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biochemistry.WobblePairing

/-!
# Tests for wobble pairing at the third codon position

Apply `WantedExt.Biology.WobblePairingWanted.wobbleThirdBases_card` to C, A, G, U and
inosine, checking each cardinality and both forbidden singletons for
`WantedExt.Biology.WobblePairingWanted.wobbleThirdBases`.

Source: F. H. C. Crick, "Codon–anticodon pairing: the wobble hypothesis",
Journal of Molecular Biology 19(2) (1966), 548–555, Table 1, p. 552, and the
prediction that it is not possible to code for C alone or A alone,
https://doi.org/10.1016/S0022-2836(66)80022-0.
-/

@[expose] public section

namespace DomainsTest.Biology.Biochemistry.WobblePairing

open WantedExt.Biology.WobblePairingWanted

example : (wobbleThirdBases (some 1)).card = 1 ∧
    wobbleThirdBases (some 1) ≠ {1} ∧ wobbleThirdBases (some 1) ≠ {0} :=
  ⟨wobbleThirdBases_card.1, wobbleThirdBases_card.2.2.2.2.2 (some 1)⟩

example : (wobbleThirdBases (some 0)).card = 1 ∧
    wobbleThirdBases (some 0) ≠ {1} ∧ wobbleThirdBases (some 0) ≠ {0} :=
  ⟨wobbleThirdBases_card.2.1, wobbleThirdBases_card.2.2.2.2.2 (some 0)⟩

example : (wobbleThirdBases (some 2)).card = 2 ∧
    wobbleThirdBases (some 2) ≠ {1} ∧ wobbleThirdBases (some 2) ≠ {0} :=
  ⟨wobbleThirdBases_card.2.2.1, wobbleThirdBases_card.2.2.2.2.2 (some 2)⟩

example : (wobbleThirdBases (some 3)).card = 2 ∧
    wobbleThirdBases (some 3) ≠ {1} ∧ wobbleThirdBases (some 3) ≠ {0} :=
  ⟨wobbleThirdBases_card.2.2.2.1, wobbleThirdBases_card.2.2.2.2.2 (some 3)⟩

example : (wobbleThirdBases none).card = 3 ∧
    wobbleThirdBases none ≠ {1} ∧ wobbleThirdBases none ≠ {0} :=
  ⟨wobbleThirdBases_card.2.2.2.2.1, wobbleThirdBases_card.2.2.2.2.2 none⟩

end DomainsTest.Biology.Biochemistry.WobblePairing
