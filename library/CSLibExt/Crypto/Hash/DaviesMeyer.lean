/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.Modes

/-!
# Davies–Meyer compression function

`Cslib.Crypto.Hash.daviesMeyer E k x = E k x + x` is the Davies–Meyer compression function of a
block cipher `E` (`Cslib.Crypto.Modes.BlockCipher`) on an additive group of blocks: it maps a
message block `k` and a chaining value `x` to a new chaining value.
-/

public section

namespace Cslib.Crypto.Hash

open Cslib.Crypto.Modes

variable {K X : Type*}

/-- **Davies–Meyer compression function.** For a block cipher $E$, a permutation $E_k$ of a group
$X$ of blocks for each key $k$ in $K$, the Davies–Meyer compression function maps a message block
$k$ and a chaining value $x$ to the new chaining value $h_{\mathrm{DM}}(k, x) = E_k(x) + x$.

The formula uses only the addition of $X$; the group structure is the page's setting.

Source: as defined on the repository page `davies-meyer-compression.md` in the card folder
`hash-constructions-and-idealized-models/` of
`graph/roadmap/ComputerScience/cryptography/hash-functions/`, with the block cipher as a keyed
family of permutations (the page's prerequisite is a block cipher (uniform family)); the page
credits [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
(not read; unverified) and J. Black, P. Rogaway and T. Shrimpton, *Black-Box Analysis of the
Block-Cipher-Based Hash-Function Constructions from PGV*, CRYPTO 2002, LNCS 2442
(not read; unverified). -/
def daviesMeyer [AddGroup X] (E : BlockCipher K X) (k : K) (x : X) : X := E k x + x

end Cslib.Crypto.Hash
