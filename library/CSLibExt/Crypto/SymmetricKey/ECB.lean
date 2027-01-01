/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.Modes

/-!
# Electronic codebook (ECB) mode

`ecbScheme E` is electronic codebook mode for a block cipher `E`
(`Cslib.Crypto.Modes.BlockCipher`), as a private-key encryption scheme
(`Cslib.Crypto.Framework.SymmEncScheme`): it encrypts a message of whole blocks block by block
under a uniform key, and decrypts block by block with the inverse permutation.
-/

public section

namespace Cslib.Crypto.Modes

open Cslib.Crypto.Framework

variable {K X : Type*} [Fintype K] [Nonempty K]

/-- **Electronic codebook (ECB) mode.** For a block cipher $E$, a keyed permutation $E_k$ of a set
$X$ of blocks for each key $k$ in a finite nonempty set $K$, the private-key encryption scheme that
draws a key $k$ uniformly from $K$, encrypts a message $m = m_1 \| \cdots \| m_\ell$ of whole blocks
as the point mass at $E_k(m_1) \| \cdots \| E_k(m_\ell)$, and decrypts a ciphertext
$c_1 \| \cdots \| c_\ell$ block by block as $E_k^{-1}(c_1) \| \cdots \| E_k^{-1}(c_\ell)$, which
never fails.

Writing messages and ciphertexts as lists of blocks, and drawing the key uniformly from $K$, is
introduced here.

Source: introduced here, for any block cipher, of electronic codebook mode on the repository page
`ecb-mode.md` in
`graph/roadmap/ComputerScience/cryptography/symmetric-key/block-cipher-modes-of-operation/`,
which is defined there for a block cipher (uniform family) with block length $b$; the page credits
[D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
(not read; unverified) and
[J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][katz2020modern]
(not read; unverified). -/
noncomputable def ecbScheme (E : BlockCipher K X) : SymmEncScheme (List X) K (List X) where
  gen := Cslib.Probability.PMF.uniformOfFintype K
  enc k m := PMF.pure (m.map (E k))
  dec k c := some (c.map (E k).symm)

end Cslib.Crypto.Modes
