/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# Reconstruction of preprocessed linear-layer shares

In secret-shared inference with a preprocessed linear layer, the client stores $Mr - s$, the
server stores $s$, and on receiving the masked input $x - r$ the server returns $M(x - r) + s$.
The two shares add up to $Mx$ for every choice of the masks. The identity follows from
`Matrix.mulVec_sub` and additive normalisation, so it needs neither a finite ring nor a positive
dimension.

## References

* Pratyush Mishra, Ryan Lehmkuhl, Akshayaram Srinivasan, Wenting Zheng and Raluca Ada Popa,
  "Delphi: A Cryptographic Inference Service for Neural Networks", 29th USENIX Security
  Symposium (2020), §4.2.2, p. 2510; Figure 5, step 1, p. 2511.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

/-- **Reconstruction of preprocessed linear-layer shares.** Let $R$ be a ring, $n$ a natural
number, $M \in R^{n \times n}$, and $x, r, s \in R^n$ column vectors. The client stores
$Mr - s$ and the server stores $s$. On receiving $x - r$, the server returns $M(x - r) + s$.
For every choice of the masks $r$ and $s$, the two shares satisfy
$$(Mr - s) + \bigl(M(x - r) + s\bigr) = Mx.$$
Here $(Mv)_j = \sum_{k=1}^n M_{jk} v_k$, and vector addition and subtraction are coordinatewise.
The proof is `Matrix.mulVec_sub`, $M(x - r) = Mx - Mr$, followed by additive normalisation.

Source: Pratyush Mishra, Ryan Lehmkuhl, Akshayaram Srinivasan, Wenting Zheng, and
Raluca Ada Popa, “Delphi: A Cryptographic Inference Service for Neural Networks,”
29th USENIX Security Symposium (2020), §4.2.2, p. 2510; Figure 5, step 1, p. 2511. -/
theorem preprocessed_linear_layer_reconstruction {R : Type*} [Ring R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (x r s : Fin n → R) :
    (M.mulVec r - s) + (M.mulVec (x - r) + s) = M.mulVec x := by
  rw [Matrix.mulVec_sub]
  abel

end Cslib.Crypto.Protocols.SecretSharing
