/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.QuantumInformation.Finite.QuantumFourierTransform

@[expose] public section

namespace WantedExt.QuantumInformation.QuantumFourierTransformProductWanted

open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
open scoped BigOperators

/-- **Product form of the quantum Fourier transform on a basis state.**
The hypothesis $n>0$ ensures that the register has at least one qubit. For $0\le k<2^n$,
write $k_1,\ldots,k_n$ for the bits of $k$, most significant first, and let
$\theta_\ell=\sum_{r=1}^{\ell} k_{n-\ell+r}2^{-r}$. Then
$A_{2^n}\lvert k\rangle=\bigotimes_{\ell=1}^{n}
\frac{1}{\sqrt{2}}\bigl(\lvert0\rangle+e^{2\pi i\theta_\ell}\lvert1\rangle\bigr)$.
The factors are ordered from the most significant output qubit to the least significant:
at an output string $y_1\cdots y_n$, factor $\ell$ contributes its coefficient at $y_\ell$.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §4.5. -/
theorem_wanted qftMatrix_mulVec_basis_eq_prod (n : ℕ) (_hn : 0 < n) (k : Fin (2 ^ n)) :
    Matrix.mulVec (qftMatrix (2 ^ n)) (Pi.single k (1 : ℂ)) =
      fun y : Fin (2 ^ n) =>
        ∏ j : Fin n,
          let suffix : ℝ :=
            ∑ r : Fin (j.val + 1),
              if k.val.testBit (j.val - r.val) then ((2 : ℝ) ^ (r.val + 1))⁻¹ else 0
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (if y.val.testBit (n - (j.val + 1)) then
               Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (suffix : ℂ))
             else 1)

end WantedExt.QuantumInformation.QuantumFourierTransformProductWanted
