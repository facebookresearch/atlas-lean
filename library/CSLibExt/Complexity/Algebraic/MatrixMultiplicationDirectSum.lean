/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.FiniteTensor

/-!
# Direct sums of matrix multiplication tensors

Over any field, a finite family of matrix products with natural-number dimensions need not
have a common shape. Flattening each pair of matrix indices lets `tensorDirectSum` assemble
the blocks in order, including the empty family.
-/

@[expose] public section

namespace Cslib.Complexity.Algebraic.AsymptoticSpectrum

open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

universe u

/-- **Direct sum of matrix multiplication tensors.** For a field $F$, a natural number $p$
and three families of natural numbers $n_i,m_i,k_i$ indexed by $0 \le i < p$, form the block
direct sum of the tensors for multiplying $n_i \times m_i$ by $m_i \times k_i$ matrices over
$F$. Each block uses row-major coordinates in the three factors of dimensions $n_i m_i$,
$m_i k_i$ and $k_i n_i$, respectively. Mixed blocks have coefficient zero. The empty sum
has all three dimensions zero. -/
noncomputable def matrixMultiplicationDirectSum (F : Type u) [inst : Field F] {p : ℕ}
    (n m k : Fin p → ℕ) : FiniteTensor F :=
  let block (i : Fin p) : FiniteTensor F :=
    ⟨n i * m i, m i * k i, k i * n i,
      (trilinearTensorCoefficients F _ _ _).symm fun a b c ↦
        matrixMultiplicationTensor F (n i) (m i) (k i)
          (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) (finProdFinEquiv.symm c)⟩
  (List.ofFn block).foldr tensorDirectSum (diagonalTensor F 0)

end Cslib.Complexity.Algebraic.AsymptoticSpectrum
