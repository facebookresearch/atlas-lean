/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode

/-! # The average-radius generalized Singleton property -/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode

/-- **List-decoding MDS code of order $L$.** For a linear code $C$ of length $n$ and dimension
$k$ over a field $F$, say that $C$ is $\mathrm{LD}$-$\mathrm{MDS}(L)$ if for each centre
$y\in F^n$ and each choice of $L+1$ distinct codewords the sum of their Hamming distances
from $y$ exceeds $L(n-k)$. The property concerns the sum, not the maximum of those distances.

Source: J. Brakensiek, S. Gopi and V. Makam, [*Generic Reed–Solomon Codes Achieve List-decoding
Capacity*](https://arxiv.org/pdf/2206.05256v4), version of August 28, 2024, Definitions 1.2 and
1.9, following Roth. -/
def IsListDecodingMDS {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (L : ℕ) : Prop :=
  ∀ (y : Fin n → F) (c : Fin (L + 1) ↪ C),
    L * (n - Module.finrank F C) < ∑ j, hammingDist (c j).val y

/-- **List-decoding MDS through order $L$.** A linear code over a field $F$ is
$\mathrm{LD}$-$\mathrm{MDS}(\le L)$ when it satisfies the average-radius generalized Singleton
condition at each positive order up to $L$.

Source: J. Brakensiek, S. Gopi and V. Makam, [*Generic Reed–Solomon Codes Achieve List-decoding
Capacity*](https://arxiv.org/pdf/2206.05256v4), version of August 28, 2024, Definition 1.9. -/
def IsListDecodingMDSUpTo {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (L : ℕ) : Prop :=
  ∀ l, 1 ≤ l → l ≤ L → C.IsListDecodingMDS l

/-- **Ordinary list-decoding consequence.** If a linear code of length $n$ and dimension $k$
over a field $F$ is $\mathrm{LD}$-$\mathrm{MDS}(L)$, then among any $L+1$ distinct codewords at
least one lies outside the closed ball of radius $L(n-k)/(L+1)$ about any specified centre.

Source: J. Brakensiek, S. Gopi and V. Makam, [*Generic Reed–Solomon Codes Achieve List-decoding
Capacity*](https://arxiv.org/pdf/2206.05256v4), version of August 28, 2024, after Definition
1.2. -/
theorem exists_outside_ball_of_isListDecodingMDS {F : Type*} [Field F] [DecidableEq F] {n L : ℕ}
    {C : LinearCode F (Fin n)} (h : C.IsListDecodingMDS L) (y : Fin n → F) (c : Fin (L + 1) ↪ C) :
    ∃ j, L * (n - Module.finrank F C) < (L + 1) * hammingDist (c j).val y := by
  classical
  by_contra! hle
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hle j
  rw [← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact (not_lt_of_ge hs) (Nat.mul_lt_mul_of_pos_left (h y c) (Nat.succ_pos L))

end Cslib.CodingTheory.LinearCode
