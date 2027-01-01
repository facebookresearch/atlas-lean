/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic

/-!
# The repeated inversion game

The inversion experiment `invertGame` gives the adversary one image of a uniform input. In the
repeated inversion game it receives the images of `t` independent uniform inputs, may adaptively
ask for any of the inputs to be revealed, and must then invert one image whose input it did not
ask for (Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(not read; unverified)).

* `repeatedInvertGame f n t m A`: the game at input length `n` with `t` instances and an adversary
  `A` with `m` uniform coins. The adversary is an adaptive oracle algorithm (`OracleComp`) whose
  queries are indices `i : Fin t`, answered by the input `x_i`, and whose output is an index and a
  candidate preimage.

The number of instances is an arbitrary natural number here; security statements take it
polynomial in the input length.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

/-- **The repeated inversion game.** Let `f` be a family of functions, `f n` mapping `n`-bit
strings to bit strings, and let `t` and `m` be natural numbers. The challenger draws inputs
$x_1, \dots, x_t \in \{0,1\}^n$ and adversary coins $\omega \in \{0,1\}^m$ independently and
uniformly, and gives the adversary the coins and the images $y_i = f_n(x_i)$ for all $i$; the
input length `n` is part of the adversary's type. The adversary is an adaptive oracle algorithm
that may ask, any number of times and depending on the answers so far, for any input $x_i$ to be
revealed, and finally outputs an index $j$ and a candidate $x' \in \{0,1\}^n$. The game outputs
`true` (the adversary wins) when $j$ was not revealed and $f_n(x') = y_j$. An output index that
was revealed loses.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
version 0.6, 2023 (not read; unverified). -/
noncomputable def repeatedInvertGame (f : (n : ℕ) → (Fin n → Bool) → List Bool) (n t m : ℕ)
    (A : (Fin m → Bool) → (Fin t → List Bool) →
      OracleComp (Fin t) (Fin n → Bool) (Fin t × (Fin n → Bool))) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype ((Fin t → Fin n → Bool) × (Fin m → Bool))).map
    fun p =>
      decide ((OracleComp.run p.1 (A p.2 fun i => f n (p.1 i))).1 ∉
          OracleComp.queries p.1 (A p.2 fun i => f n (p.1 i)) ∧
        f n (OracleComp.run p.1 (A p.2 fun i => f n (p.1 i))).2 =
          f n (p.1 (OracleComp.run p.1 (A p.2 fun i => f n (p.1 i))).1))

end Cslib.Crypto.Framework
