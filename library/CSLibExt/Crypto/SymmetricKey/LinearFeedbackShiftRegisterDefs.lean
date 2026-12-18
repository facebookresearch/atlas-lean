/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Logic.Function.Iterate
public import CSLibExt.Crypto.SymmetricKey.LinearFeedbackShiftRegister

@[expose] public section

namespace Cslib.Crypto.LFSR

/-- **Generator of a linear feedback shift register.** The generator maps a seed to its first
$\ell$ output bits. The register has $n \ge 1$ cells (the hypothesis `hn : 0 < n`) and any tap
set `taps : Finset (Fin n)`. A seed is any state `Fin n → Bool` of the register, the zero seed
included. Output bit `i`, for `i < ℓ`, is `output n hn taps seed i`: the bit at coordinate `0`,
taken before the shift at clock `i`, starting from `seed` at clock `0`. For $\ell = 0$ the output
is the empty sequence, the unique function on `Fin 0`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, §3.8, p. 75, which presents the linear feedback shift register as a
generator mapping a seed to its first $\ell$ output bits, for a nonzero seed and $\ell > n$;
allowing every seed and every $\ell$ is this definition's convention. -/
def generator (n : ℕ) (hn : 0 < n) (taps : Finset (Fin n)) (ℓ : ℕ)
    (seed : Fin n → Bool) : Fin ℓ → Bool :=
  fun i => output n hn taps seed i.val

end Cslib.Crypto.LFSR

end
