/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# Ideal oblivious transfer with a block choice

The ideal one-out-of-`2 ^ w` transfer of bits, `idealBlockChoiceOT w`, is a deterministic two-party
functionality. The sender's input is a table of `2 ^ w` bits, indexed by `Fin (2 ^ w)`, and the
receiver's input is an index into it, the value of an unsigned `w`-bit block. A functionality is
modelled as the map from the two inputs to the pair (sender's output, receiver's output). A party
that receives nothing has an output in `Unit`.

This is the ideal transfer only. No protocol, message or security definition appears here.

## References

* Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi
  and Rahul Sharma, *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020,
  [§2.2.2 and §3.1](https://arxiv.org/html/2010.06457v1) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.PPML

/-- **Ideal oblivious transfer with a block choice.** For a positive integer $w$, put
$I_w = \{0, \dots, 2^w - 1\}$, the type `Fin (2 ^ w)`. The ideal one-out-of-$2^w$ bit oblivious
transfer has two parties. The sender supplies a bit vector $(b_k)_{k \in I_w}$, with
$b_k \in \{0, 1\}$ for each $k$. The receiver privately supplies a choice $c \in I_w$, the value of
an unsigned $w$-bit block. The functionality maps these two inputs to the pair of the sender's
output, the only element of `Unit`, and the receiver's output $b_c$. So the receiver gets exactly
the selected bit, and the sender gets no output and in particular nothing that depends on $c$. This
defines the ideal transfer, not a protocol implementing it.

The definition accepts every natural $w$. For $w = 0$, which is outside the intended range,
$I_0 = \{0\}$ and the receiver gets the only bit $b_0$.

Source: Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem
Rastogi and Rahul Sharma, *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020,
[§2.2.2](https://arxiv.org/html/2010.06457v1), definition of one-out-of-many oblivious transfer,
here with $2^w$ one-bit messages, and §3.1, Algorithm 1, lines 4 and 11–12, for choices that are
blocks (not read; unverified). -/
def idealBlockChoiceOT (w : ℕ) (b : Fin (2 ^ w) → Bool) (c : Fin (2 ^ w)) : Unit × Bool :=
  ((), b c)

end Cslib.Crypto.PPML
