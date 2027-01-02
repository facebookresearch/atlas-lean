/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity

/-!
# Unary words and framed pairs of unary words

The words of zeros for natural numbers and the encoding of a pair of natural numbers with its first
entry framed, shared by the reductions that work on unary graph encodings.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop.UnaryFrame

open MetaMathlibExt BitstringEncoding

/-- **Unary word of zeros.** For a natural number $i$, the word $0^i$ consists of $i$ zero bits.
For $i = 0$ it is empty. -/
def unary (i : ℕ) : List Bool := List.replicate i false

/-- **Payload of a unary edge.** For a pair $(u,v)$ of natural numbers, the payload is
$\delta(0^u) 0^v$. Here $0^u$ and $0^v$ are strings of $u$ and $v$ zeros, juxtaposition denotes
concatenation, and framing a bit string $w$ as $\delta(w)$ prefixes each bit with $1$ and appends
one final $0$. Only the first endpoint is framed. -/
def edgePayload (e : ℕ × ℕ) : List Bool := delimit (unary e.1) ++ unary e.2

end Cslib.Complexity.PolynomialEncoding.FrameLoop.UnaryFrame
