/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Probability.PMF

/-!
# Two-message protocols and input-private evaluation

* `TwoMessageProtocol`: a receiver with input `x` and random coins `r` sends one message, a
  sender holding a key `k` answers it deterministically, and the receiver computes its output
  from `x`, `r` and the answer.
* `TwoMessageProtocol.IsInputPrivateEvaluation P F`: the receiver outputs `F k x` for every
  value of its coins in the support of their distribution, and the law of its message is the
  same for every input `x`. The sender sees only its key and that message, so this is perfect
  correctness together with perfect privacy of the receiver's input.

`IsInputPrivateEvaluation` is not the notion of an oblivious pseudorandom function. It asks
nothing about what the receiver learns about the key and nothing of `F`: a protocol in which the
sender sends its key satisfies it for every `F`. RFC 9497 also asks that the client learn nothing
about the key and that `F` be pseudorandom (Abstract, Sections 1 and 7.1). Protocols with more
messages, or with a randomized sender, are outside `TwoMessageProtocol`.

## References

* A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups", RFC 9497, Internet Research Task Force, December 2023,
  Sections 1, 3 and 7.1.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols

/-- **Two-message protocol.** A two-message protocol between a receiver and a sender consists of
a probability distribution on a set $R$ of receiver coins and three maps. The receiver, with
input $x \in X$ and coins $r \in R$, sends the message $\mathrm{request}(x, r) \in M$. The sender,
holding a key $k \in K$, answers a message $m \in M$ with $\mathrm{reply}(k, m) \in N$. On the
answer $n \in N$, the receiver outputs $\mathrm{output}(x, r, n) \in Y$. So, on input $x$, key
$k$ and coins $r$, the receiver outputs
$\mathrm{output}(x, r, \mathrm{reply}(k, \mathrm{request}(x, r)))$.

Source: derived here, after the two-message OPRF protocol of A. Davidson, A. Faz-Hernandez,
N. Sullivan and C. A. Wood, "Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups",
RFC 9497, Internet Research Task Force, December 2023, Sections 3 and 3.3, in which the client
sends one message and the server sends one answer. The distribution of the receiver's coins and
the deterministic answer map of the sender are the modelling choice made here. -/
structure TwoMessageProtocol (K X Y R M N : Type*) where
  /-- The distribution of the receiver's coins. -/
  coins : PMF R
  /-- The receiver's message on its input and coins. -/
  request : X → R → M
  /-- The sender's answer, with its key, to a message. -/
  reply : K → M → N
  /-- The receiver's output on its input, its coins and the sender's answer. -/
  output : X → R → N → Y

/-- **Input-private evaluation.** A two-message protocol $P$, with receiver inputs $x \in X$,
keys $k \in K$ and coin distribution $\mu$ on $R$, is an input-private evaluation of a keyed
function $F$, which maps a key $k \in K$ and an input $x \in X$ to $F(k, x) \in Y$, when both of
the following hold.

* For every $x \in X$, every $k \in K$ and every $r$ in the support of $\mu$,
  $\mathrm{output}(x, r, \mathrm{reply}(k, \mathrm{request}(x, r))) = F(k, x)$.
* For all $x, x' \in X$, the law of $\mathrm{request}(x, r)$ for $r$ drawn from $\mu$ equals
  the law of $\mathrm{request}(x', r)$ for $r$ drawn from $\mu$.

So the receiver outputs $F(k, x)$ with probability one, and the receiver's message, which is all
the sender sees besides its key, has a law that does not depend on $x$.

This is not the notion of an oblivious pseudorandom function. It asks nothing about what the
receiver learns about $k$, and nothing of $F$: the protocol in which the sender sends $k$ and the
receiver outputs $F(k, x)$ satisfies it for every $F$. RFC 9497 also asks that the client learn
nothing about the key and that $F$ be pseudorandom (Abstract, Sections 1 and 7.1).

Source: A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom
Functions (OPRFs) Using Prime-Order Groups", RFC 9497, Internet Research Task Force, December
2023, Section 3 (in the OPRF mode, the client obtains the PRF output and the server gains no
information) and Section 7.1 (input secrecy that holds unconditionally: even a server with
unlimited computing power gains no information about the client's input $x$). The perfect,
two-message reading of these two properties given here, correctness with probability one and a
law of the receiver's message that does not depend on its input, is derived here. -/
structure TwoMessageProtocol.IsInputPrivateEvaluation {K X Y R M N : Type*}
    (P : TwoMessageProtocol K X Y R M N) (F : K → X → Y) : Prop where
  /-- The receiver outputs $F(k, x)$ for every input $x$, every key $k$ and every value of the
  coins in the support of their distribution. -/
  correct : ∀ (x : X) (k : K), ∀ r ∈ P.coins.support,
    P.output x r (P.reply k (P.request x r)) = F k x
  /-- The law of the receiver's message is the same for all inputs. -/
  inputPrivate : ∀ x x' : X, P.coins.map (P.request x) = P.coins.map (P.request x')

end Cslib.Crypto.Protocols
