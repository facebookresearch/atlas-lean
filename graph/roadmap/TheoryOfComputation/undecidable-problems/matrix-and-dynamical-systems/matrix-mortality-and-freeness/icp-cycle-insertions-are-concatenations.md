# Cycle insertions in a solution are concatenations of cycles

Let $W$ be the [Bell–Potapov encoding](identity-correspondence-encoding.md) of a restricted instance $P$ that has no solution. If a solution of $W$ has the form $LQR$, where $L$, $Q$ and $R$ are nonempty products of elements of $W$ and $Q$ is a cycle, then $Q$ is not inserted inside another cycle, and $LQR$ is a concatenation of cycles each of which starts with the same element (Lemma 10 of the source); in the source's proof these cycles all begin with the same border letter.

## Depends on

- [Bell–Potapov encoding of a restricted Post correspondence instance](identity-correspondence-encoding.md)

## Proof depends on

- [No cycle of the encoding of an unsolvable instance is the identity](icp-cycles-of-unsolvable-instances.md)

## Proof sketch

From $LQR = (\varepsilon, \varepsilon)$ also $QRL = (\varepsilon, \varepsilon)$. Write $Q$ with initial border letter $x_i$ and final border letter $x_i^{-1}$, and let $x_k$ be the initial border letter of $L$. By [No cycle of the encoding of an unsolvable instance is the identity](icp-cycles-of-unsolvable-instances.md) the pair inside the border letters of $Q$ is not $(\varepsilon, \varepsilon)$, so $Q$ can only be cancelled by $RL$, which is therefore a concatenation of cycles starting with $x_i$, and $QRL$ is a concatenation of cycles. Splitting $Q = Q_1 Q_2$ at its border letters $x_k^{-1} x_k$ rewrites $LQR$ as $(L Q_1)(Q_2 R)$, a concatenation of cycles starting with $x_k$.

## Sources

- P. C. Bell and I. Potapov, "On the undecidability of the identity correspondence problem and its applications for word and matrix semigroups", *International Journal of Foundations of Computer Science* 21(6):963–978, 2010, doi:10.1142/S0129054110007660; read in arXiv:0902.1975v3, <https://arxiv.org/abs/0902.1975v3>: Section 2, Lemma 10 with its proof.
