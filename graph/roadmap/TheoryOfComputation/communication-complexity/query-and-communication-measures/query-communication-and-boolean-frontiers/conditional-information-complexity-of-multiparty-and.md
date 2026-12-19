# Conditional information complexity of the $k$-party AND

Let $k \ge 1$ and let $\mathrm{AND}_k : \{0, 1\}^k \to \{0, 1\}$ be the conjunction of $k$ bits, one bit per player in the [number-in-hand model](number-in-hand-blackboard-protocols.md). Let $\mathbf{Z} = (Z_1, \dots, Z_k) \in \{0, 1\}^k$ and $D \in \{1, \dots, k\}$ be random variables such that $D$ is uniformly distributed and, for every $i$, given $D = i$ one has $Z_j = 0$ for all $j \ne i$ and $Z_i$ uniform on $\{0, 1\}$. Let $\varepsilon$ be a constant with

$$\varepsilon < \frac{3}{10} \Bigl(1 - \sqrt{\tfrac{1}{2} \log_2 \tfrac{4}{3}}\Bigr).$$

Then there is a constant $c(\varepsilon) > 0$, depending only on $\varepsilon$, such that the [conditional $\varepsilon$-error information complexity](conditional-information-cost-of-a-multiparty-protocol.md) of $\mathrm{AND}_k$ as a promise problem on the legal inputs $0^k$, $e_1, \dots, e_k$ and $1^k$ ($e_i$ having its single $1$ in position $i$), over protocols with error at most $\varepsilon$ on these inputs, satisfies

$$\mathrm{IC}_\varepsilon(\mathrm{AND}_k; \mathbf{Z} \mid D) \ge \frac{c(\varepsilon)}{k}.$$

## Remarks

The source's claims beyond the statement above. Gronemeier writes: "It is easy to see that icost($P$; $\mathbf{Z}|D$) $= 1/k$ for a trivial deterministic protocol $P$ for AND$_k$ where each player in turn writes his input to the blackboard until the first 0 is written. Therefore our lower bound is optimal." (Section 3), and proves, as Corollary 3.17: "For every randomized $k$-player zero-error protocol with input $\mathbf{Z}$ and transcript $M(\mathbf{Z})$ the conditional information cost satisfies $I(M(\mathbf{Z}) : \mathbf{Z}|D) \ge 1/(2k)$." (Section 3.3).

## Depends on

- [Number-in-hand blackboard protocols](number-in-hand-blackboard-protocols.md)
- [Conditional information cost of a multiparty protocol](conditional-information-cost-of-a-multiparty-protocol.md)

## Sources

- A. Gronemeier, "Asymptotically optimal lower bounds on the NIH-multi-party information complexity of the AND-function and disjointness", *Proceedings of STACS 2009*, LIPIcs 3, pp. 505–516, 2009, <https://doi.org/10.4230/LIPIcs.STACS.2009.1846>: Definition 3.1 and Theorem 3.2, proved in Sections 3.1 and 3.2. Gronemeier states Theorem 3.2 for protocols with error at most $\varepsilon$ on every input (Definition 3.3); his proof uses the error bound only at the inputs $0^k$ and $1^k$ (Lemma 3.14), the other lemmas using only the rectangle property of protocols (Observation 3.4), as the reduction of Section 2.4 to the unique intersection promise requires.
