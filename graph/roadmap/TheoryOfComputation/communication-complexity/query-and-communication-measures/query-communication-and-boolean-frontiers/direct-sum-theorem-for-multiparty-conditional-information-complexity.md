# Direct-sum theorem for multiparty conditional information complexity

Let $B$ be a set, $n, k \ge 1$, and let $f : (B^n)^k \to \{0, 1\}$ be a $g$-$h$-direct sum for $g : \{0, 1\}^n \to \{0, 1\}$ and $h : B^k \to \{0, 1\}$ ([Direct-sum decompositions and collapsing distributions](direct-sum-decompositions-and-collapsing-distributions.md)). Let $\mathbf{X} \in B^k$ and $D$ be random variables such that the distribution of $\mathbf{X}$ is collapsing for $g$ and $h$ and $D$ partitions $\mathbf{X}$. Let $\mathbf{Y} = (\mathbf{Y}_1, \dots, \mathbf{Y}_k) \in (B^n)^k$ and $\mathbf{E} \in \operatorname{support}(D)^n$ be random variables, and write $Y_i^j$ and $E^j$ for the $j$-th coordinates of $\mathbf{Y}_i$ and $\mathbf{E}$. If the random variables $V_j = ((Y_1^j, \dots, Y_k^j), E^j)$, $j = 1, \dots, n$, are independent and each has the distribution of $(\mathbf{X}, D)$, then

$$\mathrm{IC}_\varepsilon(f; \mathbf{Y} \mid \mathbf{E}) \ge n \cdot \mathrm{IC}_\varepsilon(h; \mathbf{X} \mid D),$$

where $\mathrm{IC}_\varepsilon$ is the [conditional $\varepsilon$-error information complexity](conditional-information-cost-of-a-multiparty-protocol.md) in the number-in-hand model.

## Depends on

- [Conditional information cost of a multiparty protocol](conditional-information-cost-of-a-multiparty-protocol.md)
- [Direct-sum decompositions and collapsing distributions](direct-sum-decompositions-and-collapsing-distributions.md)

## Sources

- A. Gronemeier, "Asymptotically optimal lower bounds on the NIH-multi-party information complexity of the AND-function and disjointness", *Proceedings of STACS 2009*, LIPIcs 3, pp. 505–516, 2009, <https://doi.org/10.4230/LIPIcs.STACS.2009.1846>: Theorem 2.8, credited there to Bar-Yossef, Jayram, Kumar and Sivakumar.
- Z. Bar-Yossef, T. S. Jayram, R. Kumar and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, <https://doi.org/10.1016/j.jcss.2003.11.006>: Lemma 5.1 (information cost decomposition), Lemma 5.5 (reduction lemma) and Theorem 5.6 (direct sum theorem), proved for two parties; Section 7 applies the same direct-sum paradigm to $t$ parties.
