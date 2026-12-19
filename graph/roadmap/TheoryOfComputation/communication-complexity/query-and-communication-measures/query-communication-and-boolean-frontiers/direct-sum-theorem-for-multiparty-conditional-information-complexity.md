# Direct-sum theorem for multiparty conditional information complexity

Let $B$ be a set, $n, k \ge 1$, $g : \{0, 1\}^n \to \{0, 1\}$, let $h$ be a promise problem on a set $K_h \subseteq B^k$ of legal inputs ($K_h = B^k$ for a total $h$), and let $f$ be a promise problem on $K_f \subseteq (B^n)^k$ that is a $g$-$h$-direct sum ([Direct-sum decompositions and collapsing distributions](direct-sum-decompositions-and-collapsing-distributions.md)). Let $\mathbf{X} \in K_h$ and $D$ be random variables such that the distribution of $\mathbf{X}$ is collapsing for $g$ and $h$ and $D$ partitions $\mathbf{X}$, and suppose that every input whose columns lie in the support of $\mathbf{X}$, except for one column in $K_h$, is in $K_f$. Let $\mathbf{Y} = (\mathbf{Y}_1, \dots, \mathbf{Y}_k) \in (B^n)^k$ and $\mathbf{E} \in \operatorname{support}(D)^n$ be random variables, and write $Y_i^j$ and $E^j$ for the $j$-th coordinates of $\mathbf{Y}_i$ and $\mathbf{E}$. If the random variables $V_j = ((Y_1^j, \dots, Y_k^j), E^j)$, $j = 1, \dots, n$, are independent and each has the distribution of $(\mathbf{X}, D)$, then

$$\mathrm{IC}_\varepsilon(f; \mathbf{Y} \mid \mathbf{E}) \ge n \cdot \mathrm{IC}_\varepsilon(h; \mathbf{X} \mid D),$$

where $\mathrm{IC}_\varepsilon$ is the [conditional $\varepsilon$-error information complexity](conditional-information-cost-of-a-multiparty-protocol.md) in the number-in-hand model, over protocols with error at most $\varepsilon$ on the legal inputs.

## Depends on

- [Conditional information cost of a multiparty protocol](conditional-information-cost-of-a-multiparty-protocol.md)
- [Direct-sum decompositions and collapsing distributions](direct-sum-decompositions-and-collapsing-distributions.md)

## Sources

- A. Gronemeier, "Asymptotically optimal lower bounds on the NIH-multi-party information complexity of the AND-function and disjointness", *Proceedings of STACS 2009*, LIPIcs 3, pp. 505–516, 2009, <https://doi.org/10.4230/LIPIcs.STACS.2009.1846>: Theorem 2.8, stated for total $f$ and $h$ and credited there to Bar-Yossef, Jayram, Kumar and Sivakumar; Section 2.4 applies it to set disjointness with a distribution that "honors the unique intersection promise".
- Z. Bar-Yossef, T. S. Jayram, R. Kumar and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, <https://doi.org/10.1016/j.jcss.2003.11.006>: Lemma 5.1 (information cost decomposition), Lemma 5.5 (reduction lemma) and Theorem 5.6 (direct sum theorem), proved for two parties and for legal inputs $\mathcal{L}^n$ that are legal coordinatewise; the reduction lemma embeds a legal input of $h$ in one coordinate among support points, which is where the legality hypothesis above enters. Section 7 applies the same paradigm to $t$ parties, and its footnote 3 says of the stronger promise of multiparty disjointness, "this can be handled via a simple modification to the direct sum paradigm and will not be described here".
