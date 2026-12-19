# A compatible variable extends a subset of a cluster

**Lemma (Cao–Li, §7, Lemma 7.3, arXiv v2, pp. 20–21).** Let $C$ be a cluster in a rank-$n$ cluster algebra with skew-symmetrizable exchange matrices, let $S\subseteq C$, and let $x$ be a cluster variable of the same algebra. For $s\in S$, write $d(s,x)$ for the coordinate at $s$ of the denominator vector of $x$ in a cluster containing $s$. If $d(s,x)\le 0$ for every $s\in S$, then some cluster contains $S\cup\{x\}$. The conclusion keeps the variables in $S$, not necessarily the other variables in $C$.

## Depends on

- [Cluster variables of a seed pattern](../cluster-variables.md), for clusters and their variables; Cao–Li, §2.1, Definitions 2.1–2.4 (v2, p. 4).
- [What a denominator coordinate tells us about two cluster variables](denominator-coordinate-trichotomy.md), for the independence of $d(s,x)$ from the reference cluster and the interpretation of $d(s,x)\le 0$; Cao–Li, §7, Definition 7.1 and Remark 7.2 (v2, p. 20).

## Proof depends on

- Cao–Li, §6.1, Proposition 6.1(i) (v2, p. 16), for reducing the cluster-containment question to principal coefficients based at the seed with cluster $C$.
- Cao–Li, §4.2, Definitions 4.4–4.5 and Theorem 4.8 (v2, pp. 10–11), for choosing a cluster by mutations outside the positions occupied by $S$ and matching the $g$-vector of $x$ on those mutation positions. A $g$-vector is the multidegree in the principal-coefficient grading (§2.1, v2, p. 5).
- Cao–Li, §2.1, Theorem 2.7(i) (v2, p. 5), for row sign-coherence. In the proof of Lemma 7.3 (v2, p. 20), for each $s\in S$ a cluster containing $s$ and $x$ supplies a row with a positive entry from $s$, so the entry for $x$ in that row is nonnegative.
- Cao–Li, §3, Theorem 3.2 (v2, p. 7), and §5, Proposition 5.4(i) (v2, pp. 14–15), for the comparison used at the end of the argument: cluster monomials with the same $g$-vector are equal, and equal cluster monomials have the same set of variables with positive exponents.

## Sources

- P. Cao and F. Li, [*The enough $g$-pairs property and denominator vectors of cluster algebras*](https://doi.org/10.1007/s00208-020-02033-1), *Mathematische Annalen* **377** (2020), nos. 3–4, 1547–1572. [arXiv:1803.05281v2](https://arxiv.org/pdf/1803.05281v2), §7, Lemma 7.3, pp. 20–21.
