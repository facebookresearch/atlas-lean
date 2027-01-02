# A big Witt ring is the inverse limit of its finite truncations

**Lemma (Hesselholt, §1, proofs of Proposition 1.6 and Lemma 1.9).** Let $A$ be a commutative ring with identity and let $S$ be a divisor-closed set of positive integers. Write $\mathcal{F}(S)$ for the finite divisor-closed subsets of $S$, ordered by inclusion. For divisor-closed sets $U\subseteq T$, let $R_U^T:W_T(A)\to W_U(A)$ be the restriction map between the corresponding big Witt rings. The restrictions from $S$ induce a ring isomorphism

$$
W_S(A)\longrightarrow\varprojlim_{T\in\mathcal{F}(S)} W_T(A),\qquad x\longmapsto (R_T^S(x))_{T\in\mathcal{F}(S)}.
$$

The ring on the right consists of families $(x_T)_{T\in\mathcal{F}(S)}$ with $x_T\in W_T(A)$ and $R_U^T(x_T)=x_U$ whenever $U\subseteq T$, with ring operations taken componentwise. Every index of $S$ belongs to some finite divisor-closed subset of $S$.

## Depends on

- [The big Witt ring determined by its ghost polynomials](../binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)
- [Restriction of big Witt vectors to fewer indices](restriction.md)

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), no. 1, 135–207, DOI `10.1007/s11511-015-0124-y`. Locators in [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3): §1, final paragraph of the proof of Proposition 1.6, p. 10; opening of the proof of Lemma 1.9, p. 11.
