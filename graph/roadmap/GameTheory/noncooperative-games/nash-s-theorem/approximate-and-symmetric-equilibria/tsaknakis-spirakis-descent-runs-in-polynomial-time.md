# The Tsaknakis–Spirakis descent phase runs in polynomial time

Let $n \ge 1$ and let $(R, C)$ be an $n \times n$ [explicit bimatrix game with rational payoffs](../../explicit-bimatrix.md) whose entries all lie in $[0, 1]$. For every rational $\delta > 0$, the [descent phase](tsaknakis-spirakis-descent-phase.md) for $\delta$, started at a pure profile $(e_i, e_j)$, computes an output in time bounded by a polynomial in $1/\delta$ and the [size](../../size-2.md) of $(R, C)$.

This is the source's Lemma 1, stated for real payoff matrices with entries in $[0, 1]$, a constant $\delta$ and an arbitrary initial profile, read here for rational payoffs and a pure initial profile. The source fixes no model of computation and does not say which optimal solutions of the linear programs the phase takes; it does not claim the bound for every choice of them.

## Remarks

The source's claims beyond the statement above. The source calls the output of the descent phase a $\delta$-stationary point: the directional derivative of the maximum regret there is at least $-\delta$, for the directional derivative defined by Tsaknakis and Spirakis (Lemma 1 and footnote 1, p. 5).

## Expansion

The source cites Tsaknakis and Spirakis (2008) for this lemma and gives no proof; the proof is in that paper, not read here. A good expansion adds pages for the steps of that proof.

## Depends on

- [Explicit bimatrix game with rational payoffs](../../explicit-bimatrix.md)
- [Size of an explicit bimatrix game](../../size-2.md)
- [Descent phase of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-descent-phase.md)

## Proof depends on

Dependencies not recorded.

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31 (not read; unverified); read in arXiv:2204.11525v2, <https://arxiv.org/abs/2204.11525v2>: §3, Lemma 1 with footnote 1 and the descent phase, p. 5; the source credits Lemma 1 to Tsaknakis and Spirakis.
- H. Tsaknakis and P. G. Spirakis, *An optimization approach for approximate Nash equilibria*, Internet Mathematics 5(4) (2008), 365–382, as credited by the source (not read; unverified). <https://doi.org/10.1080/15427951.2008.10129172>
