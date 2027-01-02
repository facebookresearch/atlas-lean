# Feller chain minima and first ladder heights

Let $(S_j)_{j\ge0}$ be a real random walk starting at $S_0=0$, with independent, identically distributed increments of atomless common law. Assume that almost surely $\limsup_{j\to\infty}S_j=+\infty$ and $\liminf_{j\to\infty}S_j=-\infty$. Let $S^\uparrow,S^\downarrow$ be its upward and downward Feller chains and define the strict ascending and weak descending first ladder epochs by

$$
\tau^+=\inf\{j\ge1:S_j>0\},\qquad \tau^{-0}=\inf\{j\ge1:S_j\le0\},
$$

where the indices are integers and $\inf\varnothing=\infty$. Both epochs are almost surely finite by oscillation. The minima

$$
A=\min_{j\ge1}S_j^\uparrow,\qquad B=\min_{j\ge1}(-S_j^\downarrow)
$$

are almost surely attained at finite indices and are finite and strictly positive. The variables $A$ and $B$ are independent, $A$ has the law of $S_{\tau^+}$, and $B$ has the law of $-S_{\tau^{-0}}$. These are marginal identifications; they do not assert that both ladder heights taken from the original walk are independent.

## Proof sketch

Oscillation supplies infinitely many selected increments on each side, and transience of the two chains after reflecting the downward one ensures the minima are attained. The last indices of those minima are the first future minimum index of the upward chain and the first future maximum index of the downward chain. The ladder-segment identities give the marginal laws at these indices. The two minima are measurable functions of separate independent chains. Finally, no positive-time position of the original walk equals zero with positive probability, so the weak descending ladder height is strictly negative almost surely.

## Depends on

- [Feller chains from sign-selected increments](feller-chains-from-sign-selected-increments.md)
- [Ladder epochs, ladder heights, and first-passage survival time](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md)
- [Independence of random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Feller chains from sign-selected increments](feller-chains-from-sign-selected-increments.md) — the chain segments ending at the last post-start extremum.
- [Ladder epochs and ladder heights](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md) — the corresponding first strict ascending and weak descending ladder pairs.
- [Independence of random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md) — independence is preserved under separate measurable maps.

## Sources

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, [arXiv:2007.13991v2](https://arxiv.org/pdf/2007.13991v2), authors' version: Theorem 1.3, p. 3, for independence; Lemma 2.2(ii), p. 7, for transience; §2, Eq. (2.5), p. 8, and Proposition 2.3, Eqs. (2.7)–(2.8), p. 9, for the extremum indices and their ladder laws; and §3.3, Eqs. (3.9)–(3.10), p. 12, for the first-segment specialization.
