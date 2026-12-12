# Poisson approximation for uniform k-way coincidences

Let $X_1,\ldots,X_n$ be the first $n$ terms of an i.i.d. sequence uniform on a set of size $d\ge 1$. Fix $2\le k\le n$. Let $W$ count the unordered $k$-element sets of indices on which all the samples agree. Thus a value seen $r$ times contributes $\binom{r}{k}$, not just one, and $\lambda=\mathbb E W=\binom{n}{k}d^{1-k}$. Use the convention $\binom{u}{v}=0$ for $v>u$. Define

$$B_1=\binom{n}{k}\left(\binom{n}{k}-\binom{n-k}{k}\right)d^{2-2k},\qquad B_2=\binom{n}{k}\sum_{j=1}^{k-1}\binom{k}{j}\binom{n-k}{k-j} d^{1-2k+j}.$$

For $Z\sim\operatorname{Poisson}(\lambda)$, write $\|\mathcal L(W)-\mathcal L(Z)\|$ for the source's total variation norm, equal to twice the total variation distance $d_{\rm TV}(P,Q)=\sup_A|P(A)-Q(A)|$. Then

$$\|\mathcal L(W)-\mathcal L(Z)\|\le 2(B_1+B_2)\frac{1-e^{-\lambda}}{\lambda}.$$

The source separately gives the single-event estimate, which is not doubled:

$$|\Pr(W=0)-e^{-\lambda}|\le (B_1+B_2)\frac{1-e^{-\lambda}}{\lambda}.$$

## Depends on

- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Poisson law as a probability measure](../poisson-limit-theorem/poisson-prob-measure.md)
- [Total variation distance between finite measures](../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Poisson approximation for the number of occurrences](tv-dist-law-wto-nat-poisson-le.md)

## Proof sketch

For each $k$-set $S$ let $I_S$ indicate coincidence on $S$, and take its neighbourhood to be the $k$-sets meeting $S$. The indicators outside this neighbourhood together depend only on sample indices outside $S$, so $b_3=0$. Each $I_S$ has mean $d^{1-k}$. The number of $k$-sets meeting $S$ is $\binom{n}{k}-\binom{n-k}{k}$; this gives $b_1=B_1$, with the diagonal included. For $S\ne T$ with $|S\cap T|=j>0$, both coincidences occur exactly when all $2k-j$ samples in $S\cup T$ agree. There are $\binom{k}{j}\binom{n-k}{k-j}$ such $T$ for each $S$, so $b_2=B_2$ by the ordered-pair convention. Apply the scalar Chen–Stein bound (Theorem 1) in the source's norm. The zero-event error is one event in the supremum defining total variation, so it is not doubled.

## Expansion

Formalize the $k$-set indicators, count their overlapping neighbours, and apply the scalar approximation with vanishing outside-neighbourhood dependence. In the event-supremum convention the norm bound reads $d_{\rm TV}(\mathcal L(W),\mathcal L(Z))\le (B_1+B_2)(1-e^{-\lambda})/\lambda$, half of the norm bound above.

## Sources

- R. Arratia, L. Goldstein and L. Gordon, *Poisson Approximation and the Chen–Stein Method*, Statistical Science **5** (1990), 403–434, Theorem 1, p. 406, and §4.1, pp. 407–409 (birthday coincidences and the overlapping-set neighbourhood). <https://doi.org/10.1214/ss/1177012015> ([author-hosted copy](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/pacs.pdf)).
