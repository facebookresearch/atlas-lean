# Poisson approximation for local sequence matches

Let $(A_i)$ and $(B_j)$ be two independent sequences of independent letters, with respective laws $\mu$ and $\nu$ on a common finite alphabet. Write $p=\Pr(A_1=B_1)\in(0,1)$ and fix a quality $a\in(p,1]$. A pair of equal-length windows has quality at least $a$ if at least the fraction $a$ of the aligned letters agree; only contiguous windows and aligned comparisons are allowed.

Let $H(a,p)=a\log(a/p)+(1-a)\log((1-a)/(1-p))$, with the second term zero at $a=1$. For two independent letters $B,B'$ of law $\nu$ and an independent letter $A$ of law $\mu$, put $q=\Pr(A=B=B')$. Define

$$\beta(a;\mu,\nu)=\frac{\displaystyle\sup_{u\ge0}\left(2au-\log\left(qe^{2u}+2(p-q)e^u+1-2p+q\right)\right)-H(a,p)}{H(a,p)}.$$

This is the relative decay rate for a second high-quality match when only the second window receives fresh letters. The rate $\beta(a;\nu,\mu)$ interchanges which sequence receives fresh letters.

Suppose $m,n\to\infty$ with $\log n/\log(mn)\to\rho$ and

$$1-\beta(a;\nu,\mu)<\rho<\beta(a;\mu,\nu).$$

- Let $M^a_{m,n}$ be the longest quality-$a$ window pair in the first $m$ and $n$ letters (zero if none exists). Let $R^a_{mn}$ be the longest contiguous window containing at least the fraction $a$ of heads among the first $mn$ independent tosses of a $p$-coin. Then $d_{\rm TV}(\mathcal L(M^a_{m,n}),\mathcal L(R^a_{mn}))$ tends to zero faster than a negative power of $mn$.
- For the fixed-window comparison, let $t$ be an integer with $at$ integral and $t H(a,p)/\log(mn)\to 1$. Let $N(m,n;t)$ be the largest match count over pairs of length-$t$ windows in the two words, and let $S(L,t)$ be the maximum number of heads in a length-$t$ window starting at one of the first $L$ positions of the infinite $p$-coin sequence. Then $|\Pr(N(m,n;t)<at)-\Pr(S((m-t)(n-t),t)<at)|$ tends to zero faster than a negative power of $mn$.

## Depends on

- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Total variation distance between finite measures](../../convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Probability of no occurrence](abs-prob-w-eq-zero-sub-exp-le.md)

## Proof sketch

With $V_{ij}$ indicating a quality-$a$ match of length $t$ starting at $(i,j)$, consecutive successes on a diagonal can overlap heavily. The proof applies Chen–Stein to indicators that count only the starts of clusters, excluding preceding successes on the same diagonal. The neighbourhood consists of start pairs close in either coordinate, giving $b_3=0$. For $b_2$, one-sided overlaps are controlled by the displayed relative rate and its version with the laws exchanged; the strict balance condition makes the contributions decay. Doubly overlapping windows require the separate bound of Lemma 3. After accounting for boundary windows, the Poisson zero-count comparison is made with the corresponding cluster count for the independent-coin model. The longest-window argument uses the analogous indicators for windows of length between $t$ and $2t$ and sums the threshold errors.

## Expansion

Separate the one-sided and two-sided overlapping-window estimates, the cluster-start and boundary comparison, and the passage from fixed windows to the longest high-quality window. Keep $\mu$ and $\nu$ distinct in the two one-sided estimates.

## Sources

- R. Arratia, L. Gordon and M. S. Waterman, *The Erdős–Rényi Law in Distribution, for Coin Tossing and Sequence Matching*, Ann. Statist. **18** (1990), 539–570, §6.1–6.3, Lemmas 3–4, (32), and Theorems 3–4, pp. 558–564. The fixed-window assertion uses the rare-event scale indicated in §6.2–6.3. <https://doi.org/10.1214/aos/1176347615> ([author-hosted copy](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-093.pdf)).
