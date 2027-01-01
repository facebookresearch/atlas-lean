# Poisson approximation for local sequence matches

Let $(A_i)$ and $(B_j)$ be two independent sequences of independent letters, with respective laws $\mu$ and $\nu$ on a common finite alphabet. Write $p=\Pr(A_1=B_1)\in(0,1)$ and fix a quality $a\in(p,1]$. A pair of equal-length windows has quality at least $a$ if at least the fraction $a$ of the aligned letters agree; only contiguous windows and aligned comparisons are allowed.

Let $H(a,p)=a\log(a/p)+(1-a)\log((1-a)/(1-p))$, with the second term zero at $a=1$. For positions $i,j$ let $V_{ij}=V(i,j,s,t)$ indicate at least $s$ matches between the length-$t$ window $A_i\cdots A_{i+t-1}$ of the first sequence and the window $B_j\cdots B_{j+t-1}$ of the second (AGW (24); the $i$-window lies in $A$, the $j$-window in $B$). Let $\theta(a;\mu,\nu)$ be the directional rate of Arratia–Gordon–Waterman (1990), (29), (32) and Lemma 4: with $G(a;\mu,\nu)$ the large-deviation rate of a second quality-$a$ window pair that reuses the sequence of law $\mu$ and draws fresh letters from the sequence of law $\nu$, given a first such pair,

$$\theta(a;\mu,\nu)=\frac{G(a;\mu,\nu)}{H(a,p)}=\lim_{t\to\infty,\,s/t\to a}\frac{\log E(V_{0t}\mid V_{00}=1)}{\log E(V_{00})},$$

the limit of that ratio. This is the relative decay rate for a second high-quality match when only the sequence of law $\nu$ receives fresh letters. The rate $\theta(a;\nu,\mu)$ interchanges the two laws. (In the printed source the numbered (32) labels this $V_{0t}$ ratio $\theta(a;\nu,\mu)$ and pairs $\theta(a;\nu,\mu)$ with $G(a;\mu,\nu)$; this page follows the orientation of Lemma 4 and Theorems 3–4, in which $\theta(a;\mu,\nu)$ is the rate for the pairs that reuse the $\mu$-sequence, namely the $V_{0t}$ ratio above.)

- **Longest window.** Suppose $m,n\to\infty$ with $\log n/\log(mn)\to\rho$ and $1-\theta(a;\nu,\mu)<\rho<\theta(a;\mu,\nu)$. Let $M^a_{m,n}$ be the longest quality-$a$ window pair in the first $m$ and $n$ letters (zero if none exists), and let $R^a_{mn}$ be the longest contiguous window containing at least the fraction $a$ of heads among the first $mn$ independent tosses of a $p$-coin, taking the length to be zero if none qualifies. Then $d_{\rm TV}(\mathcal L(M^a_{m,n}),\mathcal L(R^a_{mn}))$ tends to zero faster than a negative power of $mn$.
- **Fixed window.** Let $Z_1,Z_2,\dots$ be independent $p$-coins, let $1\le t<\min(m,n)$ be an integer with $s=at$ an integer, and suppose the ratio $\rho=\log n/\log(mn)$ satisfies $\theta(a;\mu,\nu)>\rho>1-\theta(a;\nu,\mu)$. Let $N(m,n;t)$ be the largest match count over pairs of length-$t$ windows in the two words, let $S(L,t)$ be the maximum number of heads in a length-$t$ window starting at one of the first $L$ positions of the $p$-coin sequence, and let $I(a)$ be the doubly-adjacent large-deviation rate of Arratia–Gordon–Waterman, defined in (25) by $I(a)=\lim_{t\to\infty}-\tfrac{1}{2t}\log E(V_{00}V_{01})$ with $s=\lfloor at\rfloor$ (equivalently the Legendre transform of the free energy in (26)–(28)). Its normalization carries the factor $\tfrac{1}{2t}$; the per-pair bound of Lemma 3 is $E(X_\alpha X_\beta)\le e^{-2tI(a)}$, with decay exponent the rate $2I(a)$, and $2I(a)>H(a,p)$. Then

$$|\Pr(N(m,n;t)<s)-\Pr(S((m-t)(n-t),t)<s)| < (4t^2+5t(m+n)+7t+1)\,\Pr(Z_1+\cdots+Z_t\ge s)+4t^2mn\,e^{-2tI(a)}+2tmn^2e^{-t(1+\theta(a;\mu,\nu))H(a,p)}+2tnm^2e^{-t(1+\theta(a;\nu,\mu))H(a,p)}.$$

## Depends on

- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Total variation distance between finite measures](../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Probability of no occurrence](abs-prob-w-eq-zero-sub-exp-le.md)

## Proof sketch

With $V_{ij}$ indicating at least $s$ matches in the length-$t$ diagonal window at $(i,j)$ and $Y_{ij}$ exactly $s$ (as in (24)), consecutive successes on a diagonal can overlap heavily. The proof applies Chen–Stein to the cluster-start indicators $X_{ij}=Y_{ij}\prod_{l=1}^{t}(1-Y_{i-l,j-l})$, which exclude preceding $Y$ hits on the same diagonal. The neighbourhood consists of start pairs close in either coordinate, giving $b_3=0$. For $b_2$, one-sided overlaps are controlled by the displayed relative rate and its version with the laws exchanged; when $tH(a,p)/\log(mn)\to1$ and $\log n/\log(mn)$ tends to a limit strictly between $1-\theta(a;\nu,\mu)$ and $\theta(a;\mu,\nu)$, as in the Expansion, the one-sided error terms decay. Doubly overlapping windows require the separate bound of Lemma 3. After accounting for boundary windows, the Poisson zero-count comparison is made with the corresponding cluster count for the independent-coin model. The longest-window argument uses the analogous indicators for windows of length between $t$ and $2t$ and sums the threshold errors.

## Expansion

Separate the one-sided and two-sided overlapping-window estimates, the cluster-start and boundary comparison, and the passage from fixed windows to the longest high-quality window. Keep $\mu$ and $\nu$ distinct in the two one-sided estimates. The directional rate has the closed form $\theta(a;\mu,\nu)=\big(\sup_{u\ge0}(2au-\log(qe^{2u}+2(p-q)e^u+1-2p+q))-H(a,p)\big)/H(a,p)$, where $q=\Pr(A=B=B')$ for an independent letter $A$ of law $\mu$ and two letters $B,B'$ of law $\nu$; this follows by optimizing the moment-generating function of the paired matches (Arratia–Gordon–Waterman, §6.2, (29), (31), (32), and the proof of Lemma 4, p. 561). In the limiting regime $tH(a,p)/\log(mn)\to1$ with $\log n/\log(mn)$ converging to a limit $\rho$ strictly between $1-\theta(a;\nu,\mu)$ and $\theta(a;\mu,\nu)$, the fixed-window bound tends to zero faster than a negative power of $mn$.

## Sources

- R. Arratia, L. Gordon and M. S. Waterman, *The Erdős–Rényi Law in Distribution, for Coin Tossing and Sequence Matching*, Ann. Statist. **18** (1990), 539–570, §6.1–6.3, Lemmas 3–4, (32), and Theorems 3–4, pp. 558–564. The rare-event scaling $tH(a,p)/\log(mn)\to1$ applies to the limiting consequence in Expansion, not to the finite estimate (Theorem 3). <https://doi.org/10.1214/aos/1176347615> ([author-hosted copy](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-093.pdf)).
