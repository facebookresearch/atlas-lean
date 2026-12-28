# Reversal identifies the finite-horizon workload law

Let $X_1,X_2,\ldots$ be independent identically distributed real random variables. Set $W_0=S_0=0$ and, for each integer $n\ge 1$, set $W_n=\max\{0,W_{n-1}+X_n\}$ and $S_n=\sum_{i=1}^n X_i$. Write $M_n=\max_{0\le k\le n}S_k$ and $M_\infty=\sup_{k\ge 0}S_k\in[0,+\infty]$, with integer indices. At every integer horizon $n\ge 0$,

$$
W_n=\max_{0\le j\le n}(S_n-S_{n-j})\quad\text{on each path},\qquad W_n\stackrel{\mathrm d}{=}M_n.
$$

Here $j=0$ contributes zero and $\stackrel{\mathrm d}{=}$ denotes equality in distribution. The forward maxima $M_n$ increase to $M_\infty$. In terms of the workload law, for every real threshold $x$, including atoms,

$$
\mathbb P(W_n\le x)\downarrow\mathbb P(M_\infty\le x)\qquad(n\to\infty).
$$

If $M_\infty$ is finite almost surely, the laws of $W_n$ converge weakly on $\mathbb R$ to its law. If $M_\infty=+\infty$ almost surely, mass escapes to $+\infty$: the limit at each finite threshold is zero, so there is no weak limit that is a probability law on $\mathbb R$.

In particular, suppose $X_i=U_i-V_i$, where all the $U_i,V_i$ are mutually independent finite nonnegative random variables, with one common law for the $U_i$ and one for the $V_i$. In this setting a probability limit law on $\mathbb R$ exists exactly when $\mathbb P(X_1=0)=1$ or $S_n\to-\infty$ almost surely. In the zero-input case the definitions give $W_n=M_n=M_\infty=0$ for all $n$ almost surely.

## Depends on

- [Lindley workload started from zero](empty-start-lindley-workload.md)
- [Running and all-time maxima of a walk](running-and-all-time-walk-maxima.md)

## Proof depends on

- [Lindley duality](../../random-walks/maximal-segment-score-of-a-random-sequence/lindley-eq-walk-max-reverse.md)
- [Forward and reversed walk maxima have the same law](forward-and-reversed-walk-maxima-have-the-same-law.md)
- [Finiteness of the walk supremum for service-minus-interarrival increments](finiteness-criterion-for-the-all-time-walk-maximum.md)

## Sources

- Onno Boxma, Offer Kella and Michel Mandjes, "On fluctuation-theoretic decompositions via Lindley-type recursions", [arXiv:2212.01811](https://arxiv.org/abs/2212.01811), §3 (15)–(16) and §5 (58) for the pathwise identity; §5 (60), first coordinate, for the finite-horizon law; §3, Remark 4 before (22), for the monotone limit of the forward maxima. The finite-threshold and escape statements express that limit in terms of distribution functions.
