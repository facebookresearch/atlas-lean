# Le Cam's first lemma (general contiguity characterization)

For sequences of probability measures $(P_n)$ and $(Q_n)$ on $(\Omega_n, \mathcal{F}_n)$, $(Q_n)$ is contiguous with respect to $(P_n)$ if and only if every weak cluster point $V$ of $dQ_n/dP_n$ under $P_n$ satisfies $\mathbb{E}[V] = 1$, equivalently every weak cluster point $U$ of $dP_n/dQ_n$ under $Q_n$ satisfies $\mathbb{P}(U > 0) = 1$.

Let $(\Omega_n, \mathcal{F}_n)$ be measurable spaces and let $P_n, Q_n$ be probability measures on $(\Omega_n, \mathcal{F}_n)$ for each $n \ge 1$. Write $dQ_n/dP_n : \Omega_n \to [0, \infty)$ for the Radon–Nikodym derivative of the $P_n$-absolutely continuous part in the Lebesgue decomposition of $Q_n$ with respect to $P_n$, and symmetrically $dP_n/dQ_n$ for the $Q_n$-absolutely continuous part of $P_n$. Then the following four statements are equivalent:

1. $Q_n \lhd P_n$ (contiguity: $P_n(A_n) \to 0 \implies Q_n(A_n) \to 0$ for every sequence $A_n \in \mathcal{F}_n$).
2. Whenever $dP_n/dQ_n$ converges in distribution along a subsequence under $Q_n$ to a $[0, \infty)$-valued random variable $U$, $\mathbb{P}(U > 0) = 1$.
3. Whenever $dQ_n/dP_n$ converges in distribution along a subsequence under $P_n$ to a $[0, \infty)$-valued random variable $V$, $\mathbb{E}[V] = 1$.
4. For every sequence of measurable real random variables $T_n : \Omega_n \to \mathbb{R}$, $T_n \to 0$ in $P_n$-probability implies $T_n \to 0$ in $Q_n$-probability.

In particular, when $dQ_n/dP_n \xrightarrow{d} V$ under $P_n$ along the full sequence, $Q_n \lhd P_n$ holds if and only if $\mathbb{E}[V] = 1$.

## Proof

Let $L_n$ be the forward likelihood ratio under $P_n$ and $R_n$ the reverse ratio under $Q_n$. For a cutoff $K>0$, the bounded expectations $E_{P_n}[\min(L_n,K)]$ and $E_{Q_n}[\min(KR_n,1)]$ are equal. Each is the minimum of $K P_n(A)+Q_n(A^c)$ over measurable events $A$. To attain it from the forward ratio, take the region $L_n>K$ together with a $P_n$-null set carrying the singular part of $Q_n$. Omitting this last set would implicitly assume absolute continuity.

Contiguity is equivalent to the following uniform condition: for each $r<1$, some fixed cutoff gives a minimum greater than $r$ for all sufficiently large $n$. If this fails, choose larger and larger cutoffs and bad rows. The minimizing events then have $P_n$-probabilities tending to zero but their $Q_n$-probabilities stay away from zero on the selected rows. Conversely the minimum bounds $Q_n(A)$ from above by $K P_n(A)$ plus the shortfall of that minimum from one.

The likelihood ratios in each direction have expectation at most one. Markov's inequality gives tightness, so the bad rows have a further weakly convergent subsequence. Bounded continuous cutoffs pass to its limit. As the cutoff increases, the forward test increases to the identity, and the reverse test increases to the indicator of the positive half-line. Thus the same uniform condition says precisely that every forward limit has mean one or, equivalently, that every reverse limit is positive almost surely. Indicators give the converse from transfer of convergence in probability back to the event condition.

## Background

- [Le Cam's first lemma](../../contiguity-and-le-cam-s-lemmas/is-contiguous-with-density-exp.md): the locally asymptotically normal specialization with log-likelihood ratio converging to $N(-\sigma^2/2, \sigma^2)$.

## Expansion

Statement prerequisites:

- [Contiguity of sequences of measures](../../contiguity-and-le-cam-s-lemmas/is-contiguous.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Radon–Nikodym derivative as a ratio of densities](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-eq-div-rn-deriv-add.md)

Proof prerequisites:

- [Contiguity of sequences of measures](../../contiguity-and-le-cam-s-lemmas/is-contiguous.md)
- [Contiguity transfers convergence in probability](../../contiguity-and-le-cam-s-lemmas/tendsto-measure-abs-sub-ge.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Sources

- J. Duchi, [*Contiguity and Asymptotics*](https://web.stanford.edu/class/stats300b/Slides/13-contiguity.pdf), Stanford Stats 300b (2021), slides 13–7 and 13–8.

- L. Le Cam, "Locally asymptotically normal families of distributions", *University of California Publications in Statistics* 3 (1960), 37–98.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 6.4, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005, Theorem 12.3.1, [DOI:10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X).
