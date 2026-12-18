# Wyner–Ziv asymptotic optimality of sliding-window Lempel–Ziv

For a stationary ergodic source the logarithm of the waiting time until the current block recurs, divided by the block length, converges to the entropy rate; hence sliding-window Lempel–Ziv compression is asymptotically optimal.

**Theorem (Wyner–Ziv, 1989).** Let $X = (X_k)_{k \in \mathbb{Z}}$ be a stationary ergodic process on a finite alphabet with entropy rate $H$ (bits per symbol). For $n \ge 1$ let $N_n = \min\{t \ge 1 : X_{-t+1}^{-t+n} = X_1^n\}$ be the recurrence (waiting) time of the block $X_1^n$ in the past, which is finite almost surely. Then

$$
\frac{1}{n}\log_2 N_n \longrightarrow H \quad \text{in probability as } n \to \infty .
$$

(Almost sure convergence was proved later by Ornstein and Weiss; it is not part of this statement.) Wyner and Ziv deduce that the sliding-window Lempel–Ziv algorithm (LZ77), which encodes each new phrase by a pointer into the previous $n_w$ symbols, is asymptotically optimal: its compression ratio converges in probability to $H$ when the window length $n_w$ tends to infinity, in the order of limits specified in the paper (the phrase-length and window-length limits are related through the recurrence-time asymptotics).

## Expansion

The upper bound $\limsup (1/n)\log N_n \le H$ uses Kac's lemma: for a typical block $x_1^n$ of probability about $2^{-nH}$, the expected return time is the reciprocal of its probability, and Markov's inequality controls the waiting time. The lower bound uses that if $N_n$ were much smaller than $2^{nH}$ for a non-negligible set of blocks, the blocks could be encoded by pointers into the recent past with fewer than $nH$ bits, contradicting the asymptotic equipartition property. The coding corollary bounds the LZ77 phrase lengths by the recurrence-time asymptotics.

Key unstated prerequisites needed before this node is ready for formalization:

- Kac's recurrence lemma for stationary ergodic processes.
- The Shannon–McMillan–Breiman theorem (asymptotic equipartition for stationary ergodic sources).
- The LZ77 sliding-window parsing and its pointer encoding.

## Depends on

- [Information in successive observations](../../../../Dynamics/ergodic-theory/entropy-of-factors-and-processes/information-in-orbit-names.md)
- [Size $z$ of the greedy LZ77 factorization](../../../../ComputerScience/string-algorithms/string-attractors-and-repetitiveness-measures/lz77-factorization-size.md)

## Proof depends on

- [Information in successive observations](../../../../Dynamics/ergodic-theory/entropy-of-factors-and-processes/information-in-orbit-names.md)
- [Size $z$ of the greedy LZ77 factorization](../../../../ComputerScience/string-algorithms/string-attractors-and-repetitiveness-measures/lz77-factorization-size.md)
- [Kolmogorov–Sinai entropy](../../../../Dynamics/ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Sources

- A. D. Wyner and J. Ziv, "Some asymptotic properties of the entropy of a stationary ergodic data source with applications to data compression", *IEEE Transactions on Information Theory* 35(6) (1989), 1250–1258, [doi:10.1109/18.45281](https://doi.org/10.1109/18.45281) (main theorems on recurrence times and their coding corollary).
