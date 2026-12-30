# Athreya–Karlin embedding at successive splits

Consider the [generalized Pólya urn](generalized-polya-urn.md) with fixed nonzero start, uniform draws and nonnegative integer additions of finite second moment. Suppose its mean addition matrix $A$ is irreducible and has Perron root $\lambda_1>0$, the spectral radius of $A$.

There exists an associated [branching process](urn-branching-process.md) for all $t\ge 0$, with independent mean-one exponential lifetimes and type-$i$ offspring law $e_i+\xi_i$. Its successive split times $\tau_n$ are almost surely finite and tend to infinity. With $\tau_0=0$, the entire sequence of post-split populations has the urn law:

$$
\bigl(X(\tau_n)\bigr)_{n\ge 0}\ \stackrel{\mathrm{law}}{=}\ (U_n)_{n\ge 0}.
$$

In this realization of the urn, $U_n=X(\tau_n)$ for every $n$, including draws that leave the counts unchanged.

## Depends on

- [Generalized Pólya urn with random additions](generalized-polya-urn.md)
- [Urn branching process with a split counter](urn-branching-process.md)

## Proof depends on

- [Competing exponential clocks](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md)
- [Jump-and-holding-time construction of a minimal CTMC](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Non-explosion criteria on a countable state space](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/non-explosion-criteria-and-kolmogorov-equations.md)

## Sources

- S. Janson, [*Functional limit theorems for multitype branching processes and generalized Pólya urns*](https://www2.math.uu.se/~svantejs/papers/sj154_2.pdf), Stochastic Processes and their Applications 110 (2004), 177–245, author's revision of 11 November 2003, §1, pp. 1–3 (non-explosion and equality in law with unit activities), §2, pp. 4–5 (irreducible case), Lemma 3.14, p. 15 (hitting times), and §11, proof of Theorem 3.21, pp. 60–61 (realization by counting splits).
- Historical reference [8] in Janson, p. 66: K. B. Athreya and S. Karlin, *Embedding of urn schemes into continuous time Markov branching processes and related limit theorems*, Annals of Mathematical Statistics 39 (1968), 1801–1817 (not read; unverified).
