# Trace distance as optimal equal-prior discrimination bias

Let $\rho$ and $\sigma$ be density operators (positive semidefinite operators of trace one) on a nonzero finite-dimensional complex Hilbert space, and let $I$ be its identity operator. An effect is an operator $E$ for which both $E$ and $I-E$ are positive semidefinite, denoted $0\le E\le I$. If either state is prepared with probability $1/2$, the binary measurement with effects $E$ and $I-E$ has success probability $p(E)=\tfrac12\operatorname{Tr}(E\rho)+\tfrac12\operatorname{Tr}((I-E)\sigma)$ when the outcomes are labeled $\rho$ and $\sigma$, respectively. Then

$$
T(\rho,\sigma)
=\max_{P=P^*=P^2}\operatorname{Tr}(P(\rho-\sigma))
=\max_{0\le E\le I}\operatorname{Tr}(E(\rho-\sigma))
=\max_{0\le E\le I}\bigl(2p(E)-1\bigr).
$$

The first maximum ranges over all orthogonal projections on the same space, including $0$ and $I$.

## Depends on

- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on

- [Operator norm bound for a weighted sum of positive operators](positive-operator-sum-norm-bound.md)

## Sources

- J. Watrous, The Theory of Quantum Information, Cambridge University Press (2018), January 2018 author copy, Theorem 3.4 at prior probability 1/2, Eqs. (3.11) and (3.14)–(3.20), pp. 128–129. https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf
