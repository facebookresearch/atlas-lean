# Almost sure asymptotic freeness of randomly rotated deterministic matrices

A deterministic matrix and a Haar-unitary conjugate of another deterministic matrix are almost surely asymptotically free when each deterministic matrix sequence is uniformly bounded in operator norm and converges in distribution on its own.

Write $\operatorname{tr}_N = N^{-1} \operatorname{Tr}$. For each $N \ge 1$, let $A_N$ and $B_N$ be deterministic $N \times N$ complex matrices, and let $U_N$ be a random matrix distributed according to the normalized [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) of the unitary group $U(N)$. Assume both deterministic sequences are uniformly bounded in operator norm and that $A_N$ converges in distribution to an element $a$, and $B_N$ to an element $b$, of noncommutative probability spaces (unital complex algebras with a linear functional taking the value $1$ at the unit): $\operatorname{tr}_N(A_N^n)$ converges to the value at $a^n$, and $\operatorname{tr}_N(B_N^n)$ to the value at $b^n$, for every $n \ge 1$. No convergence of mixed moments of $A_N$ and $B_N$ is assumed. Then $(A_N, U_N B_N U_N^*)$ converges in distribution to $(a, b)$, where $a$ and $b$ are elements of one noncommutative probability space with the distributions above whose unital subalgebras are [freely independent](../is-freely-independent.md), both with respect to $\mathbb{E} \circ \operatorname{tr}_N$ and almost surely with respect to $\operatorname{tr}_N$. In particular $A_N$ and $U_N B_N U_N^*$ are almost surely asymptotically free.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Free independence](../is-freely-independent.md)

## Proof depends on

- [Weingarten formula for Haar-distributed unitary matrices](weingarten-formula-haar-unitary.md)
- [Leading asymptotics of the unitary Weingarten function](unitary-weingarten-function-asymptotics.md)
- [Free independence](../is-freely-independent.md)

## Expansion

Mingo and Speicher (§4.3, p. 111) note that this does not follow from [almost sure asymptotic freeness of Haar-distributed unitary and deterministic matrices](almost-sure-asymptotic-freeness-haar-unitary.md) as stated, which needs the mixed moments of $A_N$ and $B_N$ to converge: in its proof, restricted to moments in which $U_N$ and $U_N^*$ alternate, the structure of the Weingarten formula keeps $A_N$ and $B_N$ from meeting in a mixed moment. They refer to A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, London Mathematical Society Lecture Note Series 335, Cambridge University Press (2006), Lecture 23, for a detailed proof. A good expansion links pages for that computation of the limit in expectation and for the estimate that turns it into almost sure convergence.

## Sources

- J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs 35, Springer (2017), [Springer](https://link.springer.com/book/10.1007/978-1-4939-6942-5), read in the authors' preprint version, Chapter 4, §4.3, Theorem 9 and the remarks after it, p. 111.
