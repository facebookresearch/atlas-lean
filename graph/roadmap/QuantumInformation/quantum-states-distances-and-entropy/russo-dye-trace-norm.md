# Russo–Dye formula for the induced trace norm

Let $H$ and $K$ be nonzero finite-dimensional complex Hilbert spaces, and write $\mathcal L(H)$ and $\mathcal L(K)$ for the spaces of linear endomorphisms of $H$ and $K$. Let $\Phi:\mathcal L(H)\to\mathcal L(K)$ be a complex-linear map that sends positive semidefinite operators to positive semidefinite operators. Then

$$
\max_{A\in\mathcal L(H),\,\lVert A\rVert_1\le 1}\lVert\Phi(A)\rVert_1
=\max_{u\in H,\,\lVert u\rVert=1}\operatorname{Tr}\bigl(\Phi(uu^*)\bigr).
$$

Here $\lVert\cdot\rVert_1$ is the trace norm, $\lVert u\rVert$ is the Hilbert space norm, and $uu^*$ is the orthogonal projection onto the line spanned by the unit vector $u$.

## Depends on

- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on

- [Operator norm bound for a weighted sum of positive operators](positive-operator-sum-norm-bound.md)

## Sources

- J. Watrous, The Theory of Quantum Information, Cambridge University Press (2018), January 2018 author copy, Theorem 3.39, Eqs. (3.234)–(3.240), pp. 167–168. https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf
