# Bose enhancement for symmetrized products

For $n$ bosons in mutually orthogonal one-particle states, the probability that all are found in one common state is $n!$ times what the same product of one-particle probabilities gives for distinguishable particles, and adding one more boson multiplies it by $n+1$ times that boson's own probability.

**Theorem.** Let $\mathcal H$ be a complex inner product space, $n\ge1$, and let $\mathcal H^{\otimes n}$ with its product inner product and the permutation operators $P_\sigma$ be as on [the antisymmetrized-products page](antisymmetrized-products-and-the-exclusion-principle.md). Let

$$
\mathcal S_n=\frac1{n!}\sum_\sigma P_\sigma .
$$

Then $\mathcal S_n$ is an orthogonal projection, and for all $\psi_1,\dots,\psi_n\in\mathcal H$

$$
\|\mathcal S_n(\psi_1\otimes\cdots\otimes\psi_n)\|^2=\frac1{n!}\operatorname{perm}\big(\langle\psi_i,\psi_j\rangle\big)_{i,j=1}^n .
$$

If $\psi_1,\dots,\psi_n$ are orthonormal, $\Psi_n=\sqrt{n!}\,\mathcal S_n(\psi_1\otimes\cdots\otimes\psi_n)$ is a unit vector, and for every unit vector $e\in\mathcal H$

$$
|\langle e^{\otimes n},\Psi_n\rangle|^2=n!\prod_{i=1}^n|\langle e,\psi_i\rangle|^2,\qquad\text{while}\qquad|\langle e^{\otimes n},\psi_1\otimes\cdots\otimes\psi_n\rangle|^2=\prod_{i=1}^n|\langle e,\psi_i\rangle|^2 .
$$

If $\psi_1,\dots,\psi_{n+1}$ are orthonormal, then $|\langle e^{\otimes(n+1)},\Psi_{n+1}\rangle|^2=(n+1)\,|\langle e,\psi_{n+1}\rangle|^2\,|\langle e^{\otimes n},\Psi_n\rangle|^2$.

Feynman argues that the amplitude for $n$ bosons to end in the same state carries a factor $\sqrt{n!}$, so the probability is $n!$ times larger than for distinguishable particles, and that a boson enters a state already holding $n$ bosons with probability enhanced by $n+1$, the factor behind stimulated emission. In the exact statement the starting one-particle states must be orthonormal: the normalization of a symmetrized product of states that overlap involves the full permanent of their Gram matrix.

## Depends on

- [Antisymmetrized products and the exclusion principle](antisymmetrized-products-and-the-exclusion-principle.md)

## Proof depends on

- [Antisymmetrized products and the exclusion principle](antisymmetrized-products-and-the-exclusion-principle.md)

## Expansion

As for the antisymmetrizer, the $P_\sigma$ are unitary and form a representation of the symmetric group, so $\mathcal S_n^*=\mathcal S_n=\mathcal S_n^2$ and $\|\mathcal S_nx\|^2=\langle x,\mathcal S_nx\rangle=\frac1{n!}\sum_\sigma\prod_i\langle\psi_i,\psi_{\sigma^{-1}(i)}\rangle$, which is the permanent divided by $n!$. For an orthonormal family the Gram matrix is the identity, whose permanent is $1$. Since $\mathcal S_ne^{\otimes n}=e^{\otimes n}$, $\langle e^{\otimes n},\mathcal S_nx\rangle=\langle\mathcal S_ne^{\otimes n},x\rangle=\prod_i\langle e,\psi_i\rangle$, and the remaining identities are arithmetic.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 4-1 to 4-4 ([official online edition](https://www.feynmanlectures.caltech.edu/III_04.html#Ch4-S3)); the source derives the factors $n!$ and $n+1$ for bosons going into the same state and uses the latter for the emission and absorption of photons.
