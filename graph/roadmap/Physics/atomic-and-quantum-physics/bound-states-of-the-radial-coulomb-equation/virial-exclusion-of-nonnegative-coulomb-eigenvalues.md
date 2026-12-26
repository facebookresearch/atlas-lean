# Virial theorem exclusion of nonnegative Coulomb eigenvalues

Let $H = H_0 + V$ on $L^2(\mathbb{R}^n)$ where $H_0 = -\Delta$ is the free Schrödinger operator and $V$ is symmetric, relatively bounded with respect to $H_0$, and homogeneous of degree $-1$ under the unitary dilation group $U(s)\psi(x) = e^{-ns/2}\psi(e^{-s}x)$, meaning $U(-s) V U(s) = e^{-s} V$ for every $s \in \mathbb{R}$. Then every normalized eigenfunction $\psi$ of $H$ with eigenvalue $\lambda \in \mathbb{R}$ satisfies

$$
\lambda = -\langle \psi, H_0 \psi \rangle = \frac{1}{2} \langle \psi, V \psi \rangle.
$$

In particular, every eigenvalue $\lambda$ of $H$ is strictly negative.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

None.

## Expansion

- Prove that the dilation group $U(s)\psi(x) = e^{-ns/2}\psi(e^{-s}x)$ conjugates $H$ to $H(s) = U(-s) H U(s) = e^{-2s} H_0 + e^{-s} V$ with domain $D(H(s)) = D(H)$ for every $s \in \mathbb{R}$ (Teschl, 2014, Section 10.2, p. 259, (10.8)–(10.10)).
- Prove that for an eigenfunction $\psi \in D(H)$ with $H\psi = \lambda\psi$, $\langle \psi, [U(s), H]\psi \rangle = 0$ for every $s \in \mathbb{R}$ (Teschl, 2014, Section 10.2, p. 259, (10.11)).
- Prove that $\lim_{s \to 0} s^{-1} \langle \psi, [U(s), H]\psi \rangle = -\langle \psi, (2 H_0 + V)\psi \rangle$ (Teschl, 2014, Section 10.2, p. 259, (10.12)).
- Prove that $\langle \psi, H_0 \psi \rangle > 0$ for every nonzero $\psi \in D(H_0)$ (used without proof in Teschl, 2014, Section 10.2, p. 259, Theorem 10.4).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=271), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §10.2, p. 259, Theorem 10.4, (10.8)–(10.13).
