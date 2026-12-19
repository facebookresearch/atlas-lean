# The relative promise gap for local Hamiltonians

Fix a local dimension $d$ and a locality bound $k$. An instance on $n$ particles specifies $m\ge 1$ Hermitian terms $H_1,\ldots,H_m$ on $(\mathbb C^d)^{\otimes n}$. Each term has operator norm at most one and acts as the identity outside at most $k$ particles: the input gives its support and its matrix on that support. The matrix entries and the real energy thresholds $a<b$ are specified with polynomially many bits in $n$.

Write $H=\sum_{i=1}^m H_i$ and let $E_0$ be its smallest eigenvalue. The promise is that either $E_0\le a$ (yes) or $E_0\ge b$ (no). The *absolute promise gap* is $\Gamma=b-a$; the *relative promise gap* is

$$
\gamma=\frac{b-a}{m}.
$$

In the usual local Hamiltonian problem the absolute gap is at least inverse polynomial in $n$. A constant relative gap instead requires $b-a\ge\varepsilon m$ for some fixed $\varepsilon>0$ independent of the instance. These are thresholds on the ground energy, not a gap between two eigenvalues of $H$.

## Depends on

- [Smallest eigenvalue of a Hermitian matrix](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/lambda-min.md)

## Proof depends on

None.

## Sources

- D. Aharonov, I. Arad and T. Vidick, [*The Quantum PCP Conjecture*](https://arxiv.org/abs/1309.7495v1) (2013), §1.1, Definition 1.1 and footnote 4 (inclusive thresholds); §1.2, Conjecture 1.3.
