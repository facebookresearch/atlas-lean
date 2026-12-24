# Product form of the quantum Fourier transform on a basis state

Let $n$ be a positive integer, let $N=2^n$, and let $k$ be an integer with $0\le k<N$. Write $k=k_1\cdots k_n$ in binary, where $k_j\in\{0,1\}$ for $1\le j\le n$ and $k_1$ is the most significant bit. Let $A_N$ be the [quantum Fourier transform matrix](qft-matrix.md), and let $\lvert k\rangle=\lvert k_1\cdots k_n\rangle$ be the corresponding computational basis state. For $1\le\ell\le n$, write $0.k_{n-\ell+1}\cdots k_n=\sum_{r=1}^{\ell}k_{n-\ell+r}2^{-r}$. Then

$$
A_N\lvert k\rangle
=
\bigotimes_{\ell=1}^{n}
\frac{1}{\sqrt{2}}
\left(\lvert0\rangle+e^{2\pi i\,0.k_{n-\ell+1}\cdots k_n}\lvert1\rangle\right),
$$

where the $\ell$-th tensor factor is the $\ell$-th output qubit counted from the most significant one.

## Depends on

- [Quantum Fourier transform matrix](qft-matrix.md)

## Proof depends on

- [Quantum Fourier transform matrix](qft-matrix.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §4.5. <https://arxiv.org/pdf/1907.09415v6>
