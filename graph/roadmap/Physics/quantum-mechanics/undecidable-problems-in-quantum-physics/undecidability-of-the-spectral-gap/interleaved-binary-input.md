# Interleaved binary phase for a spin chain

Write $n\in\mathbb N$ in binary as $n_1\cdots n_m$ without leading zeros, using the single digit $0$ for zero. Pair each digit with a flag: $b_j=1$ for $1\le j<m$ and $b_m=0$. The phase parameter and length weight are

$$
\phi(n)=\sum_{j=1}^m (2n_j+b_j)4^{-j},\qquad \mu(n)=2^{-2m}.
$$

Use the terminating binary expansion $0.n_1 b_1\cdots n_m b_m$. The encoding length is $2m$, including the last flag, even when the fraction admits a shorter expansion.

## Depends on

None.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: Theorem 1, (2)–(3), pp. 2–3, §III.D, (4), p. 5, and §V.A, (9), p. 13.
