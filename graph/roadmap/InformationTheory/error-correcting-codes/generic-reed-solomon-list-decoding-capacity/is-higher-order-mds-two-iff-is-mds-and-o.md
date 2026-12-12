# $\mathrm{MDS}(2)$ is MDS, and $\mathrm{MDS}(\ell)$ is monotone in $\ell$

Let $F$ be a
field and $G \in F^{k \times n}$ the generator matrix of a linear $[n, k]$ code $C$, that is, a
matrix of rank $k$ whose rows span $C$ (here $k = 0$ is allowed). Then

* $G$ is $\mathrm{MDS}(2)$ if and only if $C$ is MDS, that is, $C$ corrects every pattern of
  $n - k$ erasures;
* in particular, if $C$ is nonzero, $G$ is $\mathrm{MDS}(2)$ if and only if the minimum
  distance of $C$ attains the Singleton bound: $d(C) = n - \dim C + 1$;
* for all positive integers $\ell' \le \ell$, if $G$ is $\mathrm{MDS}(\ell)$ then $G$ is
  $\mathrm{MDS}(\ell')$.

The hypothesis that $G$ has full row rank $k$ makes $G$ a generator matrix of an $[n, k]$ code,
as in the source. The Singleton form is restricted to nonzero codes because the zero code has
infinite minimum distance.

## Sources

- J. Brakensiek, S. Gopi, V. Makam, "Lower bounds for maximally recoverable tensor codes and higher order MDS codes", IEEE Trans. Inform. Theory 68(11) (2022), arXiv:2107.10822; and "Generic Reed-Solomon codes achieve list-decoding capacity", STOC 2023, arXiv:2206.05256.
