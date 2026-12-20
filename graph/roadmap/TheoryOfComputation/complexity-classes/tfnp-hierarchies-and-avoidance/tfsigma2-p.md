# The total search class TFΣ₂P

A relation $R$ on pairs of bitstrings belongs to
$\mathrm{TF}\Sigma_2\mathrm{P}$ if there are a polynomial $p$ with natural coefficients and a
polynomial-time Boolean test $V$ on triples of bitstrings satisfying both conditions:

* For each $x$, some $y$ of length at most $p(|x|)$ satisfies $R(x,y)$.
* For all $x,y$, without a length restriction on $y$, $R(x,y)$ holds exactly when $V(x,y,z)$
  accepts every string $z$ of length exactly $p(|x|)$. At length zero this tests the empty string.

Time is measured on the canonical encoding of the triple $(x,(y,z))$.

## Sources

- [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2, Definition 1, p. 7)](<https://arxiv.org/abs/2106.00875v3>).
