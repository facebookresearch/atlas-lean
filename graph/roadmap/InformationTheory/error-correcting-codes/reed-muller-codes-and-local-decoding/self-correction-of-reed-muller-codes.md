# Self-correction of Reed-Muller codes by interpolation along lines

Let $F$ be a field, let $m, d$ be natural numbers, and let $\nu_0, \dots, \nu_d$ be distinct nonzero elements of $F$, with Lagrange basis polynomials $\ell_0, \dots, \ell_d$ for these nodes. For a word $w : F^m \to F$ and $x, v \in F^m$, let $h_{x,v}$ be the Lagrange interpolant of the values $w(x + \nu_i v)$ at the nodes $\nu_i$; the *line decoder* outputs $h_{x,v}(0)$. Let $\mathrm{RM}(m, d)$ be the Reed–Muller code of evaluation tables on $F^m$ of polynomials of total degree at most $d$. Then:

1. $h_{x,v}$ has degree at most $d$ and satisfies $h_{x,v}(\nu_i) = w(x + \nu_i v)$ for every $i$, every polynomial of degree at most $d$ with these values equals $h_{x,v}$, and the decoder outputs $\sum_i \ell_i(0)\, w(x + \nu_i v)$;
2. every $p \in \mathrm{RM}(m, d)$ satisfies $p(x) = \sum_i \ell_i(0)\, p(x + \nu_i v)$ for all $x, v \in F^m$;
3. if $F$ is finite with $q$ elements and $d < q - 1$, then for every $p \in \mathrm{RM}(m, d)$ and every word $w$: each map $v \mapsto x + \nu_i v$ is a bijection of $F^m$; for every $x$, at most $(d + 1)$ times the number of points where $w$ and $p$ differ of the directions $v \in F^m$ make the decoder output a value other than $p(x)$; and if $w$ differs from $p$ on at most a $\delta$ fraction of the points of $F^m$, then for every $x$ the decoder outputs $p(x)$ for at least a $1 - (d + 1)\delta$ fraction of the directions $v \in F^m$.

Items 1, 2 and the counting bound of item 3 are refinements derived here; the sources state the final bound of item 3.

## Expansion

Statement prerequisites:

- [Minimum distance of q-ary Reed-Muller codes](minimum-distance-of-q-ary-reed-muller-codes.md)
- [Lagrange interpolant](../../../Analysis/approximation-theory/lagrange-interpolation/eval-interpolant.md)

## Sources

- S. Yekhanin, "Locally Decodable Codes", Foundations and Trends in Theoretical Computer Science 6(3), 2012, Section 2.2.1, Proposition 2.4 and its proof.
- S. Arora, B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
- V. Guruswami, A. Rudra, M. Sudan, "Essential Coding Theory", draft book, 2019.
