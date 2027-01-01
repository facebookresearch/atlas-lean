# Existential undecidability for Laurent series fields with a named generator and subgroup

**Theorem (Gitin, Theorem 9, p. 5).** Let $q=p^r$, where $p$ is prime and $r\ge 1$ is an integer, and let $K=\mathbb{F}_q((t))$. Fix $\alpha\in K^{\times}$ with positive $t$-adic valuation. Expand the ring language by a constant for $\alpha$ and a unary predicate for the multiplicative subgroup $\alpha^{\mathbb{Z}}=\{\alpha^j:j\in\mathbb{Z}\}$. No algorithm decides which existential sentences of this expanded language are true in $(K,\alpha,\alpha^{\mathbb{Z}})$.

## Proof idea

Gitin uses the parameter-free existential ring definition of the valuation ring $\mathbb{F}_q[[t]]$, the ring of formal power series, to select the positive powers from the named subgroup: intersect it with the valuation ring and remove $1$. The Artin–Schreier criterion then supplies the test on exponents used to interpret $(\mathbb{N},0,1,+,\mid_p)$ by existential formulas, where $n\mid_p m$ means $m=np^k$ for some nonnegative integer $k$. The existential theory of this arithmetic structure is undecidable, as recalled in step (I) on p. 2.

## Depends on

- [Laurent Series Local Field](../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/equal-characteristic-ffmodels/laurent-series-local-field.md)

## Proof depends on

- [Artin–Schreier criterion for Laurent series exponents](artin-schreier-criterion-for-laurent-series-exponents.md)

## Sources

- Leo Gitin, *Undecidability of expansions of Laurent series fields by cyclic discrete subgroups*, arXiv:2408.13900v1 (2024), Theorem 9 and its proof (p. 5), and “Pheidas’ work,” step (I) (p. 2). <https://arxiv.org/abs/2408.13900v1>
