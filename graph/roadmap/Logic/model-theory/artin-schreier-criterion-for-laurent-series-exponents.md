# Artin–Schreier criterion for Laurent series exponents

**Lemma (Gitin, Proposition 8, p. 5).** Let $q=p^r$, where $p$ is prime and $r\ge 1$ is an integer, and let $K=\mathbb{F}_q((t))$. Write $v_t$ for the $t$-adic valuation and fix $\alpha\in K^{\times}$ with $v_t(\alpha)>0$. For positive integers $m,n$, write $n\mid_p m$ if $m=np^k$ for some integer $k\ge 0$. There is a positive integer $N$ depending on $\alpha$ such that, for all positive integers $m,n$,

$$
n\mid_p m \quad\Longleftrightarrow\quad m\ge n\ \text{and there exists }a\in K\text{ with }\alpha^{-mN}-\alpha^{-nN}=a^p-a.
$$

## Proof idea

Gitin writes $\alpha=\beta^{p^j}$ with $j\ge 0$ and $\beta$ not a $p$th power in $K$. If $p$ does not divide $v_t(\beta)$, Lemma 2 gives $N=1$. If $p$ divides $v_t(\beta)$, let $D$ be the least exponent of $\beta^{-1}$ with nonzero coefficient that is not divisible by $p$. Lemma 7 gives a test for $\beta$ by choosing $N>1+D/v_t(\beta)$ with $p\nmid N$. Proposition 8 then applies Remark 3 to pass back from $\beta$ to $\alpha$.

## Depends on

- [Laurent Series Local Field](../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/equal-characteristic-ffmodels/laurent-series-local-field.md)

## Proof depends on

- [Frobenius on Laurent series](../../RingTheory/formal-power-series/coeff-pow-exp-char.md)

## Sources

- Leo Gitin, *Undecidability of expansions of Laurent series fields by cyclic discrete subgroups*, arXiv:2408.13900v1 (2024), Proposition 8 (p. 5); Lemma 2 (pp. 2–3), Remark 3 (p. 3), Definition 5 (pp. 3–4), and Lemma 7 (pp. 4–5) for the proof. <https://arxiv.org/abs/2408.13900v1>
