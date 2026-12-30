# Terminal remainders for digit descent

For $\alpha\in\mathbb C$ put $R=\{P(\alpha):P\in\mathbb Z[X]\}$. Let $D\subseteq R$ be finite and let $H:R\to[0,\infty)$ have finite sublevel sets: for every $t\ge 0$, only finitely many $x\in R$ have $H(x)\le t$.

Suppose $c>0$ and for every $x\in R$ with $H(x)\ge c$ there exist $a\in D$ and $y\in R$ with $x=a+\alpha y$ and $H(y)<H(x)$. Then $T=\{y\in R:H(y)<c\}$ is finite and every $x\in R$ has a representation

$$
x=\sum_{j=0}^{m-1}a_j\alpha^j+\alpha^m t,\qquad a_j\in D,\quad t\in T,\quad m\ge 0.
$$

For $m=0$ the sum is empty. Thus $D\cup T$ is a single finite alphabet of elements of $R$.

## Depends on

- [Polynomial evaluation](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md)

## Expansion

Check how the simultaneous bounds and discreteness in the cited lemmas give a maximum with finite sublevel sets.

## Sources

Shigeki Akiyama, Jörg M. Thuswaldner and Toufik Zaïmi, *Characterisation of the numbers which satisfy the height reducing property*, Indagationes Mathematicae 26 (2015), 24–27, DOI 10.1016/j.indag.2014.03.003, arXiv:1402.1586v2, pp. 3–4, Lemmas 1–2, for the setting of the descent. The result is derived here.
