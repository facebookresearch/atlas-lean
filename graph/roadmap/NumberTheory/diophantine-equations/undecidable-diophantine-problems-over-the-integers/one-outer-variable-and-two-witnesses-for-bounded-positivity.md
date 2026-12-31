# One outer variable and two final witnesses for bounded polynomial positivity

Let $B\in\mathbb Z[b,c]$ and $W\in\mathbb Z[b,c,f]$ be such that $W(b,c,f)\ge0$ for all integers $b,c$ and every integer $f$ with $f<0$ or $f>B(b,c)$, and such that $W(b,c,f)>0$ if moreover $b,c\ge0$. From the coefficients of $B$ and $W$ one can compute polynomials $U\in\mathbb Z[u]$ and $h\in\mathbb Z[u,x,y,z]$ such that $U(u)\ge0$ for all $u\in\mathbb N=\{0,1,\ldots\}$ and the following two sentences are equivalent.

1. $\exists b,c\in\mathbb N\ \ \forall f\in\mathbb N:\ f\le B(b,c)\ \Longrightarrow\ W(b,c,f)>0$.
2. $\exists u\in\mathbb N\ \ \forall x\in\mathbb N\cap[0,U(u)]\ \ \exists y,z\in\mathbb N:\ h(u,x,y,z)=0$.

One can take the following polynomials. Let $K\in\mathbb Z[u]$ have nonnegative coefficients, $K(0)\ge1$, and $K(u)>B(b,c)$ for all $u\in\mathbb N$ and all integers $b,c$ with $|b|,|c|\le(u+1)^2$. Let

$$
b=u-\tfrac12y(y+1),\quad c=y-b,\quad f=x-yK(u),\quad \alpha=(f+1)(K(u)-f),
$$

$$
U=(u+1)K(u)-1,\qquad h=2^e\bigl(\alpha\,(1-(b+1)(c+1))-1-z\bigr)\bigl(\alpha\,W(b,c,f)-1-z\bigr),
$$

with $e$ so large that $h$ has integer coefficients.

## Depends on

- [Bounded-universal Diophantine inputs over the natural numbers](bounded-universal-diophantine-inputs.md)

## Proof depends on

None.

## Expansion

Look for an encoding with these quantifiers in the literature on representations of enumerable sets with few quantifiers, and compare it with this one.

## Sources

- Yu. V. Matiyasevich, *Arithmetical representations of enumerable sets with a small number of quantifiers*, Zap. Nauchn. Sem. LOMI 32 (1972), 77–84 (not read; unverified); [English translation](https://doi.org/10.1007/BF01084081), J. Soviet Math. 6 (1976), no. 4, 410–416 (not read; unverified): background, for representations with few quantifiers.
- The statement in this form and its proof are derived here.
