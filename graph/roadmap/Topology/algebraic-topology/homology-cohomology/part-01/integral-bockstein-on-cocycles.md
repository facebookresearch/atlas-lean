# Computing the integral Bockstein at two on cocycles

Let $X$ be a topological space and $q\ge 0$ an integer. Write $C^*(X;A)$
for singular cochains with coefficients in an abelian group $A$, with
coboundary $d$ given by precomposition with the singular boundary. Take
$C^{-1}(X;A)=0$. Write $r$ for reduction of integral cochains modulo two
and $\mathbb F_2=\mathbb Z/2\mathbb Z$.

Let $u\in C^q(X;\mathbb F_2)$ satisfy $du=0$. There exists an integral
cochain $a$ with $ra=u$. For every such lift there is a unique integral
$(q+1)$-cochain $b$ with $2b=da$, and $db=0$. Its class $[b]$ is the
image of $[u]$ under the connecting homomorphism

$$
\beta_q:H^q(X;\mathbb F_2)\longrightarrow H^{q+1}(X;\mathbb Z)
$$

for $0\to\mathbb Z\xrightarrow{\times 2}\mathbb Z\xrightarrow{r}\mathbb F_2\to 0$.

More precisely, let $v\in C^{q-1}(X;\mathbb F_2)$ and let $a'$ be any
integral lift of $u+dv$. Write $2b'=da'$. For **every** integral lift $w$
of $v$ there is a unique integral $q$-cochain $c$ such that

$$
a'-a-dw=2c,\qquad b'-b=dc.
$$

This covers a change of lift alone by taking $v=w=0$.

## Depends on

- [Singular cohomology with coefficients](../singular-cohomology-coefficients.md)
- [Exactness of singular cochains at two](exactness-of-singular-cochains-at-two.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md), for the connecting map on representatives.

## Proof depends on

- [The singular boundary squares to zero](../singular-homology/singular-boundary-squared-zero.md)

## Expansion

Check the coefficient and sign conventions against the source. Treat the
change of representative and the identification with the connecting map
separately, including the zero cochain group in degree $-1$.

## Sources

- Arun Debray, *Characteristic Classes*, UT Austin summer minicourse notes,
  2020, §3.1, Example 3.2, p. 10, for the coefficient sequence.
- The cochain formula with its explicit change of lift is derived here.
