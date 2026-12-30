# Pair symmetry from the two skew symmetries and the first Bianchi identity

Let $K$ be a field of characteristic different from $2$, let $V$ be a vector space over $K$, and let $T:V^4\to K$ be $4$-linear with

1. $T(a,b,c,d)=-T(b,a,c,d)$,
2. $T(a,b,c,d)=-T(a,b,d,c)$,
3. $T(a,b,c,d)+T(a,c,d,b)+T(a,d,b,c)=0$

for all $a,b,c,d\in V$. Then $T(a,b,c,d)=T(c,d,a,b)$ for all $a,b,c,d\in V$. No inner product is assumed.

In the case $K=\mathbb R$ with an inner product on $V$, $T$ then satisfies the conditions of an [algebraic curvature tensor](is-algebraic-curvature-tensor.md): conditions 1 and 2 are its two skew symmetries, the conclusion is its pair symmetry, and its cyclic condition, on the first three slots, holds too. Indeed, after the pair exchange,

$$
T(x,y,z,w)+T(y,z,x,w)+T(z,x,y,w)=-\bigl(T(w,x,y,z)+T(w,y,z,x)+T(w,z,x,y)\bigr),
$$

which is minus condition 3 with the fourth vector $w$ fixed in the first slot.

## Depends on

- [Algebraic curvature tensors](is-algebraic-curvature-tensor.md)

## Proof depends on

- [Algebraic curvature tensors](is-algebraic-curvature-tensor.md), for the comparison in the real case; the proof combines four instances of condition 3 and uses conditions 1 and 2 to compare the terms

## Expansion

Compare the statement with the symmetries of the Riemann tensor in a textbook on Riemannian geometry and give the place.

## Sources

- J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176, Springer, 2018, Chapter 7 (not read; unverified): background, for the symmetries of the curvature tensor.
- The proof is derived here.
