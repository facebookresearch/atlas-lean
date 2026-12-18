# Verschiebung shifts and scales the ghost components

Let $A$ be a commutative ring with identity, let $S$ be a possibly empty set of positive integers closed under taking positive divisors, and let $n$ be a positive integer. Set $S/n=\{d\geq 1:nd\in S\}$. For $a\in W_{S/n}(A)$, form $b\in W_S(A)$ by setting $b_m=a_{m/n}$ when $n$ divides $m$ and $b_m=0$ otherwise. Write $w_{T,k}$ for the ghost component at $k\in T$ of a big Witt vector indexed by $T$. Then for each $m\in S$,

$$
w_{S,m}(b)=\begin{cases}
 n\,w_{S/n,m/n}(a), & n\mid m,\\
 0, & n\nmid m.
\end{cases}
$$

Here the factor $n$ denotes repeated addition in $A$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The big Witt ring determined by its ghost polynomials](../binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)

## Proof depends on

None.

## Sources

- Lars Hesselholt, The big de Rham–Witt complex, Acta Mathematica 214 (2015), 135–207, doi:10.1007/s11511-015-0124-y, arXiv:1006.3125v3, §1, proof of Lemma 1.3, p. 8.
