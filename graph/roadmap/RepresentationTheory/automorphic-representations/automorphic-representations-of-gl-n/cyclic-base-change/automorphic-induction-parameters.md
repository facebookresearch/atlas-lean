# Automorphic induction at unramified places in prime degree

Let $E/F$ be a cyclic extension of number fields of prime degree $\ell$, and let $n\ge 1$.
Let $\pi_E$ and $\pi_F$ be automorphic representations of $\mathrm{GL}_n(\mathbb A_E)$ and
$\mathrm{GL}_{n\ell}(\mathbb A_F)$ respectively, with $\mathbb A_K$ the adeles of $K$. Write
$t_{\pi_K,u}$ for the diagonal Satake matrix at an unramified finite place $u$, up to permutation.
Fix a primitive $\ell$-th root of unity $\zeta$.

**Definition.** $\pi_F$ is automorphically induced from $\pi_E$ if, for almost every finite place
$v$ of $F$ unramified in $E$, the components at $v$ and all $w\mid v$ are unramified and

$$
t_{\pi_F,v}=
\begin{cases}
\displaystyle\bigoplus_{w\mid v}t_{\pi_E,w} & v\text{ split completely},\\
\displaystyle\bigoplus_{j=0}^{\ell-1}\zeta^j T & v\text{ inert},\quad T^\ell=t_{\pi_E,w}.
\end{cases}
$$

At an inert place $w$ is the unique place above $v$ and $T$ is any diagonal choice of roots.
In Weil group notation the parameter there is induced from $W_{E_w}$ to $W_{F_v}$; in the split
case it is the direct sum of the parameters over $w\mid v$ using $E_w\cong F_v$.

## Expansion

Separate the split and inert formulas (6.1)–(6.2) from the description by unramified Weil
representations in §6(i)–(ii).

## Depends on

- [Primes in Galois extensions of prime degree split, are inert, or ramify totally](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/ramification-in-extensions-of-number-fields/ncard-primes-over-ramification-idx-inert.md), for the two unramified splitting types
- [Tensor product theorem for automorphic representations](../../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the local factors
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for $t_{\pi_K,u}$
- [Weil groups of local fields and the archimedean local Langlands correspondence for GLₙ](../../../reductive-groups-over-local-fields/weil-groups-and-the-archimedean-local-langlands-correspondence.md), for unramified Weil representations and induction

## Proof depends on

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 3, §6, pp. 214–215, cases (i)–(ii)
  and Definition 6.1; the prime-degree formulas (6.1)–(6.2) in the proof of Theorem 6.2, pp. 215–216.
  This page takes only the prime-degree case over number fields.
