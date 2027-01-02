# Each Hasse–Schmidt coefficient has differential order at most its index

Let $k$ be a commutative ring with identity, let $A$ be a commutative $k$-algebra with identity, and let $D$ be a Hasse–Schmidt derivation of $A$ over $k$ of length $m$, where $m$ is a positive integer or $\infty$. For every nonnegative integer $n$ with $n\le m$, the map $D_n:A\to A$ is a $k$-linear differential operator of order at most $n$. At infinite length there is no upper restriction on $n$.

Here, for $a\in A$, let $M_a:A\to A$ be multiplication by $a$ and write $C_a(T)=T\circ M_a-M_a\circ T$ for the commutator of a $k$-linear endomorphism $T:A\to A$ with $M_a$. For a nonnegative integer $r$, order at most $r$ means that $(C_{a_r}\circ\cdots\circ C_{a_0})(T)$ is the zero map for every choice of $a_0,\ldots,a_r\in A$.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md), for the coefficient maps and the base algebra structure.
- [Linear map](../../../../../Algebra/modules/linear-map.md), for the endomorphisms in the commutator criterion.

## Proof depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md), for the product formula and the identity coefficient.
- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), for commutation of multiplication maps.

## Proof

At $n=0$, $D_0=\mathrm{id}_A$ commutes with every multiplication map. For $n>0$, apply the product identity to $ax$ with $a,x\in A$ and subtract $aD_n(x)$. As an identity of endomorphisms this gives

$$C_a(D_n)=\sum_{i=1}^n M_{D_i(a)}\circ D_{n-i}.$$

For all $b,c\in A$ and all $k$-linear endomorphisms $T$, commutation of $M_b$ and $M_c$ gives $C_b(M_c\circ T)=M_c\circ C_b(T)$. By induction each $D_{n-i}$ is killed by any $n-i+1$ successive commutators, and hence by any $n$ successive commutators since $i\ge1$. By additivity of the commutator, the right-hand side is killed by any $n$ further commutators. Thus $D_n$ is killed by any $n+1$ successive commutators, as required.

## Sources

- María de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (2019), Introduction, p. 1, and §1, Definition 1.1 and the differential-order assertion immediately following it, p. 2. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
