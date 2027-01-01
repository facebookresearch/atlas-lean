# Frobenius maps shift the big Witt ghost indices

Let $S$ be a divisor-closed subset of the positive integers, let $n$ be a positive integer, and put $S/n=\{d\ge 1:nd\in S\}$. This set is divisor-closed: if $e\mid d$ and $nd\in S$, then $ne\mid nd$ and hence $ne\in S$. Neither truncation set is required to be finite or nonempty; the Witt ring on the empty set is the zero ring.

There is a unique family of unital ring homomorphisms

$$
F_{n,A}:W_S(A)\longrightarrow W_{S/n}(A),
$$

indexed by commutative rings $A$ with identity, that is natural in $A$ and satisfies

$$
w_d(F_{n,A}(a))=w_{nd}(a)
$$

for every $a\in W_S(A)$ and $d\in S/n$. Here $W_T(A)$ is the big Witt ring on a truncation set $T$, and $w_j$ denotes its $j$th ghost component for $j\in T$. Naturality means that for every unital ring homomorphism $f:A\to B$ between commutative rings, $W_{S/n}(f)\circ F_{n,A}=F_{n,B}\circ W_S(f)$, where $W_T(f)$ applies $f$ to each Witt coordinate.

## Depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Functor](../../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

- [Shifted big Witt ghosts lift over the universal polynomial ring](shifted-ghost-image-over-polynomial-rings.md)
- [Big Witt ghosts determine the vector over a torsion-free ring](big-witt-ghost-injectivity.md)
- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)

## Proof outline

Take $R=\mathbb Z[X_m\mid m\in S]$ and the vector $x=(X_m)_{m\in S}\in W_S(R)$. The shifted ghost sequence of $x$ lifts to a vector $b\in W_{S/n}(R)$, uniquely because $R$ is torsion-free as an additive group. For $a=(a_m)_{m\in S}\in W_S(A)$, evaluate the coordinates of $b$ by the unique unital ring homomorphism $R\to A$ sending $X_m$ to $a_m$. This gives a natural map with the required ghost identity. Any other natural map with that identity agrees at $x$ and therefore at every $a$ by evaluation.

If $A$ is torsion-free as an additive group, the target ghost map is injective. Since the ghost maps and the coordinate selection $(z_m)_{m\in S}\mapsto(z_{nd})_{d\in S/n}$ preserve the ring operations and unit, so does $F_{n,A}$. For arbitrary $A$, choose a surjection $B\to A$ from an integer polynomial ring. The induced map $W_S(B)\to W_S(A)$ is surjective because it acts coordinatewise. Naturality then transports preservation of the ring operations and unit from $B$ to $A$.

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), 135–207, [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), §1, Lemma 1.4 and its proof, p. 8 of the linked version.
