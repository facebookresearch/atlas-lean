# Galois descent for semilinear actions

Let $L/K$ be a Galois extension of fields, finite or infinite, and $G = \operatorname{Gal}(L/K)$ with its Krull topology.

1. **Galois descent.** Let $W$ be a finite-dimensional $L$-vector space with a semilinear action of $G$, that is, an action by additive maps with $g(aw) = g(a)\,g(w)$ for $g \in G$, $a \in L$ and $w \in W$, such that every element of $W$ has an open stabilizer in $G$ (automatic when $L/K$ is finite). Then the natural $L$-linear map $L \otimes_K W^G \to W$, $a \otimes w \mapsto aw$, is an isomorphism.
2. **Hilbert's Theorem 90 for $\mathrm{GL}_n$.** If $L/K$ is finite, then $H^1(G, \mathrm{GL}_n(L)) = 1$ for every $n \ge 1$: every map $A \colon G \to \mathrm{GL}_n(L)$ with $A(\sigma\tau) = A(\sigma)\,\sigma(A(\tau))$ for all $\sigma, \tau \in G$ has the form $A(\sigma) = B\,\sigma(B)^{-1}$ for some $B \in \mathrm{GL}_n(L)$.

Fontaine–Ouyang state clause 2 for every Galois extension, finite or not (Theorem 1.114 (3)); this page states the finite case, which is what the descent arguments of the pages on Sen's theory use.

## Depends on

None among the pages.

## Proof depends on

- [Speiser's lemma](../../../../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/galois-descent/bijective-lift-base-change-invariants.md), which is clause 1 for finite $L/K$; for clause 2 it is applied to the twisted action $\sigma * v = A(\sigma)\,\sigma(v)$ on $L^n$, which is a semilinear action by the cocycle condition: a $K$-basis $b_1, \dots, b_n$ of the invariants is an $L$-basis of $L^n$, and the matrix $B$ with columns $b_1, \dots, b_n$ satisfies $A(\sigma)\,\sigma(B) = B$
- [Fixed vectors span](../../../../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/galois-descent/mem-span-of-finite-index.md), for clause 1 for infinite $L/K$: a vector $w$ is fixed by $\operatorname{Gal}(L/F)$ for a finite Galois subextension $F/K$, as its stabilizer is open; applied to the action of $G$ on the field $F$, whose kernel $\operatorname{Gal}(L/F)$ has finite index in $G$, and on the $F$-vector space $W^{\operatorname{Gal}(L/F)}$, it makes $w$ an $F$-linear combination of $G$-invariant vectors (Brinon–Conrad instead fix an $L$-basis of $W$ and descend the $F$-span of the basis along $F/K$)
- [Invariant vectors linearly independent over K are linearly independent over L](../../../../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/galois-descent/linear-independent-invariants.md), for the injectivity in clause 1 for infinite $L/K$, the field $K$ being the fixed field of $G$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: (2.4.3), p. 20 (classical Galois descent for vector spaces, with a proof "resting on the non-vanishing of discriminants for finite Galois extensions", and its generalization to arbitrary Galois extensions under the hypothesis "that each element of $D'$ has an open stabilizer").
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  Theorem 1.114 (Hilbert's Theorem 90, for a Galois extension "finite or not"; (3): "for all $n \ge 1$, $H^1(L/K, \mathrm{GL}_n(L))$ is trivial") with Cartier's proof through Dedekind's independence of characters, p. 45; Proposition 3.8, p. 67 (an $L$-representation of $\operatorname{Gal}(L/K)$, with $L$ discrete, is trivial).
