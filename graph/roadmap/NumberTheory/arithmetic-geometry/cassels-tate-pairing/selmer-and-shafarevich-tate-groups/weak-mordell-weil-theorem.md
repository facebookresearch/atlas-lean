# The weak Mordell–Weil theorem

Let $K$ be a number field and $A$ an
[abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$. For every integer
$n \ge 1$, the group $A(K)/nA(K)$ is finite.

Proof (Milne). Choose a finite set $S$ of places of $K$ containing the archimedean places, the places of bad reduction of
$A$ and the places above the primes dividing $n$, so that $n$ is a unit in $R_{K,S}$. The
[reduction lemma](reduction-lemma-for-isogenies.md) gives the exact sequence $0 \to A_n \to A(K_S) \xrightarrow{n} A(K_S) \to 0$,
whose cohomology sequence gives an injection $A(K)/nA(K) \hookrightarrow H^1(G_S, A_n)$, and $H^1(G_S, A_n)$ is finite.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over $K$

## Proof depends on

- [The reduction lemma for isogenies over the ring of S-integers](reduction-lemma-for-isogenies.md), for the Kummer sequence over $K_S$
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the finitely many places of bad reduction
- [Finiteness and cohomological dimension of Galois groups with restricted ramification](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-and-global-fields/galois-cohomology-of-number-fields/finiteness-and-cohomological-dimension-of-g-s.md), for the finiteness of $H^1(G_S, A_n)$ for finite $S$ (its item 2)

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Proposition 6.2 and its proof, p. 74 ("For any integer $n$ prime to the characteristic of $K$, $A(K)/nA(K)$ is
  a finite group"; the proof cites his (4.15) for the finiteness of $H^1(G_S, A_n)$).
