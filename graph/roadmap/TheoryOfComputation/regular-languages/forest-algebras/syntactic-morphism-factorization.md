# Factorization through a surjective recognizing morphism

Let $L\subseteq H_A$ be a forest language over a finite alphabet $A$. Suppose $\beta=(\beta_H,\beta_V):A^\Delta\to(H,V)$ is a pair of monoid homomorphisms preserving the action and both insertion operations, is surjective on both sorts, and recognizes $L$: there is $X\subseteq H$ with $L=\beta_H^{-1}(X)$. Then there is an insertion-preserving morphism $\gamma:(H,V)\to(H_L,V_L)$ such that

$$
\gamma_H\circ\beta_H=(\alpha_L)_H,\qquad
\gamma_V\circ\beta_V=(\alpha_L)_V.
$$

Here $\alpha_L$ is the syntactic projection. The factor takes $\beta_H(s)$ to the class of $s$ and $\beta_V(p)$ to the class of $p$. Equal images in either sort give syntactically equivalent representatives: equal forest images remain equal after applying any context, and equal context images give equal forest images after substitution. The target $(H,V)$ is not required to be finite.

## Depends on

- [Recognition of a forest language by a morphism](recognition-by-a-forest-algebra.md)
- [The syntactic quotient and its projection](syntactic-forest-quotient.md)

## Proof depends on

- [Syntactic equivalence of forests](syntactic-equivalence-of-forests.md)
- [Syntactic equivalence of forest contexts](syntactic-equivalence-of-contexts.md)

## Sources

- M. Bojańczyk and I. Walukiewicz, [“Forest algebras”](https://www.labri.fr/perso/igw/Papers/igw-forest2.pdf), in *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008; in the linked author's copy, §3, Definition 3.7 and Proposition 3.14 with its proof. The proposition prints the equality on the vertical sort; the horizontal equality uses Note 3.5 in that copy: the vertical component determines the horizontal component, since every forest is a context applied to the empty forest.
