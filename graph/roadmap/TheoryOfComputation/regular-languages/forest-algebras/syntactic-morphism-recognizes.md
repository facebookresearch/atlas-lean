# The syntactic forest morphism recognizes its language

Let $L\subseteq H_A$ be any forest language over a finite alphabet $A$, and let $\alpha_L$ be its [syntactic morphism](syntactic-forest-quotient.md). Take $X_L\subseteq H_L$ to be the set of forest classes having a representative in $L$. Then

$$
L=(\alpha_L)_H^{-1}(X_L).
$$

Indeed the empty context is among the tests defining forest equivalence, so a class with a representative in $L$ has all its representatives in $L$. The syntactic morphism is surjective and insertion-preserving, so it recognizes $L$ under both conventions. No regularity or finiteness of the syntactic algebra is assumed.

## Depends on

- [Recognition of a forest language by a morphism](recognition-by-a-forest-algebra.md)
- [The syntactic quotient and its projection](syntactic-forest-quotient.md)

## Proof depends on

- [Syntactic equivalence of forests](syntactic-equivalence-of-forests.md)

## Sources

- M. Bojańczyk and I. Walukiewicz, [“Forest algebras”](https://www.labri.fr/perso/igw/Papers/igw-forest2.pdf), in *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008; in the linked author's copy, the first assertion of Proposition 3.14 and the accepting set in its proof.
- M. Bojańczyk, L. Segoufin and H. Straubing, [“Piecewise testable tree languages”](https://arxiv.org/pdf/1208.5129v2), *Logical Methods in Computer Science* 8(3:26), 2012, §3, p. 7 (recognition by the syntactic projection).
