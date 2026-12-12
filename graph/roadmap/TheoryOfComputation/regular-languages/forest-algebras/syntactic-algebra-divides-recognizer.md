# The syntactic algebra divides every recognizing algebra

Let $L\subseteq H_A$ be a language of forests over a finite alphabet $A$. If $(H,V)$ recognizes $L$ in the 2012 sense, then its syntactic forest algebra $(H_L,V_L)$ divides $(H,V)$: it is a quotient of a subalgebra of $(H,V)$.

Neither finiteness of $(H,V)$ nor surjectivity of the original recognizing homomorphism $\beta:A^\Delta\to(H,V)$ is assumed. This is the division statement, not a claim that the syntactic morphism factors through the whole codomain of a non-surjective homomorphism. The surjective factorization theorem uses the [2008 recognition convention](syntactic-morphism-factorization.md).

To apply the transformation-monoid criterion, take $K=\beta_H(H_A)$ and send $\beta_H(s)$ to the class of $s$. If two forests have the same $\beta_H$-image, they have the same image under every context test and hence lie in the same syntactic class. The resulting map $K\to H_L$ is an onto monoid homomorphism. For the vertical class of $p$, the lift $\beta_V(p)$ preserves $K$ and induces the required action, since $\beta_V(p)\beta_H(s)=\beta_H(ps)$. This argument does not require the pair of images of $\beta$ to form a forest algebra.

## Depends on

- [Recognition of a forest language by a morphism](recognition-by-a-forest-algebra.md)
- [The syntactic quotient and its projection](syntactic-forest-quotient.md)
- [Division of forest algebras](forest-algebra-division.md)

## Proof depends on

- [Syntactic equivalence of forests](syntactic-equivalence-of-forests.md)
- [Division agrees with transformation-monoid division](forest-algebra-division-iff-tm-division.md)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, [“Wreath products of forest algebras, with applications to tree logics”](https://arxiv.org/pdf/1208.6172v2), *Logical Methods in Computer Science* 8(3:19), 2012, §4.2, pp. 10–11 (the sentence following the definition of division and Lemma 4.1 for the transformation-monoid criterion).
