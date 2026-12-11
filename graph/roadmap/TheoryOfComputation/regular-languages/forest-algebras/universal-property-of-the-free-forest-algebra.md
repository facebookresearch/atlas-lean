# Universal property of the free forest algebra

Let $A$ be a finite alphabet and $A^\Delta=(H_A,V_A)$ its forest algebra of forests and contexts. For every forest algebra $(H,V)$ and every function $f:A\to V$, there is a unique **insertion-preserving** forest algebra morphism $(\alpha_H,\alpha_V):A^\Delta\to(H,V)$ such that

$$ \alpha_V(a\square)=f(a)\qquad\text{for every }a\in A. $$

Here $a\square$ is the context consisting of a root labelled $a$ whose only child is the hole. The morphism preserves the two monoid structures, substitution as the action, and both left and right insertion.

## Depends on

- [The forest algebra of forests and contexts](forest-algebra-of-forests-and-contexts.md)
- [Insertion-preserving forest algebra morphisms](insertion-preserving-forest-algebra-morphisms.md)

## Proof depends on

- [Ordered trees and forests over an alphabet](ordered-trees-and-forests.md)
- [One-hole forest contexts and substitution](one-hole-forest-contexts.md)
- [The forest algebra of forests and contexts](forest-algebra-of-forests-and-contexts.md)
- [Insertion-preserving forest algebra morphisms](insertion-preserving-forest-algebra-morphisms.md)

## Sources

- M. Bojańczyk and I. Walukiewicz, “Forest algebras”, in [*Logic and Automata: History and Perspectives*](https://archive.illc.uva.nl/TLG/index.php%3Fpage=10_1_3_2.html), Amsterdam University Press, 2008, §3, Lemma 3.6 and its proof, pp. 112–113. The definition of morphism on p. 112 includes preservation of both insertions.
- M. Bojańczyk, H. Straubing and I. Walukiewicz, [“Wreath products of forest algebras, with applications to tree logics”](https://arxiv.org/pdf/1208.6172v2), *Logical Methods in Computer Science* 8(3:19), 2012, §4.1, p. 10 (the alphabet, the vertical generators and the extension property).
