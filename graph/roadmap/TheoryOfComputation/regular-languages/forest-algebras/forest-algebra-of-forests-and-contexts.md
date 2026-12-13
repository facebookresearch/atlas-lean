# The forest algebra of forests and contexts

For a finite alphabet $A$, the forest algebra denoted by $A^\Delta$ has as its horizontal monoid $H_A$ the ordered forests over $A$ under concatenation, and as its vertical monoid $V_A$ the one-hole contexts over $A$ under composition. The action sends a context $p$ and a forest $s$ to $ps$, the forest obtained by substituting $s$ into the hole of $p$. The horizontal identity is the empty forest $0$; the vertical identity is the empty context $\square$. Left insertion sends a forest $s$ to $s+\square$, and right insertion sends it to $\square+s$. This is the concrete algebra called the *free forest algebra on $A$*.

## Depends on

- [Ordered trees and forests over an alphabet](ordered-trees-and-forests.md)
- [One-hole forest contexts and substitution](one-hole-forest-contexts.md)
- [Forest algebra axioms](forest-algebra-axioms.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk and I. Walukiewicz, “Forest algebras”, in [*Logic and Automata: History and Perspectives*](https://archive.illc.uva.nl/TLG/index.php%3Fpage=10_1_3_2.html), Amsterdam University Press, 2008, §3, p. 112 (the two insertions in the concrete algebra).
- M. Bojańczyk, H. Straubing and I. Walukiewicz, [“Wreath products of forest algebras, with applications to tree logics”](https://arxiv.org/pdf/1208.6172v2), *Logical Methods in Computer Science* 8(3:19), 2012, §2, pp. 3–4 (forests, contexts and substitution), and §4.1, p. 10 (the algebra $A^\Delta$ and its identities).
