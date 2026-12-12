# One-hole forest contexts and substitution

Let $A$ be a finite alphabet and $H_A$ its set of ordered forests. A context is a forest with a single hole $\square$ at a leaf position; the other nodes carry labels from $A$. Write $V_A$ for the set of contexts. Substituting a forest $s\in H_A$ into the hole of $p\in V_A$ gives a forest $ps$. Substituting a context $q\in V_A$ into the same hole gives a context $pq$. This composition is the monoid operation on $V_A$; its identity is the hole $\square$ alone.

The hole need not have a parent: for $s,t\in H_A$, the context $s+\square+t$ satisfies $(s+\square+t)u=s+u+t$ for every forest $u\in H_A$.

## Depends on

- [Ordered trees and forests over an alphabet](ordered-trees-and-forests.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, [“Wreath products of forest algebras, with applications to tree logics”](https://arxiv.org/pdf/1208.6172v2), *Logical Methods in Computer Science* 8(3:19), 2012, §2, p. 4 (contexts, both substitutions and contexts with a hole at the root level).
