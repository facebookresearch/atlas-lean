# Inherited properties of Galton–Watson trees

Let $\nu$ be a probability law on $\mathbb N$, let $T$ be the
[labelled Galton–Watson tree](../galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
with offspring law $\nu$, started from one root, and let $q$ be its
[extinction probability](../galton-watson-process/extinction-prob.md), the
probability that $T$ is finite. For a locally finite ordered tree $t$ and a
child $i$ of its root, the descendant tree of $i$ is $t^{(i)}=\{w : iw\in t\}$.
Call a measurable set $A$ of locally finite ordered trees inherited if every
finite tree lies in $A$, and if $t\in A$ implies $t^{(i)}\in A$ for every
child $i$ of the root of $t$. Then for every inherited $A$,

$$\mathbb P(T\in A)\in\{q,1\}.$$

Equivalently, when $q<1$, every inherited property has conditional
probability $0$ or $1$ given that $T$ is infinite. When $q=1$ the tree is
finite almost surely and $\mathbb P(T\in A)=1$.

## Depends on

- [Labelled Galton–Watson trees and projection to generation counts](../galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Extinction probability of a Galton–Watson process](../galton-watson-process/extinction-prob.md)

## Proof depends on

- [Extinction probability is the least fixed point](../galton-watson-process/is-least-extinction-prob.md)
- [Galton–Watson extinction criterion](../galton-watson-process/extinction-prob-eq-one-iff.md)

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 5.1: the definition of an inherited property and Proposition 5.6 with its proof, which shows $\mathbb P(T\in A)\in\{q,1\}$ (p. 137); descendant trees of labelled trees (p. 138).
