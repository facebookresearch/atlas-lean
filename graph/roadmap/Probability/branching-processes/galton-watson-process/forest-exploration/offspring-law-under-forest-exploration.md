# Independent offspring in breadth-first forest exploration

Let $k\ge1$ and let $\nu$ be a probability law on $\mathbb N=\{0,1,\ldots\}$. Realize $k$ independent [labelled Galton–Watson trees](../ulam-harris-labelled-galton-watson-trees-and-pro.md) with law $\nu$ from independent offspring variables $\xi_u\sim\nu$, one for each potential vertex label, and give each root its own first letter $1,\ldots,k$. Explore breadth-first: initially put the roots in a queue in order; at each step remove the first vertex, reveal its offspring number and append its children in order of their child labels.

For one ancestor ($k=1$), let $X'_i$ be the offspring number revealed at step $i$, $S'_0=1$, $S'_i=S'_{i-1}+X'_i-1$, and let $T'$ be the first $i$ with $S'_i=0$, the total progeny. Then $(S'_i)_{0\le i\le T'}$ has the same law as $(S_i)_{0\le i\le T}$, where $S_0=1$, $S_i=S_{i-1}+X_i-1$ for independent $X_i\sim\nu$, and $T$ is the first $i$ with $S_i=0$. For $k$ ancestors, the total number of vertices has the law of the first time the walk started at $k$ with these steps reaches $0$.

## Depends on

- [Labelled Galton–Watson trees and projection to generation counts](../ulam-harris-labelled-galton-watson-trees-and-pro.md)

## Expansion

- Define the queue recursively and show that the next label, or the fact that the queue is empty, is determined by the earlier revealed counts. Establish that each label is removed at most once and that a FIFO queue visits a whole generation before the next one, and within a generation in lexicographic order.
- Derived, not stated in the sources: with the padding $X_i=Y_i$ once the queue is empty, where $(Y_i)_{i\ge1}$ are independent of law $\nu$ and independent of the offspring array, the revealed counts $(X_i)_{i\ge1}$ of the joint $k$-root queue are independent with common law $\nu$, without conditioning on the eventual size or on extinction. Locate a source for this joint law, including when the queue empties before the end of a finite observation.

## Sources

- R. van der Hofstad, [*Random Graphs and Complex Networks*, Vol. I](https://rhofstad.win.tue.nl/NotesRGCN.pdf), §3.3, pp. 90–92, (3.3.1), Figure 3.4 and the proof of Lemma 3.6; §3.5, p. 98, (3.5.2).
- J. Pitman, [*Combinatorial Stochastic Processes*, Chapter 6, author's draft of March 2005](https://bibserver.berkeley.edu/csp/march05/006.pdf), §6.2, Lemma 3 and the discussion preceding (17) (plane forests and the queue interpretation).
