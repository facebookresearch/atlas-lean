# Stopped active-queue law for one Galton–Watson tree

Let $\nu$ be any probability law on $\mathbb N$ and let a Galton–Watson tree with offspring law $\nu$ start from one ancestor. In its breadth-first exploration, let $Q_i$ count the active, not yet examined vertices after $i$ examinations, with $Q_0=1$, and let $T$ be the total progeny, allowing $T=\infty$. The queue path is recorded up to and including $T$ when $T$ is finite and for all $i\ge0$ when it is infinite.

On a possibly different probability space, let $X_1,X_2,\ldots$ be independent with common law $\nu$, set $S_0=1$ and $S_i=S_{i-1}+X_i-1$, and put $\tau=\inf\{i\ge1:S_i=0\}$ with $\inf\varnothing=\infty$. Then the random length and recorded path $(T,(Q_i)_{0\le i\le T})$ have the same law as $(\tau,(S_i)_{0\le i\le\tau})$. No conditioning on extinction or finite total size is imposed.

## Depends on

- [Breadth-first forest queue and offspring code](offspring-law-under-forest-exploration.md)
- [First passage of the exploration walk](../../total-progeny-and-the-hitting-time-theorem/is-first-passage.md)

## Proof depends on

- [Labelled Galton–Watson trees and projection to generation counts](../ulam-harris-labelled-galton-watson-trees-and-pro.md)

## Expansion

Link the conditional law of the offspring count of the next unexamined vertex given the revealed history, and the active-queue recurrence with its empty-queue case. The stopped path, rather than a tail of the forest, is the object whose law is compared.

## Sources

- R. van der Hofstad, [*Random Graphs and Complex Networks*, Vol. I](https://rhofstad.win.tue.nl/NotesRGCN.pdf), Cambridge University Press, §3.3, (3.3.1)–(3.3.2), Figure 3.4, Lemma 3.6 and the first paragraph after its proof, pp. 90–92.
