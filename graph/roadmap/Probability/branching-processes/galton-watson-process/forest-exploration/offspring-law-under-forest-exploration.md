# Breadth-first forest queue and offspring code

Let $k\ge1$ be an integer. Consider a locally finite ordered forest of $k$ rooted trees, possibly with infinitely many vertices in total. Give the roots first labels $1,\ldots,k$ and label the $j$th ordered child of a vertex $u$ by appending $j$ to $u$.

Initialize an ordered queue with all $k$ roots from left to right. At each step with nonempty queue, remove its head $u$, record its number of children $C_i$, and append those children in their order to the tail. Stop recording when the queue empties; if it never empties, record at every positive integer step. This enumerates the forest in breadth-first order across all roots, not by exploring each tree separately. If $N\in\mathbb N\cup\{\infty\}$ is the number of vertices, the associated integer code starts at $B_0=0$ and has increment $B_i-B_{i-1}=C_i-1$ for $1\le i\le N$, with all positive integers allowed if $N=\infty$.

In the labelled Galton–Watson model, $C_i$ at an examined vertex is its offspring variable $\xi_u$; the forest is obtained by assigning independent copies of a common offspring law $\nu$ on $\mathbb N$ to potential labels and retaining the children of each retained vertex. For the padded convention, given auxiliary counts $(Y_i)_{i\ge1}$, set $\widehat C_i=C_i$ when a vertex is examined at step $i$, and $\widehat C_i=Y_i$ when the queue was already empty before that step. Padding is not part of the forest code $B$.

## Depends on

- [Labelled Galton–Watson trees and projection to generation counts](../ulam-harris-labelled-galton-watson-trees-and-pro.md)

## Proof depends on

None.

## Sources

- L. Chaumont, [“Breadth First Search Coding of Multitype Forests with Application to Lamperti Representation”](https://doi.org/10.1007/978-3-319-18585-9_24), *Séminaire de Probabilités XLVII*, Lecture Notes in Mathematics, Springer, 2015, pp. 561–584; [author’s chapter, §3.1 and Figure 2, pp. 7–8](https://chaumont.pages.math.cnrs.fr/rpdfiles/ch7.pdf#page=7) for all roots in one breadth-first order, and §3.2, (10)–(11), p. 10, for the code.
- R. van der Hofstad, [*Random Graphs and Complex Networks*, Vol. I](https://rhofstad.win.tue.nl/NotesRGCN.pdf), Cambridge University Press, §3.3, Figure 3.4 and the paragraph following (3.3.2), p. 91, for the active-queue interpretation with one root.
