# Total size is the first zero in joint breadth-first forest exploration

Let $F$ be a plane forest with $k\ge1$ ordered roots, each vertex having finitely many children. Its total size $N$ is the number of its vertices, with $N=\infty$ for an infinite forest. Explore $F$ with one first-in–first-out queue. Put all $k$ roots in the queue in their plane order. At each step remove the first vertex and append its children in their plane order. Let $x_j$ be the number of children of the vertex removed at step $j$, and write

$$S_0=k,\qquad S_j=k+\sum_{h=1}^j(x_h-1)$$

on the domain of the exploration, including its last step if it terminates. The first time $S_j=0$ is $N$, with $\inf\varnothing=\infty$.

## Depends on


- [Labelled Galton–Watson trees and projection to generation counts](../ulam-harris-labelled-galton-watson-trees-and-pro.md) (the underlying ordered tree only)
- [Breadth-first forest queue and offspring code](offspring-law-under-forest-exploration.md)

## Proof depends on


- [Each generation is a finite block of the joint breadth-first order](joint-breadth-first-generation-blocks.md)

## Expansion

The joint breadth-first order exhausts each finite generation and reaches every vertex even in an infinite forest. Establish that the queue length equals $S_j$ at step zero and after each removal, including steps within a generation and the final removal in a finite forest. Use this identity and exhaustion to justify that the first zero occurs after the last vertex in a finite forest and that no finite step has queue length zero in an infinite forest. Keep any probabilistic continuation separate from the stopped queue.

## Sources

- L. Chaumont, [*Breadth first search coding of multitype forests with application to Lamperti representation*](https://doi.org/10.1007/978-3-319-18585-9_24), in *Séminaire de Probabilités XLVII*, Lecture Notes in Mathematics 2137, Springer, 2015. In the [author's version](https://chaumont.pages.math.cnrs.fr/rpdfiles/ch7.pdf), §3.1 and Fig. 2 (pp. 7–8) specify the common root-first order; §3.2, (7), (10)–(12), Definition 3 and Theorem 4 with its proof (pp. 8–12) give the coding and first passage, including the infinite case, specialized here to one type.
