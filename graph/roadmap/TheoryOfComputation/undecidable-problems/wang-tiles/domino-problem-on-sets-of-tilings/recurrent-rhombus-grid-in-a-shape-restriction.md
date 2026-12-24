# A recurrent rhombus grid in a shape restriction

Let $X$ be a nonempty subshift of edge-to-edge tilings of $\mathbb R^2$ by translates of rhombi from a finite shapeset $\mathcal S$. For $\mathcal U\subseteq\mathcal S$, write $X_{\mathcal U}$ for the space of tilings using only shapes in $\mathcal U$. A ribbon of a given edge type is a bi-infinite chain of tiles in which each step crosses a shared edge of that type and leaves the next tile through its opposite edge. Here an edge type is its edge vector up to sign.

There are a nonempty subset $\mathcal U\subseteq\mathcal S$ and a shape $r\in\mathcal U$ such that $Y=X\cap X_{\mathcal U}$ is nonempty and the following holds for every $y\in Y$. Some radius $R>0$, allowed to depend on $y$, has the property that every closed disk of radius $R$ contains an entire tile of shape $r$ in $y$. Choose two adjacent side vectors $u,v$ that span a representative of $r$ as a parallelogram from one vertex. There is a bijection $(i,j)\mapsto b_{i,j}$ from $\mathbb Z^2$ to the tiles of shape $r$ in $y$ with these properties:

- For each fixed $j$, the tiles $b_{i,j}$, ordered by increasing $i$, are precisely the tiles of shape $r$ on one ribbon of edge type represented by $v$. Every ribbon of that type is represented by a row. The next occurrence is reached by leaving the current tile through its edge parallel to $v$ on the positive $u$ side.
- For each fixed $i$, the tiles $b_{i,j}$, ordered by increasing $j$, are precisely the tiles of shape $r$ on one ribbon of edge type represented by $u$. Every ribbon of that type is represented by a column. The next occurrence is reached by leaving the current tile through its edge parallel to $u$ on the positive $v$ side.

## Depends on

- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)

## Proof depends on

- [Finite patch tests for the rhombus domino problem](finite-patch-tests-for-rhombus-domino.md)

## Sources

- Benjamin Hellouin de Menibus, Victor H. Lutfalla and Camille Noûs, "The Domino problem is undecidable on every rhombus subshift", [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1), Section 3.2, Definitions 17 and 20, Lemmas 18, 19 and 21, and Figure 19; Section 3.3, Definition 23 and Lemmas 24–25.
