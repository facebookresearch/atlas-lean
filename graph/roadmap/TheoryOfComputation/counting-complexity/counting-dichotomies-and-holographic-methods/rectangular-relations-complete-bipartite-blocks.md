# Rectangular relations have complete bipartite blocks

**Lemma (Dyer–Richerby, Lemma 1).** Let $B\subseteq X\times Y$ be a relation on finite sets, and suppose each element of $X$ and each element of $Y$ occurs in a pair of $B$. Call $B$ *rectangular* if $(a,c),(a,d),(b,d)\in B$ implies $(b,c)\in B$ for all $a,b\in X$ and $c,d\in Y$. If $B$ is rectangular, every connected component of its bipartite graph is complete bipartite. The graph has a separate copy of each side, with an edge from $x\in X$ to $y\in Y$ exactly when $(x,y)\in B$.

**Proof.** If a component is not complete bipartite, choose two nonadjacent vertices on opposite sides in that component and take a shortest path between them, starting on the $X$ side. Its first four vertices have the form $x_0,y_0,x_1,y_1$. Their three consecutive edges force the edge from $x_0$ to $y_1$ by rectangularity, contradicting the choice of a shortest path.

## Sources

- M. Dyer and D. Richerby, “An effective dichotomy for the counting constraint satisfaction problem,” *SIAM Journal on Computing* 42(3):1245–1274, 2013, [doi:10.1137/100811258](https://doi.org/10.1137/100811258). [arXiv:1003.3879v4](https://arxiv.org/pdf/1003.3879v4), §3, definition of rectangularity and Lemma 1, p. 7.
