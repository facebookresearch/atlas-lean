# The domino problem is undecidable on the surface group of genus two

Let

$$
G_2=\langle a,b,c,d\mid[a,b][c,d]\rangle,\qquad [a,b]=aba^{-1}b^{-1},\qquad [c,d]=cdc^{-1}d^{-1},
$$

be the surface group of genus $2$. Its [domino problem](domino-problem-of-a-group.md) is undecidable.

## Depends on

- [Domino problem of a finitely generated group](domino-problem-of-a-group.md)

## Proof depends on

- [The domino problem is undecidable on orbit graphs of expanding substitutions](domino-problem-undecidable-orbit-graphs.md)

## Expansion

- Prove that the substitution $\alpha\mapsto(\alpha\beta^5)^4\alpha\beta^4$, $\beta\mapsto(\alpha\beta^5)^5\alpha\beta^4$ on two letters, whose images have lengths $29$ and $35$, has the expanding eigenvalue $17+12\sqrt2$ (Aubrun, Barbieri and Moutot, arXiv:1811.08420v1, Section 5.2).
- Construct a finite system of local direction rules on the Cayley graph of $G_2$ for the generators $a,b,c,d$. A solution tells every element which of its eight neighbors is its left and which its right neighbor, which is its upper neighbor, if it has one, and which are its lower neighbors, numbered from left to right: five if there is an upper neighbor, six if there is none. Prove that the system has a solution (Aubrun, Barbieri and Moutot, arXiv:1811.08420v1, Section 5.2).
- Prove that every solution identifies the vertices of $G_2$ with those of an [orbit graph](domino-problem-undecidable-orbit-graphs.md) of this substitution. The rows are the bi-infinite lines of left and right neighbors, which lie below one another like the integers, and the letter of an element is $\alpha$ if it has an upper neighbor and $\beta$ if not. The edges of the orbit graph become paths of bounded length in the Cayley graph, not edges with new labels: the edge labeled $\mathrm{next}$ is one step to the right neighbor, and the edge labeled $k$, to a child, is one step down to the first lower neighbor followed by $k$ steps to the right, $0\le k\le34$ (Aubrun, Barbieri and Moutot, arXiv:1811.08420v1, Section 5.2).
- Given a finite alphabet and a finite set of forbidden patterns for the orbit graph, compute an instance of the domino problem of $G_2$ whose letters are pairs of a direction symbol and a color: it consists of the direction rules and of local tests along the paths that represent the edges of the given patterns. Prove that $G_2$ has a coloring that satisfies this instance exactly when the orbit graph has one that avoids the given patterns, by carrying colorings over along the identification of the vertices, in both directions. Here it does not matter which orbit a solution of the direction rules gives: all orbit graphs of this substitution have the same finite patterns, so by compactness they admit colorings for the same instances (compare Aubrun, Barbieri and Moutot, 2019, Section 5.3, proof of Theorem 19).

## Sources

N. Aubrun, S. Barbieri and E. Moutot, The domino problem is undecidable on surface groups, MFCS 2019, LIPIcs 138, article 46, 2019, [published version](https://doi.org/10.4230/LIPIcs.MFCS.2019.46): Section 5.1; Section 5.3, Theorem 19.

The same authors, arXiv:1811.08420v1: Section 5.2, for the substitution, the direction rules and the identification of the vertices.
