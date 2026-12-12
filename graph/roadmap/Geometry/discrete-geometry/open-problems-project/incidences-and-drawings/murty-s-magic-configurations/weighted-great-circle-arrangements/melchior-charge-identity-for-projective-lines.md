# Melchior's charge identity for a projective line arrangement

Euler's formula turns the statistics of an arrangement into one identity, which Melchior used to bound the number of ordinary vertices.

Let $\mathcal A$ be an arrangement of finitely many lines in the projective plane with at least two vertices, and for $j \ge 2$ and $k \ge 3$ let $t_j$ be the number of vertices where exactly $j$ lines cross and $p_k$ the number of faces bounded by $k$ edges, as in [cells of a real projective line arrangement](triangles-in-arrangements-of-projective-lines/real-projective-line-arrangement-cells.md).

**Lemma.** The arrangement satisfies $f_0 - f_1 + f_2 = 1$ for its numbers of vertices, edges and faces, and

$$
\sum_{j\ge2}(3-j)\,t_j + \sum_{k\ge3}(3-k)\,p_k \;=\; 3 .
$$

## Proof sketch

Euler's formula for the projective plane gives $f_0 - f_1 + f_2 = 1$, by induction on the lines: adding a line to an arrangement of at least two lines splits an old face into two for each of its new edges and an old edge into two for each of its new vertices, leaving the alternating sum unchanged. Sorting the vertices and faces by multiplicity and size gives $\sum_j t_j = f_0$ and $\sum_k p_k = f_2$, the latter because there is no face bounded by two edges once the arrangement has two vertices; counting the pairs of an edge and a face it borders gives $\sum_k k\,p_k = 2f_1$, and counting the pairs of a vertex and an edge ending there, a vertex of multiplicity $j$ being incident to $2j$ edges, gives $\sum_j j\,t_j = f_1$. Substituting,

$$
\sum_j (3-j)t_j + \sum_k (3-k)p_k = (3f_0 - f_1) + (3f_2 - 2f_1) = 3(f_0 - f_1 + f_2) = 3 .
$$

## Remarks

The source's claims beyond the statement above. Felsner writes: "Observe that in the definition of $Y$ only the coefficient of $t_2$ is positive, it is 1. This gives a strengthening of Proposition 5.2 in its dual form." (p. 73)

## Depends on

- [Cells of a real projective line arrangement](triangles-in-arrangements-of-projective-lines/real-projective-line-arrangement-cells.md)

## Proof depends on

None.

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §5.2 (p. 73): Proposition 5.3 (Euler's formula for a projective arrangement) with its proof, the statistics $t_j$ and $p_k$, Melchior's quantity $Y$ and the computation $Y = 3(f_0 - f_1 + f_2) = 3$, and Proposition 5.4, which it proves.
