# Input word of two graphs and a dimension

For a [finite simple graph](graph.md) $G$ on the vertices $0,1,\dots,n-1$, the code of $G$ is the [self-delimiting binary code](self-delimiting-binary-code.md) of its order $n$ followed by its [adjacency word](matrix-word.md): the $n^2$ bits of its adjacency matrix, row after row, the bit in row $i$ and column $j$ being $1$ exactly when $i$ and $j$ are adjacent. The diagonal bits are $0$, both symmetric entries are included, and a graph with no vertices has the code $0$.

For finite simple graphs $G$ and $H$ and a natural number $k$, the input word of $(G,H,k)$ is the code of $G$, followed by the code of $H$, followed by the self-delimiting binary code of $k$.

## Depends on

- [Finite simple graphs on `Fin n`](graph.md)
- [Adjacency word](matrix-word.md)
- [Self-delimiting binary code of a natural number](self-delimiting-binary-code.md)

## Sources

- [The graph code `graphCode` and the input word `pairCode`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VariableWL.lean#L104-L111) in the challenge statement of the openai/math formal development.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
