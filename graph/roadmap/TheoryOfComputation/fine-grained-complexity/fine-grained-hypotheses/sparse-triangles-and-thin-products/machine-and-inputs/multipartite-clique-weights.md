# Weight blocks and selections for multipartite cliques

For a fixed number $k$ of labelled parts, let $n,\kappa\in\mathbb N$. Each
part of the complete $k$-partite graph has $n$ vertices. After $n$ the
restricted word RAM receives $k^2$ integer matrices $W^{ij}$ of size
$n\times n$, one block per ordered pair of parts, in block order and by rows
within a block. The absolute bound $n^\kappa$ applies to every entry, even
in the blocks with $i\ge j$.

**Indexing convention for this definition.** Label parts $1,\dots,k$ and
number the vertices within each part from $0$ to $n-1$. Order the blocks
lexicographically by $(i,j)$, with $j$ varying fastest. For $1\le i,j\le k$,
block $W^{ij}$ starts at offset $((i-1)k+j-1)n^2$ from the first word after
the size header. With $n$ in cell $0$, the cell holding entry $W^{ij}_{uv}$
for $0\le u,v<n$ is

$$
1+((i-1)k+j-1)n^2+un+v.
$$

A selection $v=(v_1,\dots,v_k)$ specifies one vertex index $0\le v_i<n$ in
each part $i$. The same indexing applies to the selected vertices returned
by the minimum and maximum problems. Indices in different parts need not
differ. The weight of the selection is

$$
S_W(v)=\sum_{1\le i<j\le k} W^{ij}_{v_i v_j}.
$$

Only blocks with $i<j$ contribute. The empty sum is zero. An empty part
precludes any selection; with no parts the selection is the empty tuple.

## Depends on

- [Restricted integer word RAM](restricted-integer-word-ram.md)
- [Row-major packing of a square matrix](../../../../../ComputerScience/cryptography/privacy-preserving-machine-learning/row-major.md)

## Sources

- ATLAS, *Integer problems on the restricted word RAM*, paragraph 3, revision `98eed09c7e59`.
- Problems: Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), unrefereed preprint (2026), §5.3 (not read; unverified).
- Related clique problems (the order of block pairs and vertex numbering above are local conventions): anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`ZeroWeightKClique`, `3sum-apsp/EndStatement.lean`, lines 69–137](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L69-L137) (not read; unverified) and [`MinKClique` and `MaxKClique`, `3sum-apsp/PaperStatements.lean`, lines 3561–3617](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3561-L3617) (not read; unverified).
