# Surface codes on closed surfaces

Let $\Sigma$ be a closed orientable surface of genus $g \ge 1$ with a cellulation (a graph embedded in $\Sigma$ whose faces
are discs). The surface code puts a qubit on each edge, with check operators $A_s = \prod_j X_j^{(\partial_1)_{s j}}$ for vertices
and $B_p = \prod_j Z_j^{(\partial_2)_{j p}}$ for faces, where $\partial_1$ and $\partial_2$ are the cellular boundary matrices
reduced modulo $2$, so incidences are counted with multiplicity: an edge traversed twice by the boundary of a face, such
as a pendant edge inside the face, does not appear in $B_p$, and a loop at $s$ does not appear in $A_s$. (Taking products
over the sets of incident edges instead would make such a face check anticommute with the vertex check at the leaf.) It encodes $2g$ qubits, the dimension of the first homology group
$H_1(\Sigma; \mathbb{F}_2)$, and its distance is the least number of edges of a homologically nontrivial cycle of the graph
or of the dual graph. The [toric code](toric-code.md) is the case $g = 1$ with the square lattice. Kitaev phrases the
count as a $4^g$-fold degenerate ground space of the corresponding Hamiltonian.

## Proof depends on

- [Pauli weight in binary XZ coordinates](../pauli-xz-operators/pauli-weight-in-binary-xz-coordinates.md)

## Expansion


The [Pauli-weight formula](../pauli-xz-operators/pauli-weight-in-binary-xz-coordinates.md) supplies the weight comparison for the distance proof: neither the $X$ nor the $Z$ part of a Pauli operator has greater weight than the whole operator. The remaining steps are to construct the cellular chain complex over $\mathbb{F}_2$ with incidence multiplicities and show $\partial_1\partial_2=0$, compute $\dim H_1(\Sigma;\mathbb{F}_2)=2g$, and identify the Pauli normalizer modulo stabilizers and scalar phases with $H_1\oplus H^1$. The distance proof also needs the identification of nonzero logical classes with homologically nontrivial cycles in the cellulation and its dual.

## Depends on

- [Toric code](toric-code.md)

## Informally uses

- [Logical operators of the toric code](logical-operators-of-the-toric-code.md)
- [Dimension of a stabilizer code](../stabilizer-codes/finrank-stabilizer-code.md)

## Sources

- E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*, J. Math. Phys. 43 (2002), 4452–4505, arXiv:quant-ph/0110143, Section III.B (the paragraph on generalisations: "For a closed orientable Riemann surface of genus $g$, $2g$ qubits can be encoded").
- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), 2–30, arXiv:quant-ph/9707021, Section 2 of the published article (Section 1 of the arXiv version) ("On a compact orientable surface of genus $g$, the ground state is $4^g$-fold degenerate").
