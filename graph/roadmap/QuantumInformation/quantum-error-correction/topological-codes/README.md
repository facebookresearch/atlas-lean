# Topological codes

Kitaev's toric code places qubits on the edges of a square lattice on the torus, with four-qubit check operators on
vertices and faces. It encodes two qubits, its logical operators are products along homologically nontrivial loops, and
its distance is the linear size $L$ of the lattice. The planar surface code replaces the torus by a square with two kinds
of boundary and encodes one qubit with distance $L$. Minimum-weight matching of the defects decodes bit flips, with a
threshold error rate below which decoding succeeds with probability tending to one.

To count possible winding errors, fix the starting vertex and lift the steps from the
torus to the square lattice. A simple loop with nonzero winding ends at a different
lift of its start. Its other vertices were distinct even before lifting. Thus the lifted
path is self-avoiding. This is where the decoding argument uses the count of walks
with unrestricted endpoint. The square-lattice connective constant is estimated
numerically at about $2.638$. Dennis, Kitaev, Landahl and Preskill distinguish the
polygon counts in their threshold estimate from the walk counts for a finite time interval.

- [Toric code](toric-code.md)
- [The toric code check operators commute](toric-code-check-operators-commute.md)
- [The toric code encodes two qubits](toric-code-encodes-two-qubits.md)
- [Logical operators of the toric code](logical-operators-of-the-toric-code.md)
- [The toric code has distance $L$](toric-code-has-distance-l.md)
- [Planar surface code](planar-surface-code.md)
- [Parameters of the planar surface code](planar-surface-code-parameters.md)
- [Surface codes on closed surfaces](surface-codes-on-closed-surfaces.md)
- [Minimum-weight decoding of the toric code](minimum-weight-decoding-of-the-toric-code.md)
- [Threshold for minimum-weight decoding of the toric code](threshold-for-minimum-weight-decoding-of-the-toric-code.md)
- [Threshold for toric-code decoding with faulty syndrome measurements](threshold-for-toric-code-decoding-with-faulty-syndrome-measurements.md)
- [Homologically nontrivial cycles on the $L \times L$ torus have length at least $L$](homologically-nontrivial-cycles-on-the-torus-have-length-at-least-l.md)
- [The probability that a fixed cycle lies in the error plus the correction](probability-that-a-fixed-cycle-lies-in-the-error-plus-the-correction.md)
- [Counting rooted self-avoiding walks](rooted-self-avoiding-walk-counts.md)
- [Elementary bounds for self-avoiding walks](elementary-bounds-for-self-avoiding-walks.md)
- [Submultiplicativity of walk counts](submultiplicativity-of-walk-counts.md)
- [The connective constant of the square lattice](square-lattice-connective-constant.md)
- [Growth rate of square-lattice walks](growth-rate-of-square-lattice-walks.md)
- [Half-space walks on the square lattice](square-lattice-half-space-walks.md)
- [Splitting a walk at its last lowest vertex](splitting-at-the-last-lowest-vertex.md)
- [The half-space walk bound](half-space-walk-bound.md)
- [The Hammersley–Welsh bound on the square lattice](hammersley-welsh-bound-on-the-square-lattice.md)
- [Minimum-weight decoding fails only on a homologically nontrivial cycle](minimum-weight-decoding-fails-only-on-a-nontrivial-cycle.md)
- [Color code](color-code.md)
- [Triangular color codes have transversal Clifford gates](triangular-color-codes-have-transversal-clifford-gates.md)
- [Lattice surgery](lattice-surgery.md)

## Related topics

- [Stabilizer codes: correctability criterion and distance](../stabilizer-codes-correctability-criterion-and-distance.md): the distance criterion used for the toric and planar codes.

## Sources

- L. Avena, M. Heydenreich, F. den Hollander, E. Verbitskiy and W. van Zuijlen, [*Random Walks*](https://prob.math.leidenuniv.nl/lecturenotes/RandomWalks.pdf), lecture notes, February 2016, §4.1, pp. 38–39, (4.1)–(4.7).
- H. Duminil-Copin, S. Ganguly, A. Hammond and I. Manolescu, [*Bounding the number of self-avoiding walks: Hammersley–Welsh with polygon insertion*](https://arxiv.org/abs/1809.00760v2), Ann. Probab. 48 (2020), 1644–1692, arXiv version 2, §1.1, Theorem 1.1.
- E. Dennis, A. Kitaev, A. Landahl and J. Preskill, [*Topological quantum memory*](https://arxiv.org/abs/quant-ph/0110143v1), J. Math. Phys. 43 (2002), 4452–4505, arXiv version 1, §§V.B–C, pp. 19–20, (55)–(58), and §VI, p. 22, discussion before (70).

- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), 2–30, arXiv:quant-ph/9707021, Section 2 of the published article (Section 1 of the arXiv version).
- E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*, J. Math. Phys. 43 (2002), 4452–4505, arXiv:quant-ph/0110143, Sections III–V.

- [Number of torus edges](card-edge.md)

- [Value of an edge index](edge-equiv-val.md)

- [Face check on amplitudes](face-check-mul-vec-apply.md)

- [Face check bit on an edge](face-check-z-edge.md)

- [Edges in a plaquette boundary](mem-plaquette-iff.md)

- [Edges in a vertex star](mem-star-iff.md)

- [Vertex check on amplitudes](vertex-check-mul-vec-apply.md)

- [Vertex check bit on an edge](vertex-check-x-edge.md)

- [Toric-code membership](mem-toric-code-iff.md)

- [Four edges per check](toric-check-support-card.md)

- [Card checks](card-checks.md)

- [Card edge](card-edge-2.md)

- [Card incident](card-incident.md)

- [Column inter cut](column-inter-cut.md)

- [Logical X commute face](logical-x-commute-face.md)

- [Logical not commute](logical-not-commute.md)

- [Mask dot](mask-dot.md)

- [Mem code iff](mem-code-iff.md)

- [Mem incident iff](mem-incident-iff.md)

- [Plaquette card](plaquette-card.md)

- [Plaquette inter cut card](plaquette-inter-cut-card.md)

- [Site commute logical Z](site-commute-logical-z.md)

- [Site face commute](site-face-commute.md)

- [Star card](star-card.md)

- [Star inter column card](star-inter-column-card.md)

- [Star inter plaquette card](star-inter-plaquette-card.md)

- [String lengths](string-lengths.md)
