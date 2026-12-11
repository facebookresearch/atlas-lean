# Finite codes for anchored planar boundary trails

Identify $\mathbb Z^2$ with the lower-left corners of unit squares in the plane. For a finite set $X\subseteq\mathbb Z^2$ of squares containing the square at $(0,0)$, direct each square's four sides counterclockwise and keep a side only if the square across it is not in $X$. A side is identified by the square on its left and its direction index, in the order bottom, right, top, left.

For each integer $n\ge0$, take the codes consisting of an initial corner $(a,h)$ with $0\le a<2n$ integral and $h\in\{0,1\}$, and a word of $n$ steps chosen from east, north, west and south. There are exactly $4n\,4^n$ codes of length $n$. Some $n>0$ and some such code trace $n$ distinct directed sides of the boundary of $X$.

## Depends on

- None.

## Proof depends on

- None.

## Sources

- [Directed boundary convention](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/PlanarBoundary.lean#L12-L26), [code and its traced sides](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/PlanarBoundary.lean#L292-L305), [exact count and boundary witness](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/PlanarBoundary.lean#L359-L367).
- [Public `CriticalZ3` verification record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), for the fixed Lean solution; run 38017370880 records acceptance by Lean and nanoda.
- [Critical bond and site percolation on the cubic lattice](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf) (September 24, 2026 preprint), §3.1, Lemma 3.1, for the related simple-cycle count; the directed-trail code and count above follow the Lean source.
