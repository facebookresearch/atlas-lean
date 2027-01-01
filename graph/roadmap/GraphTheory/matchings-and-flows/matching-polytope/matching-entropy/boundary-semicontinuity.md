# Lower semicontinuity of matching entropy at the boundary

The following is claimed in the openai/math matching-entropy formal development (revision 3344da59).

Let $P$ be the labelled perfect-matching polytope of a finite loopless multigraph with an even number of vertices. For $x\in P$, let $H(x)$ be the supremum of the Shannon entropies of matching laws with edge marginals $x$, using natural logarithms and $0\log 0=0$. Then $H$ is lower semicontinuous on all of $P$: for every $x\in P$ and every $r<H(x)$, all $y\in P$ sufficiently close to $x$ satisfy $H(y)>r$. The neighborhood is relative to $P$, so this includes boundary marginals.

## Depends on

- [Labelled Perfect Matching Polytope](../labelled-perfect-matching-polytope.md)

## Proof depends on

- [An entropy-maximizing law at fixed matching marginals](maximizing-law.md)

## Sources

- [Radial extension in the matching polytope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Face.lean#L262-L306).
- [Mixing inequality and `maxMatchingEntropy_lowerSemicontinuousOn`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Continuity.lean#L19-L60); [nonnegativity of maximum entropy](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Entropy.lean#L151-L156).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
