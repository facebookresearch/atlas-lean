# Decision-tree depth of a Boolean function

Let $E$ be a finite set of coordinates and let $f\colon\{0,1\}^E\to\{0,1\}$ be a total
Boolean function. A deterministic binary decision tree has leaves labelled by bits and
internal nodes labelled by coordinates in $E$. To evaluate the tree at an input $x$, start
at the root. At a node labelled $i$, follow the child for the bit $x_i$; at a leaf, return
its label. The tree computes $f$ if its output equals $f(x)$ for every input $x$.

The depth of a leaf is zero. The depth of an internal node is one plus the maximum of the
depths of its two subtrees. The **decision-tree depth** $D(f)$ is the least depth among all
trees computing $f$. Trees need not avoid repeated coordinates. The empty coordinate set
is allowed; its only input is the empty assignment, and a leaf computes any function on it.

## Related topics

- [Boolean degree](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/boolean-degree.md) and the [unique multilinear extension](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/multilinear-extension.md)
- [Sensitivity, block sensitivity, and certificates](sensitivity-and-certificates.md)
- [Output-specific certificate complexity](output-specific-certificate-complexity.md)
- [A tree attains the minimum depth](exists-tree-decision-tree-depth.md)

## Sources

- H. Buhrman and R. de Wolf, [Complexity measures and decision tree complexity: a survey](https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf), *Theoretical Computer Science* 288(1), 2002, pp. 21–43, §3.1.
