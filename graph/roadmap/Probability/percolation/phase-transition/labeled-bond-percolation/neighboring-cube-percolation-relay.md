# Relaying a percolation connection between neighboring cubes

Fix one of the cubic-lattice models with scale data from [Finite scales below a percolating parameter](finite-scales-below-a-percolating-parameter.md). Take $c_0,c_1\in\mathbb Z^3$ whose difference is $\pm(20r+1)e_i$ for some coordinate unit vector $e_i$. Put $Q_j=\Lambda_{10r}(c_j)$ and $B_j=\Lambda_{4r}(c_j)$ for $j=0,1$. The union $D=Q_0\cup Q_1$ has no missing layer of vertices between the two cubes. Fix a finite subgraph $G$ containing $D$ and all lattice edges with both endpoints in $D$. Its bits are independent and have probability $q$ when internal to $D$, including the bonds joining the two cubes in the bond model; probabilities outside $D$ may be arbitrary in $[0,1]$.

If $o$ is a vertex of $G$ outside $D$, then, for open paths in $G$,

$$
\mathbb P(o\leftrightarrow B_0,\ o\not\leftrightarrow B_1)\le13\eta.
$$

## Depends on

- [Finite scales below a percolating parameter](finite-scales-below-a-percolating-parameter.md)

## Proof depends on

- [Extending a percolation connection through a fresh region](fresh-region-connection-extension.md)

## Sources

- [The thirteen geometric interfaces](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/Relay.lean#L238-L259) and [the probability estimate in a signed coordinate frame](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/RelayProbability.lean#L209-L216), [applied to that chain](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/RelayProbability.lean#L236-L289).
- [Public `CriticalZ3` verification record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), for the fixed Lean solution; run 38017370880 records acceptance by Lean and nanoda.
- [Critical bond and site percolation on the cubic lattice](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf) (September 24, 2026 preprint), §5, Lemma 5.1 and Table 1.
