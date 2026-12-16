# Extending a percolation connection through a fresh region

Fix one of the two cubic-lattice models and scale data $a,K,R,r,q,\delta,\eta,\tau,\gamma$ as in [Finite scales below a percolating parameter](finite-scales-below-a-percolating-parameter.md). Let $G$ be a finite subgraph of the cubic lattice containing all vertices of a set $D$ and every lattice edge internal to $D$. Give the bits independent probabilities in $[0,1]$, all equal to $q$ on bits internal to $D$. Fix a source $o$ in $G$ outside $D$, a vertex target set $T$, and a finite nonempty rectangular box $B$ with integer endpoints. Let $B^{(R)}$ be the box obtained by extending both ends of each coordinate interval by $R$.

Suppose $B^{(R)}\subseteq D$. At each $u\in B^{(R)}$, some cube $\Lambda_n(u)$ with $n\in\{2r,2r+1,10r\}$ lies in $D$ and has a quarter-face contained in $T$. With $\leftrightarrow$ denoting open paths in $G$, one has

$$
\mathbb P(o\leftrightarrow B,\ o\not\leftrightarrow T)<\eta.
$$

## Depends on

- [Finite scales below a percolating parameter](finite-scales-below-a-percolating-parameter.md)

## Proof depends on

- [Finite bond and site failure comparison](finite-percolation-failure-comparison.md)
- [Harris inequality for finitely dependent increasing events](../../../correlation-inequalities/harris-fkg-bk/harris-inequality/ih-harris-of-finite-depends-on.md)

## Sources

- [`LatticeGraph.extension_bound`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/Extension.lean#L169-L184) and [the specialization `ScaleData.extension_interface`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/RelayProbability.lean#L137-L159).
- [Public `CriticalZ3` verification record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), for the fixed Lean solution; run 38017370880 records acceptance by Lean and nanoda.
- [Critical bond and site percolation on the cubic lattice](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf) (September 24, 2026 preprint), §4, Lemma 4.1 (the statement above uses the source-outside-$D$ hypothesis of the checked specialization).
