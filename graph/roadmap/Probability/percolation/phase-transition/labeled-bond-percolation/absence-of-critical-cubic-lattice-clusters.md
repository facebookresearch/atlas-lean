# No infinite critical bond or site cluster on the cubic lattice

In nearest-neighbor Bernoulli bond percolation on $\mathbb Z^3$ at the bond critical probability, with probability one the bond cluster of every vertex is finite. In nearest-neighbor Bernoulli site percolation on $\mathbb Z^3$ at the site critical probability, with probability one the site cluster of every vertex is finite. In each case the critical probability is the infimum of parameters in $[0,1]$ for which the origin cluster has a positive probability of being infinite; for an empty parameter set the convention is infimum zero. A closed site has the empty cluster. The two almost-sure statements concern different product laws, without requiring a coupling.

## Depends on

- [Cubic bond and site percolation and their origin thresholds](cubic-bond-and-site-laws.md)

## Proof depends on

- [Bernoulli critical probability below one for $d \ge 2$](../bounds-on-the-critical-probability/pc-lt-one-of-two-le-via-fk.md)
- [The cubic site critical probability is below one](cubic-site-critical-probability-below-one.md)
- [Lowering a percolating parameter on the cubic lattice](lowering-a-percolating-parameter.md)

## Sources

- [Formalization scope](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/213.md).

- [The origin-critical statements](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/Main.lean#L13-L30), [probability invariance and the almost-sure theorem `OAI.CriticalZ3.critical_no_infinite`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/Main.lean#L69-L110), and [the comparator's laws and separate critical probabilities](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CriticalZ3.lean#L9-L54).
- [Public `CriticalZ3` verification record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), for the fixed Lean solution; run 38017370880 records acceptance by Lean and nanoda.
- [Critical bond and site percolation on the cubic lattice](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf) (September 24, 2026 preprint), Theorem 1.1 and §6.3.
- H. Duminil-Copin, *Sixty years of percolation*, Proceedings of the International Congress of Mathematicians (ICM 2018), 2829–2856 (2019), [Sections 1.2 and 1.3.1](https://arxiv.org/abs/1712.04651v1), for the historical conjectures.
