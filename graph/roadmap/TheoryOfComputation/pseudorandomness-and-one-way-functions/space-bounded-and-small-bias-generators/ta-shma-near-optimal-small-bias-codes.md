# Ta-Shma: explicit almost optimal ε-balanced codes

Ta-Shma constructed explicit ε-balanced binary codes whose rate nearly matches the Gilbert–Varshamov bound, equivalently ε-biased sets of size almost n/ε².

**Theorem (Ta-Shma, 2017).** For every $\varepsilon > 0$ and $n$ there is an explicit (polynomial-time constructible) multiset $S$ of elements of $\{0,1\}^n$, of size $|S| = O(n/\varepsilon^{2 + o(1)})$ counted with multiplicity, that is $\varepsilon$-biased: for every nonzero $a \in \mathbb{F}_2^n$, $|\mathbb{E}_{s}(-1)^{\langle a, s \rangle}| \le \varepsilon$ for $s$ a uniformly random element of $S$ counted with multiplicity, where $o(1) \to 0$ as $\varepsilon \to 0$. Equivalently there are explicit binary linear codes in which every nonzero codeword has relative weight in $[(1 - \varepsilon)/2, (1 + \varepsilon)/2]$, with rate $\Omega(\varepsilon^{2 + o(1)})$.

## Expansion

Start from an explicit code of constant bias and amplify its bias by taking parities along walks in an expander graph, as in Rozenman–Wigderson amplification; the naive walk loses a square in the rate. Ta-Shma uses walks on the $s$-wide replacement product of two expanders, in which the small graph's steps are themselves pseudorandom, and shows that the parity of $t$ steps has bias roughly $\lambda^{(1 - o(1)) t}$ while the number of walks grows only by the degree of the large graph per step.

Key unstated prerequisites needed before this node is ready for formalization:

- Bias amplification by parities along expander walks.
- The wide replacement product of expander graphs and its spectral analysis.

## Depends on

- [Small-bias distribution and generator](small-bias-distributions.md)

## Proof depends on

- [Small-bias distribution and generator](small-bias-distributions.md)

## Sources

- A. Ta-Shma, "Explicit, almost optimal, epsilon-balanced codes", Proceedings of the 49th Annual ACM Symposium on Theory of Computing (STOC 2017), 238–251, [doi:10.1145/3055399.3055408](https://doi.org/10.1145/3055399.3055408) (main theorem, stated in the abstract and Section 1).
