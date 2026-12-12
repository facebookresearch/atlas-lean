# Lu–Reingold–Vadhan–Wigderson: extractors optimal up to constant factors

Lu, Reingold, Vadhan and Wigderson constructed seeded randomness extractors that are optimal up to constant factors, with logarithmic seed length and output linear in the min-entropy.

**Theorem (Lu–Reingold–Vadhan–Wigderson, 2003).** For every constant error $\varepsilon > 0$ and all $n$ and $k \le n$ there is an explicit $(k, \varepsilon)$-extractor $\mathrm{Ext} : \{0,1\}^n \times \{0,1\}^{d} \to \{0,1\}^{m}$ with seed length $d = O(\log n)$ and output length $m = \Omega(k)$: for every distribution $X$ on $\{0,1\}^n$ of min-entropy at least $k$, $\mathrm{Ext}(X, U_d)$ is $\varepsilon$-close to uniform on $\{0,1\}^m$.

## Expansion

The construction combines condensers and block-source extraction. A condenser transforms a source of min-entropy $k$ into a shorter source of constant entropy rate using a short seed; a constant-rate source is then split into a block source by a careful recursive partition, and block sources are extracted with short seeds by composing extractors. The main innovation is a condenser with constant-factor entropy loss based on error-correcting codes and a win-win analysis of whether a source splits evenly.

Key unstated prerequisites needed before this node is ready for formalization:

- Seeded extractors, condensers and block sources.
- Composition of extractors for block sources with short seeds.

## Depends on

- [Radhakrishnan–Ta-Shma seed-length and entropy-loss lower bounds for extractors](radhakrishnan-ta-shma-extractor-lower-bounds.md)

## Proof depends on

- [Radhakrishnan–Ta-Shma seed-length and entropy-loss lower bounds for extractors](radhakrishnan-ta-shma-extractor-lower-bounds.md)

## Sources

- C.-J. Lu, O. Reingold, S. Vadhan and A. Wigderson, "Extractors: optimal up to constant factors", Proceedings of the 35th Annual ACM Symposium on Theory of Computing (STOC 2003), 602–611, [doi:10.1145/780542.780630](https://doi.org/10.1145/780542.780630) (main theorem, stated in the abstract and Section 1).
