# Split PDL-tableaux and closed split PDL-tableaux

A *split PDL-tableau* for a [split sequent](split-sequent.md) $\Gamma_1; \Gamma_2$ is a [split tableau](split-tableau.md) $\mathcal{T} = (V, \lessdot, r, \Lambda, L)$ over the [split PDL-rules](split-modal-rules.md) that obeys the local-rule restriction of [Local split rules and local split PDL-tableaux](local-split-rules.md) (for $i \in \{1, 2\}$, no child of an $(L+)_i$-node is expanded by $(L-)_i$) together with the two stopping conditions:

- **(T1S)** every [loaded-path repeat](split-repeat.md) in $\mathcal{T}$ is a leaf;
- **(T2S)** every [free repeat](split-repeat.md) in $\mathcal{T}$ is a leaf.

A split PDL-tableau is *closed* if every leaf of $\mathcal{T}$ is either a [closed node](split-repeat.md) or a [loaded-path repeat](split-repeat.md). A split PDL-tableau that is not closed is *open*.

In particular, because every node label (including the root $\Gamma_1; \Gamma_2$) is a [split sequent](split-sequent.md) and every [split PDL-rule](split-modal-rules.md) preserves the single-loaded-formula invariant, at each node there is at most one pair $(i,\neg\xi)$ consisting of a side $i$ and a negated [loaded formula](loaded-formulas.md) $\neg\xi$ on that side, with $\xi \in \underline{\mathcal{F}}$. A one-node tree labelled by a split sequent $\Gamma_1; \Gamma_2$ is a closed split PDL-tableau if $\Gamma_1 \cup \Gamma_2$ is closed and an open split PDL-tableau otherwise (a pair of sequents with a negated loaded formula in each component, or two negated loaded formulas in one component, is not a split sequent and therefore has no split PDL-tableau); a loaded repeat whose path from its companion contains a free node is not required by (T1S) or (T2S) to be a leaf.

## Remarks

The source's claims beyond the statement above. Lemma 8.9 (p. 23:67) states that every split PDL-tableau is finite, and Lemma 8.10 (p. 23:67) states that for every tableau over the split PDL-rules and nodes $s \le t$, $\operatorname{voc}(\Lambda_i(s)) \supseteq \operatorname{voc}(\Lambda_i(t))$ for each $i \in \{1, 2\}$.

## Depends on

- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Split sequents](split-sequent.md)
- [Split tableaux over a set of inference rules](split-tableau.md)
- [Local split rules and local split PDL-tableaux](local-split-rules.md)
- [Split modal rules and split PDL-rules](split-modal-rules.md)
- [Closed nodes, repeats, companions and loaded-path repeats in split tableaux](split-repeat.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 4.1, p. 23:36 (remark after Definition 4.5), and Section 8, Definitions 8.7–8.8 and Lemmas 8.9–8.10, p. 23:67.
