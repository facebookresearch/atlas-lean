# Closed nodes, repeats, companions and loaded-path repeats in split tableaux

Let $\mathcal{T} = (V, \lessdot, r, \Lambda, L)$ be a [split tableau](split-tableau.md) over the [split PDL-rules](split-modal-rules.md), with left and right [split sequent](split-sequent.md) components $\Lambda_1(v)$ and $\Lambda_2(v)$ at each node $v \in V$.

- A node $t \in V$ is *closed* if the union $\Lambda_1(t) \cup \Lambda_2(t)$ is a [closed sequent](closed-sequent.md) (that is, $\bot \in \Lambda_1(t) \cup \Lambda_2(t)$, or $\{\varphi, \neg\varphi\} \subseteq \Lambda_1(t) \cup \Lambda_2(t)$ for some formula $\varphi$, whether in the same component or across opposite components). Otherwise $t$ is *open*.
- A node $s \in V$ is *free* if $\Lambda_1(s) \cup \Lambda_2(s)$ is a free sequent (contains no negated [loaded formula](loaded-formulas.md) $\neg\xi$ with payload $\xi \in \underline{\mathcal{F}}$), and *loaded* otherwise. Because every node label $\Lambda(s)$ is a [split sequent](split-sequent.md) obeying the single-loaded-formula invariant, every loaded node has exactly one loaded component containing a unique negated loaded formula $\neg\xi$ ($\xi \in \underline{\mathcal{F}}$), and its opposite component is free.
- A node $t \in V$ is a *repeat* if there exists a proper ancestor $s < t$ in $(V, \lessdot, r)$ with $\Lambda_1(t) = \Lambda_1(s)$ and $\Lambda_2(t) = \Lambda_2(s)$ (componentwise equality). In that case, the unique ancestor $s < t$ with this property nearest to $t$ is called the *companion* of $t$, denoted $c(t)$.
- A repeat $t \in V$ is a *loaded-path repeat* if every node on the path from $c(t)$ to $t$ (including both endpoints $c(t)$ and $t$) is loaded.
- A repeat $t \in V$ is a *free repeat* if $t$ is a free node (as in the unsplit Definition 4.3, p. 23:36).

A loaded repeat whose path from $c(t)$ to $t$ passes through at least one free node is neither a loaded-path repeat nor a free repeat.

## Remarks

The source's claims beyond the statement above. Immediately after Definition 8.6 (p. 23:67), the source defines a *cluster* of a split tableau, analogously to Definition 4.17 (p. 23:41), as a maximal strongly connected subset of nodes after adding an edge from each leaf that is a loaded-path repeat to its companion.

## Depends on

- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Closed and open sequents](closed-sequent.md)
- [Split sequents](split-sequent.md)
- [Split tableaux over a set of inference rules](split-tableau.md)
- [Split modal rules and split PDL-rules](split-modal-rules.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 4.1, Definition 4.3 and the remark after Definition 4.5, p. 23:36, and Section 8, Definition 8.6, p. 23:67.
