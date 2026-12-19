# Uniform split PDL-tableaux

A [split PDL-tableau](split-pdl-tableau.md) $\mathcal{T} = (V, \lessdot, r, \Lambda, L)$ is *uniform* if it satisfies the following two conditions at its interior nodes (the nodes at which a rule $L(s)$ is applied). Because every node label $\Lambda(s)$ of $\mathcal{T}$ is a [split sequent](split-sequent.md) obeying the single-loaded-formula invariant, whenever a component $\Lambda_i(s)$ is loaded it contains a unique negated [loaded formula](loaded-formulas.md) $\neg\xi$ ($\xi \in \underline{\mathcal{F}}$) and the opposite component $\Lambda_{3-i}(s)$ is automatically unloaded (free):

- **(U1)** For every interior node $s \in V$ and $i \in \{1, 2\}$, if the component $\Lambda_i(s)$ is [loaded](split-sequent.md) and the unloaded component $\Lambda_{3-i}(s)$ is not [basic](basic-set.md), then $L(s)$ is a [local split rule](local-split-rules.md) applied to a formula in the unloaded component $\Lambda_{3-i}(s)$.
- **(U2)** For all interior nodes $s, t \in V$ and $i \in \{1, 2\}$, if $\Lambda_i(s) = \Lambda_i(t)$ is loaded and not basic (as a possibly loaded sequent, i.e., $(\Lambda_i(s))^-$ is not basic), and the unloaded components $\Lambda_{3-i}(s)$ and $\Lambda_{3-i}(t)$ are both basic, then $L(s) = L(t)$ and the rule applications at $s$ and at $t$ act on the same principal formula in the loaded component $\Lambda_i(s) = \Lambda_i(t)$.

A *uniform closed split PDL-tableau* is a [split PDL-tableau](split-pdl-tableau.md) that is both uniform and closed. In particular, every node of a uniform closed split PDL-tableau has at most one loaded component, with at most one negated loaded formula $\neg\xi$ ($\xi \in \underline{\mathcal{F}}$) in it.

## Remarks

The source's claims beyond the statement above. Definition 8.11 (p. 23:68) states U1 and U2 for nodes $s, t \in \mathcal{T}$ without explicitly restricting to interior nodes, and refers to the component other than the loaded $\Lambda_i(s)$ as the unloaded component; by Definition 8.2 (p. 23:65), $L$ assigns a rule only to interior nodes. Remark 8.12 (p. 23:68) states that condition U1 is not explicitly used in the proofs, and serves to simplify the formulation of condition U2 by ensuring that all local rules are applied to the unloaded component before synchronizing rule applications in the loaded component.

## Depends on

- [Basic sets of PDL formulas](basic-set.md)
- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Split sequents](split-sequent.md)
- [Split tableaux over a set of inference rules](split-tableau.md)
- [Local split rules and local split PDL-tableaux](local-split-rules.md)
- [Split PDL-tableaux and closed split PDL-tableaux](split-pdl-tableau.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 8, Definition 8.2, p. 23:65, and Section 8.1, Definition 8.11 and Remark 8.12, p. 23:68.
