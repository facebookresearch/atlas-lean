# Split tableaux over a set of inference rules

Given a set $\mathsf{L}$ of schematic inference rules on [split sequents](split-sequent.md), a *split tableau* $\mathcal{T}$ for a split sequent $\Gamma_1; \Gamma_2$ over $\mathsf{L}$ is a tuple $(V, \lessdot, r, \Lambda, L)$ such that:

- $(V, \lessdot, r)$ is a rooted tree (as in [Sequents and tableaux over a set of inference rules](tableau-over-rules.md));
- $L$ assigns a rule $L(v) \in \mathsf{L}$ to every interior node $v \in V$;
- $\Lambda$ assigns a split sequent $\Lambda(v)$ to every node $v \in V$, with $\Lambda(r) = \Gamma_1; \Gamma_2$;
- for every interior node $u \in V$ with children $v_1, \ldots, v_n$, the transition $\Lambda(u) / \Lambda(v_1) \mid \cdots \mid \Lambda(v_n)$ is a rule instance of $L(u)$, respecting all side conditions and the convention that the principal formula is not an element of the context of the component on which the rule acts.

For a node $v \in V$ with $\Lambda(v) = \Gamma_1; \Gamma_2$, write $\Lambda_1(v) := \Gamma_1$ for its *first* (or *left*) *component* and $\Lambda_2(v) := \Gamma_2$ for its *second* (or *right*) *component*. Because every node label $\Lambda(v)$ is a [split sequent](split-sequent.md), every node of a split tableau (including the root of a single-node tableau) satisfies the single-loaded-formula invariant: there is at most one pair $(i,\neg\xi)$ with $i \in \{1,2\}$, $\xi \in \underline{\mathcal{F}}$ and $\neg\xi \in \Lambda_i(v)$, so at most one component is loaded and, when loaded, it contains a unique negated loaded formula. A single-node tree $V = \{r\}$ with $\Lambda(r) = \Gamma_1; \Gamma_2$ (a split sequent) and empty $L$ is a split tableau for $\Gamma_1; \Gamma_2$ over any $\mathsf{L}$.

## Depends on

- [Sequents and tableaux over a set of inference rules](tableau-over-rules.md)
- [Split sequents](split-sequent.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 2.3, p. 23:12 (rule instances), and Section 8, Definition 8.2, p. 23:65.
