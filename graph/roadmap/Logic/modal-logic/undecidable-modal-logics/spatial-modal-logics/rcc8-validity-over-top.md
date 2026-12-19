# RCC8 modal validity over all topological spaces

Let $A$ be a set of propositional variables in a universe $u$ (possibly empty, finite, countable or uncountable), and let $\varphi$ be a formula of $\mathcal{L}_{\mathrm{RCC8}}$ over $A$ (as in [modal logics of topological relations](modal-logics-of-topological-relations.md)). The formula $\varphi$ is *valid over $\mathcal{TOP}$* if it is valid in the class [$\mathcal{TOP}$](full-topological-region-structures.md) of all full regular closed concrete region structures $\mathfrak{R}(\mathfrak{T}, \mathfrak{T}_{\mathrm{reg}})$ on nonempty [topological spaces](../../../../Topology/topological-spaces/topological-space.md) $\mathfrak{T}$ in the same universe $u$ as $A$: for every structure $S \in \mathcal{TOP}$ in universe $u$, every valuation of $A$ on $S$, and every region $w$ of $S$, $\varphi$ holds at $w$.

## Remarks

The set of formulas satisfying this validity predicate is the logic $L_{\mathrm{RCC8}}(\mathcal{TOP})$ of Lutz and Wolter (§4, p. 10), generalized from countably many propositional variables (§3, p. 7) to an arbitrary set $A$ of variables in universe $u$ and with the ambient spaces restricted to that same universe $u$. For the unpacked characterization over all nonempty topological spaces in universe $u$, see [Valid Top iff](../valid-top-iff.md).

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, [doi:10.2168/LMCS-2(2:5)2006](https://doi.org/10.2168/LMCS-2(2:5)2006), [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2): Section 2, p. 6 ($\mathcal{TOP}$), Section 3, p. 7 (the modal language) and Section 4, pp. 9–10 ($L_{\mathrm{RCC8}}(\mathcal{TOP})$).
