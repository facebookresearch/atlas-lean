# The PHFL comparison formula tests natural-number order

Let $n,m\in\mathbb N=\{0,1,2,\ldots\}$ and let $\varphi,\psi$ be PHFL formulas of type $\mathrm{Prop}$ on $M_*$ in a common type environment. Fix any assignment of semantic values of the declared types to their free variables. At the pair of states $(s_0,s'_0)$, suppose $\varphi$ takes the values $(2^{-n},1-2^{-n})$ and $\psi$ takes the values $(2^{-m},1-2^{-m})$. Their values at the other states are unrestricted. Write $E$ for the one-step expectation modality. Then $[E((E\varphi\wedge p_1)\vee(\psi\wedge p'_0))]_{\ge 1/2}$ has value $1$ at $s_0$ if $n\le m$, and value $0$ there otherwise.

## Depends on

- [Four-state Markov chain for the PHFL arithmetic encoding](phfl-arithmetic-chain.md)
- [Formula](formula.md)
- [Type Domain](type-domain.md)
- [Semantics](semantics.md)
- [Threshold](threshold.md)

## Proof depends on

None.

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", Logical Methods in Computer Science 17(4), 2021, doi:10.46298/lmcs-17(4:15)2021, arXiv:2011.14303v4, Section 4.2, comparison calculation, p. 15:14.
