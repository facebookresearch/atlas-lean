# The PHFL successor formula preserves the number encoding

Let $n\in\mathbb N=\{0,1,2,\ldots\}$, and let $\varphi$ be a PHFL formula of type $\mathrm{Prop}$ on $M_*$. Evaluate it under any assignment of semantic values of the declared types to its free variables. Suppose its values at $s_0$ and $s'_0$ are $2^{-n}$ and $1-2^{-n}$, respectively; the other state values are unrestricted. Write $E$ for the one-step expectation modality on $M_*$. Under the same assignment, the formula $E((E\varphi\wedge(p_1\vee p'_1))\vee p_0)$ has values $2^{-(n+1)}$ at $s_0$ and $1-2^{-(n+1)}$ at $s'_0$.

## Depends on

- [Four-state Markov chain for the PHFL arithmetic encoding](phfl-arithmetic-chain.md)
- [Formula](formula.md)
- [Type Domain](type-domain.md)
- [Semantics](semantics.md)

## Proof depends on

None.

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", Logical Methods in Computer Science 17(4), 2021, doi:10.46298/lmcs-17(4:15)2021, arXiv:2011.14303v4, Section 4.2, successor calculation, pp. 15:13–15:14.
