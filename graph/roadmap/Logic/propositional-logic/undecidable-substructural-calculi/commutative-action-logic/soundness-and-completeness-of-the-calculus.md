# Soundness and completeness of CommACT for commutative action lattices

A sequent is derivable in $\mathbf{CommACT}$ exactly when it is true in every commutative action lattice under every valuation.

Valuations and truth of a sequent in a [commutative action lattice](commutative-action-lattice.md) are as on [the soundness and completeness of $\mathbf{CommACT}_\omega$](soundness-and-completeness-of-the-infinitary-calculus.md): a valuation $v : \mathrm{Var} \to \mathcal{A}$ extends to formulas homomorphically, with $\multimap$ read as the residual, a sequent $A_1, \ldots, A_n \vdash B$ with $n \geq 1$ is true under $v$ when $\bar v(A_1) \cdot \ldots \cdot \bar v(A_n) \preceq \bar v(B)$, and ${} \vdash B$ is true under $v$ when $\mathbf{1} \preceq \bar v(B)$.

**Theorem (Kuznetsov).** A sequent is derivable in [$\mathbf{CommACT}$](commutative-action-logic-calculus.md) if and only if it is true under every valuation in every commutative action lattice.

## Depends on

- [The calculus CommACT](commutative-action-logic-calculus.md)
- [Commutative action lattices](commutative-action-lattice.md)
- [Soundness and completeness of CommACTω for star-continuous commutative action lattices](soundness-and-completeness-of-the-infinitary-calculus.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "This axiomatization of Kleene star exactly corresponds to its definition as $a^* = \min_\preceq \{ b \mid \mathbf{1} \preceq b \mbox{ and } a \cdot b \preceq b \}$. Thus, soundness and completeness are established by a standard Lindenbaum – Tarski argument" (Section 2.1, p. 5).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.1, Theorem 3, pp. 5–6.
