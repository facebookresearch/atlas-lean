# Soundness and completeness of CommACTω for star-continuous commutative action lattices

A sequent is derivable in $\mathbf{CommACT}_\omega$ exactly when it is true in every commutative $*$-continuous action lattice under every valuation.

Let $\mathcal{A}$ be a [commutative action lattice](commutative-action-lattice.md). A *valuation* is a map $v : \mathrm{Var} \to \mathcal{A}$; it extends to formulas of [$\mathbf{CommACT}_\omega$](infinitary-commutative-action-logic-calculus.md) by $\bar v(\mathbf{0}) = \mathbf{0}$, $\bar v(\mathbf{1}) = \mathbf{1}$, $\bar v(A \multimap B) = \bar v(A) \multimap \bar v(B)$, $\bar v(A \cdot B) = \bar v(A) \cdot \bar v(B)$, $\bar v(A \vee B) = \bar v(A) \vee \bar v(B)$, $\bar v(A \wedge B) = \bar v(A) \wedge \bar v(B)$ and $\bar v(A^*) = \bar v(A)^*$. A sequent $A_1, \ldots, A_n \vdash B$ with $n \geq 1$ is *true* under $v$ when $\bar v(A_1) \cdot \ldots \cdot \bar v(A_n) \preceq \bar v(B)$ (the order of the factors does not matter, as $\cdot$ is commutative), and ${} \vdash B$ is true under $v$ when $\mathbf{1} \preceq \bar v(B)$.

**Theorem (Kuznetsov).** A sequent is derivable in $\mathbf{CommACT}_\omega$ if and only if it is true under every valuation in every commutative [$*$-continuous action lattice](star-continuous-action-lattice.md).

## Depends on

- [The infinitary calculus CommACTω](infinitary-commutative-action-logic-calculus.md)
- [Commutative action lattices](commutative-action-lattice.md)
- [Star-continuous action lattices](star-continuous-action-lattice.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "The “only if” part (soundness) is proved by (transfinite) induction on the structure of derivation. For the “if” part (completeness), we use the standard Lindenbaum – Tarski canonical model construction." (proof of Theorem 1, p. 5).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.1, Theorem 1 and its proof, pp. 4–5.
