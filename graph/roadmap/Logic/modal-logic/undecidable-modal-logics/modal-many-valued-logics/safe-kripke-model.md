# Safe many-valued Kripke model

Let $A$ be an $\mathrm{FL}_{ew}$-algebra. An $A$-Kripke model $M=(W,R,e)$ has a nonempty set $W$ of worlds, a binary relation $R\subseteq W\times W$, and a valuation $e:W\times\mathrm{Var}\to A$. The accessibility relation is two-valued even when $A$ is not. Formula evaluation extends $e$ by interpreting the constants and binary connectives pointwise by the corresponding operations of $A$, and by the clauses

$$
e(v,\square\alpha)=\inf_{vRw} e(w,\alpha),\qquad e(v,\lozenge\alpha)=\sup_{vRw} e(w,\alpha).
$$

The empty infimum is $1$ and the empty supremum is $0$. A model is *safe* when these infima and suprema exist in $A$ at every world for every formula. For a class $\mathsf A$ of algebras, $K_{\mathsf A}$ is the class of all safe $A$-Kripke models for $A\in\mathsf A$, and $\omega K_{\mathsf A}$ consists of those with finitely many worlds (not necessarily a finite algebra).

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Bounded commutative integral residuated lattice](flew-algebra.md)
- [Many-valued modal formula](modal-formula.md)

## Proof depends on

None.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, Definition 2.3, notation and footnote 11 (p. 1583); footnote 1 (p. 1577) for the two-valued accessibility relation.
