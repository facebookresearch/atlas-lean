# Frame correspondence for diamond and falsity

A CK frame $F=(W,e,\le,R)$ validates $N_\Diamond$, the formula $\Diamond\bot\to\bot$, if and only if

$$
\forall w\in W\;\bigl((\forall u\in W\ (w\le u\Rightarrow uRe))\Rightarrow w=e\bigr).
$$

## Proof sketch

Since $e$ alone forces $\bot$, the CK diamond clause says that $w$ forces $\Diamond\bot$ exactly when every extension of $w$ has an $R$-edge to $e$. The condition says that such a $w$ must force $\bot$. Requiring this of every $w$ gives validity of the implication. Forbidding all edges to $e$ from other worlds is sufficient but not necessary.

## Depends on

- [CK birelational models and frame validity](ck-birelational-model.md)
- [Hilbert derivability in IK, for the additional axiom schemata](ik-derivability.md)

## Proof depends on

None.

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, Definition V.1, Proposition V.2, Example V.4 and Proposition V.6; [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF pp. 5–6.
