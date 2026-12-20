# Medvedev spectrum of finite-type subshifts

Fix a nonempty finite generating set $S$ of a group $G$, the quotient map $\rho:F(S)\to G$ from the free group, and a finite nonempty alphabet $A$. For a subshift $X\subseteq A^G$ put

$$
\widehat X=\{x\circ\rho:x\in X\},\qquad m(X)=m(\widehat X).
$$

Index the coordinates by reduced words in length-lexicographic order for a fixed order of the letters. Encode each symbol by a distinct binary block of fixed positive length. A computable configuration here means an $x$ whose pullback is computable: given a word $w$, output $x(\rho(w))$.

Write $M_{\mathrm{SFT}}(G)$ for the set of these degrees as $X$ ranges over **nonempty** subshifts of finite type (SFTs) on $G$, allowing the finite alphabet to vary.

## Depends on

- [Finitely generated group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Free group](../../../GroupTheory/free-groups/free-group.md)
- [Subshifts of finite type on a finitely generated group](../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
- [Medvedev degrees of mass problems](medvedev-reducibility.md)

## Proof depends on

None.

## Sources

- S. Barbieri and N. Carrasco-Vargas, [*Medvedev degrees of subshifts on groups*](https://arxiv.org/abs/2406.12777v2), Theoretical Computer Science 1086 (2026), 116251, arXiv:2406.12777v2 numbering, §§2.2–2.3 and Definition 2.5, pp. 4–5, and Definitions 3.1 and 3.3, pp. 6–7.
