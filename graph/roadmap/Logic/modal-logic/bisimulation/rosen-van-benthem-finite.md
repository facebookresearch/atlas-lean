# Rosen's van Benthem theorem over finite structures

A first-order formula in one free variable is invariant under bisimulation on finite Kripke structures exactly when it is equivalent on finite Kripke structures to a basic modal formula, so van Benthem's characterization survives restriction to finite models.

**Theorem (Rosen, 1997).** Let $\varphi(x)$ be a first-order formula in the language of Kripke structures (one binary accessibility relation and unary predicates for the propositions). Suppose that for all finite pointed Kripke structures $(\mathcal K, s)$ and $(\mathcal K', s')$ that are bisimilar, $\mathcal K \models \varphi(s)$ if and only if $\mathcal K' \models \varphi(s')$. Then there is a basic modal formula $\psi$ such that $\mathcal K \models \varphi(s) \iff (\mathcal K, s) \models \psi$ for every finite pointed Kripke structure $(\mathcal K, s)$; the converse holds because modal formulas are bisimulation-invariant.

## Expansion

The classical proofs combine the compactness theorem with saturated models. Compactness fails when only finite structures are admitted, so these proofs do not restrict to them; saturation is not the obstacle, since every finite structure is saturated. Rosen's argument shows that a bisimulation-invariant first-order formula of quantifier rank $q$ is already invariant under $\ell$-bisimulation for some $\ell$ depending on $q$, by unravelling finite structures into trees, pruning to bounded depth and making many disjoint copies so that Ehrenfeucht–Fraïssé games cannot distinguish them; properties of finite pointed structures that are invariant under $\ell$-bisimulation are expressible by modal formulas of depth at most $\ell$, because $\varphi$ involves only finitely many propositions and over a finite set of propositions there are, up to equivalence, only finitely many modal formulas of depth at most $\ell$.

Key unstated prerequisites needed before this node is ready for formalization:

- Bounded bisimulation $\sim_\ell$ and its characterization by modal formulas of depth $\ell$ over a finite set of propositions
- Tree unravellings and disjoint-copy constructions preserving first-order types of bounded rank

## Depends on

None.

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Sources

- E. Rosen, "Modal logic over finite structures", Journal of Logic, Language and Information 6(4) (1997), 427–439, [doi:10.1023/A:1008275906015](https://doi.org/10.1023/A:1008275906015) (main theorem).
