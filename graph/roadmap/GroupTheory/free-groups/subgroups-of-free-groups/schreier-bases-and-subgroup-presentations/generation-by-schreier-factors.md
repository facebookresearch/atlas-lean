# Schreier generators from a finite right transversal

Let $G$ be a group with decidable equality, let $H\le G$, and let $T,X\subseteq G$ be finite sets. Suppose $X$ generates $G$, $1\in T$, and each right coset of $H$ contains exactly one member of $T$. Write $\overline{g}$ for that member of $Hg$. The elements $tx(\overline{tx})^{-1}$ for $t\in T$ and $x\in X$ generate the whole group $H$.

## Sources

Source: A. Hulpke, [*Notes on Computational Group Theory*](https://www.math.colostate.edu/~hulpke/CGT/cgtnotes.pdf), Spring 2010, §I.4, Lemma I.16, pp. 8–9.

Source: The Mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Subgroup.closure_mul_image_eq_top'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Schreier.lean#L132 "Subgroup.closure_mul_image_eq_top'") (finite sets, with decidable equality for their operations).
