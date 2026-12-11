# Proof obligations for undecidability of quantified array folds logic

Daca, Henzinger and Kupriyanov propose a reduction from Hilbert's tenth problem to satisfiability of array folds logic with an existential block followed by a universal block. Their array is existentially chosen; the universally quantified variable is an integer index. Addition is already in the logic. The remaining arithmetic proof obligation is to give a formula with this prefix that represents multiplication: for every $x,y,z\in\mathbb N$ (including zero), it must have a model with these values exactly when $x=y\cdot z$.

## Depends on

- [Array folds logic](array-folds-logic.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Some multi-stack machine has an undecidable halting set](../../computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## Expansion

Distinguish the [window test printed in the proof](quantified-window-fold-test.md) from a proof that multiplication is representable. The latter needs both directions: every product must admit witnesses, and every satisfying choice of witnesses must yield a product. The undecidability of Hilbert's tenth problem is the starting point of the reduction, not a proof of this arithmetic step.

## Remarks

The source's claims beyond the statement above. “Array Folds Logic with an $\exists^*\forall^*$ quantifier prefix is undecidable.” — Daca, Henzinger and Kupriyanov, §4.1, Theorem 2.

## Sources

- Przemysław Daca, Thomas A. Henzinger and Andrey Kupriyanov, [“Array Folds Logic”](https://doi.org/10.1007/978-3-319-41540-6_13), CAV 2016, pp. 230–248, §4.1, Theorem 2 and its proof (Hilbert's tenth problem and the intended multiplication encoding). [Author version, p. 14](https://arxiv.org/pdf/1603.06850v3#page=14).
