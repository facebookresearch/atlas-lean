# Complementation preserves minimum leaf size

For every integer $d\ge 2$ and every nonconstant Boolean function $f$, let $\neg f$ be its pointwise complement. The minimum numbers of input leaves needed to compute $f$ and its complement at depth $d$ are equal:

$$
L_d(f)=L_d(\neg f).
$$

## Depends on

- [Minimum leaf size of a depth-bounded formula](formula-leaf-size.md)

## Proof depends on

De Morgan's laws for finite disjunctions and conjunctions.

## Sources

- In Mathlib: [complement of a finite supremum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Lattice/Fold.lean#L421 "Finset.compl_sup") and [complement of a finite infimum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Lattice/Fold.lean#L425 "Finset.compl_inf").
- Rahul Ilango, [*Approaching MCSP from Above and Below*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Lemma 2.2, p. 34:12.
