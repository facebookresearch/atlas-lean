# Occurrence-bounded interpolation for the Lambek calculus

For each primitive type $p_i$, let $\sigma_i(A)$ be the number of occurrences of $p_i$ in a type $A$, and extend $\sigma_i$ additively to finite sequences of types. If $\Phi$ is nonempty and $\Gamma\,\Phi\,\Delta\to C$ is derivable in the Lambek calculus, then there is a type $B$ such that

1. $\Phi\to B$ is derivable;
2. $\Gamma\,B\,\Delta\to C$ is derivable; and
3. for every $i$,

    $$
    \sigma_i(B)\leq \min\bigl(\sigma_i(\Phi),\sigma_i(\Gamma\,\Delta\,C)\bigr).
    $$

## Depends on

- [Types of the Lambek calculus](../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/ltype.md)
- [Derivability in the Lambek calculus](../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)

## Proof depends on

- [Cut elimination for the Lambek calculus](cut-elimination.md)

## Proof sketch

Pentus obtains this nonempty-antecedent version by the same induction on a cut-free derivation as Roorda's interpolation theorem, with the displayed occurrence bound on the interpolant.

## Sources

- M. Pentus, "Lambek grammars are context free", in *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science (LICS 1993)*, IEEE, 1993, 429–433, [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565). Section 3, Lemma 3, p. 431.
- D. Roorda, *Resource Logics: Proof-theoretical Investigations*, PhD thesis, University of Amsterdam, 1991, p. 84, cited by Pentus for the interpolation theorem whose nonempty-antecedent modification is stated as Lemma 3.
