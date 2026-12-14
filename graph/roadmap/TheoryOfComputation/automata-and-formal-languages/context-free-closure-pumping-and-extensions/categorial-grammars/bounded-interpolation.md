# Occurrence-bounded interpolation for the Lambek calculus

For each primitive type $p_i$, let $\sigma_i(A)$ be the number of occurrences of $p_i$ in a type $A$, and extend $\sigma_i$ additively to finite sequences of types. If $\Phi$ is nonempty and $\Gamma\,\Phi\,\Delta\to C$ is derivable in the Lambek calculus, then there is a type $B$ such that

1. $\Phi\to B$ is derivable;
2. $\Gamma\,B\,\Delta\to C$ is derivable; and
3. for every $i$,

    $$
    \sigma_i(B)\leq \min\bigl(\sigma_i(\Phi),\sigma_i(\Gamma\,\Delta\,C)\bigr).
    $$

## Depends on

- [Types of the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/ltype.md)
- [Derivability in the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)

## Proof depends on

- [Cut elimination for the Lambek calculus](cut-elimination.md)

## Proof sketch

By cut elimination, take a cut-free derivation and induct on it, with the induction hypothesis strengthened to every split of an antecedent into $\Gamma$, nonempty $\Phi$ and $\Delta$. For each last-rule case, apply the strengthened hypothesis to its premise or premises and reconstruct the conclusion with the corresponding Lambek rule; additivity of the occurrence counters gives the displayed bound.

## Remarks

The source's claims beyond the statement above. Pentus writes: “This lemma is a slight modification of the Interpolation theorem for the Lambek calculus proved by Dirk Roorda in [10, p. 84]. The only difference is that Roorda allows also sequents with empty antecedents to occur in derivations. We omit the straightforward proof by induction on a cut-free derivation of $\Gamma\,\Phi\,\Delta\to C$.” (Section 3, p. 431.)

## Sources

- M. Pentus, "Lambek grammars are context free", in *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science (LICS 1993)*, IEEE, 1993, 429–433, [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565). Section 3, Lemma 3, p. 431.
- D. Roorda, *Resource Logics: Proof-theoretical Investigations*, PhD thesis, University of Amsterdam, 1991. Chapter V, Section 7, “Appendix: Towards the Lambek calculus”, Theorem, p. 84; the occurrence bound is the Mat condition of Section 2.2, p. 63.
