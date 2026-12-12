# Negated containment constraints normalize to decomposed languages

Every negated containment constraint is equisatisfiable with either the formula true or a finite disjunction of constraints whose variable languages each have one nontrivial strongly connected component.

A variable is *finite* when its regular language is finite. It is *decomposed* when its language is represented by a deterministic finite automaton with one initial state, one final state and one nontrivial maximal strongly connected component. A [negated containment constraint](negated-containment-constraints.md) is *normalized* when a variable occurs, no variable is finite and every variable is decomposed.

**Lemma.** Given

$$
\varphi=\neg\operatorname{Contains}(N,H)\wedge\Phi_L,
$$

one can effectively construct either true or a finite disjunction $\bigvee_i\varphi_i$ of normalized negated containment constraints such that $\varphi$ is satisfiable if and only if $\bigvee_i\varphi_i$ is satisfiable.

The transformation claims equisatisfiability, not logical equivalence of the formulas under the same assignments.

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)
- [Flat regular languages for negated containment](negated-containment-flat-regular-languages.md)

## Proof depends on

None.

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 2.1, Lemma 3; Appendix A, proof of Lemma 3.
