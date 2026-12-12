# Non-erasing equivalence with regular and length constraints

Fix a finite terminal alphabet $\Sigma$ with $|\Sigma|\ge 2$. Given two patterns with regular and length constraints $(\alpha,r_\alpha,\ell_\alpha)$ and $(\beta,r_\beta,\ell_\beta)$, it is undecidable whether

$$
L_{NE}(\alpha,r_\alpha,\ell_\alpha)=L_{NE}(\beta,r_\beta,\ell_\beta).
$$

The problem remains undecidable when both patterns are terminal-free. The substitutions here are non-erasing and must satisfy both types of constraint; disjunctions of systems of length inequalities are allowed.

## Proof idea

Given a nondeterministic two-counter automaton $A$ without input, the authors construct patterns whose non-erasing languages are equal exactly when $A$ has no accepting computation. In this construction the first pattern has no constraints; the second uses regular constraints and a disjunction of systems of length inequalities. The patterns constructed with terminals can then be replaced by terminal-free ones using singleton regular constraints.

## Depends on

- [Pattern languages with regular and length constraints](pattern-languages-with-regular-and-length-constraints.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of nondeterministic two-counter automata without input](two-counter-automaton-emptiness.md)
- [Eliminating terminals with singleton regular constraints](eliminating-terminals-with-singleton-constraints.md)

## Sources

- Dirk Nowotka and Max Wiedenhöft, [“The Equivalence Problem of E-Pattern Languages with Length Constraints Is Undecidable”](https://doi.org/10.4230/LIPIcs.CPM.2025.4), CPM 2025, §4, Theorem 19 and its proof, pp. 4:12–4:14; Corollary 16 and the paragraph after Theorem 19 for the terminal-free restriction.
