# Equivalence of erasing pattern languages with length constraints

Fix a finite terminal alphabet $\Sigma$ with $|\Sigma|\ge 2$. Given two patterns with length constraints $(\alpha,\ell_\alpha)$ and $(\beta,\ell_\beta)$ over $\Sigma$, it is undecidable whether

$$
L_E(\alpha,\ell_\alpha)=L_E(\beta,\ell_\beta).
$$

Here substitutions may erase variables. Undecidability holds even when both patterns are terminal-free and each length constraint consists of a single system of linear Diophantine inequalities, with no disjunction.

## Proof idea

The authors construct patterns from a nondeterministic two-counter automaton $A$ without input. The second pattern uses Freydenberger and Reidenbach's tester pairs $\gamma_i,\delta_i$; the length constraints select a suffix block. The inclusion $L_E(\beta,\ell_\beta)\subseteq L_E(\alpha,\ell_\alpha)$ always holds. A word in $L_E(\alpha,\ell_\alpha)$ but not in $L_E(\beta,\ell_\beta)$ exists if and only if $A$ has an accepting computation. Thus the two languages are equal exactly when the set of accepting computation encodings $\mathrm{ValC}(A)$ is empty.

## Depends on

- [Pattern languages with length constraints](pattern-languages-with-length-constraints.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of nondeterministic two-counter automata without input](two-counter-automaton-emptiness.md)
- [Freydenberger–Reidenbach tester pairs for erasing equivalence](erasing-tester-pairs.md)

## Sources

- Dirk Nowotka and Max Wiedenhöft, [“The Equivalence Problem of E-Pattern Languages with Length Constraints Is Undecidable”](https://doi.org/10.4230/LIPIcs.CPM.2025.4), CPM 2025, Theorem 8 and its proof, pp. 4:7–4:9; Appendix C, pp. 4:20–4:21, for larger alphabets.
