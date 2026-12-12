# Terminal-free non-erasing inclusion with length constraints

Fix a finite alphabet $\Sigma$ with $|\Sigma|\ge 2$. Given two terminal-free patterns with length constraints $(\alpha,\ell_\alpha)$ and $(\beta,\ell_\beta)$, it is undecidable whether

$$
L_{NE}(\alpha,\ell_\alpha)\subseteq L_{NE}(\beta,\ell_\beta).
$$

Both patterns are nonempty words of variables. Substitutions map their variables to nonempty words over $\Sigma$. The problem remains undecidable when neither length constraint contains a disjunction.

## Proof idea

For two letters the result already holds without length constraints, by Saarela's theorem. For larger alphabets Nowotka and Wiedenhöft adapt Bremer and Freydenberger's binary construction using the fixed universal machine $U_{15,2}$. Given an initial configuration $I$, the patterns test for a halting computation of that machine from $I$: inclusion fails exactly when such a computation exists. In the larger-alphabet construction a new variable for each additional letter has substitution length one.

## Depends on

- [Pattern languages with length constraints](pattern-languages-with-length-constraints.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Binary terminal-free non-erasing pattern inclusion](binary-terminal-free-non-erasing-inclusion.md)
- [Bremer–Freydenberger bounded-variable binary inclusion](bounded-variable-binary-pattern-inclusion.md)
- [Bremer–Freydenberger patterns for terminal-free non-erasing inclusion](non-erasing-tester-pairs.md)
- [Neary–Woods small universal Turing machines](../../../turing-machines/universal-machines/small-universal-turing-and-register-machines/neary-woods-small-universal-turing-machines.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Dirk Nowotka and Max Wiedenhöft, [“The Equivalence Problem of E-Pattern Languages with Length Constraints Is Undecidable”](https://doi.org/10.4230/LIPIcs.CPM.2025.4), CPM 2025, §3, Theorem 10, Corollary 11 and Theorem 12, pp. 4:9–4:11; Appendices B and D, pp. 4:19–4:22.
