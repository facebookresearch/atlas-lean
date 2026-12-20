# Functional weighted automaton

Functionality bounds the number of distinct values of accepting runs on each word by one.

**Definition.** Let $V \in \{\mathrm{Sum}, \mathrm{Avg}, \mathrm{Ratio}\}$ and let $A$ be a $V$-automaton with a finite set of
states and decidable equality of states and of letters, as in [Quantitative language of an automaton](quantitative-language-of-an-automaton.md). Then $A$ is
*functional* if for every finite word $w$ over $\Sigma$ the set

$$
\{ v \mid v \text{ is the value of an accepting run of } A \text{ on } w \}
$$

has at most one element, possibly none. The source requires this for the words $u \dashv$ with no $\dashv$ in $u$;
here it is required for every finite word, including the empty word.

See [Functionality, run by run](../part-02/functional-iff.md) for the pairwise formulation and
[Value of a functional automaton](../part-02/quant-lang-eq-run-value.md) for the common value on an accepted word.

## Sources

- E. Filiot, R. Gentilini, J.-F. Raskin, "Quantitative languages defined by functional automata", *Logical Methods in Computer Science* 11(3), article 14 (2015), [arXiv:1111.0862v4](https://arxiv.org/abs/1111.0862v4): Section 2, pp. 5–6 (the relation $R^V_A$ induced by $A$ and functionality).
