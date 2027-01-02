# Equivalence of register automata over polynomials with composition is undecidable

For register automata whose registers hold univariate rational polynomials updated with addition, multiplication and composition, equivalence is undecidable already for deterministic automata on words, and functionality already over a one-letter alphabet.

Let $\mathcal C=(\mathbb Q[x],+,\times,\circ)$ be the [composition algebra](composition-algebra.md) and consider [bottom-up register automata](bottom-up-register-automaton.md) over $\mathcal C$.

**Theorem.** Instances are finite: each transition carries a polynomial function of $\mathcal C$ given by a term over $+$, $\times$, $\circ$ and the register variables, whose constants are polynomials in $\mathbb Q[x]$ given by their lists of rational coefficients; output functions are given the same way.

1. The equivalence problem for deterministic register automata over $\mathcal C$ is undecidable already when the input alphabet is monadic: no algorithm decides, given two deterministic automata over $\mathcal C$ with the same ranked input alphabet, whose input symbols have rank at most $1$, whether they define the same partial function.
2. Functionality of register automata over $\mathcal C$ is undecidable already for a monadic input alphabet made of one unary letter $a$ and one constant $\bot$, i.e. inputs $a^k\bot$.

Functionality and equivalence of functional automata over $\mathcal C$ are undecidable.

## Depends on

- [Bottom-up register automaton](bottom-up-register-automaton.md)
- [Composition algebra](composition-algebra.md)
- [Polynomial functions](is-polynomial.md)
- [Determinism](deterministic.md)
- [Monadic input](monadic.md)
- [Functionality](functional.md)
- [Equivalence problem](equivalence-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The register automaton of a two-counter machine detects computations reaching the last state](two-counter-runs-and-nonzero-outputs.md)
- [The one-letter guessing automaton is functional exactly when the last state is unreachable](one-letter-guessing-automaton-functionality.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Remarks

The source's claims beyond the statement above. Without composition, functionality and equivalence of functional automata are decidable over the polynomial ring $(\mathbb Q[X],+,\times)$ in a finite set $X$ of variables (Theorem 4), and over every algebra $\mathcal A$ that this ring simulates (Corollary 5), meaning that some map from $\mathcal A$ to a power $\mathbb Q[X]^k$ turns each operation of $\mathcal A$ into a polynomial function of the ring (Definition 1). The source reduces equivalence of macro tree transducers to equivalence of register automata over polynomials with composition (p. 14).

## Sources

- Adrien Boiret, Radosław Piórkowski and Janusz Schmude, "Reducing Transducer Equivalence to Register Automata Problems Solved by \"Hilbert Method\"", in *FSTTCS 2018*, LIPIcs 122, 2018, pp. 48:1–48:16, doi:[10.4230/LIPIcs.FSTTCS.2018.48](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48); numbering of arXiv:1806.04361v2 ([arXiv](https://arxiv.org/abs/1806.04361v2)): Section 4: Theorem 17 (functionality and equivalence of functional automata over $(\mathbb Q[x],+,\times,\circ)$ are undecidable) with the reduction of macro tree transducers before it, p. 14, the definition of two-counter machines and their reachability problem, pp. 14–15, and Theorem 20 at the end of the section with its proof, p. 17 (deterministic monadic equivalence and one-letter functionality); the decidable case over $(\mathbb Q[X],+,\times)$ is Theorem 4, and Corollary 5 at the end of Section 2, p. 7, transfers it to the algebras that $\mathbb Q[X]$ simulates (Definition 1, p. 3).
