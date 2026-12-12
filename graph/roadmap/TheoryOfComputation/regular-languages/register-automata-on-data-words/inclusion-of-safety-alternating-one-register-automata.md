# Inclusion of safety alternating one-register automata is decidable but not primitive recursive

Whether every data $\omega$-word accepted by one safety one-way alternating automaton with one register is accepted by another is decidable, but no algorithm decides it within a primitive recursive bound.

**Theorem (Lazić).** The inclusion problem for [safety one-way alternating automata with one register](safety-alternating-one-register-automata.md) (safety 1ARA$_1$), which asks, given two such automata $\mathcal A_1$ and $\mathcal A_2$ over the same alphabet, whether $L(\mathcal A_1)\subseteq L(\mathcal A_2)$, is

1. [decidable](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), and
2. not primitive recursive: no algorithm decides it in time bounded by a primitive recursive function of the sizes of $\mathcal A_1$ and $\mathcal A_2$

(Theorem 5.1).

## Depends on

- [Safety alternating automata with one register on data ω-words](safety-alternating-one-register-automata.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Theorem 5.1 also states that "refinement for safety LTL$^{\downarrow}_1$(X, R)", validity of an implication between two sentences of the safety fragment of future-time LTL with the freeze quantifier and one register, is decidable and not primitive recursive; and the source establishes "that already satisfiability for negations of safety sentences is not primitive recursive, and hence also universality for safety 1ARA$_1$" (Section 1, "Contribution"). By contrast, [nonemptiness of safety 1ARA$_1$](nonemptiness-of-safety-alternating-one-register-automata.md) is EXPSPACE-complete.

## Expansion

For decidability, the proof of Theorem 5.1 dualizes $\mathcal A_2$ and reads the dual with the co-safety condition, which by Löding and Thomas recognizes the complement of $L(\mathcal A_2)$; it forms the intersection automaton $\mathcal A_\cap$ with $\mathcal A_1$, whose accepting runs eventually contain only states of $\mathcal A_1$, and translates it as in Theorem 3.2 into a safety counter automaton with incrementing errors and nondeterministic transfers, with an extra pass-through state recording that all counters of $\mathcal A_2$ are zero. A saturation of the reachable configurations, which terminates by Dickson's lemma, and the run-length bound from the proof of Theorem 3.3 then decide whether such a configuration with an infinite continuation is reachable. For the lower bound, it reduces in logarithmic space, through refinement for safety LTL$^{\downarrow}_1$(X, R), from satisfiability over finite data words of LTL$^{\downarrow}_1$(X, F), which Demri and Lazić show is not primitive recursive. A good expansion adds pages for the complementation of safety automata by co-safety duals, for the counter-automaton saturation, and for the logical reduction.

## Sources

- Ranko Lazić, "Safety alternating automata on data words", *ACM Transactions on Computational Logic* 12(2), article 10, 2011, doi:[10.1145/1877714.1877716](https://doi.org/10.1145/1877714.1877716); read in arXiv:0802.4237v3 ([arXiv](https://arxiv.org/abs/0802.4237v3)), whose numbering is used: Section 1 ("Contribution") and Section 5 (Theorem 5.1 with its proof).
- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, 2009, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246); read in arXiv:cs/0610027v3 ([arXiv](https://arxiv.org/abs/cs/0610027v3)): Theorem 5.2, used for the lower bound.
