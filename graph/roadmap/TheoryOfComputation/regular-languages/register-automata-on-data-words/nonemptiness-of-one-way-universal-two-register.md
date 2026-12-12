# Nonemptiness of one-way universal two-register automata is undecidable

No algorithm decides whether a given [one-way universal register automaton](one-way-universal-register-automata.md) with two registers accepts some data word.

**Theorem (Demri and Lazić).** Over finite data words, nonemptiness for one-way universal register automata with two registers is $\Sigma^0_1$-hard, and over infinite data words it is $\Sigma^1_1$-hard. In particular the problem is undecidable: there is no algorithm that, given a one-way universal two-register automaton $\mathcal{A}$ over a finite alphabet, decides whether $L^{<\omega}(\mathcal{A}) \ne \emptyset$.

The hardness is obtained by reduction from nonemptiness for Minsky counter automata, which is $\Sigma^0_1$-complete over finite words and $\Sigma^1_1$-complete over infinite words. Two registers are needed for it: with one register, nonemptiness for one-way universal register automata is decidable over finite data words, although not primitive recursive.

## Depends on

- [One-way universal register automata](one-way-universal-register-automata.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), 2009; read in the preprint [arXiv:cs/0610027v3](https://arxiv.org/abs/cs/0610027v3), whose numbering is used: Theorem 5.4 and the opening of its proof (the hardness of nonemptiness for $1\mathrm{URA}_2$, in the notation of Section 2.5, by reduction from Minsky counter automata), Theorem 2.9(a) (nonemptiness for Minsky counter automata), Theorem 4.4 with the paragraph before it and Theorem 5.2 (one register), and Section 2.7 (nonemptiness).
- Andrzej S. Murawski, Steven J. Ramsay and Nikos Tzevelekos, "Bisimilarity in fresh-register automata", *Logical Methods in Computer Science* 21(1), 2025, paper 13, doi:[10.46298/lmcs-21(1:13)2025](https://doi.org/10.46298/lmcs-21(1:13)2025); read in [arXiv:2005.06411v5](https://arxiv.org/abs/2005.06411v5), whose numbering is used: Section 8, which states that the emptiness problem for $\mathrm{URA}_2$ is undecidable and credits it to Demri and Lazić.
