# Nonemptiness of one-way universal two-register automata is undecidable

No algorithm decides whether a given [one-way universal register automaton](one-way-universal-register-automata.md) with two registers accepts some finite data word.

**Theorem (Demri and Lazić).** Over finite data words, nonemptiness for one-way universal register automata with two registers is $\Sigma^0_1$-hard, and over infinite data words it is $\Sigma^1_1$-hard. Hardness is under [many-one reductions](../../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md) in both cases: every recursively enumerable set many-one reduces to the first problem, and every $\Sigma^1_1$ problem to the second. In particular the problem over finite data words is undecidable: there is no algorithm that, given a one-way universal two-register automaton $\mathcal{A}$ over a finite alphabet, decides whether $L^{<\omega}(\mathcal{A}) \ne \emptyset$.

## Depends on

- [One-way universal register automata](one-way-universal-register-automata.md)
- [The arithmetical class $\Sigma_n$](../../../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [m-complete for the recursively enumerable sets](../../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../../equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)

## Remarks

The source's claims beyond the statement above, in the numbering of arXiv:cs/0610027v3. With one register instead of two, nonemptiness over finite data words becomes decidable. Write $1\mathrm{ARA}_1$ and $1\mathrm{URA}_1$ for the one-way alternating and the one-way universal register automata with one register, and $\mathrm{LTL}^{\downarrow}_1$ for the source's freeze LTL with one register.

- Upper bounds (Theorem 4.4): nonemptiness for $1\mathrm{ARA}_1$ and satisfiability for $\mathrm{LTL}^{\downarrow}_1(\mathsf{X}, \mathsf{U})$ are decidable over finite data words and lie in $\Pi^0_1$ over infinite ones.
- Lower bounds (Theorem 5.2): already nonemptiness for $1\mathrm{URA}_1$ and satisfiability for $\mathrm{LTL}^{\downarrow}_1(\mathsf{X}, \mathsf{F})$ are not primitive recursive over finite data words, and they are $\Pi^0_1$-hard over infinite ones.
- Counter automata (Theorem 2.9(a)): for counter automata without errors, which the source calls Minsky, nonemptiness is $\Sigma^0_1$-complete over finite words and $\Sigma^1_1$-complete over infinite words. The two-register hardness above is reduced from this problem.

## Sources

- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246); read in arXiv:cs/0610027v3 ([arXiv](https://arxiv.org/abs/cs/0610027v3)), whose numbering is used: Theorem 5.4 and its proof (the hardness of nonemptiness for $1\mathrm{URA}_2$, in the notation of Section 2.5), Section 2.7 (nonemptiness), and, for the remarks, Theorem 2.9(a), Theorem 4.4 and Theorem 5.2.
- Andrzej S. Murawski, Steven J. Ramsay and Nikos Tzevelekos, "Bisimilarity in fresh-register automata", *Logical Methods in Computer Science* 21(1), 2025, paper 13, doi:[10.46298/lmcs-21(1:13)2025](https://doi.org/10.46298/lmcs-21(1:13)2025); read in [arXiv:2005.06411v5](https://arxiv.org/abs/2005.06411v5), whose numbering is used: Section 8, which states that the emptiness problem for $\mathrm{URA}_2$ is undecidable and credits it to Demri and Lazić.
