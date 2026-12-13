# Nonemptiness of one-way alternating one-register automata on data ω-words is Π⁰₁-complete

Whether a one-way alternating automaton with one register accepts some data $\omega$-word is undecidable: the problem is complete for the class $\Pi^0_1$ of co-recursively-enumerable problems, already for universal automata.

**Theorem (Demri and Lazić).** Consider [one-way alternating automata with one register](one-way-alternating-one-register-automata.md) (1ARA$_1$), with their weak acceptance condition, given by finite descriptions coded as natural numbers in a standard way. The set of automata $\mathcal A$ with $L_\omega(\mathcal A)\neq\emptyset$, that is, the automata that accept at least one data $\omega$-word, is [$\Pi^0_1$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)-complete:

1. it is in $\Pi^0_1$ (Theorem 4.4);
2. it is $\Pi^0_1$-hard, and this holds already when $\mathcal A$ ranges over universal automata, those whose transition formulae contain no disjunction (Theorem 5.2).

In particular, nonemptiness of 1ARA$_1$ over data $\omega$-words is not [decidable](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [One-way alternating automata with one register on data words](one-way-alternating-one-register-automata.md)
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "We remark that, for infinite data words, it is straightforward to extend Theorems 4.3 and 4.4 to register automata with Büchi acceptance, without affecting the complexity bounds." (Demri and Lazić, Section 4, before Theorem 4.3.) Lazić recalls the result as "undecidable (more precisely, $\Pi^0_1$-hard) over infinite ones with the weak acceptance mechanism [Muller et al. 1986] and thus also with Büchi or co-Büchi acceptance" (Lazić, Section 1, "Context").

The same bounds hold for satisfiability of LTL with the freeze quantifier and one register over data $\omega$-words, which [Freeze LTL with past or a second register is Σ¹₁-complete on data words](../../../Logic/temporal-logic/temporal-logics-on-data-words/freeze-ltl-with-past-or-two-registers.md) records beside its main result. For [safety automata](safety-alternating-one-register-automata.md), which accept by the safety condition instead, nonemptiness is [EXPSPACE-complete](nonemptiness-of-safety-alternating-one-register-automata.md).

## Expansion

Both bounds go through counter automata with incrementing errors, whose counters may increase spontaneously at any time; the source shows (Theorem 2.9(b)) that their nonemptiness over infinite words, with Büchi acceptance, is $\Pi^0_1$-complete: membership by a search that, by Dickson's lemma and Kőnig's lemma, terminates exactly when no accepting infinite run exists, and hardness by adapting Ouaknine and Worrell's proof for insertion channel machines with emptiness testing, reducing from emptiness over finite words of deterministic error-free (Minsky) counter automata with two counters. For the upper bound, the proof of Theorem 4.4 computes from $\mathcal A$ an incrementing counter automaton whose language is the set of letter sequences of the data $\omega$-words $\mathcal A$ accepts: it replaces the two-player acceptance games by one-player games on sets of states with big-step successors, abstracts a set of states by counting, for each set of locations, how many data carry exactly those locations, and shows that incrementing errors do not enlarge the language. For the lower bound, the proof of Theorem 5.2 computes in logarithmic space, from an incrementing counter automaton, a universal 1ARA$_1$ over an alphabet of transitions whose accepted data $\omega$-words are the runs of the counter automaton, with data pairing increments and decrements of each counter (conditions (1), (2), (3′) and (4)–(7)). A good expansion adds pages for incrementing counter automata, for the $\Pi^0_1$-completeness of their nonemptiness over infinite words, and for the two translations.

## Sources

- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, 2009, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246); read in arXiv:cs/0610027v3 ([arXiv](https://arxiv.org/abs/cs/0610027v3)), whose numbering is used: Theorem 2.9(b) on incrementing counter automata, Theorem 4.4 with its proof, and Theorem 5.2 with its proof.
- Ranko Lazić, "Safety alternating automata on data words", *ACM Transactions on Computational Logic* 12(2), article 10, 2011, doi:[10.1145/1877714.1877716](https://doi.org/10.1145/1877714.1877716); read in arXiv:0802.4237v3 ([arXiv](https://arxiv.org/abs/0802.4237v3)): Section 1 ("Context"), which recalls the result.
