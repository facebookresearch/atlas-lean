# Atomic query answering in future TEL◯ is PTIME-complete

[Temporal atomic query answering](temporal-atomic-query-answering.md) with TBoxes of the [future fragment](future-fragment.md) of TEL◯ is P-complete in combined complexity and in data complexity:

1. the problem of deciding, given a TBox $\mathcal T$ of the future fragment, a [temporal ABox](temporal-abox.md) $\mathcal A$ and a fact $A(a, n)$, whether $(\mathcal T, \mathcal A) \models A(a, n)$ in the sense of [entailment in TEL◯](tel-next-entailment.md), is in P and is P-hard;
2. for every TBox $\mathcal T$ of the future fragment, the problem of deciding, given a temporal ABox $\mathcal A$ and a fact $A(a, n)$, whether $(\mathcal T, \mathcal A) \models A(a, n)$ is in P, and for some TBox $\mathcal T$ of the future fragment this problem is P-hard.

Here a problem is in [P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md) when the decision problem that holds of exactly the bitstrings coding, as on [temporal atomic query answering](temporal-atomic-query-answering.md), its inputs with answer yes is in P, and it is *P-hard* when every decision problem in P is [log-space many-one reducible](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md) to it. The page reads P-completeness for data complexity as item 2, and assumes that P-hardness refers to log-space many-one reductions.

## Remarks

The source's claims beyond the statement above. Remark 29 (p. 7) explains that numbers are encoded in unary, as in Gutiérrez-Basulto et al. (its reference [27]): with $n$ written in binary in $\bigcirc^n$, the grammar obtained from a TBox would be exponentially larger, since $c^n$ is a word of length $n$, and the source's algorithms would be exponentially slower in $|\mathcal T|$. The source does not say which reductions its hardness refers to; the page adds that they are log-space many-one reductions.

## Depends on

- [Temporal atomic query answering](temporal-atomic-query-answering.md)
- [The future fragment of TEL◯](future-fragment.md)
- [Temporal ABoxes](temporal-abox.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [The complexity class P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Log-space many-one reductions](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Proof depends on

- [Entailment in TEL◯ coincides with derivability](entailment-iff-derivable.md)
- [From future TEL◯-TBoxes to unary conjunctive grammars](future-tbox-to-unary-conjunctive-grammar.md)
- [The length of a power of a word](../../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/length-to-list-pow.md)

## Informally uses

- [Binary length and powers of two](../../../../../SetTheory/number-systems/binary-length-and-powers-of-two.md)

## Expansion

The proof sketch of Theorem 27 (Section 5.2, p. 6) uses two results that no page states. For the upper bounds, it reduces the problem in polynomial time to membership of a word in the language of a conjunctive grammar, which it decides in polynomial time by the source's Theorem 6 (p. 3); Theorem 6 states that this membership problem is P-complete, and the source credits it to the two papers of A. Okhotin named under Sources (its references [36] and [37]). For the lower bounds, it points to the corresponding results for the atemporal description logic $\mathcal{EL}$ and cites the article of Calvanese, De Giacomo, Lembo, Lenzerini and Rosati named under Sources (its reference [19]). A good expansion lists under `## Proof depends on` a page for each of the two results, from a source that settles it: that membership of a given word in the language of a given conjunctive grammar is decidable in polynomial time, and that atomic query answering (instance checking) with $\mathcal{EL}$ TBoxes of a form that the future fragment contains is P-hard under log-space many-one reductions, in data complexity and in combined complexity.

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Theorem 27 and its proof sketch, Section 5.2, pp. 6–7, with the full proof in Appendix F.1, Lemmas F.1 and F.2, pp. 15–19, and Remark 29, p. 7. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), which assumes throughout that every role name of a TBox is rigid (Section 3, p. 8234), states the case of TBoxes without local role names as Theorem 9, p. 8235. The source cites its lower bound from D. Calvanese, G. De Giacomo, D. Lembo, M. Lenzerini and R. Rosati, *Data complexity of query answering in description logics*, *Artificial Intelligence* 195, 2013, pp. 335–360, doi:[10.1016/j.artint.2012.10.003](https://doi.org/10.1016/j.artint.2012.10.003), and the polynomial-time membership test for conjunctive grammars that its upper bound uses (its Theorem 6) from A. Okhotin, *A recognition and parsing algorithm for arbitrary conjunctive grammars*, *Theoretical Computer Science* 302(1), 2003, pp. 365–399, and A. Okhotin, *A simple P-complete problem and its language-theoretic representations*, *Theoretical Computer Science* 412(1), 2011, pp. 68–82.
