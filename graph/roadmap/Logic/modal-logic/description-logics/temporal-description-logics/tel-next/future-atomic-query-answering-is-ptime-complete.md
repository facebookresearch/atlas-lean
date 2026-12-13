# Atomic query answering in future TEL◯ is PTIME-complete

[Temporal atomic query answering](temporal-atomic-query-answering.md) with TBoxes of the [future fragment](future-fragment.md) of TEL◯ is P-complete in combined complexity and in data complexity:

1. the problem of deciding, given a TBox $\mathcal T$ of the future fragment, a [temporal ABox](temporal-abox.md) $\mathcal A$ and a fact $A(a, n)$, whether $(\mathcal T, \mathcal A) \models A(a, n)$ in the sense of [entailment in TEL◯](tel-next-entailment.md), is in P and is P-hard;
2. for every TBox $\mathcal T$ of the future fragment, the problem of deciding, given a temporal ABox $\mathcal A$ and a fact $A(a, n)$, whether $(\mathcal T, \mathcal A) \models A(a, n)$ is in P, and for some TBox $\mathcal T$ of the future fragment this problem is P-hard.

Here a problem is in [P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md) when the decision problem that holds of exactly the bitstrings coding, as on [temporal atomic query answering](temporal-atomic-query-answering.md), its inputs with answer yes is in P, and it is *P-hard* when every decision problem in P is [log-space many-one reducible](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md) to it. The page reads P-completeness for data complexity as item 2, and assumes that P-hardness refers to log-space many-one reductions.

## Remarks

The source states: "Theorem 27. TAQA with $\mathcal{TEL}^{\bigcirc}_{\mathit{future}}$-TBoxes is P-complete, both for combined and data complexity." (Section 5.2, p. 6), and its proof sketch begins: "The lower bounds hold already for the description logic $\mathcal{EL}$ (without temporal operators) [19]." (p. 6). The source does not say which reductions its hardness refers to; the page adds that they are log-space many-one reductions.

The source's claims beyond the statement above. "Following Gutiérrez-Basulto et al. [27], we assume a unary encoding of numbers. If sequences $\bigcirc\cdots\bigcirc$ were written as $\bigcirc^n$ with $n$ encoded in binary, translating a TBox into a grammar would cause an exponential blow-up (since $c^n$ is actually a word of length $n$), making our algorithms exponentially slower w.r.t. $|\mathcal T|$." (Remark 29, p. 7).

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

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Theorem 27 and its proof sketch, Section 5.2, pp. 6–7, with the full proof in Appendix F.1, Lemmas F.1 and F.2, pp. 15–19, and Remark 29, p. 7. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), which assumes throughout that all role names in TBoxes are rigid (Section 3, p. 8234), states the case of TBoxes without local role names as Theorem 9, p. 8235. The source cites its lower bound from D. Calvanese, G. De Giacomo, D. Lembo, M. Lenzerini and R. Rosati, "Data complexity of query answering in description logics", *Artificial Intelligence* 195, 2013, pp. 335–360, doi:[10.1016/j.artint.2012.10.003](https://doi.org/10.1016/j.artint.2012.10.003), and the polynomial-time membership test for conjunctive grammars that its upper bound uses (its Theorem 6) from A. Okhotin, "A recognition and parsing algorithm for arbitrary conjunctive grammars", *Theoretical Computer Science* 302(1), 2003, pp. 365–399, and A. Okhotin, "A simple P-complete problem and its language-theoretic representations", *Theoretical Computer Science* 412(1), 2011, pp. 68–82.
