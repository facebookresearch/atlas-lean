# Temporal atomic query answering

*Temporal atomic query answering* (TAQA) is the problem of deciding, given a knowledge base $(\mathcal T, \mathcal A)$ of a [TEL◯-TBox](tel-next-tbox.md) $\mathcal T$ and a [temporal ABox](temporal-abox.md) $\mathcal A$, and a fact $A(a, n)$ with $A \in \mathsf{N_C}$, $a \in \mathsf{N_I}$ and $n \in \mathbb Z$, whether $(\mathcal T, \mathcal A) \models A(a, n)$ in the sense of [entailment in TEL◯](tel-next-entailment.md). TAQA *with* a class of TBoxes, such as the TBoxes of the [future fragment](future-fragment.md), takes $\mathcal T$ from that class; for TBoxes extended with [rigid concept names](rigid-concept-names.md), entailment is read with the models that respect the rigid concept names.

In *combined complexity* the size of an input is $|\mathcal T| + |\mathcal A| + |A(a, n)|$. In *data complexity* the TBox is fixed: for a fixed TBox $\mathcal T$, the problem is to decide, given a temporal ABox $\mathcal A$ and a fact $A(a, n)$, whether $(\mathcal T, \mathcal A) \models A(a, n)$.

The page assumes that the names of each kind (individual names, concept names, rigid role names and local role names) are indexed by the natural numbers, with the rigid concept names, where they are used, forming a decidable set of indices. It assumes that an input is written as a bitstring in which each name is given by its kind and the binary numeral of its index and each integer by its sign and its absolute value in unary, and that these bitstrings are coded by natural numbers in the standard way. A set of inputs is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source states: "The *temporal atomic query answering* (TAQA) problem is that of deciding, given a temporal KB $(\mathcal T, \mathcal A)$ and a fact $A(a, n)$, whether $(\mathcal T, \mathcal A) \models A(a, n)$. We consider *combined complexity*, where the size of the input is $|\mathcal T|+|\mathcal A|+|A(a, n)|$, and *data complexity*, where $\mathcal T$ is fixed." (Section 2.1, paragraph "Query answering and ultimately periodic TBoxes", p. 3). On the unary encoding it states: "Following Gutiérrez-Basulto et al. [27], we assume a unary encoding of numbers. If sequences $\bigcirc\cdots\bigcirc$ were written as $\bigcirc^n$ with $n$ encoded in binary, translating a TBox into a grammar would cause an exponential blow-up (since $c^n$ is actually a word of length $n$), making our algorithms exponentially slower w.r.t. $|\mathcal T|$." (Remark 29, p. 7). The source does not say how inputs are coded for an algorithm; the page adds the coding above.

## Depends on

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)
- [Temporal ABoxes](temporal-abox.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [The future fragment of TEL◯](future-fragment.md)
- [TEL◯ with rigid concept names](rigid-concept-names.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 2.1, paragraph "Query answering and ultimately periodic TBoxes", p. 3, and Remark 29, p. 7. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), gives the same definition in Section 2, p. 8233.
