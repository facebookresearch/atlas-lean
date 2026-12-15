# From future TEL◯-TBoxes to unary conjunctive grammars

There is an algorithm that, given a TBox $\mathcal T$ of the [future fragment](future-fragment.md) of TEL◯, constructs in time polynomial in $|\mathcal T|$ a [conjunctive grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/conjunctive-grammars-over-a-unary-alphabet/conjunctive-grammars.md) $G_{\mathcal T}$ with a set $N$ of nonterminals over the one-letter alphabet $\{c\}$ (its start symbol is not used) such that for all concept names $A, B \in \mathsf{N_C}(\mathcal T)$ there is a nonterminal $N_{AB} \in N$ with

$$
c^n \in L_{G_{\mathcal T}}(N_{AB}) \iff \mathcal T \models A \sqsubseteq \bigcirc^n B \qquad \text{for every } n \in \mathbb N,
$$

where $L_{G_{\mathcal T}}(N_{AB})$ is the language of the nonterminal $N_{AB}$ and $\models$ is [entailment in TEL◯](tel-next-entailment.md).

## Remarks

The source states: "Theorem 10 (TBoxes to Grammars). For every $\mathcal{TEL}^{\bigcirc}_{\mathit{future}}$-TBox $\mathcal T$, one can construct in polynomial time a unary conjunctive grammar $G_{\mathcal T} = (N, \{c\}, R)$ such that for any $A, B \in \mathsf{N_C}(\mathcal T)$, there is $N_{AB} \in N$ such that $c^n \in L_{G_{\mathcal T}}(N_{AB})$ iff $\mathcal T \models A \sqsubseteq \bigcirc^n B$." (Section 3, p. 4), and, on grammars: "When the start symbol is not specified, we write $G = (N, \Sigma, R)$." (Section 2.2, p. 3).

## Depends on

- [The future fragment of TEL◯](future-fragment.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [Conjunctive grammars](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/conjunctive-grammars-over-a-unary-alphabet/conjunctive-grammars.md)

## Proof depends on

- [Entailment in TEL◯ coincides with derivability](entailment-iff-derivable.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Theorem 10, Lemma 11 and Definition 12, Section 3, p. 4, with the proofs in Appendix D.1, pp. 11–13. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), which assumes throughout that all role names in TBoxes are rigid (Section 3, p. 8234), states the case of TBoxes without local role names as Theorem 2, p. 8234.
