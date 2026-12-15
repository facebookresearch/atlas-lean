# From unary conjunctive grammars to future TEL◯-TBoxes

There is an algorithm that, given a [conjunctive grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/conjunctive-grammars-over-a-unary-alphabet/conjunctive-grammars.md) $G$ with a set $N$ of nonterminals over the one-letter alphabet $\{c\}$, constructs in time polynomial in the size of $G$ a TBox $\mathcal T_G$ of the [future fragment](future-fragment.md) of TEL◯ and a concept name $A \in \mathsf{N_C}(\mathcal T_G)$ such that for every nonterminal $\mathcal B \in N$ there is a concept name $B \in \mathsf{N_C}(\mathcal T_G)$ with

$$
\mathcal T_G \models A \sqsubseteq \bigcirc^n B \iff c^n \in L_G(\mathcal B) \qquad \text{for every } n \in \mathbb N,
$$

where $L_G(\mathcal B)$ is the language of the nonterminal $\mathcal B$ and $\models$ is [entailment in TEL◯](tel-next-entailment.md).

## Remarks

The source states: "Theorem 14 (Grammars to TBoxes). For every unary conjunctive grammar $G = (N, \{c\}, R)$, one can construct in polynomial time a $\mathcal{TEL}^{\bigcirc}_{\mathit{future}}$-TBox $\mathcal T_G$ and $A \in \mathsf{N_C}(\mathcal T_G)$, such that for every $\mathcal B \in N$ there is $B \in \mathsf{N_C}(\mathcal T_G)$ such that $\mathcal T_G \models A \sqsubseteq \bigcirc^n B$ iff $c^n \in L_G(\mathcal B)$." (Section 3, p. 4). The source defines the size of a grammar: "The *size* $|G|$ of $G$ is the number of symbols needed to write it down." (Section 2.2, p. 3).

## Depends on

- [Conjunctive grammars](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/conjunctive-grammars-over-a-unary-alphabet/conjunctive-grammars.md)
- [The future fragment of TEL◯](future-fragment.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)

## Proof depends on

- [Entailment in TEL◯ coincides with derivability](entailment-iff-derivable.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Theorem 14, Definition 15 and Lemmas 17 and 18, Section 3, pp. 4–5, with the proofs in Appendix D.2, pp. 13–14. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), which assumes throughout that all role names in TBoxes are rigid (Section 3, p. 8234), states the theorem as Theorem 3, p. 8234.
