# Some TBox of the future fragment of TEL◯ is not ultimately periodic

There is a TBox $\mathcal T$ of the [future fragment](future-fragment.md) of TEL◯ that is not [ultimately periodic](ultimately-periodic-tbox.md): for some concept names $A, B \in \mathsf{N_C}(\mathcal T)$, the set $\{ n \in \mathbb Z \mid \mathcal T \models A \sqsubseteq \bigcirc^n B \}$ is not a [semilinear](semilinear-sets-of-integer-vectors.md) subset of $\mathbb Z$.

## Remarks

The source's claims beyond the statement above. Its proof applies Theorem 14 to the grammar $G$ of its Example 8 and obtains $\{n \in \mathbb N \mid \mathcal T_G \models A \sqsubseteq \bigcirc^n B\} = \{4^k \mid k \in \mathbb N\}$, a set that is not semilinear (proof of Theorem 25, p. 6).

## Depends on

- [The future fragment of TEL◯](future-fragment.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [Linear and semilinear sets of integer vectors](semilinear-sets-of-integer-vectors.md)
- [Ultimately periodic TEL◯-TBoxes](ultimately-periodic-tbox.md)

## Proof depends on

- [From unary conjunctive grammars to future TEL◯-TBoxes](unary-conjunctive-grammar-to-future-tbox.md)
- [Entailment in TEL◯ coincides with derivability](entailment-iff-derivable.md)
- [Mem language powers Of Four Grammar iff](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/conjunctive-grammars-over-a-unary-alphabet/mem-language-powers-of-four-grammar-iff.md)

## Expansion

The proof of Theorem 25 (i) (Section 5.1, p. 6) uses that the set $\{4^k \mid k \in \mathbb N\}$ is not semilinear, and no page states this. A good expansion lists under `## Proof depends on` a page, from a source that settles it, stating that this set is not a [semilinear](semilinear-sets-of-integer-vectors.md) subset of $\mathbb Z$. Leads: [Not is Regular language powers Of Four Grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/conjunctive-grammars-over-a-unary-alphabet/not-is-regular-language-powers-of-four-g.md) states that the language of Jeż's grammar for the powers of four is not regular. The source credits its Theorem 7 (p. 3) to R. J. Parikh, *On context-free languages*, *Journal of the ACM* 13(4), 1966, pp. 570–581, doi:[10.1145/321356.321364](https://doi.org/10.1145/321356.321364), and draws from it on the same page that regularity of a unary language is equivalent to semilinearity of its Parikh image; no page states Theorem 7 or this consequence. Theorem 7 is about subsets of $\mathbb N^n$, while the semilinear sets here are subsets of $\mathbb Z$ with integer offsets and periods.

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Theorem 25 (i) and its proof, Section 5.1, p. 6, and Example 8, Section 2.2, p. 3. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), which assumes throughout that every role name of a TBox is rigid (Section 3, p. 8234), states it for TBoxes without local role names as Theorem 7 (i), p. 8235. The source credits the grammar of Example 8 to A. Jeż, *Conjunctive grammars generate non-regular unary languages*, *International Journal of Foundations of Computer Science* 19(3), 2008, pp. 597–615, doi:[10.1142/S012905410800584X](https://doi.org/10.1142/S012905410800584X).
