# Undecidability via Buszkowski rules

Kanovich, Kuznetsov and Scedrov prove that derivability in the [Lambek calculus with a relevant modality](../lambek-calculus-with-a-relevant-modality.md) is undecidable, already with right division alone. The modality permits contraction and permutation but not weakening. Their proof adapts Buszkowski's construction from the case where antecedents must be nonempty, then uses the relevant modality to encode the added rules (§3, p. 5, and §4, pp. 10–13).

- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)
- [Cut is admissible for Buszkowski rule extensions](cut-admissibility.md)
- [A binary normal form for unrestricted grammar reachability](binary-grammar-normal-form.md)
- [Buszkowski rule extensions describe recursively enumerable languages](recursively-enumerable-languages.md)
- [A fixed Buszkowski rule extension has undecidable derivability](fixed-extension-undecidability.md)
- [Formulas coding Buszkowski rules](buszkowski-rule-codes.md)
- [Internalizing Buszkowski rules with a relevant modality](internalizing-buszkowski-rules.md)
- [The Lambek calculus with a relevant modality is undecidable](undecidability.md)
- [Marked-code simulation of the first Buszkowski rule](simulate-first-buszkowski-rule.md)
- [Marked-code simulation of the second Buszkowski rule](simulate-second-buszkowski-rule.md)
- [Right-division calculus with a set of marked antecedent formulas](right-division-marked-set-calculus.md)
- [Normal form for right-division derivations with marked rule codes](normalize-marked-rule-code-derivations.md)
- [Decoding normalized marked derivations into Buszkowski rule extensions](decode-normalized-marked-derivations.md)

## Remarks

The authors note that ${!}\mathbf{L}^*$ is a conservative fragment of Morrill and Valentín's $\mathbf{Db}{!}{?}$. Its undecidability answers Morrill and Valentín's question about the larger calculus (Remark 1, p. 3). By contrast, if ${!}$ is applied only to variables, derivability in ${!}\mathbf{L}^*$ is in NP (Theorem 6, p. 15). The authors also note that allowing ${!}$ on formulas of Horn depth 2, with $r/(p/q)$ as an example, already gives undecidability (§6, p. 15).

## Related topics

- [Lambek grammars generate only context-free languages](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/categorial-grammars/lambek-grammars-generate-context-free-languages.md): the comparison with pure Lambek grammars in §6 (pp. 15–16).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Locators are to the authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4).
