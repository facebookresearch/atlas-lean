# Atomic sequents in Buszkowski extensions need no division rules

**Lemma (Kanovich, Kuznetsov and Scedrov, §3, p. 8).** Let $\mathcal R$ be a finite set of Buszkowski rules. In the cut-free calculus $\mathbf{L}^*+\mathcal R$, every derivation of a sequent containing only primitive types (variables) uses only identity axioms and rules from $\mathcal R$.

## Depends on

- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)

## Proof

Read the derivation from the conclusion toward its premises. Every division rule has a compound type in its conclusion, so none can apply at a sequent containing only primitive types. Each Buszkowski rule whose conclusion contains only primitive types also has only primitive types in its premises: the first form splits the antecedent, and the second appends a fixed primitive type to it. In both forms the premise succedents are primitive. This keeps every sequent in the derivation atomic until an identity axiom is reached (§1, p. 2; §3, pp. 5, 8).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4), §1, p. 2 (division rules), and §3, p. 5 (Buszkowski rules) and p. 8 (opening of the reverse direction of the proof of Theorem 3).
