# Undecidability of the Lambek calculus with an exponential under Lambek's restriction

Kanovich, Kuznetsov and Scedrov extend the product-free Lambek calculus by the exponential $!$ of linear logic while keeping Lambek's restriction to nonempty antecedents. Imposing the restriction on the calculus without it only through the two rules that introduce a division in the succedent, $(\to \backslash)$ and $(\to /)$, does not suffice: in the resulting calculus, a sequent whose antecedent begins with a bang-formula is derivable exactly when it is derivable without the restriction (Lemma 2.2, p. 5). Their calculus [$\mathbf{EL}^-$](el-minus.md) instead requires a non-bang-formula in the remaining antecedent for $(\to \backslash)$ and $(\to /)$ and for the rule $(! \to)$, which replaces a type $A$ of the antecedent by $!A$, and it has no rule introducing $!$ on the right. In it, a derivable sequent whose antecedent consists of bang-formulas has one of these bang-formulas as its succedent (Lemma 3.1, p. 6); in particular, no derivable sequent has an empty antecedent. Their marked calculus [$\mathbf{EL}^{\mathrm{mk}}$](marked-calculus-el-mk.md) expresses the restriction with bits instead. Both calculi have undecidable derivability, already with right division alone (Theorems 11 and 12). The proof starts from Buszkowski's theorem that for some finite set of special non-logical axioms, derivability in the Lambek calculus extended by them is undecidable. It codes each axiom as a type and places these types under $!$ in the antecedent, where weakening, contraction and permutation make each of them available as often as a derivation needs it (§§8–9, pp. 16–20).

- [The calculus EL⁻: an exponential under Lambek's restriction](el-minus.md)
- [The Lambek calculus with special non-logical axioms](special-nonlogical-axioms.md)
- [Cut is admissible in the Lambek calculus with special non-logical axioms](cut-admissibility-for-special-axioms.md)
- [Lambek grammars with special non-logical axioms](lambek-grammars-with-special-axioms.md)
- [Lambek grammars with special non-logical axioms generate the languages of generative grammars](generative-grammar-languages.md)
- [A fixed finite set of special non-logical axioms with undecidable derivability](undecidable-fixed-axiom-set.md)
- [Encoding special non-logical axioms by the exponential under Lambek's restriction](encoding-axioms-by-the-exponential.md)
- [The Lambek calculus with an exponential under Lambek's restriction is undecidable](el-minus-undecidable.md)
- [The marked calculus ELᵐᵏ](marked-calculus-el-mk.md)
- [The marked calculus and EL⁻ agree on sequents with a banged prefix](marked-calculus-agrees-with-el-minus.md)
- [The marked calculus ELᵐᵏ is undecidable](marked-calculus-undecidable.md)

## Remarks

Kanovich, Kuznetsov and Scedrov also prove that cut is admissible in $\mathbf{EL}^-$ (Theorem 2, pp. 7–9) and state that on sequents without $!$ both calculi derive exactly what the Lambek calculus with Lambek's restriction derives (Proposition 7, p. 15). $\mathbf{EL}^-$ keeps derivability under substitution of a type without $!$ for a primitive type but not under substitution in general (§5, p. 9), while $\mathbf{EL}^{\mathrm{mk}}$ keeps it under every substitution (Theorem 5, p. 14) and admits cut on types without $!$ (Theorem 6, p. 14) but not in general (p. 14). So neither calculus has all three of Lambek's restriction, admissible cut and substitution of arbitrary types, and the authors show that no extension of the Lambek calculus by an exponential with the properties below can have all three (§1.4, p. 4). For any extension with the seven properties they list, among them admissible cut, substitution of arbitrary types, weakening, contraction and permutation for $!$, and the Lambek rules under a form of Lambek's restriction, adding one type $!q$, with $q$ a primitive type, at the left end of the antecedent of a sequent derivable without Lambek's restriction makes it derivable (Theorem 3, p. 11). A version without weakening holds for sequents built from a single primitive type $p$, with $!(p \backslash p)$ added at the right end of the antecedent; it assumes contraction and permutation, and the rule $(! \to)$ under the strongest form of Lambek's restriction for it (Theorem 4, pp. 12–13). Without Lambek's restriction, the extension $\mathbf{EL}^*$ of the Lambek calculus by the exponential is undecidable by earlier work the authors cite (Theorem 1, p. 3).

## Related topics

- [Undecidability via Buszkowski rules](../relevant-lambek-undecidability/README.md): undecidability of the Lambek calculus with a relevant modality, without Lambek's restriction.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities*, Journal of Logic and Computation 30(1) (2020) 239–256, <https://doi.org/10.1093/logcom/exaa010> (not read; unverified). Read as arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>, whose numbering is used throughout.
- W. Buszkowski, *Lambek calculus with nonlogical axioms*, in *Language and Grammar* (C. Casadio et al., eds.), CSLI Lecture Notes 168, 2005, pp. 77–93. Read as the author's copy, <https://buszko.web.amu.edu.pl/NONLOG1.pdf>, for Buszkowski's theorems on special non-logical axioms.
