# Kripke completeness of finitely axiomatized normal modal logics is undecidable

Thomason showed that no algorithm decides, given a modal formula $\beta$, whether the normal modal logic axiomatized by $\beta$ is Kripke complete. Every recursively enumerable set many-one reduces to the set of such $\beta$: for formulas with $m \geq 3$ modalities by part (b) of his Theorem, and for one modality, the case of $\mathrm{NExt}\,\mathbf K$, by his Addendum. The proof codes a recursively enumerable set $C$ by a bimodal axiom $\beta$ and a computable sequence of formulas $\alpha_n$, so that $n \in C$ exactly when $\beta \wedge \neg\alpha_n$ axiomatizes an inconsistent logic, and adds, in a further modality, the axiom $\gamma$ of a Kripke incomplete unimodal logic: the logic axiomatized by $\beta \wedge \neg\alpha_n \wedge \gamma$ is inconsistent, hence complete, when $n \in C$, and incomplete when $n \notin C$. The Addendum carries this to one modality through Thomason's reduction of polymodal logics to unimodal ones.

- [Kripke completeness of single-axiom normal unimodal logics is undecidable](kripke-completeness-of-unimodal-logics-is-undecidable.md)
- [Every recursively enumerable set reduces to Kripke completeness of single-axiom normal unimodal logics](kripke-completeness-is-universal-for-one-modality.md)
- [Every recursively enumerable set reduces to Kripke completeness of single-axiom logics with m ≥ 3 modalities](kripke-completeness-is-universal-for-three-modalities.md)
- [A bimodal axiom and a computable sequence of formulas that code a recursively enumerable set](bimodal-coding-of-recursively-enumerable-sets.md)
- [Under the coding conditions, n ∈ C exactly when β ∧ ¬αₙ axiomatizes an inconsistent logic](coded-membership-is-inconsistency.md)
- [Some single-axiom normal unimodal logic is Kripke incomplete](kripke-incomplete-unimodal-logic.md)
- [A consistent axiom in the other modalities keeps a logic Kripke incomplete](consistent-axiom-keeps-incompleteness.md)
- [Kripke frames for normal polymodal logics](kripke-frames-for-polymodal-logics.md)
- [Kripke completeness of a finitely axiomatized normal polymodal logic](kripke-completeness-of-polymodal-logics.md)
- [General frames for normal polymodal logics](general-frames-for-polymodal-logics.md)
- [Connected general frame](connected-general-frame.md)
- [Refined general frame](refined-general-frame.md)
- [r-persistence of modal formulas](r-persistence/README.md)
- [General frames determine a finitely axiomatized normal polymodal logic](general-frames-determine-the-logic.md)
- [Admissible values of variables suffice for a general frame valuation](admissible-valuations.md)
- [The valid formulas of a general frame form a normal polymodal logic](frame-validities-are-normal.md)
- [Canonical worlds and accessibility for a normal polymodal logic](canonical-worlds.md)
- [Every locally consistent set extends to a canonical world](canonical-world-extension.md)
- [A diamond in a canonical world has a witnessing successor](canonical-successor.md)
- [Truth in the canonical polymodal model is membership](canonical-truth.md)
- [The canonical general frame validates exactly the given polymodal logic](canonical-general-frame.md)
- [Validity on a generated subframe of a general frame](generated-subframe-validity.md)
- [A general frame refuting a formula can be replaced by a connected, refined one](connected-refined-replacement.md)
- [Connected, refined general frames determine a finitely axiomatized normal polymodal logic](connected-refined-frames-determine-the-logic.md)

In the unimodal language of [modal formulas](../../kripke-semantics/formula.md), $\mathbf K \oplus \varphi$ is the least normal modal logic containing $\varphi$, closed under modus ponens, uniform substitution and necessitation: the [theorems](../../normal-modal-logics/derivable.md) of $\mathbf K \oplus \Lambda$ for $\Lambda$ the closure of $\{\varphi\}$ under [substitution](../../kripke-semantics/subst.md). A logic is Kripke complete if it is the set of formulas valid in some class of Kripke frames, the frames of [Kripke models](../../kripke-semantics/kripke-model.md).

As surveyed by Chen and Takahashi, the finite model property, decidability and Kripke completeness are also undecidable in $\mathrm{NExt}\,\mathbf{K4}$, where $\mathbf{K4} = \mathbf K \oplus (\Box p \to \Box\Box p)$, and the finite model property, decidability and tabularity are undecidable in $\mathrm{NExt}\,\mathbf K$ (Chagrov and coauthors; Kracht and Wolter, see [decidability, the finite model property and tabularity of finitely axiomatized modal logics are undecidable](../decidability-fmp-and-tabularity-of-modal.md)). By contrast, consistency is decidable in $\mathrm{NExt}\,\mathbf K$, because this lattice has only two coatoms (Makinson), but it is undecidable for normal bimodal logics ([consistency of finitely axiomatized polymodal logics is undecidable](../completeness-undecidability/consistency-of-finitely-axiomatized-logics.md)).

## Sources

S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, [doi:10.4064/-9-1-341-345](https://doi.org/10.4064/-9-1-341-345); read in the publisher's scan of the printed pages, which carries the published page numbers: pp. 341–343 (definitions, the Proposition and the Theorem), pp. 343–344 (the Lemma and the proof of the Theorem) and pp. 344–345 (remarks and the Addendum).

Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), which carries the EPTCS page numbers: Section 1, pp. 189–191 (the paragraph on $\mathrm{NExt}\,\mathbf K$ and Table 1), and Section 2 (decidability of properties in $\mathrm{NExt}\,L_0$).
