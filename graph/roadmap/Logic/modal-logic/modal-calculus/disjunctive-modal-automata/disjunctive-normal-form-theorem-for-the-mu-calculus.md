# Every μ-calculus formula is equivalent to a disjunctive formula

Janin and Walukiewicz's normal form theorem states that the modal μ-calculus loses no expressive power when conjunction is restricted to the special conjunctions of disjunctive formulas.

**Theorem (Janin and Walukiewicz; Walukiewicz).** For every formula of the modal μ-calculus there is an equivalent [disjunctive formula](disjunctive-mu-formulas.md), equivalent meaning satisfied by the same states of all transition systems under all valuations; the disjunctive formula can be constructed effectively, and it can be taken in automaton normal form.

The construction starts from a tableau for a guarded, well-named formula. Running a deterministic parity automaton that recognizes the tableau paths carrying a least fixed point trace turns the regular tableau into a finite tree with back edges that unwinds to it, colouring each target of a back edge so that an infinite path carries a least fixed point trace exactly when the highest node it visits infinitely often has the colour for rejection; a disjunctive formula is read off bottom-up, closing each back-edge variable with $\mu$ or $\nu$ according to its colour.

On labelled binary trees, where every state has exactly one $l$-transition and one $r$-transition, the same argument gives disjunctive formulas whose special conjunctions are of the form $l \to \{\alpha_l\} \wedge r \to \{\alpha_r\} \wedge \Gamma$ with $\Gamma$ a conjunction of literals; these are ordinary nondeterministic parity tree automata, so the theorem contains the equivalence of the μ-calculus with nondeterministic parity automata on binary trees. The normal form is semantic.

## Depends on

- [Multimodal μ-calculus formulas with the cover constructor](multimodal-mu-formulas.md)
- [Satisfaction in the multimodal μ-calculus](multimodal-mu-satisfaction.md)
- [Disjunctive formulas of the multimodal μ-calculus](disjunctive-mu-formulas.md)

## Proof depends on


- [Safra–Piterman determinization of Büchi automata: state bound](../../../../TheoryOfComputation/omega-automata-and-games/parity-automata/safra-piterman-determinization-of-b-chi-automata/safra-piterman-wanted.md)
- [Expressing a diamond by a cover](diamond-as-cover.md)
- [Expressing a box by two covers](box-as-cover.md)
- [Well-named formulas and their binding function](well-named-mu-calculus-binding.md)
- [Guardedness in the modal μ-calculus](guarded-mu-calculus-formula.md)
- [Tableaux for guarded modal μ-calculus formulas](mu-calculus-tableau.md)
- [Markings of modal μ-calculus tableaux](mu-calculus-tableau-marking.md)

## Expansion

The syntactic definitions of well-namedness and guardedness, the tableau rules, and ordinary markings are proof prerequisites. The reduction to guarded form (Proposition 2.4) and the justification for taking the input well named remain separate steps. The tableau semantics still requires the dependency order and least-fixed-point traces, local and global consistency of markings, and the equivalence between satisfaction and existence of a consistent marking (Section 3, Theorem 3.11). The parity step still requires recognition of paths carrying a least-fixed-point trace, determinization for that path language, and the construction and verification of the finite coloured tree with back edges (Lemma 4.5); a generic determinization bound alone does not give those steps. The bottom-up formula read-off still needs a precise construction and a proof that it yields a disjunctive formula with an equivalent tableau (Theorem 4.4). The labelled binary-tree specialization, including its singleton covers and the correspondence with nondeterministic parity tree automata, remains a separate statement with dependencies on tree-automata definitions (Remark 5.8).

## Sources

- D. Janin and I. Walukiewicz, "Automata for the modal μ-calculus and related results", MFCS 1995, LNCS 969, 552–562; read in the extended version, BRICS Report RS-95-27 ([doi:10.7146/brics.v2i27.19929](https://doi.org/10.7146/brics.v2i27.19929), [PDF](https://www.brics.dk/RS/95/27/BRICS-RS-95-27.pdf)), whose numbering is cited here: Proposition 2.4 (guarded form), Section 3 (tableaux), Section 4, Theorem 4.4 and Lemma 4.5 (the disjunctive normal form theorem and its proof via deterministic parity automata), Remark 5.8 (binary trees).
- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the authors' copy ([open copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf)), whose numbering is cited here: Section 5.3, Theorem 5.2 (modal automata and closed formulas), Section 5.4, Theorem 5.3 (equivalent restricted modal automata, via determinization), Proposition 5.4 (restricted automata to anf formulas) and the effective construction described after it, attributed to Walukiewicz.
