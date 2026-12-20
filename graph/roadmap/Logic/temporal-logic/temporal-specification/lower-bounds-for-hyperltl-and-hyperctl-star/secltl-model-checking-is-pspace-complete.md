# Model checking SecLTL is PSPACE-complete

**Theorem (Dimitrova, Finkbeiner, Kovács, Rabe and Seidl; Clarkson, Finkbeiner, Koleini, Micinski, Rabe and Sánchez).** For [SecLTL](secltl.md) on input-enabled transition systems:

1. the combined model checking problem (given an input-enabled transition system $M$ and a SecLTL formula $\varphi$) is [PSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)-complete in $|M|$ and $|\varphi|$ (Dimitrova et al., Section 1, p. 3, and Section 3.3, Theorem 3, p. 11);
2. there exist fixed disjoint finite sets $\mathcal{V}_{\mathcal{I}}$ and $\mathcal{V}_{\mathcal{O}}$ of binary input and output variables and a fixed SecLTL formula $\psi$ over $\mathcal{V}_{\mathcal{I}} \cup \mathcal{V}_{\mathcal{O}}$ in which the hide operator $\mathcal{H}$ does not occur in the scope of temporal operators (in particular, $\psi$ has no nested hide operators) such that deciding $M \models \psi$ for a given input-enabled transition system $M = (\mathcal{V}_{\mathcal{I}}, \mathcal{V}_{\mathcal{O}}, S, s_0, \delta)$ is [PSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)-complete in $|M|$ (Dimitrova et al., Section 1, p. 3, and Section 3.3, Theorem 3, p. 11; Clarkson et al., Section 5.3, p. 12, and Section 6, p. 14).

## Depends on

- [SecLTL](secltl.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Alternating Büchi automaton for a SecLTL formula](secltl-to-alternating-buchi-automaton.md)
- [Miyano–Hayashi theorem](../../../../TheoryOfComputation/omega-automata-and-games/alternating-automata/miyano-hayashi-theorem.md)
- [Lasso characterization of Büchi nonemptiness](../../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/language-nonempty-iff-has-lasso.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../../../TheoryOfComputation/complexity-classes/savitch.md)
- [Model checking LTL for concurrent programs is PSPACE-complete](ltl-model-checking-for-concurrent-programs-is-pspace-complete.md)

## Remarks

The source's claims beyond the statement above. For an input-enabled transition system $M = (\mathcal{V}_{\mathcal{I}}, \mathcal{V}_{\mathcal{O}}, S, s_0, \delta)$ and a SecLTL formula $\varphi$, Dimitrova et al. establish the explicit upper bounds $O(|M| \cdot 2^{O(|\varphi| \cdot |S|^2)})$ in time and $O((\log |M| + |\varphi| \cdot |S|^2)^2)$ in space (Section 3.2, Theorem 1, p. 10 of the White Rose copy). For the Restricted SecLTL fragment (negation normal form without the dual leak operator $\mathcal{L}$, without nested $\mathcal{H}$, and with LTL formulas as the right operand of $\mathcal{U}$ and the left operand of the release operator $\mathcal{R}$), the combined model checking problem remains PSPACE-complete while the system complexity is [NLOGSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)-complete (Section 4, Proposition 3 and Theorem 4, pp. 11–14).

## Sources

- R. Dimitrova, B. Finkbeiner, M. Kovács, M. N. Rabe and H. Seidl, "Model Checking Information Flow in Reactive Systems", in *Verification, Model Checking, and Abstract Interpretation (VMCAI 2012)*, Lecture Notes in Computer Science 7148, Springer, 2012, pp. 169–185, doi:[10.1007/978-3-642-27940-9_12](https://doi.org/10.1007/978-3-642-27940-9_12); read in the accepted post-peer-review copy at White Rose Research Online, <https://eprints.whiterose.ac.uk/156479/7/vmcai12.pdf> (whose page numbers are used): Section 1 (p. 3), Section 3.2, Proposition 2 and Theorem 1 (p. 10), Section 3.3, Theorem 3 (p. 11), and Section 4, Proposition 3 and Theorem 4 (pp. 11–14).
- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal logics for hyperproperties", in *Principles of Security and Trust (POST 2014)*, Lecture Notes in Computer Science 8414, Springer, 2014, pp. 265–284, doi:[10.1007/978-3-642-54792-8_15](https://doi.org/10.1007/978-3-642-54792-8_15); read in the authors' proceedings copy (<https://software.imdea.org/~cesar/papers/clarkson14temporal.pdf>) and in the companion extended version arXiv:1401.4492v2 (<https://arxiv.org/abs/1401.4492v2>), which share the same section, theorem and page numbers here: Section 5.3 (p. 12) and Section 6 (p. 14).
