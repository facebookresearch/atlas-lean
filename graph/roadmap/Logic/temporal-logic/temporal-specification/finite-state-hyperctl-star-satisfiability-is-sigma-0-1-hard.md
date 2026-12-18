# Finite-state HyperCTL* satisfiability is Σ⁰₁-hard

**Theorem (Clarkson, Finkbeiner, Koleini, Micinski, Rabe and Sánchez).** For [HyperCTL*](hyperctl-star.md), the *finite-state satisfiability problem*, which asks, given a HyperCTL* specification $\varphi$, whether there exists a finite [Kripke structure](kripke-structures-with-initial-states.md) $K = (S, s_0, \delta, AP, L)$ (with a single initial state $s_0$ and total transition relation, so $\delta(s)$ is nonempty for every $s \in S$) satisfying $K \models \varphi$, is hard for [$\Sigma^0_1$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) (Clarkson et al., POST 2014, Section 6, Theorem 7; companion technical report arXiv:1401.4492v2, Section 6, Theorem 7 and Appendix C, Theorem 12).

Here $\Sigma^0_1$ is the first existential level of the arithmetical hierarchy, and $\Sigma^0_1$-hardness means that every $\Sigma^0_1$ set of natural numbers many-one reduces to the set of finitely satisfiable HyperCTL* specifications under a standard effective coding.

## Depends on

- [HyperCTL*](hyperctl-star.md)
- [Kripke structures with initial states](kripke-structures-with-initial-states.md)
- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

None.

## Expansion

Clarkson et al. (POST 2014, Section 6, after Theorem 7; companion technical report arXiv:1401.4492v2, Appendix C, proof of Theorem 12) outline a reduction from finite-state LTL synthesis for a two-process distributed architecture with disjoint input variables $I_1, I_2$ and output variables $O_1, O_2$, crediting $\Sigma^0_1$-hardness of that finite-state synthesis problem to R. Rosner, *Modular synthesis of reactive systems*, PhD thesis, The Weizmann Institute of Science, 1992, Theorem 5.1.8 (not read; unverified).

This page becomes ready once an expansion supplies:

- A planned page establishing $\Sigma^0_1$-hardness of the source problem, finite-state distributed LTL synthesis for two processes with disjoint input and output variables. The page [Distributed synthesis for CTL and LTL specifications is undecidable for architecture A₀](distributed-synthesis-for-a0-is-undecidable.md) states undecidability for that two-process architecture from Finkbeiner and Schewe (LICS 2005, Lemma 5.1), whose proof reduces halting on the empty tape; strengthening that reduction to $\Sigma^0_1$-hardness (or stating Rosner's Theorem 5.1.8 from a read settling source) supplies the source problem.
- A verified many-one reduction from that source problem to finite-state HyperCTL* satisfiability (the sketch $\psi = \psi_1 \wedge \psi_2 \wedge \psi_3$ in arXiv:1401.4492v2, Appendix C, proof of Theorem 12 omits the path variable subscript $\pi'$ on input atoms in $\psi_2$ and leaves the initial state's input valuation unconstrained at step $0$, so an expansion must pin the step-$0$ input convention), or alternatively a finite-model reduction from the Post correspondence encoding on [Satisfiability of ∀∃ HyperLTL is undecidable](satisfiability-of-hyperltl-and-hyperctl-star/satisfiability-of-forall-exists-hyperltl.md).

## Remarks

The source's claims beyond the statement above. In POST 2014 (Section 6, Theorem 7 and the sentence following it), Clarkson et al. also state $\Sigma^1_1$-hardness of general HyperCTL* satisfiability (see [General HyperCTL* satisfiability is Σ¹₁-hard](general-hyperctl-star-satisfiability-is-sigma-1-1-hard.md)) and refer to their companion technical report arXiv:1401.4492v2 for the proof by reduction from distributed LTL synthesis. Appendix C of arXiv:1401.4492v2 is an unrefereed companion technical report.

Finite-state satisfiability is in fact $\Sigma^0_1$-complete, as Fortin, Kuijer, Totzke and Zimmermann record (Proposition 5.8, crediting Finkbeiner, Rabe and Sánchez and Finkbeiner and Hahn); see [HyperCTL* satisfiability is Σ²₁-complete](satisfiability-of-hyperltl-and-hyperctl-star/hyperctl-star-satisfiability-is-sigma-2-1.md).

## Sources

- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal Logics for Hyperproperties", in *Principles of Security and Trust (POST 2014)*, Lecture Notes in Computer Science 8414, Springer, 2014, pp. 265–284, doi:10.1007/978-3-642-54792-8_15; read in the authors' PDF (<https://software.imdea.org/~cesar/papers/clarkson14temporal.pdf>): Section 2 (Kripke structures), Section 4 (HyperCTL* specifications and satisfaction) and Section 6 (Satisfiability, Theorem 7).
- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal Logics for Hyperproperties", companion technical report arXiv:1401.4492v2 (<https://arxiv.org/abs/1401.4492v2>): Section 2, Section 4, Section 6 (Theorem 7) and Appendix C (Theorem 12 and its proof).
