# General HyperCTL* satisfiability is Σ¹₁-hard

**Theorem (Clarkson, Finkbeiner, Koleini, Micinski, Rabe and Sánchez).** For [HyperCTL*](hyperctl-star.md), the *general satisfiability problem*, which asks, given a HyperCTL* specification $\varphi$, whether there exists a possibly infinite [Kripke structure](kripke-structures-with-initial-states.md) $K = (S, s_0, \delta, AP, L)$ (with a single initial state $s_0$ and total transition relation, so $\delta(s)$ is nonempty for every $s \in S$) satisfying $K \models \varphi$, is hard for [$\Sigma^1_1$](../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md) (Clarkson et al., POST 2014, Section 6, Theorem 7; companion technical report arXiv:1401.4492v2, Section 6, Theorem 7 and Appendix C, Theorem 12).

Here $\Sigma^1_1$ and $\Sigma^1_1$-hardness under many-one reductions are as on [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md), under a standard effective coding of HyperCTL* specifications.

## Depends on

- [HyperCTL*](hyperctl-star.md)
- [Kripke structures with initial states](kripke-structures-with-initial-states.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

None.

## Expansion

Clarkson et al. (POST 2014, Section 6, after Theorem 7; companion technical report arXiv:1401.4492v2, Appendix C, proof of Theorem 12) outline a reduction from LTL synthesis for a two-process distributed architecture with disjoint input variables $I_1, I_2$ and output variables $O_1, O_2$ when infinite transition systems are allowed, crediting $\Sigma^1_1$-hardness of that synthesis problem to R. Rosner, *Modular synthesis of reactive systems*, PhD thesis, The Weizmann Institute of Science, 1992, Theorem 5.1.11 (not read; unverified).

This page becomes ready once an expansion supplies:

- A planned page establishing $\Sigma^1_1$-hardness of general (possibly infinite-state) distributed LTL synthesis for two processes with disjoint input and output variables from a read settling source, together with a verified many-one reduction to general HyperCTL* satisfiability (the sketch $\psi = \psi_1 \wedge \psi_2 \wedge \psi_3$ in arXiv:1401.4492v2, Appendix C, proof of Theorem 12 omits the path variable subscript $\pi'$ on input atoms in $\psi_2$ and leaves the initial state's input valuation unconstrained at step $0$, so an expansion must pin the step-$0$ input convention).
- Alternatively, a reduction from [HyperLTL satisfiability is Σ¹₁-complete](satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-is-sigma-1-1-complete.md) or [HyperCTL* satisfiability is Σ²₁-complete](satisfiability-of-hyperltl-and-hyperctl-star/hyperctl-star-satisfiability-is-sigma-2-1.md).

## Remarks

The source's claims beyond the statement above. In POST 2014 (Section 6, Theorem 7 and the sentence following it), Clarkson et al. also state $\Sigma^0_1$-hardness of finite-state HyperCTL* satisfiability (see [Finite-state HyperCTL* satisfiability is Σ⁰₁-hard](finite-state-hyperctl-star-satisfiability-is-sigma-0-1-hard.md)) and refer to their companion technical report arXiv:1401.4492v2 for the proof by reduction from distributed LTL synthesis. Appendix C of arXiv:1401.4492v2 is an unrefereed companion technical report.

Fortin, Kuijer, Totzke and Zimmermann show that general satisfiability is $\Sigma^2_1$-complete; see [HyperCTL* satisfiability is Σ²₁-complete](satisfiability-of-hyperltl-and-hyperctl-star/hyperctl-star-satisfiability-is-sigma-2-1.md).

## Sources

- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal Logics for Hyperproperties", in *Principles of Security and Trust (POST 2014)*, Lecture Notes in Computer Science 8414, Springer, 2014, pp. 265–284, doi:10.1007/978-3-642-54792-8_15; read in the authors' PDF (<https://software.imdea.org/~cesar/papers/clarkson14temporal.pdf>): Section 2 (Kripke structures), Section 4 (HyperCTL* specifications and satisfaction) and Section 6 (Satisfiability, Theorem 7).
- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal Logics for Hyperproperties", companion technical report arXiv:1401.4492v2 (<https://arxiv.org/abs/1401.4492v2>): Section 2, Section 4, Section 6 (Theorem 7) and Appendix C (Theorem 12 and its proof).
