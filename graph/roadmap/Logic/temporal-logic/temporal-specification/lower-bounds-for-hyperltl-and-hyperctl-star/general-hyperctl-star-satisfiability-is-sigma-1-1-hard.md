# General HyperCTL* satisfiability is Σ¹₁-hard

**Theorem (Clarkson, Finkbeiner, Koleini, Micinski, Rabe and Sánchez; Fortin, Kuijer, Totzke and Zimmermann).** For [HyperCTL*](../hyperctl-star.md), the *general satisfiability problem*, which asks, given a HyperCTL* specification $\varphi$, whether there exists a possibly infinite [Kripke structure](../kripke-structures-with-initial-states.md) $K = (S, s_0, \delta, AP, L)$ (with a single initial state $s_0$ and total transition relation, so $\delta(s)$ is nonempty for every $s \in S$) satisfying $K \models \varphi$, is hard for [$\Sigma^1_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md) (Clarkson et al., POST 2014, Section 6, Theorem 7; subsumed by $\Sigma^2_1$-completeness in Fortin, Kuijer, Totzke and Zimmermann, LMCS 21(1), 2025, Section 5, Theorem 5.1 and Section 5.3, Lemma 5.7).

Here $\Sigma^1_1$ and $\Sigma^1_1$-hardness under many-one reductions are as on [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md), under a standard effective coding of HyperCTL* specifications.

## Depends on

- [HyperCTL*](../hyperctl-star.md)
- [Kripke structures with initial states](../kripke-structures-with-initial-states.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [HyperCTL* satisfiability is Σ²₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperctl-star-satisfiability-is-sigma-2-1.md)

## Expansion

The settled theorem statement above is independent of the unrefereed reduction sketch in Appendix C of arXiv:1401.4492v2. Two distinct proof routes can discharge this page:

1. **Established published route (Fortin, Kuijer, Totzke and Zimmermann, LMCS 2025, Theorem 5.1 and Section 5.3, Lemma 5.7).** Once [HyperCTL* satisfiability is Σ²₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperctl-star-satisfiability-is-sigma-2-1.md) is expanded (adding $\Sigma^2_1$ and Lemmas 5.4 to 5.7 of Fortin et al.) together with the inclusion $\Sigma^1_1 \subseteq \Sigma^2_1$, $\Sigma^1_1$-hardness of general HyperCTL* satisfiability follows directly from Lemma 5.7 and Theorem 5.1 (since every HyperCTL* sentence beginning with a path quantifier is a HyperCTL* specification). Alternatively, $\Sigma^1_1$-hardness follows from [HyperLTL satisfiability is Σ¹₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-sigma-1-1/hyperltl-satisfiability-sigma-1-1-completeness.md) (Fortin et al., Section 3, Theorem 3.1 and Section 3.2, Lemma 3.3) by lifting nonempty trace-set models to Kripke structures.
2. **Distributed-synthesis route (replacing the Appendix C sketch of arXiv:1401.4492v2).** First, add a planned page establishing $\Sigma^1_1$-hardness of unrestricted distributed LTL synthesis for two processes with disjoint input and output variables from a read settling source (credited in arXiv:1401.4492v2, Appendix C to R. Rosner, *Modular synthesis of reactive systems*, PhD thesis, The Weizmann Institute of Science, 1992, Theorem 5.1.11 (not read; unverified)). Second, add a complete replacement reduction from unrestricted two-process distributed LTL synthesis to general HyperCTL* satisfiability: it must restore the missing path variable subscripts $\pi'$ on input atoms in $\psi_2$, resolve the mismatch between input-complete successors ($\mathbf{X}$, steps $\ge 1$) and root evaluation of the embedded LTL formula $\varphi$ at step $0$ (for example by evaluating $\varphi$ under $\mathbf{X}$ or constraining the root input label to $\upsilon_0$), and prove both directions of the equivalence for arbitrary (possibly infinite) implementations and Kripke structures.

## Remarks

The source's claims beyond the statement above. In POST 2014 (Section 6, Theorem 7 and the sentence following it), Clarkson et al. also state $\Sigma^0_1$-hardness of finite-state HyperCTL* satisfiability (see [Finite-state HyperCTL* satisfiability is Σ⁰₁-hard](finite-state-hyperctl-star-satisfiability-is-sigma-0-1-hard.md)) and refer to their companion technical report arXiv:1401.4492v2 for a proof by reduction from distributed LTL synthesis. Appendix C of arXiv:1401.4492v2 (Theorem 12 and its proof) is an unrefereed companion technical report; its reduction sketch $\psi = \psi_1 \wedge \psi_2 \wedge \psi_3$ omits path variable subscripts on input atoms in $\psi_2$, leaves the initial state's input valuation unconstrained at step $0$, and credits $\Sigma^1_1$-hardness of unrestricted two-process distributed LTL synthesis to Rosner (1992, Theorem 5.1.11) (not read; unverified).

Fortin, Kuijer, Totzke and Zimmermann show that general satisfiability is $\Sigma^2_1$-complete (Theorem 5.1 and Lemma 5.7); see [HyperCTL* satisfiability is Σ²₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperctl-star-satisfiability-is-sigma-2-1.md).

## Sources

- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal Logics for Hyperproperties", in *Principles of Security and Trust (POST 2014)*, Lecture Notes in Computer Science 8414, Springer, 2014, pp. 265–284, doi:10.1007/978-3-642-54792-8_15; read in the authors' PDF (<https://software.imdea.org/~cesar/papers/clarkson14temporal.pdf>): Section 2 (Kripke structures), Section 4 (HyperCTL* specifications and satisfaction) and Section 6 (Satisfiability, Theorem 7).
- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, doi:10.46298/lmcs-21(1:3)2025; numbers from arXiv:2303.16699v5 (<https://arxiv.org/abs/2303.16699v5>): Section 3 (Theorem 3.1, Lemma 3.3) and Section 5 (Theorem 5.1, Section 5.3, Lemma 5.7).
- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal Logics for Hyperproperties", unrefereed companion technical report arXiv:1401.4492v2 (<https://arxiv.org/abs/1401.4492v2>): Section 6 (Theorem 7) and Appendix C (Theorem 12 sketch).
