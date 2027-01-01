# Finite-state HyperCTL* satisfiability is Σ⁰₁-hard

**Theorem (Clarkson, Finkbeiner, Koleini, Micinski, Rabe and Sánchez; Fortin, Kuijer, Totzke and Zimmermann).** For [HyperCTL*](../hyperctl-star.md), the *finite-state satisfiability problem*, which asks, given a HyperCTL* specification $\varphi$, whether there exists a finite [Kripke structure](../kripke-structures-with-initial-states.md) $K = (S, s_0, \delta, AP, L)$ (with a single initial state $s_0$ and total transition relation, so $\delta(s)$ is nonempty for every $s \in S$) satisfying $K \models \varphi$, is hard for [$\Sigma^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) (Clarkson et al., POST 2014, Section 6, Theorem 7; Fortin, Kuijer, Totzke and Zimmermann, LMCS 21(1), 2025, Section 5.4, Proposition 5.8).

Here $\Sigma^0_1$ is the first existential level of the arithmetical hierarchy, and $\Sigma^0_1$-hardness means that every $\Sigma^0_1$ set of natural numbers many-one reduces to the set of finitely satisfiable HyperCTL* specifications under a standard effective coding.

## Depends on

- [HyperCTL*](../hyperctl-star.md)
- [Kripke structures with initial states](../kripke-structures-with-initial-states.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Many-one reducibility of predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducibility/a-computable-transformation-of-inputs.md)

## Proof depends on

- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [The halting set is recognizable](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-halting-set.md)
- [Every r.e. predicate is the halting set of a machine with finite alphabets](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/exists-finite-tm2-halts-on-iff-of-re-pre.md)
- [Halting agrees with evaluation for multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm2-halts-on-iff-eval-dom.md)
- [The emulation halts iff the multi-stack machine halts](../../../../TheoryOfComputation/turing-machines/single-tape/simulating-multi-stack-machines-on-a-single-tape/tr-eval-dom.md)
- [A multi-stack machine is supported by all its labels](../../../../TheoryOfComputation/turing-machines/single-tape/simulating-multi-stack-machines-on-a-single-tape/supports-univ.md)
- [The emulation visits finitely many states](../../../../TheoryOfComputation/turing-machines/single-tape/simulating-multi-stack-machines-on-a-single-tape/tr-supports.md)
- [The restricted machine evaluates like the original](../../../../TheoryOfComputation/turing-machines/single-tape/restricting-a-single-tape-machine-to-a-supportin/eval-restrict.md)
- [Primitive recursive coding of a finite type](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/primcodable-of-fintype.md)
- [The input encoding of the single-tape emulation is primitive recursive](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/primrec-tr-init-encode-nat.md)
- [Single-tape halting many-one reduces to string rewriting reachability](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/many-one-reducible-tm0-halts-on-sr.md)
- [Reachability with nonempty sides many-one reduces to MPCP with nonempty words](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/many-one-reducible-sr-mpcp.md)
- [The total reduction of reachability with nonempty sides to MPCP](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/reduce.md)
- [The MPCP instance of a reachability instance](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/to-mpcp.md)
- [MPCP many-one reduces to PCP](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/many-one-reducible-mpcp-pcp.md)
- [The total reduction from MPCP to PCP](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/reduce.md)
- [The reduction from MPCP to PCP](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/to-pcp.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [HyperLTL](../hyperltl.md)

## Informally uses

- [Satisfiability of ∀∃ HyperLTL is undecidable](../satisfiability-of-hyperltl-and-hyperctl-star/satisfiability-of-forall-exists-hyperltl.md)

## Remarks

The source's claims beyond the statement above. In POST 2014 (Section 6, Theorem 7 and the sentence following it), Clarkson et al. also state $\Sigma^1_1$-hardness of general HyperCTL* satisfiability (see [General HyperCTL* satisfiability is Σ¹₁-hard](general-hyperctl-star-satisfiability-is-sigma-1-1-hard.md)) and refer to their companion technical report arXiv:1401.4492v2 for a proof by reduction from distributed LTL synthesis. Appendix C of arXiv:1401.4492v2 (Theorem 12 and its proof) is an unrefereed companion technical report; its reduction sketch $\psi = \psi_1 \wedge \psi_2 \wedge \psi_3$ omits path variable subscripts on input atoms in $\psi_2$, leaves the initial state's input valuation unconstrained at step $0$, and credits $\Sigma^0_1$-hardness of finite-state two-process distributed LTL synthesis to Rosner (1992, Theorem 5.1.8) (not read; unverified).

Finite-state satisfiability is in fact $\Sigma^0_1$-complete, as Fortin, Kuijer, Totzke and Zimmermann record (Section 5.4, Proposition 5.8, crediting Finkbeiner, Rabe and Sánchez and Finkbeiner and Hahn); see [HyperCTL* satisfiability is Σ²₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperctl-star-satisfiability-is-sigma-2-1.md).

## Sources

- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal Logics for Hyperproperties", in *Principles of Security and Trust (POST 2014)*, Lecture Notes in Computer Science 8414, Springer, 2014, pp. 265–284, doi:10.1007/978-3-642-54792-8_15; read in the authors' PDF (<https://software.imdea.org/~cesar/papers/clarkson14temporal.pdf>): Section 2 (Kripke structures), Section 4 (HyperCTL* specifications and satisfaction) and Section 6 (Satisfiability, Theorem 7).
- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, doi:10.46298/lmcs-21(1:3)2025; numbers from arXiv:2303.16699v5 (<https://arxiv.org/abs/2303.16699v5>): Section 3.2 (Proposition 3.5) and Section 5.4 (Proposition 5.8).
- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal Logics for Hyperproperties", unrefereed companion technical report arXiv:1401.4492v2 (<https://arxiv.org/abs/1401.4492v2>): Section 6 (Theorem 7) and Appendix C (Theorem 12 sketch).
