# Single-trace satisfiability of asynchronous HyperLTL is Σ¹₁-hard

Whether an asynchronous HyperLTL sentence, which compares traces along fair trajectories that advance them at independent speeds, has a model consisting of one single trace is $\Sigma^1_1$-hard, although single-trace satisfiability of synchronous HyperLTL is just LTL satisfiability.

**Logic.** Traces are infinite words over $2^{AP}$. Asynchronous HyperLTL (A-HLTL) sentences are $Q_1 x_1 \cdots Q_n x_n\, \psi$ with trace quantifiers $Q_i \in \{\exists, \forall\}$ and $\psi$ of the form $\mathsf{E}\theta$ or $\mathsf{A}\theta$, where $\theta$ is a quantifier-free formula of [HyperLTL](../hyperltl.md), built from atoms $p_x$ with $\neg$, $\vee$, $\mathsf{X}$ and $\mathsf{U}$. A *trajectory* over a nonempty set $V$ of trace variables is an infinite sequence $t$ of nonempty subsets of $V$; it is *fair* if every $x \in V$ belongs to $t(i)$ for infinitely many $i$. Each variable $x$ is bound to a trace and a position; one step of $t$ advances by one the positions of the variables in $t(0)$ and leaves the others, and $\mathsf{X}$ and $\mathsf{U}$ are evaluated along these steps, with $p_x$ true if $p$ holds at the current position of the trace of $x$. $\mathsf{E}\theta$ holds if $\theta$ holds for some fair trajectory over the quantified variables, starting at position $0$, and $\mathsf{A}\theta$ if it holds for all of them. Trace quantifiers range over a given set of traces. This is the variant of [asynchronous HyperLTL](asynchronous-hyperltl.md) in which trajectories are required to be fair.

**Problem.** The *single-trace satisfiability problem* asks whether a given A-HLTL sentence is satisfied by a set consisting of exactly one trace.

**Theorem (Bozzelli, Peron and Sánchez).** The single-trace satisfiability problem of A-HLTL is $\Sigma^1_1$-hard: every set of natural numbers definable by a formula $\exists f\, \forall n\, R(f, n, x)$ of second-order arithmetic, with $f$ ranging over functions $\mathbb N \to \mathbb N$ and $R$ recursive, many-one reduces to it. In particular it is undecidable and not in the arithmetical hierarchy.

The proof constructs sentences with only two trace variables.

For HyperLTL, single-trace satisfiability coincides with LTL satisfiability and is PSPACE-complete.

## Depends on


- [HyperLTL](../hyperltl.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Asynchronous HyperLTL](asynchronous-hyperltl.md)

## Proof depends on


- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/computability/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)
- [Segment code for a two-counter configuration](counter-machine-configuration-segment.md)
- [Common stuttering expansions preserve the configuration sequence](stuttering-preserves-configurations.md)
- [Temporal test for one-segment-shifted alignment](shifted-segment-alignment.md)
- [Temporal test for a machine step between aligned segments](aligned-counter-successor-test.md)

## Expansion

The source problem is recurrence for a nondeterministic two-counter machine: a computation starts with the designated initial transition and both counters zero, and must use the designated recurrent transition infinitely often. The segment code represents configurations over $\Delta\cup\{c_1,c_2,\#,\mathit{beg},\mathit{pad}\}$. Stuttering invariance identifies the configuration sequences of the two readings of one trace. The boundary test aligns segment $i$ of the first reading with segment $i+1$ of the second for $i\ge 2$, and the local successor test checks the machine step at each such boundary.

The remaining step is to assemble the two-variable sentence $\varphi_M=\exists x_1\,\exists x_2\,\mathsf E\psi$ and prove the singleton-model equivalence. The matrix must enforce infinite concatenations of well-formed segments on both readings, the zero-counter initial configuration and its immediate successor on the first reading (accounting for the normalization that the initial transition increments the first counter), and infinitely many occurrences of the recurrent transition. It must also impose shifted alignment and the local successor test at every aligned boundary after the initial segments. For soundness, recover the recurrent computation from the two readings induced by a satisfying fair trajectory. For completeness, show how a recurrent computation yields one trace with padding and a fair trajectory realizing the required alignment, with at least one variable advancing at each global step.

## Sources

- L. Bozzelli, A. Peron and C. Sánchez, "Expressiveness and decidability of temporal logics for asynchronous hyperproperties", in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, Leibniz International Proceedings in Informatics 243, Schloss Dagstuhl, 2022, article 27, doi:10.4230/LIPIcs.CONCUR.2022.27; read as arXiv:2207.02956v1, <https://arxiv.org/abs/2207.02956v1>: the section "Results for Asynchronous HyperLTL" (the definition of A-HLTL with fair trajectories, the paragraph "Undecidability of single-trace satisfiability for A-HLTL" and its theorem) and the appendix constructing $\varphi_M$, of arXiv:2207.02956v1.
