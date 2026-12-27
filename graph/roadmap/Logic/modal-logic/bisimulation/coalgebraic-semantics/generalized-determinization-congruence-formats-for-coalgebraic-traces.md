# Congruence rule formats for coalgebraic trace semantics via generalized determinization

Does there exist a congruence rule format for coalgebraic trace equivalence that arises from [abstract GSOS](abstract-gsos-bisimilarity-is-a-congruence.md) laws over the Eilenberg–Moore category $\mathrm{EM}(P)$ via generalized determinization?

Given a [set endofunctor](coalgebra-of-a-set-endofunctor.md) and a monad $P$ (for instance the powerset monad for nondeterministic transition systems), *generalized determinization* turns a coalgebra $X \to P(L \times X)$ into a determinized coalgebra $PX \to (PX)^L$ in the Eilenberg–Moore category $\mathrm{EM}(P)$, where final-coalgebra behavioural equivalence coincides with trace equivalence. Applying Turi and Plotkin's [GSOS distributive-law](gsos-rules-as-natural-transformations.md) framework directly in $\mathrm{EM}(P)$ requires the operational rules to define morphisms in $\mathrm{EM}(P)$ (for the powerset monad, join-semilattice homomorphisms). Jourde, Urbat, Goncharov, Tsampas, and Forster prove that the classical De Simone rule format fails this condition and leave open whether any nontrivial congruence format for trace equivalence fits generalized determinization.

## Depends on


- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)
- [GSOS rules are natural transformations](gsos-rules-as-natural-transformations.md)
- [Abstract GSOS: universal semantics and bisimilarity as a congruence](abstract-gsos-bisimilarity-is-a-congruence.md)
- [Completed traces in the powerset Kleisli category](completed-traces-in-kleisli-powerset.md)

## Proof depends on

None.

## Expansion

The [completed trace map](completed-traces-in-kleisli-powerset.md) covers labelled transition systems with explicit termination; the general Hasuo–Jacobs–Sokolova construction via final coalgebras in order-enriched Kleisli categories remains separate. The [pre-De Simone law](pre-de-simone-law.md) and the [powerset De Simone law](powerset-de-simone-law.md) give the underlying law and its additional naturality condition in the nondeterministic case. The general affine-part condition, the Kleisli congruence theorem, and its applications to classical De Simone rules and almost-surely terminating probabilistic specifications remain separate steps. The [lax bialgebra definition](lax-bialgebra-on-preorders.md) supplies the ordered compatibility condition, not the weak-bisimulation up-to-context result for cool formats.

The Eilenberg–Moore route still calls for separate accounts of generalized determinization and the counterexample showing that De Simone rules need not induce Eilenberg–Moore morphisms. The companion questions concern probabilistic systems without almost-sure termination and infinite traces, stateful and higher-order trace formats, and fibrational formats for trace distance. Neither a congruence format arising via generalized determinization nor an impossibility theorem for that route follows from the Kleisli results.

## What would settle it

Either an explicit syntactic rule format whose operational specifications lift to abstract GSOS laws in $\mathrm{EM}(P)$ (for a nontrivial trace monad $P$ such as powerset or subdistribution) yielding trace equivalence as a congruence, or a characterization/impossibility theorem showing that no nontrivial syntactic rule format satisfies the $\mathrm{EM}(P)$-morphism requirement. Establishing congruence formats via Kleisli categories (as for De Simone laws) does not settle the Eilenberg–Moore generalized-determinization route.

## Status

The cited CONCUR 2026 paper explicitly poses this as unclear/open in Section 8; this page does not certify its present status. The same paper settles Kleisli-category De Simone laws for classical and almost-surely terminating probabilistic trace semantics, while also flagging non-almost-surely terminating probabilistic traces, stateful and higher-order effects, and trace-distance formats as open future directions.

## Sources

- R. Jourde, H. Urbat, S. Goncharov, S. Tsampas and J. Forster, "Compositionality in Coalgebraic Trace Semantics", *37th International Conference on Concurrency Theory (CONCUR 2026)*, LIPIcs 391, Schloss Dagstuhl, 2026, pp. 38:1–38:21, doi:10.4230/LIPIcs.CONCUR.2026.38, full version arXiv:2605.18285: Abstract, Section 1, Theorem 5.15, Theorem 7.10, and Section 8 (pp. 38:17–38:18, counterexample for De Simone rules in $\mathrm{EM}(P)$, open question whether any generalized-determinization format exists, and open extensions to infinite traces, effects, and trace distances).
- F. Bonchi, D. Petrişan, D. Pous and J. Rot, "Lax Bialgebras and Up-To Techniques for Weak Bisimulations", *26th International Conference on Concurrency Theory (CONCUR 2015)*, LIPIcs 42, Schloss Dagstuhl, 2015, pp. 240–253, doi:10.4230/LIPIcs.CONCUR.2015.240: Abstract (lax bialgebras for weak bisimilarity in cool formats).
