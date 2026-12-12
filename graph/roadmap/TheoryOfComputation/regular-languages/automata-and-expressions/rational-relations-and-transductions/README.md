# Rational relations and transductions

Rational relations are the rational subsets of a product $A^* \times B^*$ of free monoids, equivalently the relations realized
by finite transducers that read and write words. They are closed under composition (Elgot and Mezei) and decompose into an
inverse morphism, an intersection with a regular language and a morphism (Nivat), so they preserve regular and context-free
languages; their equivalence and intersection problems are undecidable. Rational functions, the single-valued ones, have
decidable equivalence, and those mapping the empty word to the empty word factor into a left and a right sequential function. Sequential transducers that output one letter per
step are in [sequential transducers, Mealy and Moore machines](../sequential-transducers-mealy-and-moore-machines/README.md).

Producing an output and checking a supplied output are different tasks. On nonempty inputs the finite-valued relations recognized by deterministic two-tape automata form a proper subclass of those realized by finite-valued transducers that read one input letter per step, and likewise for functional relations. The nonempty-input convention matters: a transducer of this kind cannot produce a nonempty output on empty input. Burjons, Frei and Raszyk extend Fischer and Rosenberg's undecidability result for general two-tape automata to these restricted transducers ([LICS 2021](https://doi.org/10.1109/LICS52264.2021.9470688), [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), Section I, Figure 1 and “Question of Decidability”).

- [Rational relations and transducers](rational-relations-and-transducers.md)
- [Transducers realize exactly the rational transductions](transducers-realize-exactly-the-rational-transductions.md)
- [Nivat's theorem](nivat-s-theorem.md)
- [Elgot–Mezei composition theorem](elgot-mezei-composition-theorem.md)
- [Rational transductions preserve regular and context-free languages](rational-transductions-preserve-regular-and-context-free.md)
- [Undecidable problems for rational relations](undecidable-problems-for-rational-relations.md)
- [Functionality of rational transductions is decidable](functionality-of-rational-transductions-is-decidable.md)
- [Equivalence of rational functions is decidable](equivalence-of-rational-functions-is-decidable.md)
- [Sequential and subsequential functions](sequential-and-subsequential-functions.md)
- [Choffrut's characterization of subsequential functions](choffrut-s-characterization-of-subsequential-functions.md)
- [Ginsburg–Rose characterization of sequential functions](ginsburg-rose-characterization-of-sequential-functions.md)
- [Rational functions factor into left and right sequential functions](rational-functions-factor-into-sequential-functions.md)
- [Two-way transducers and MSO-definable string transductions](two-way-transducers-and-mso-transductions.md)
- [MSO-definable string transductions are exactly the deterministic two-way transductions](mso-transductions-are-two-way-transductions.md)
- [Subsequentiality of a rational function is decidable](subsequentiality-of-a-rational-function-is-decidable.md)
- [Antimorphic permutations and input-preserving transducers](theta-input-preserving-transducers/README.md)
- [Uniformization of relations](uniformization-of-relations/README.md)
- [Deterministic two-tape finite automata](deterministic-two-tape-finite-automata.md)
- [Finite-valued nondeterministic transducers](finite-valued-nondeterministic-transducers.md)
- [Bounded trailing of a transducer](bounded-trailing.md)
- [Shortening trail blocks gives distinct outputs on one input](shortening-trail-blocks-gives-distinct-outputs.md)
- [Bounded trailing characterizes deterministic two-tape recognition](bounded-trailing-characterizes-two-tape-recognition.md)
- [Empty-tape halting for machines that write a nonblank at every step is undecidable](empty-tape-halting-with-nonblank-writes.md)
- [Unbounded configuration length on the empty tape is undecidable](unbounded-configuration-length-on-the-empty-tape.md)
- [Bounded trailing is undecidable](bounded-trailing-is-undecidable.md)
- [Existence of an equivalent deterministic two-tape automaton is undecidable](deterministic-two-tape-recognizability-is-undecidable.md)
- [Lipschitz robustness of deterministic transducers is undecidable](lipschitz-robustness-of-transducers.md)
- [Membership in the composition closure of synchronous subsequential relations is undecidable](membership-in-the-composition-closure-of-synchro.md)
- [Origin transducers and resynchronizers](origin-transducers-and-resynchronizers/README.md)
- [Infinitary rational relations](infinitary-rational-relations/README.md)
- [Regular and automatic relations](regular-and-automatic-relations/README.md)
- [Exists Unique start](exists-unique-start.md)
- [Value eq iff](value-eq-iff.md)
- [Is Omega Rational value](is-omega-rational-value.md)
- [Continuity Set eq domain iff](continuity-set-eq-domain-iff.md)
- [Eq of spells](eq-of-spells.md)
- [Not spells empty](not-spells-empty.md)
- [Mem cylinder succ iff dist lt](mem-cylinder-succ-iff-dist-lt.md)
- [Continuous At subtype iff prefix](continuous-at-subtype-iff-prefix.md)
- [Finite graphs give rational transductions](of-finite-graph.md)
- [Outputs of a rational function agree](eq-of-mem.md)
- [Characterization by accepting paths](mem-realized-iff.md)
- [Computable projections](computable-projections.md)
- [Tm2 Decidable functional](tm2-decidable-functional.md)
- [Tm2 Decidable functional continuous](tm2-decidable-functional-continuous.md)
