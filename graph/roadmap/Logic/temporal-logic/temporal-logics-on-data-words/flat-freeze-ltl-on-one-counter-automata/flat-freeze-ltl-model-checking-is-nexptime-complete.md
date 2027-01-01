# Model checking one-counter automata against flat freeze LTL is NEXPTIME-complete

[Existential model checking](existential-and-universal-model-checking-of-one-counter-automata.md) of [one-counter automata](one-counter-automata-with-state-labels.md) against [flat](flat-and-co-flat-freeze-ltl-formulas.md) sentences of [freeze LTL](freeze-ltl-with-order-tests.md) is NEXPTIME-complete, and so is existential model checking of one-counter automata with succinct updates, written in binary, against flat sentences: each of the two problems lies in the class [NEXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md) of problems decidable in nondeterministic exponential time, and every decision problem in NEXP has a polynomial-time many-one reduction to it.

## Expansion

The upper bound follows a chain of reductions (Figure 1, p. 33:7):

1. Succinct updates are removed in polynomial time (Lemma 4.5, pp. 33:14–33:15). Each update by an integer $z$ with $|z| \ge 2$ becomes a gadget that changes the counter by $+1$ or $-1$ (the sign of $z$) once for each of the binary numbers $1, 2, \dots, |z|$, which it writes as blocks of fresh propositions; an LTL formula forces these blocks to count correctly, and the sentence, put in negation normal form, is relativized to the positions outside the gadgets, which keeps it flat.
2. A one-counter automaton and a flat sentence are translated in exponential time into a one-counter automaton with parameterized tests, OCA(P), whose transitions may also compare the counter with parameters, natural numbers fixed for the whole run, together with a set $F$ of states, such that some infinite initialized run of the first automaton satisfies the sentence if and only if, for some values of the parameters, some infinite initialized run of the OCA(P) visits a state of $F$ infinitely often (Lemma 4.3, p. 33:14, which the source attributes to Demri and Sangnier). Under flatness each register may be taken to be set at most once, and each register then becomes a parameter of the OCA(P). The source notes that the construction of Demri and Sangnier covers only the register test ${=}\, r$ and says that it extends easily to the tests ${\lt}\, r$ and ${\gt}\, r$.
3. This repeated reachability problem for OCA(P) reduces in polynomial time to reachability of a state (Lemma 4.1, pp. 33:12–33:13).
4. Reachability for OCA(P) is NP-complete (Theorem 3.8, p. 33:11). An alternating two-way automaton of size quadratic in the OCA(P) accepts exactly the words that encode parameter values under which the target state is reachable (Lemma 3.3, p. 33:9). Through a Büchi automaton for its language, this bounds the parameter values needed, and then the counter values, by some $d \in 2^{O(n^4)}$, where $n$ is the size of the OCA(P) (Lemma 3.5 and Corollary 3.6, p. 33:10). A nondeterministic algorithm guesses the parameter values, written in binary, and a polynomial number of intermediate configurations, and checks the segments between them: those that keep the counter constant directly, and the others with the polynomial-time algorithms of Lemma 3.7 (p. 33:11) for runs of a one-counter automaton between two counter values, which the source attributes to Galil. Together with step 3, this makes the repeated reachability problem for OCA(P) NP-complete (Corollary 4.2, p. 33:13).

Steps 2 to 4 give the upper bound for one-counter automata (Corollary 4.4, p. 33:14), and step 1 extends it to succinct updates (Corollary 4.6, p. 33:15). For the lower bound, model checking OCA(P) against LTL is NEXP-hard, even with a single parameter compared by equality tests only: the source adapts a reduction from succinct 3SAT that it attributes to Göller, Haase, Ouaknine and Worrell, and removes succinct updates as in step 1 (Theorem 4.7, pp. 33:15–33:16). This problem reduces to model checking one-counter automata against flat sentences: a new initial state lets the automaton move its counter to an arbitrary value, which a flat sentence stores in a register and compares with the counter at each simulated parameter test (Lemma 4.8, pp. 33:16–33:18).

Pages needed: one-counter automata with parameterized tests and their reachability and repeated reachability problems; alternating two-way automata (Definition 3.1, p. 33:8) and their translation into Büchi automata with exponentially many states, which the source, in proving Lemma 3.5 (p. 33:10), attributes to Vardi; the simulation of Lemma 3.3; the bounds of Lemma 3.5 and Corollary 3.6; the algorithms of Lemma 3.7; NP-completeness of reachability for OCA(P); the reduction of Lemma 4.1 and Corollary 4.2; the translation of Lemma 4.3; the removal of succinct updates; NEXP-hardness of model checking OCA(P) against LTL; and the reduction of Lemma 4.8.

## Depends on

- [One-counter automata with state labels](one-counter-automata-with-state-labels.md)
- [Freeze LTL with order tests on infinite data words](freeze-ltl-with-order-tests.md)
- [Flat and co-flat freeze LTL formulas](flat-and-co-flat-freeze-ltl-formulas.md)
- [Existential and universal model checking of one-counter automata](existential-and-universal-model-checking-of-one-counter-automata.md)
- [The complexity class NEXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [Succinct 3SAT is NEXP-complete](../../../../TheoryOfComputation/completeness-other-classes/succinct-3sat/succinct-three-sat-nexp-complete.md)

## Sources

- B. Bollig, K. Quaas and A. Sangnier, *The complexity of flat freeze LTL*, Logical Methods in Computer Science 15(3), paper 33 (2019), doi:10.23638/LMCS-15(3:33)2019, read in arXiv:1609.06124v8, the journal version: Theorem 4.9 (§4.2, p. 33:18); Figure 1 (p. 33:7); Definition 3.1, Lemma 3.3, Lemma 3.5, Corollary 3.6, Lemma 3.7 and Theorem 3.8 (§3, pp. 33:8–33:11); Lemma 4.1, Corollary 4.2, Lemma 4.3, Corollary 4.4, Lemma 4.5, Corollary 4.6, Theorem 4.7 and Lemma 4.8 (§4, pp. 33:12–33:18). <https://arxiv.org/abs/1609.06124v8>
