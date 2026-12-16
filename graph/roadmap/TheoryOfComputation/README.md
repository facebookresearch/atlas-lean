# Theory of Computation

Theory of computation asks three related questions: **What can be computed at all? What can a given kind of machine recognize? What resources does a computation need?**

**Computability and models of computation** asks what an algorithm can do, without imposing a time or space bound. [Turing machines](turing-machines/README.md) give one precise model; [equivalence of models](equivalence-of-models/README.md) explains why the choice of model need not change what is computable. The [halting problem](computability/halting-problem-and-rice-s-theorem/README.md) marks a limit: no algorithm can take an arbitrary machine and input and always decide whether the machine halts on that input.

**Automata and formal languages** asks which sets of strings a model can recognize and how grammars describe those sets. [Finite automata](automata-and-formal-languages/regular-languages-and-finite-automata/README.md) recognize the regular languages; [nondeterministic pushdown automata](automata-and-formal-languages/context-free-grammars-and-parsing/README.md) use a stack to recognize the context-free languages. The [Chomsky hierarchy](automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/chomsky-hierarchy/README.md) connects these models to [linear-bounded automata](automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/linear-bounded-automata/README.md) and unrestricted Turing machines. It also gives a way into [decision procedures](decision-procedures/README.md), such as testing whether an automaton accepts any string.

**Computational complexity** asks how much [time, space, or other resources](complexity-classes/time-and-space-complexity-classes/README.md) a solution needs. SAT is decidable by trying every assignment; the [Cook–Levin theorem](np-completeness/cook-levin/README.md) shows that a polynomial-time algorithm for SAT would give one for every problem in NP. The [NP-completeness catalog](np-completeness/README.md) follows those reductions across many kinds of problems.

The boundaries are about the question, not the machine. A Turing-machine simulation can show that two models compute the same things; measuring the simulation's overhead turns it into a complexity result. Reductions serve both areas: they can transfer [undecidability](undecidable-problems/README.md), or transfer hardness under a resource bound. [Descriptive complexity](descriptive-complexity/README.md) makes another connection: it characterizes complexity classes by what logical languages can express.

- [Turing machines](turing-machines/README.md)
- [Equivalence of models of computation](equivalence-of-models/README.md)
- [Computability and undecidability](computability/README.md)
- [Degrees of unsolvability and the arithmetical hierarchy](degrees-and-hierarchies/README.md)
- [Undecidable problems](undecidable-problems/README.md)
- [Decision procedures for automata, grammars and strings](decision-procedures/README.md)
- [Automata and formal languages](automata-and-formal-languages/README.md)
- [Automata on infinite words and infinite games](omega-automata-and-games/README.md)
- [Computational complexity](computational-complexity/README.md)
- [Complexity classes](complexity-classes/README.md)
- [Hierarchy theorems and proof barriers](hierarchy-theorems-and-barriers/README.md)
- [Randomized, interactive and quantum complexity](randomized-and-quantum-complexity/README.md)
- [Counting complexity](counting-complexity/README.md)
- [Pseudorandomness and one-way functions](pseudorandomness-and-one-way-functions/README.md)
- [Communication complexity](communication-complexity/README.md)
- [Boolean circuit complexity](circuit-complexity/README.md)
- [Algebraic complexity](algebraic-complexity/README.md)
- [Descriptive complexity](descriptive-complexity/README.md)
- [Kolmogorov complexity](kolmogorov-complexity/README.md)
- [NP-completeness](np-completeness/README.md)
- [Probabilistically checkable proofs and inapproximability](pcp-and-inapproximability/README.md)
- [Completeness for other complexity classes](completeness-other-classes/README.md)
- [Problems solvable in polynomial time](polynomial-time-problems/README.md)
- [Fine-grained and exponential-time complexity](fine-grained-complexity/README.md)
- [Unsorted yet](not-yet-classified/README.md)
