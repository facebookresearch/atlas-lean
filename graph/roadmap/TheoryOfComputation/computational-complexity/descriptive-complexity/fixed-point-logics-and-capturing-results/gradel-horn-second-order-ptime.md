# Grädel's capture of PTIME by second-order Horn logic

On finite structures with a successor relation and its endpoints, existential second-order sentences with a universal Horn matrix define exactly the polynomial-time properties, and those with a Krom matrix define exactly the nondeterministic logspace properties.

**Theorem (Grädel, 1992).** Let $\sigma$ contain a binary symbol $S$ and constants $\min, \max$, and consider finite $\sigma$-structures with nonempty universe in which $S$ is the successor relation of a linear order and $\min$, $\max$ denote its first and last elements (so $\min = \max$ when the universe has one element); the other symbols of $\sigma$ are arbitrary. A second-order Horn sentence is a sentence $\exists R_1 \cdots \exists R_m \, \forall \bar x \, \bigwedge_i C_i$ in which each clause $C_i$ is a disjunction of literals, the literals over $\sigma$ (including equality) are arbitrary, and at most one literal of $C_i$ is a positive atom $R_j(\bar t)$ of a quantified relation. A second-order Krom sentence has the same form with each clause containing at most two literals with quantified relation symbols. On such structures, second-order Horn sentences define exactly the classes decidable in polynomial time, and second-order Krom sentences define exactly the classes decidable in nondeterministic logarithmic space.

## Expansion

Membership in polynomial time follows by grounding the universal Horn matrix over the given structure into a propositional Horn formula of polynomial size, in which the literals over $\sigma$ are evaluated in the structure, and running unit propagation; the Krom case reduces to 2-SAT, decidable in nondeterministic logarithmic space through the implication graph. Hardness for polynomial time encodes the computation table of a polynomial-time machine, writing the transition function as Horn clauses on relations indexed by time and position. For nondeterministic logarithmic space one uses that this class is closed under complement. A class of structures in it has a complement that is accepted by a nondeterministic automaton with several heads that move along $S$ in both directions; a configuration is a state $q$ with a tuple $\bar x$ of head positions. Krom clauses say that relations $R_q$ contain the start configuration, that with each configuration they contain all its successors (implications between two atoms), and that they contain no accepting configuration. Such relations exist if and only if no accepting configuration is reachable, that is, if and only if the structure belongs to the given class. The successor relation with its actual endpoints $\min$ and $\max$ is what allows initial and final configurations and counting to be expressed.

Key unstated prerequisites needed before this node is ready for formalization:

- Grounding universal Horn and Krom matrices into propositional formulas
- Unit propagation and the implication-graph algorithm for 2-SAT
- Encoding computation tables with a successor relation and its endpoints
- Closure of nondeterministic logarithmic space under complement, and its description by automata with several two-way heads

## Depends on

- [Fagin's theorem: NP is existential second-order logic](../fagin-s-theorem/fagin.md)

## Proof depends on

- [Unit propagation preserves satisfiability](../../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/sat-iff-restrict-of-unit.md)
- [Correctness of the SCC-based 2-SAT procedure](../../../../Logic/propositional-logic/2-satisfiability/decide2-sat-eq-true-iff.md)

## Sources

- E. Grädel, "Capturing complexity classes by fragments of second-order logic", Theoretical Computer Science 101(1) (1992), 35–57, [doi:10.1016/0304-3975(92)90149-A](https://doi.org/10.1016/0304-3975%2892%2990149-A) (main theorems on SO-Horn and SO-Krom).
