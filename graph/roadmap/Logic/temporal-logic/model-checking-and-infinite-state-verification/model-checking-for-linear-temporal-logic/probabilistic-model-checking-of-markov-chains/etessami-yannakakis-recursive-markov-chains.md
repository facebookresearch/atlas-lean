# Etessami–Yannakakis recursive Markov chains

Termination probabilities of recursive Markov chains are the least solution of monotone polynomial systems, can be compared with rationals in polynomial space, and for one-exit chains almost-sure termination is decidable in polynomial time.

**Theorem (Etessami and Yannakakis, 2009).** A recursive Markov chain consists of finitely many components, each a finite Markov chain with entry and exit nodes and with rational transition probabilities, given in binary, whose transitions may call other components. For a node $u$ and an exit $x$ of the same component, let $q^*_{(u, x)}$ be the probability that a run started at $u$ with an empty call stack reaches $x$ with an empty call stack. The vector $q^*$ of these termination probabilities is the least nonnegative solution of a system $x = P(x)$ of monotone polynomial equations with nonnegative rational coefficients effectively computable from the chain. For a given rational $p$ and an index $i = (u, x)$, each of the questions $q^*_i \le p$, $q^*_i < p$, $q^*_i \ge p$, $q^*_i > p$ and $q^*_i = p$ is decidable in $\mathrm{PSPACE}$. For one-exit recursive Markov chains (equivalently stochastic context-free grammars and multi-type branching processes), deciding whether $q^*_i = 1$ is in polynomial time.

## Expansion

The least-fixed-point characterization follows from Kleene iteration of the monotone operator $P$ from $0$, and $q^* \le y$ for every nonnegative solution $y$. Hence $q^*_i \le p$ holds iff there exists $y \ge 0$ with $y = P(y)$ and $y_i \le p$, a sentence of the existential theory of the reals; $q^*_i \ge p$ holds iff no $y \ge 0$ with $y = P(y)$ and $y_i < p$ exists, the negation of such a sentence. Both are decided in polynomial space, using closure of $\mathrm{PSPACE}$ under complement, and equality combines them.

For one-exit chains, Etessami and Yannakakis combine a polynomial-time qualitative graph preprocessing with downstream SCC propagation before applying Perron–Frobenius theory. First, compute the set $Z = \{i : q^*_i = 0\}$ of zero-probability variables (those from which no finite terminating derivation exists). Next, propagate $q^* < 1$ upstream through the dependency graph: any variable $j$ that has a positive-probability rule reaching either a variable in $Z$ or a variable already classified as having $q^* < 1$ (or whose outgoing transition probabilities sum to strictly less than $1$) immediately satisfies $q^*_j < 1$ — for example, if type $A$ deterministically produces $A$ ($q^*_A = 0$) and type $S$ terminates with probability $1/2$ and produces $A$ with probability $1/2$, upstream propagation classifies $q^*_S = 1/2 < 1$ rather than deleting $A$ and testing $S$ in isolation. After discarding all variables classified $q^* < 1$ (and reducing deterministic singular components where every rule produces exactly one child, whose mean matrix has spectral radius $1$ yet $q^* = 0$), decompose the remaining conservative subsystem into strongly connected components and process them bottom-up: an irreducible non-singular SCC has $q^*_i = 1$ for all its variables if and only if no downstream SCC it depends on has $q^* < 1$ and the spectral radius $\rho(M)$ of its expected-offspring (mean/Jacobian) matrix $M$ satisfies $\rho(M) \le 1$, which is decided in polynomial time by linear programming (and whenever $\rho(M) > 1$, $q^* < 1$ is propagated upstream to all ancestor SCCs).

Key unstated prerequisites needed before this node is ready for formalization:

- Least fixed points of monotone polynomial systems and Kleene iteration
- Decision procedure for the existential theory of the reals in $\mathrm{PSPACE}$
- Qualitative preprocessing, upstream propagation of $q^* < 1$, singular-component elimination, and the Perron–Frobenius extinction criterion for multi-type branching processes

## Depends on

- [Path measure of a discrete-time Markov chain](../../probabilistic-model-checking/path-measure.md)

## Proof depends on

- [A stable Kleene iterate is the least fixed point](../../../../../ComputerScience/programming-language-semantics/dataflow-analysis-by-kleene-iteration/kildall-eq-lfp.md)
- [Canny's PSPACE algorithm for the existential theory of the reals](../../../../../TheoryOfComputation/decision-procedures/presburger-arithmetic-and-real-addition/canny-existential-reals-pspace.md)

## Sources

- K. Etessami and M. Yannakakis, "Recursive Markov chains, stochastic grammars, and monotone systems of nonlinear equations", Journal of the ACM 56(1) (2009), Article 1, [doi:10.1145/1462153.1462154](https://doi.org/10.1145/1462153.1462154) (main theorems on PSPACE comparisons and on almost-sure termination for one-exit chains).
