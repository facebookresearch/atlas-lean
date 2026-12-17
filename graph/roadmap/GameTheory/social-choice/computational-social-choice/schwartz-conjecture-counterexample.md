# Brandt et al.: a counterexample to Schwartz's tournament equilibrium set conjecture

Schwartz conjectured that every tournament has a unique minimal TEQ-retentive set. Brandt, Chudnovsky, Kim, Liu, Norin, Scott, Seymour and Thomassé refute a weakening of it: some tournament splits into two parts each of whose transitive subsets is dominated from the other part.

**Theorem (Brandt, Chudnovsky, Kim, Liu, Norin, Scott, Seymour and Thomassé, 2013).** Let $G$ be a finite tournament, $N^-(v)$ the set of in-neighbours of a vertex $v$, and $G|X$ the subtournament induced on $X \subseteq V(G)$. For a function $\varphi$ assigning to every nonempty proper subtournament $H$ a subset $\varphi(H) \subseteq V(H)$, a set $A \subseteq V(G)$ is *$\varphi$-retentive* if $A \ne \emptyset$ and $\varphi(G|N^-(a)) \subseteq A$ for every $a \in A$ (the condition is vacuous when $N^-(a) = \emptyset$). The *tournament equilibrium set* $\tau(G)$ is defined by induction on $|V(G)|$ as the union of all inclusion-minimal $\tau$-retentive subsets of $V(G)$; it is nonempty because $V(G)$ itself is $\tau$-retentive. A set $X \subseteq V(G)$ is *transitive* if it can be ordered $x_1, \dots, x_m$ with $x_i \to x_j$ for all $i < j$, and a vertex $v \notin X$ *dominates* $X$ if $v \to x$ for every $x \in X$. Consider:

- (1.1, Schwartz's conjecture) every nonempty tournament has a unique minimal $\tau$-retentive set;
- (3.2) in every tournament any two retentive sets for the Banks set $\beta$ intersect, where $\beta(G)$ is the set of sources of maximal transitive subsets;
- (3.3) for every partition $(A, B)$ of the vertex set of a tournament, $A$ or $B$ contains a transitive subset that no vertex of the tournament dominates.

Then 1.1 implies 3.2 and 3.2 implies 3.3, and there is a tournament with a partition $(A, B)$ such that every transitive subset of $A$ is dominated by a vertex of $B$ and every transitive subset of $B$ is dominated by a vertex of $A$. Hence 3.3, 3.2 and Schwartz's conjecture are false. The construction uses $k = 30$: $|A| = 2^{15}$ and $|B|$ is at most $|A|^{30}$, so the counterexample has about $10^{136}$ vertices; its two parts are tournaments whose existence is shown by a random construction.

## Expansion

The implication chain rests on Schwartz's lemma 3.1, proved in the paper by induction on the number of vertices: $\tau(G) \subseteq \beta(G)$, and every $\beta$-retentive set is $\tau$-retentive. Under 1.1 any two $\beta$-retentive sets both contain the unique minimal $\tau$-retentive set, which gives 3.2. To derive 3.3 from 3.2, take two disjoint copies of $G$ and join them so that the two copies of the partition interact in opposite directions; a failure of $\beta$-retentiveness of one copy then produces an undominated transitive set in one part.

For the counterexample, the Erdős–Moser lemma 3.4 gives, for every $n \ge 2$, a tournament on $n$ vertices whose transitive subsets have fewer than $1 + 2\log_2 n$ vertices. Take such a tournament $G_1$ on $A$ with $n = 2^{k/2}$ (so its transitive subsets have at most $k$ vertices), add a new vertex $v_X$ for every transitive $X \subseteq A$, forming $B$, put on $B$ a tournament $G_2$ whose transitive subsets have at most $k^2$ vertices, and direct $v_X \to a$ exactly for $a \in X$. Then $v_X$ dominates $X$, and any transitive $Y \subseteq B$ has at most $k^2 \cdot k = k^3 < n$ out-neighbours in $A$, so some vertex of $A$ dominates $Y$.

Key unstated prerequisites needed before this node is ready for formalization:

- Tournaments, transitive subsets, the Banks set and the recursive definition of $\tau$ via retentive sets.
- Schwartz's lemma 3.1 and the doubling construction showing that 3.2 implies 3.3.
- The Erdős–Moser bound on transitive subtournaments of random tournaments (3.4).
- The arithmetic of the choice $k = 30$, which gives $2^{k/2} > k^3$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Felix Brandt, Maria Chudnovsky, Ilhee Kim, Gaku Liu, Sergey Norin, Alex Scott, Paul Seymour and Stéphan Thomassé, "A counterexample to a conjecture of Schwartz", *Social Choice and Welfare* 40(3), 2013, 739–743, [https://doi.org/10.1007/s00355-011-0638-y](https://doi.org/10.1007/s00355-011-0638-y) (main theorem, stated in the abstract).
- Felix Brandt, Maria Chudnovsky, Ilhee Kim, Gaku Liu, Sergey Norin, Alex Scott, Paul Seymour and Stéphan Thomassé, "A counterexample to a conjecture of Schwartz", authors' revised version of April 8, 2012, [http://people.maths.ox.ac.uk/~scott/Papers/schwartz.pdf](http://people.maths.ox.ac.uk/~scott/Papers/schwartz.pdf) (Section 1 for the definitions and conjecture 1.1; Section 3: lemma 3.1, statements 3.2 and 3.3 with the implications, lemma 3.4 and the counterexample).
