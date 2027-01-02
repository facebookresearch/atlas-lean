# Hella's hierarchy theorem for generalized quantifiers

For every arity n there is a polynomial-time query on finite structures that no extension of fixpoint logic by generalized quantifiers of arity at most n can define, so no extension of fixpoint logic by finitely many generalized quantifiers captures polynomial time.

**Theorem (Hella, 1996).** Queries are over finite relational structures, and logics are compared on the class of all finite structures, with no built-in order. A *generalized (Lindström) quantifier* $Q$ is given by a class $K_Q$ of finite structures over a finite relational vocabulary $(R_1, \dots, R_r)$, closed under isomorphism; $Q$ binds formulas $\psi_1, \dots, \psi_r$, where $\psi_i$ binds as many variables as the arity of $R_i$, and $Q \bar x_1 \dots \bar x_r (\psi_1, \dots, \psi_r)$ holds in a structure $\mathfrak A$ iff $(A, \psi_1^{\mathfrak A}, \dots, \psi_r^{\mathfrak A}) \in K_Q$. The quantifier is *$n$-ary* if each $R_i$ has arity at most $n$, i.e. it binds any number of formulas but at most $n$ variables in each. Fixpoint logic $\mathrm{FP}$ extends first-order logic by least fixed points of positive formulas, and $\mathrm{FO}(\mathcal Q)$, $\mathrm{FP}(\mathcal Q)$ denote the extensions by a set $\mathcal Q$ of generalized quantifiers. Then for every natural number $n$:

- there is a query on finite structures that is expressible in $\mathrm{FP}$ but not in $\mathrm{FO}(\mathcal Q)$ for any set $\mathcal Q$ of $n$-ary quantifiers; consequently the expressive power of $\mathrm{FP}$ is not captured by adding finitely many generalized quantifiers to first-order logic;
- there is a polynomial-time computable query that is not definable in $\mathrm{FP}(\mathcal Q)$ for any set $\mathcal Q$ of $n$-ary quantifiers.

In particular, since a finite set of generalized quantifiers consists of $n$-ary quantifiers for some $n$, no logic $\mathrm{FP}(\mathcal Q)$ with $\mathcal Q$ finite captures $\mathrm{PTIME}$ on the class of all finite structures. (On ordered structures, by contrast, $\mathrm{FP}$ alone captures $\mathrm{PTIME}$, by the Immerman–Vardi theorem.)

## Expansion

The separations are proved with Hella's bijective pebble games, introduced in his 1989 paper on definability hierarchies of generalized quantifiers. As described by Grochow and Levet (§2 and Remark 2.3), the $q$-ary game on structures $\mathfrak A, \mathfrak B$ is played with pairs of pebbles $(p_i, p'_i)$. In each round:

1. Spoiler picks up $j$ pebble pairs, for some $1 \le j \le q$.
2. The winning condition is checked.
3. Duplicator chooses a single bijection $f : A \to B$ between the universes.
4. Spoiler places the picked-up pebbles of $\mathfrak A$ on a sequence $(v_1, \dots, v_j)$ of elements, and their partners on $(f(v_1), \dots, f(v_j))$.

Spoiler wins as soon as the map sending each pebbled element of $\mathfrak A$ to the corresponding pebbled element of $\mathfrak B$ is not a partial isomorphism, and wins at the start if $|A| \ne |B|$. Duplicator chooses a bijection between the *elements* of the structures, not an arbitrary bijection between $q$-tuples. (For $q = 2$ the difference matters: a permutation of ordered pairs can match the atomic types of the path $P_4$ with those of the star $K_{1,3}$, which have the same numbers of vertices and edges, while no single vertex bijection does.) Grochow and Levet report that Hella proved this game, without a bound on the number of pebbles and with transfinitely many rounds, equivalent to first-order logic with arbitrary $q$-ary generalized quantifiers (Theorem 2.5 of the 1989 paper); for $q = 1$ it is the bijective game for counting logics. Whether Spoiler may move fewer than $q$ pebbles, and when the winning condition is checked, affects the number of pebbles needed by at most $q$ and the number of rounds by at most $1$. The two separations use the $n$-ary game, for $n \ge 1$, in different ways. (The statements for $n = 0$ follow from those for $n = 1$, since a $0$-ary quantifier is also $1$-ary.) To show that a query is not definable in $\mathrm{FO}(\mathcal Q)$ for any set $\mathcal Q$ of $n$-ary quantifiers, one exhibits, for all bounds on the number of rounds and on the number of pebbles, a pair of finite structures that are separated by the query but on which Duplicator survives that many rounds with that many pebbles. To show that a query is not definable in $\mathrm{FP}(\mathcal Q)$, one exhibits, for each number of pebbles, a pair of finite structures that are separated by the query but on which Duplicator wins the game with that many pebbles and without a bound on the number of rounds. The bound on the rounds is needed in the first case: there the query is definable in $\mathrm{FP}$, hence by a formula of infinitary logic with finitely many variables, and Duplicator cannot survive arbitrarily many rounds with sufficiently many pebbles on a pair that it separates. In the second case the pair has to depend on the number of pebbles, because on two structures that are not isomorphic Spoiler wins as soon as there are as many pebbles as elements. The precise statements and numbering of the game characterization and of the separating constructions in the 1996 paper are not restated here.

Key unstated prerequisites needed before this node is ready for formalization:

- Generalized (Lindström) quantifiers, their arity, and the logics $\mathrm{FO}(\mathcal Q)$ and $\mathrm{FP}(\mathcal Q)$.
- Hella's $q$-ary bijective pebble game, in which Duplicator chooses a single element bijection and Spoiler pebbles up to $q$ elements coordinatewise, and its equivalence with logics with $q$-ary generalized quantifiers.
- For each $n \ge 1$, a fixpoint-definable query with, for all bounds on rounds and pebbles, a pair of structures that it separates and on which Duplicator survives the $n$-ary game within these bounds; and a polynomial-time query with, for each number of pebbles, such a pair on which Duplicator wins the $n$-ary game without a bound on the rounds.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Hella, "Logical hierarchies in PTIME", Information and Computation 129(1) (1996), 1–19, [doi:10.1006/inco.1996.0070](https://doi.org/10.1006/inco.1996.0070) (main results, as stated in the abstract).
- L. Hella, "Definability hierarchies of generalized quantifiers", Annals of Pure and Applied Logic 43(3) (1989), 235–271, [doi:10.1016/0168-0072(89)90070-5](https://doi.org/10.1016/0168-0072(89)90070-5) (the bijective pebble games and their equivalence with generalized quantifiers, as reported in the next source).
- J. A. Grochow and M. Levet, "On the descriptive complexity of groups without Abelian normal subgroups", Electronic Proceedings in Theoretical Computer Science 390 (2023), 185–202, [doi:10.4204/eptcs.390.12](https://doi.org/10.4204/eptcs.390.12) (§2 and Remark 2.3: description of Hella's $q$-ary bijective pebble game and of its equivalence with $q$-ary generalized quantifiers).
