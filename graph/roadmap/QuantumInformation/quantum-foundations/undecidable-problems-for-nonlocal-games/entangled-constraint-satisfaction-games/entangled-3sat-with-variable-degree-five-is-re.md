# Entangled 3SAT with every variable in five clauses is RE-hard

There is a constant $s < 1$ such that, for 3SAT instances in which every variable occurs in exactly five clauses, deciding whether the clause–variable game has quantum value 1 or at most $s$ is RE-hard.

**Theorem (Culf, Mastel, Paddock and Spirig).** Let 3SAT-5 be the set of 3SAT instances in which every variable appears in exactly 5 clauses. There is a constant $0 < s < 1$ such that it is RE-hard to decide, given a 3SAT-5 instance $B$, whether the clause–variable game of $B$ (the [constraint–variable game](constraint-system-games-and-entangled-csps.md) of $B$ with the uniform distribution on its clauses) has quantum value $1$ or at most $s$, promised that one of the two holds (Theorem 9 of arXiv:2510.03477v3).

The instances are given explicitly; the source proves the result in this direct presentation rather than for succinctly presented games, moving the exponential-time step into a padded version of the halting problem.

## Depends on

- [Constraint system games and entangled constraint satisfaction problems](constraint-system-games-and-entangled-csps.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [CNF formula](../../../../Logic/propositional-logic/conjunctive-normal-form/cnf.md)

## Proof depends on

- [Entangled constraint satisfaction problems without a weak near-unanimity polymorphism are RE-complete in the non-TVF, Boolean and 3-coloring cases](entangled-csps-with-np-complete-constraints-are.md)
- [Explicit arithmetic constant-degree expanders on every number of vertices](../../../../GraphTheory/graph-families-and-operations/explicit-and-random-expander-constructions/arithmetic-expanders-on-every-vertex-count.md)
- [The padded halting problem is RE-complete](the-padded-halting-problem-is-re-complete.md)
- [Reduction from padded halting to explicit entangled 3SAT](reduction-from-padded-halting-to-explicit-entangled-3sat.md)
- [Spectral expansion of the cycle](../../../../GraphTheory/graph-families-and-operations/explicit-and-random-expander-constructions/spectral-expansion-of-the-cycle.md)

## Expansion

Define the $G$-replacement $S|_G$ of a constraint system $S$ along a sequence of graphs $G$, and the replacement $\pi|_G$ of a question distribution $\pi$ (Definition 24 of the source).

Prove that, for a $k$-ary constraint system $S$ whose constraints have at most $L$ variables and a $(d,\lambda)$-[expander family](../../../../GraphTheory/graph-families-and-operations/explicit-and-random-expander-constructions/spectral-expanders-and-expander-families.md) $G$, every tracial state $\tau$ on the constraint–variable algebra of $S|_G$ with question distribution $\mathbb u_m|_G$ yields a tracial state $\tau'$ on that of $S$ with the uniform distribution $\mathbb u_m$ on its $m$ constraints with $\operatorname{def}(\tau')\le\frac{80L}{\lambda}\operatorname{def}(\tau)$ (Theorem 28 of the source).

Prove that a $(d,\lambda)$-[expander family](../../../../GraphTheory/graph-families-and-operations/explicit-and-random-expander-constructions/spectral-expanders-and-expander-families.md) exists for some integer $d$ and some $\lambda>0$ (Theorem 20 of the source).

Prove that, for the system $B_{x=y}$ with variables $x,y$ and the two constraints $\lnot x\lor y\lor y$ and $x\lor\lnot y\lor\lnot y$ on $\{x,y,z\}$, every state $\tau$ on its constraint–variable algebra with the uniform distribution satisfies $\|\sigma'(x)-\sigma'(y)\|_\tau^2\le64\operatorname{def}(\tau)$ (Lemma 27 of the source).

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", in *53rd International Colloquium on Automata, Languages, and Programming (ICALP 2026)*, Leibniz International Proceedings in Informatics 374, Schloss Dagstuhl, 2026, article 71, pp. 71:1–71:23, doi:10.4230/LIPIcs.ICALP.2026.71; read as arXiv:2510.03477v3, <https://arxiv.org/abs/2510.03477v3>: Section 2 (nonlocal games, constraint system games), Theorem 9 (Section 3) and its proof in Section 4 (Theorem 21, citing Culf and Mastel, Definition 22 and the remark after it on the padded halting problem, Lemma 23 on its reduction, Definition 24 and Theorem 25 on expander families, and Theorem 33 on the soundness of the expander replacement).
