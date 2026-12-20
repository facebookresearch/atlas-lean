# Entangled 3SAT with every variable in five clauses is RE-hard

There is a constant $s < 1$ such that, for 3SAT instances in which every variable occurs in exactly five clauses, deciding whether the clause–variable game has quantum value 1 or at most $s$ is RE-hard.

**Theorem (Culf, Mastel, Paddock and Spirig).** Let 3SAT-5 be the set of 3SAT instances in which every variable appears in exactly 5 clauses. There is a constant $0 < s < 1$ such that it is RE-hard to decide, given a 3SAT-5 instance $B$, whether the clause–variable game of $B$ (the [constraint–variable game](constraint-system-games-and-entangled-csps.md) of $B$ with the uniform distribution on its clauses) has quantum value $1$ or at most $s$, promised that one of the two holds (Theorem 9 of arXiv:2510.03477v3).

The instances are given explicitly; the source proves the result in this direct presentation rather than for succinctly presented games, moving the exponential-time step into a padded version of the halting problem.

## Depends on

- [Constraint system games and entangled constraint satisfaction problems](constraint-system-games-and-entangled-csps.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [CNF formula](../../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md)

## Proof depends on

- [Entangled constraint satisfaction problems without a weak near-unanimity polymorphism are RE-complete in the non-TVF, Boolean and 3-coloring cases](entangled-csps-with-np-complete-constraints-are.md)
- [Explicit arithmetic constant-degree expanders on every number of vertices](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/explicit-and-random-expander-constructions/arithmetic-expanders-on-every-vertex-count.md)
- [The padded halting problem is RE-complete](the-padded-halting-problem-is-re-complete.md)
- [Reduction from padded halting to explicit entangled 3SAT](reduction-from-padded-halting-to-explicit-entangled-3sat.md)
- [Spectral expansion of the cycle](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/explicit-and-random-expander-constructions/spectral-expansion-of-the-cycle.md)

## Expansion

- Define, for a sequence $G=(G_n)$ of graphs $G_n=([n],E_n)$ of common degree $d$ and a $k$-ary constraint system $S=(X,\{(V_i,C_i)\}_{i=1}^m)$, the $G$-replacement $S|_G$: for each $x\in X$ let $n_x=|\{i : x\in V_i\}|$ and fix a bijection $r_x:\{i : x\in V_i\}\to[n_x]$; $S|_G$ is the $k$-ary constraint system with variables $x_i$ for $i\in[m]$ and $x\in V_i$, with the constraint $(\{x_i : x\in V_i\},C_i)$ for each $i\in[m]$, and, for each $x\in X$ and each edge $\{u,v\}\in E_{n_x}$, the equality constraint $\{(a,a) : a\in\mathbb Z_k\}$ on $\{x_{r_x^{-1}(u)},x_{r_x^{-1}(v)}\}$; and, for a [probability distribution](../../../../Probability/foundations/probability-measures/is-probability-measure.md) $\pi$ on $[m]$, the distribution $\pi|_G$ with $\pi|_G(i)=\pi(i)/2$ on the constraint indexed by $i$ and $\pi|_G(x,i,j)=\pi(x)/(2dn_x)$ on the equality constraint on $x_i$ and $x_j$, where $\pi(x)=\sum_{i : x\in V_i}\pi(i)/|V_i|$ (Culf, Mastel, Paddock and Spirig, 2026, Definition 29).
- Prove that a $(d,\lambda)$-[expander family](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/explicit-and-random-expander-constructions/spectral-expanders-and-expander-families.md) exists for some integer $d$ and some $\lambda>0$ (used without proof in Culf, Mastel, Paddock and Spirig, 2026, Theorem 25, citing O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new constant-degree expanders and extractors*, 2000).
- Prove that the soundness argument for the $G$-replacement holds when the expander family consists of regular multigraphs with loops and parallel edges (not covered in Culf, Mastel, Paddock and Spirig, 2026, Theorem 33).

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", in *53rd International Colloquium on Automata, Languages, and Programming (ICALP 2026)*, Leibniz International Proceedings in Informatics 374, Schloss Dagstuhl, 2026, article 71, pp. 71:1–71:23, doi:10.4230/LIPIcs.ICALP.2026.71; read as arXiv:2510.03477v3, <https://arxiv.org/abs/2510.03477v3>: Section 2 (nonlocal games, constraint system games), Theorem 9 (Section 3) and its proof in Section 4 (Theorem 21, citing Culf and Mastel, Definition 22 and the remark after it on the padded halting problem, Lemma 23 on its reduction, Definition 24 and Theorem 25 on expander families, and Theorem 33 on the soundness of the expander replacement).
