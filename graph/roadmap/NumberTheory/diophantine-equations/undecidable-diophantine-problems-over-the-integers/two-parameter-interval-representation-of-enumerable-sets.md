# Two nonnegative parameters represent enumerable sets by intervals

Let $A\subseteq\mathbb N_0=\{0,1,2,\ldots\}$ be recursively enumerable: there is a Turing machine that halts on input $a\in\mathbb N_0$ exactly when $a\in A$. There exist an integer $m\ge1$ and polynomials $G_i,S_i,T_i\in\mathbb Z[a,b,c]$ for $1\le i\le m$ with the following properties. For every $(a,b,c)\in\mathbb N_0^3$ and every $1\le i\le m$,

$$
G_i(a,b,c)>0,\qquad T_i(a,b,c)-S_i(a,b,c)\le G_i(a,b,c).
$$

For every $a\in\mathbb N_0$,

$$
a\in A\quad\Longleftrightarrow\quad\exists b,c\in\mathbb N_0\ \ \forall i\in\{1,\ldots,m\}\ \ \exists z_i\in\mathbb Z:\ S_i(a,b,c)<z_iG_i(a,b,c)<T_i(a,b,c).
$$

The polynomials and $m$ are fixed for $A$. The pair $(b,c)$ is common to all the intervals; the multipliers $z_i$ may be negative.

## Depends on

- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Sparse witness polynomials for Diophantine representations](sparse-witness-polynomials.md)
- [An interval test for sparse base expansions](sparse-base-digits-interval-test.md)
- [A signed-digit test for a Diophantine zero](signed-digit-test-for-a-diophantine-zero.md)

## Sources

- Yuri Matiyasevich and Julia Robinson, *Two Universal 3-Quantifier Representations of Recursively Enumerable Sets*, Teoriya Algorifmov i Matematicheskaya Logika (1974), pp. 112–123, [English translation](https://arxiv.org/abs/0802.1052v1), §1 for the integer domains, §6 for (20)–(21), and §7, proof of Theorem 2, formula (32) and the paragraph verifying (20) for its polynomial parameters.
