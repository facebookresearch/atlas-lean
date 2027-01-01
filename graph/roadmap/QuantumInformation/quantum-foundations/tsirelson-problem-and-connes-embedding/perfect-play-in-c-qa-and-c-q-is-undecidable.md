# Perfect play of linear system games in the quantum-approximate and finite-dimensional models is undecidable

It is undecidable whether a linear system game has a perfect strategy in the closure $C_{qa}$ of the finite-dimensional quantum correlations, and also whether it has a perfect strategy in the finite-dimensional set $C_q$ itself.

A [linear system game](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/linear-constraint-system-games.md) is built from a binary linear system $Ax = b$ over $\mathbb{Z}_2$. For a set $C_t$ of [quantum correlations](quantum-correlation-sets-q-qs-qa-qc.md), $t \in \{q, qa, qc\}$, the game has a *perfect strategy in $C_t$* if some correlation in $C_t$ wins it with probability $1$.

**Theorem (Slofstra).**

1. There is a recursive family of linear system games such that it is undecidable to determine whether a game in the family has a perfect strategy in $C_{qa}$, and every game in the family has a perfect strategy in $C_{qc}$ if and only if it has one in $C_{qa}$ (Theorem 1.2 of the source).
2. It is undecidable to determine whether a linear system game has a perfect strategy in $C_q$ (Corollary 1.4).

Here the input is the linear system; in clause 1 it is drawn from a fixed computable family. Since a game has a perfect strategy in $C_{qa}$ exactly when its finite-dimensional quantum value is $1$, clause 1 shows that deciding whether the quantum value of a game is $1$ is hard for $\mathrm{coRE}$; the exact complexity of that problem was later shown to be $\Pi^0_2$-complete ([exact quantum value one is Π⁰₂-complete](exact-quantum-value-one-is-pi02-complete.md)).

## Depends on

- [Linear constraint system games and operator solutions](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/linear-constraint-system-games.md)
- [Quantum correlation sets C_q, C_qs, C_qa and C_qc](quantum-correlation-sets-q-qs-qa-qc.md)
- [Co-recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Cleve–Mittal: finite-dimensional operator solutions give perfect strategies](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/operator-solutions-give-perfect-strategies.md)
- [Solution group of a binary linear system](solution-group-of-binary-linear-system.md)
- [Approximate detection of the central generator implies perfect quantum-approximate play](approximate-solution-group-implies-cqa.md)

## Expansion

Assume every row is nonempty and the question distribution has full support on the incident pairs. Perfect play means winning on every incident pair. The [approximate-representation implication](approximate-solution-group-implies-cqa.md) takes uniform separation of $J$ from the identity in arbitrarily accurate finite-dimensional approximate representations to perfect $C_{qa}$ play. It uses the [winning-bias criterion](near-perfect-linear-system-bias.md). The remaining ingredients of that proof are the stability of approximate representations of elementary abelian $2$-groups and the normalization that makes $J$ act as $-I$ and the variable generators square to the identity (Lemmas 3.8 and 3.9). Proposition 3.4 supplies no general converse. Beyond the directions supplied by the existing operator-solution theorem, the exact characterizations to account for are the equivalence of perfect $C_q$ and $C_{qs}$ play with detection of $J$ by a finite-dimensional unitary representation, and the equivalence of perfect $C_{qc}$ play with $J\ne e$ in the solution group (Theorems 3.2 and 3.3).

The group-theoretic reduction requires the restricted embedding of finitely presented linear-plus-conjugacy groups into solution groups, preserving the distinguished central element and detection in finite-dimensional and approximate representations (Proposition 4.2). For clause 1, the remaining steps are to use Kharlampovich's finitely presented solvable group with undecidable word problem and give the effective reduction from word nontriviality to perfect $C_{qa}$ play on the resulting computable family. The reduction must also establish that perfect $C_{qc}$ play and perfect $C_{qa}$ play coincide on that family.

For clause 2, the remaining steps are to use the finitely presented residually finite groups of Kharlampovich, Myasnikov, and Sapir and transfer their word-problem lower bounds to games. For every computable $f:\mathbb N\to\mathbb N$, Theorem 1.3 gives a computable family $(G_n)$ such that every algorithm deciding whether $G_n$ has perfect $C_q$ play takes at least $f(N)$ steps on some input $n\le N$ for all sufficiently large $N$. Each constructed family is decidable because the word problem of a finitely presented residually finite group is decidable (footnote 2). The deduction of Corollary 1.4 must account for the cost of constructing $G_n$ when using these lower bounds to rule out one algorithm that decides perfect $C_q$ play for all linear systems.

## Sources

- W. Slofstra, "The set of quantum correlations is not closed", Forum of Mathematics, Pi 7 (2019), e1, https://doi.org/10.1017/fmp.2018.3; read in arXiv:1703.08618v2 (Theorems 1.2 and 1.3 and Corollary 1.4 of arXiv:1703.08618v2).
- H. Mousavi, S. S. Nezhadi and H. Yuen, "Nonlocal games, compression theorems, and the arithmetical hierarchy", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022), 1–11, https://doi.org/10.1145/3519935.3519949; read in arXiv:2110.04651v2 (Section 1 of arXiv:2110.04651v2, which records Slofstra's result as $\mathrm{coRE}$-hardness of the exact quantum value problem).
