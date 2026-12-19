# Every Turing degree contains a set of primes whose subring of the rationals has Hilbert's tenth problem as hard as its jump

For a set $W$ of primes let $R_W = \mathbb{Z}[W^{-1}]$. Every Turing degree contains a set $W$ such that Hilbert's tenth problem over $R_W$ is $1$-equivalent to the jump $W'$; in particular this problem is not computable from $W$.

For a set $W$ of prime numbers let $R_W = \mathbb{Z}[W^{-1}]$, the subring of $\mathbb{Q}$ in which exactly the primes of $W$ are invertible. Let $HTP(R_W)$ be the set of polynomials in $\mathbb{Z}[X_1, X_2, \dots]$, under a fixed computable coding, that have a zero with coordinates in $R_W$. Write $A \le_1 B$ when there is a total computable injective function $h$ with $x \in A \iff h(x) \in B$ for all $x$, and $A \equiv_1 B$ when $A \le_1 B$ and $B \le_1 A$; $W'$ denotes the Turing jump of $W$, the halting set relative to the oracle $W$.

Since an oracle for $W$ lists the elements of $R_W$, the set $HTP(R_W)$ is computably enumerable in $W$, so $HTP(R_W) \le_1 W'$ always holds. A set $W$ of primes is *HTP-complete* when the reverse reduction also holds, that is, when $W' \le_1 HTP(R_W)$, equivalently $HTP(R_W) \equiv_1 W'$.

**Theorem (Miller).** Every Turing degree contains an HTP-complete set $V$. Indeed, there is a uniform procedure that, given any set $C \subseteq \mathbb{N}$, computes an HTP-complete set of primes $V$ with $V \equiv_T C$.

Since $W'$ is not computable from $W$, for an HTP-complete $W$ the set $HTP(R_W)$ is not computable relative to $W$, and in particular Hilbert's tenth problem over $R_W$ is undecidable. Conventions: $\emptyset$ is HTP-complete by the Davis–Putnam–Robinson–Matiyasevich theorem, since $R_\emptyset = \mathbb{Z}$; whether the set of all primes, with $R_W = \mathbb{Q}$, is HTP-complete is open. By earlier work cited in the source, the HTP-complete sets form a meager set of Lebesgue measure zero (Theorem 3.2 of the source).

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Turing degree of a predicate](../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [The Turing jump](../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/jump.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Integrality at one prime is Diophantine over the rationals](prime-integrality-is-diophantine-over-q.md)
- [Solvability over a semilocal subring reduces to solvability over the rationals](semilocal-solvability-reduces-to-rational-solvability.md)
- [Odd primes in denominators of solutions to a quadratic norm equation](odd-primes-in-quadratic-norm-equation-denominators.md)
- [Infinitely many primes separate one quadratic norm equation from finitely many others](primes-separating-quadratic-norm-equations.md)

## Expansion

Miller's Section 2 supplies two ingredients for the proof of Theorem 4.1. Proposition 2.1 and Corollary 2.2 express the restriction to a fixed semilocal subring by polynomial equations over $\mathbb Q$. Lemma 2.4 and Corollary 2.5 identify the odd primes that can occur in solution denominators and let a requirement choose such primes without introducing them for a prescribed finite set of other requirements. What remains is to spell out the oracle priority construction, the finite-stage bound for deciding membership in $V$ from $C$, and the verification that the resulting polynomials give a computable injective reduction from $C'$ to $HTP(R_V)$.

## Sources

- Russell Miller, *HTP-complete rings of rational numbers*, J. Symbolic Logic 87 (2022), no. 1, 252–272, https://doi.org/10.1017/jsl.2021.96, read in the copy arXiv:1907.03147v2: the theorem is Theorem 4.1 there, HTP-completeness is Definition 3.1, and the measure and category statement is Theorem 3.2.
