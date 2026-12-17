# Presburger arithmetic with predicates for the powers of k and of ℓ is undecidable

For multiplicatively independent integers k, ℓ ≥ 2, the first-order theory of the natural numbers with addition and predicates for the powers of k and the powers of ℓ is undecidable, settling the case k = 2, ℓ = 3 open since the 1980s.

**Theorem (Hieronymi and Schulz).** For $k \in \mathbb N_{\ge 2}$ let $k^{\mathbb N} = \{k^i : i \in \mathbb N\}$. Let $k, \ell \in \mathbb N_{\ge 2}$ be [multiplicatively independent](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/bases-multiplicatively-independent.md), that is, $k^m \neq \ell^n$ for all positive integers $m, n$. A set $X \subseteq \mathbb N^m$ is *$k$-recognizable* if some finite automaton over the alphabet $\{0, \dots, k-1\}^m$ accepts exactly the words that spell, letter by letter, the base-$k$ representations of the coordinates of a tuple in $X$, padded with leading zeros to a common length (the standard convention of Allouche and Shallit, to which the source refers in Section 1); for $m = 1$ this is the [base-$k$ recognizability](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-base-recognizable.md) of a set of natural numbers. Then:

1. the first-order theory $\mathrm{FO}(\mathbb N, +, k^{\mathbb N}, \ell^{\mathbb N})$ is undecidable (Theorem B of the source);
2. more generally, if $X \subseteq \mathbb N^m$ is $k$-recognizable, $Y \subseteq \mathbb N^n$ is $\ell$-recognizable, and neither is first-order definable in $(\mathbb N, +)$, then $\mathrm{FO}(\mathbb N, +, X, Y)$ is undecidable (Theorem A).

By Büchi's theorem, each $\mathrm{FO}(\mathbb N, +, V_k)$ is decidable, where $V_k(x)$ is the largest power of $k$ dividing $x$ for $x \ge 1$, and $V_k(0) = 1$; Villemaire showed that $\mathrm{FO}(\mathbb N, +, V_k, V_\ell)$ is undecidable, and Bès extended this to $(\mathbb N, +, V_k, L)$ for $\ell$-recognizable $L$ not definable in $(\mathbb N, +)$. Part 2 implies the Cobham–Semënov theorem: a set that is both $k$- and $\ell$-recognizable is definable in $(\mathbb N, +)$. The structure $(\mathbb N, +, k^{\mathbb N}, \ell^{\mathbb N})$ does not define multiplication, so the undecidability is not obtained by interpreting arithmetic.

## Depends on

- [Multiplicatively independent bases](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/bases-multiplicatively-independent.md)
- [Sets recognizable in base k](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-base-recognizable.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [The second nonzero digit relation for powers of two bases](second-nonzero-digit-relation.md)
- [Finite word patterns in consecutive digit fibers](finite-patterns-in-digit-fibers.md)

## Expansion

Part 2 reduces to part 1 by Bès’s theorem: if $X$ is $k$-recognizable but not definable in $(\mathbb N,+)$, then $k^{\mathbb N}$ is definable in $(\mathbb N,+,X)$. Hieronymi and Schulz cite this as Fact 1.2 without proving it. Applying it to both predicates allows each power predicate to be replaced by its defining formula.

For part 1, one can arrange $k<\ell$ by exchanging the two predicates. The digit-relation page gives a single first-order formula for all fibers $S(x)$: the base-$k$ expansion has leading digit $1$, and its next nonzero digit has place value $x$. Finiteness of each fiber remains a separate step. If $y\in S(x)$ and $z$ is its leading place value, then $x\le y-z<kx$; the bounded-gap consequence of Baker’s theorem bounds the pairs of powers $z\in k^{\mathbb N}$ and $y\in\ell^{\mathbb N}$ with such a difference.

The finite-pattern page gives the windowed realization in Lemma 3.4. To control rows $0$ through $R$ for a word over $\{0,\ldots,R\}$, use the lemma with parameter $R+1$. The subsequent grid coding remains separate: Section 3.1 encodes tuples of finite subsets of $\mathbb N^2$ by words, and Section 3.2 uses these patterns, the successor bijection of Lemma 3.16, and the membership test of Definition 3.18 to realize the tuples on finite grids (Lemma 3.20). The final step is the effective translation from a machine to a first-order sentence asserting the existence of an accepting computation on the blank tape, using the initialization, transition, and acceptance conditions of a finite computation tableau as in the weak monadic second-order grid argument.

## Sources

- P. Hieronymi and C. Schulz, "A strong version of Cobham's theorem", in *STOC '22: Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing*, ACM, 2022, pp. 1172–1179, <https://doi.org/10.1145/3519935.3519958>; numbers from arXiv:2110.11858v2, <https://arxiv.org/abs/2110.11858v2>: Section 1 (Theorems A and B, Facts 1.1 and 1.2, the history and the outline of the proof) and Lemma 3.4.
