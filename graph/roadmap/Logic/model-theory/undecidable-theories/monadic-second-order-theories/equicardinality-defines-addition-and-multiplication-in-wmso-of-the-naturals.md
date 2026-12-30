# Equicardinality defines addition and multiplication in WMSO of the naturals

Let $\mathcal F$ be the set of finite subsets of $\mathbb N$. Weak monadic second-order (WMSO) formulas over $(\mathbb N, <)$ and its expansions have first-order variables ranging over $\mathbb N$ and set variables ranging over $\mathcal F$; a relation $R \subseteq \mathbb N^m \times \mathcal F^n$ is *definable* in a structure if some WMSO formula defines it there. Let $\mathrm{EqCard}(X, Y)$ be the relation $|X| = |Y|$ on $\mathcal F$. Then the graphs of addition and multiplication on $\mathbb N$ are definable in $(\mathbb N, <, \mathrm{EqCard})$, and the WMSO theory of $(\mathbb N, <, \mathrm{EqCard})$ is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Cardinality of a left-open interval of natural numbers](../../../../Order/intervals-and-graded-orders/finitary-intervals/consecutive-enumeration-of-finite-natural-interv/cardinality-of-a-left-open-natural-interval.md), for the addition criterion.
- [Cardinality of a right-open interval of natural numbers](../../../../Order/intervals-and-graded-orders/finitary-intervals/consecutive-enumeration-of-finite-natural-interv/cardinality-of-a-right-open-natural-interval.md), for initial segments and consecutive gaps.

## Expansion

- The addition criterion $x\le z$ and $|(x,z]|=|[0,y)|$ for $z=x+y$.
- The positive multiplication criterion for $z=xy$: a finite set $A\subseteq[0,z]$ containing $0,z$, with $|A|=|[0,x]|$ and $|[a,b)|=|[0,y)|$ for every consecutive pair $a<b$ in $A$.
- The zero-factor cases of multiplication.
- Undecidability of the first-order theory of $(\mathbb N,+,\times)$ and its effective reduction to the expanded WMSO theory.

## Sources

- Alexis Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013; read as arXiv:1310.8182v2, <https://arxiv.org/abs/1310.8182v2>: Proposition 3.1 and its proof.
