# A decidable predicate is represented when its characteristic function is

Let $T$ be a [theory](../essentially-undecidable-theory.md) in a first-order language $L$, let $\sigma = (t_n)_{n \in \mathbb N}$ be a [sequence of numerals](sequence-of-numerals-of-a-theory.md) of $T$, let $k \in \mathbb N$, and let $P \subseteq \mathbb N^k$ be a predicate on $k$-tuples of natural numbers that is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md). Let $\chi_P : \mathbb N^k \to \mathbb N$ be the characteristic function of $P$, with $\chi_P(\overline n) = 1$ for $\overline n \in P$ and $\chi_P(\overline n) = 0$ for $\overline n \notin P$; for $k = 1$ it is the [characteristic function of a set of naturals](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/turing-reducibility/char-fun.md). If $\chi_P$ is [represented](function-represented-in-a-theory.md) in $T$ with respect to $\sigma$, then $P$ is [represented](predicate-represented-in-a-theory.md) in $T$ with respect to $\sigma$.

## Remarks

The source's claims beyond the statement above. The source notes that, for a recursive predicate $P \subseteq \mathbb N^k$, a representation of $P$ amounts in essence to one of its characteristic function $\chi_P : \mathbb N^k \to \mathbb N$, and likewise for disjoint pairs of r.e. predicates, whose characteristic functions are partial. It infers that if $T$ represents every partial recursive function, then it represents every total recursive function and every disjoint pair of r.e. predicates, and that either of these in turn makes every recursive predicate representable in $T$ (p. 6). The page reads the source's recursive predicates as the predicates decidable by a multi-stack machine, and states the direction from the characteristic function to the predicate, for one predicate and one sequence of numerals. The source does not give the values of $\chi_P$; the page adds them.

## Depends on

- [Essentially undecidable theory](../essentially-undecidable-theory.md)
- [Sequence of numerals of a theory](sequence-of-numerals-of-a-theory.md)
- [Function represented in a theory](function-represented-in-a-theory.md)
- [Predicate represented in a theory](predicate-represented-in-a-theory.md)
- [Characteristic function of a set of naturals](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/turing-reducibility/char-fun.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; read as [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2) (23 July 2019), whose listing says it is to appear in that journal; the publisher's version could not be read, so the page numbers are those of the arXiv copy: Section 2.2, p. 6.
