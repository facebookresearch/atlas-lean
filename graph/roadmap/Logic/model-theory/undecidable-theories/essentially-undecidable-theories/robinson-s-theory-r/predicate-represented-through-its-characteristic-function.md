# A predicate is represented when its characteristic function is

Let $T$ be a [theory](../essentially-undecidable-theory.md) in a first-order language $L$, let $\sigma = (t_n)_{n \in \mathbb N}$ be a [sequence of numerals](sequence-of-numerals-of-a-theory.md) of $T$, let $k \in \mathbb N$, and let $P \subseteq \mathbb N^k$. Let $\chi_P : \mathbb N^k \to \mathbb N$ be the characteristic function of $P$, with $\chi_P(\overline n) = 1$ for $\overline n \in P$ and $\chi_P(\overline n) = 0$ for $\overline n \notin P$; for $k = 1$ it is the [characteristic function of a set of naturals](../../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/char-fun.md). If $\chi_P$ is [represented](function-represented-in-a-theory.md) in $T$ with respect to $\sigma$, then $P$ is [represented](predicate-represented-in-a-theory.md) in $T$ with respect to $\sigma$.

## Remarks

The source states: "Notice that a representation of a rp $P \subseteq \mathbb N^k$ is essentially the same as a representation of its characteristic function $\chi_P : \mathbb N^k \to \mathbb N$; likewise for disjoint pairs (their characteristic functions are partial). Consequently, representability of all prf in $T$ implies representability of all trf and representability of all dprp; in turn, either of the latter two properties implies representability of all rp." (p. 6), where rp, prf, trf and dprp stand for recursive predicates, partial recursive functions, total recursive functions and disjoint pairs of r.e. predicates. The page states the direction from the characteristic function to the predicate, for one predicate and one sequence of numerals. The source does not give the values of $\chi_P$; the page adds them.

## Depends on

- [Essentially undecidable theory](../essentially-undecidable-theory.md)
- [Sequence of numerals of a theory](sequence-of-numerals-of-a-theory.md)
- [Function represented in a theory](function-represented-in-a-theory.md)
- [Predicate represented in a theory](predicate-represented-in-a-theory.md)
- [Characteristic function of a set of naturals](../../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/char-fun.md)

## Proof depends on

None.

## Sources

- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; read as [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2) (23 July 2019), whose listing says it is to appear in that journal; the publisher's version could not be read, so the page numbers are those of the arXiv copy: Section 2.2, p. 6.
