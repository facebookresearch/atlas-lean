# A theory that represents every recursive set of naturals is essentially undecidable

Let $L$ be a first-order language, let $T$ be a [theory](../essentially-undecidable-theory.md) in $L$, and let $\sigma = (t_n)_{n \in \mathbb N}$ be a [sequence of numerals](sequence-of-numerals-of-a-theory.md) of $T$ whose code $\ulcorner t_n \urcorner$ is a computable function of $n$. If every set $P \subseteq \mathbb N$ that is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md) is [represented](predicate-represented-in-a-theory.md) in $T$ with respect to $\sigma$, then $T$ is [essentially undecidable](../essentially-undecidable-theory.md): every consistent extension of $T$ in $L$ is undecidable.

The page assumes that the terms and formulas of $L$ are coded by natural numbers, $\ulcorner e \urcorner$ being the code of $e$, through a coding computable in both directions: the code of a term or formula is computable from it, and from a number one can compute whether it codes a term or a formula and, if it does, which one.

## Remarks

The source's claims beyond the statement above. The source states the result as its Proposition 2.3, for theories in which all unary recursive predicates are representable with respect to one recursive sequence of numerals, and proves it as follows (p. 7). For a decidable extension $S$ of $T$, the set of those $n$ that are codes of formulas $\varphi(x)$ with $S \vdash \neg\varphi(\underline n)$ is recursive, so some formula $\varphi(x)$ represents it in $S$; let $n$ be the code of that formula. If $n$ were not in the set, representability would give $S \vdash \neg\varphi(\underline n)$, which would put $n$ in the set; so $n$ is in the set. Then $S \vdash \neg\varphi(\underline n)$ by the definition of the set and $S \vdash \varphi(\underline n)$ by representability, so $S$ is inconsistent (p. 7). The source fixes no coding; the page adds it, and reads the source's recursive predicates as the predicates decidable by a multi-stack machine.

## Depends on

- [Essentially undecidable theory](../essentially-undecidable-theory.md)
- [Sequence of numerals of a theory](sequence-of-numerals-of-a-theory.md)
- [Predicate represented in a theory](predicate-represented-in-a-theory.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Consistent set of formulas](../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Proof depends on

- [Formulas refuted at their own code by a decidable extension form a decidable set](formulas-refuted-at-their-own-code-form-a-decidable-set.md)

## Sources

- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; read as [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2) (23 July 2019), whose listing says it is to appear in that journal; the publisher's version could not be read, so the page numbers are those of the arXiv copy: Section 2.2, Proposition 2.3 and its proof, p. 7.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, Studies in Logic and the Foundations of Mathematics 13, North-Holland, 1953, Chapter II, pp. 37–73, which the paper above cites as the origin of representability and of its use for essential undecidability (pp. 6–7); not read.
