# Every total recursive function is represented in Robinson's theory R

Let $\mathsf R$ be [Robinson's theory R](robinson-s-theory-r.md). It proves $\underline m \neq \underline n$ for all natural numbers $m \neq n$ (its axiom 3), so the [numerals](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) $(\underline n)_{n \in \mathbb N}$ form a [sequence of numerals](sequence-of-numerals-of-a-theory.md) of $\mathsf R$. For every $k \in \mathbb N$, every total function $f : \mathbb N^k \to \mathbb N$ that is recursive, that is, partial recursive and defined everywhere, is [represented](function-represented-in-a-theory.md) in $\mathsf R$ with respect to the numerals: some formula $\varphi(x_0, \dots, x_{k-1}, y)$ of the language of arithmetic satisfies

$$\mathsf R \vdash \varphi(\underline{n_0}, \dots, \underline{n_{k-1}}, y) \leftrightarrow y = \underline m$$

whenever $f(n_0, \dots, n_{k-1}) = m$.

## Remarks

The source's claims beyond the statement above. Jeřábek notes, after defining his own variant of R, that Tarski, Mostowski and Robinson, *Undecidable Theories*, already proved that R represents the recursive functions, for their original, somewhat stronger formulation of the theory (p. 9), and that the book deals only with representing total recursive functions (p. 6). The page states the result for the original theory and the total recursive functions.

## Depends on

- [Robinson's theory R](robinson-s-theory-r.md)
- [Numerals](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Sequence of numerals of a theory](sequence-of-numerals-of-a-theory.md)
- [Function represented in a theory](function-represented-in-a-theory.md)

## Proof depends on

None.

## Expansion

Jeřábek's proof for [his primitive-order variant of R](jerabeks-primitive-order-variant-of-r.md) uses [provability of true Sigma-1 sentences](true-sigma-1-sentences-in-jerabeks-r.md) and [the finite bound disjunction](finite-bound-disjunction-in-jerabeks-r.md) to show that [every partial recursive function has a representing Sigma-1 formula in the variant](partial-recursive-functions-are-represented-in-jerabeks-r.md). The argument starts from a Sigma-1 definition of the function graph in the standard model. For the original theory stated above, the remaining step is to document a proof for its axioms or a transfer that preserves representation with respect to its specified numerals.

## Sources

- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; read as [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2) (23 July 2019), whose listing says it is to appear in that journal; the publisher's version could not be read, so the page numbers are those of the arXiv copy: Section 2.2, p. 6, and Section 2.3, Definition 2.8 and Propositions 2.9 and 2.10, p. 9.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, Studies in Logic and the Foundations of Mathematics 13, North-Holland, 1953, Chapter II, pp. 37–73: the original statement and proof, cited through the paper above; not read.
