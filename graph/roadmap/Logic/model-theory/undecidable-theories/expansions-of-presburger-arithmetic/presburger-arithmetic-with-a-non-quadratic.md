# Presburger arithmetic with a real algebraic scalar of degree at least three is undecidable

For a real algebraic irrational $\alpha$ of degree at least three, the truth of $\alpha$-Presburger sentences is undecidable, already for sentences with four alternating quantifier blocks of $20000$ integer variables each.

**Theorem (Hieronymi, Nguyen and Pak).** Let $\alpha$ be a real algebraic irrational number that is not quadratic. There is no algorithm that decides, given an $\exists^k\forall^k\exists^k\forall^k$ [$\alpha$-PA sentence](presburger-arithmetic-with-scalar-multiplication.md) with $k = 20000$, whether it is true in $\mathbb Z$.

Here $\alpha$ is fixed, given by its defining polynomial over $\mathbb Z$ and an isolating rational interval, and the sentence is the input, with coefficients given as integer combinations of $1, \alpha, \ldots, \alpha^{d-1}$ as on the definition page (Theorem 1.5 of the source; it follows from the $\mathbb Q(\alpha, \beta)$ result with $\beta = \alpha^2$, since $1, \alpha, \alpha^2$ are linearly independent over $\mathbb Q$). For quadratic irrational $\alpha$ the problem is decidable (Theorem 3.1 of the source); whether three alternating blocks already give undecidability for non-quadratic algebraic irrational $\alpha$ is left open (Conjecture 8.1).

## Depends on

- [Presburger arithmetic with scalar multiplications](presburger-arithmetic-with-scalar-multiplication.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Presburger arithmetic over Q(α, β) is undecidable](presburger-arithmetic-over-two-independent.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Expansion

If the degree of $\alpha$ over $\mathbb Q$ is at least three, then $1, \alpha, \alpha^2$ are linearly independent over $\mathbb Q$, and $\mathbb Q(\alpha, \alpha^2) = \mathbb Q(\alpha)$. Applying the theorem for two independent scalars with $\beta = \alpha^2$, and clearing denominators so that all coefficients lie in $\mathbb Z[\alpha]$, gives the result. Undecidability of $\alpha$-PA for non-quadratic algebraic irrational $\alpha$ can also be obtained from a careful analysis of the proof (not the statement) that the theory of $(\mathbb R, <, +, \mathbb Z, x \mapsto \alpha x)$ is undecidable (Hieronymi and Tychonievich; Section 1.2 of the source), without an explicit quantifier-alternation bound from that argument; Theorem 1.5 supplies the bound of four blocks.

- Prove that if $\alpha$ is a real algebraic irrational of degree $d \ge 3$ over $\mathbb{Q}$, then $1, \alpha, \alpha^2$ are [linearly independent](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) over $\mathbb{Q}$ (stated without proof in Hieronymi, Nguyen and Pak, 2021, arXiv:1805.03624v7, Section 7, p. 4:25).
- Prove that $\mathbb{Q}(\alpha, \alpha^2) = \mathbb{Q}(\alpha)$ (stated without proof in Hieronymi, Nguyen and Pak, 2021, arXiv:1805.03624v7, Section 7, p. 4:25).
- Find a source for the step that clearing denominators converts any sentence of Presburger arithmetic with scalars in $\mathbb{Q}(\alpha)$ into an equivalent sentence whose coefficients are integer combinations of $1, \alpha, \ldots, \alpha^{d-1}$, with the same quantifier blocks and the same number of variables in each; the source passes from Theorem 7.1 to Theorem 1.5 without stating it (Hieronymi, Nguyen and Pak, 2021, arXiv:1805.03624v7, Section 7, p. 4:25).

## Sources

- P. Hieronymi, D. Nguyen and I. Pak, "Presburger Arithmetic with algebraic scalar multiplications", *Logical Methods in Computer Science* 17(3), 2021, article 4, pp. 4:1–4:34, <https://doi.org/10.46298/lmcs-17(3:4)2021>; numbers from arXiv:1805.03624v7, <https://arxiv.org/abs/1805.03624v7>: Theorem 1.5 (deduced from Theorem 7.1 in Section 7), Theorem 3.1 and Conjecture 8.1.
- P. Hieronymi and M. A. Tychonievich, "Interpreting the projective hierarchy in expansions of the real line", *Proceedings of the American Mathematical Society* 142(9):3259–3267, 2014, <https://doi.org/10.1090/S0002-9939-2014-12023-5>: Theorem B of the [authors’ preprint](https://arxiv.org/abs/1203.6299v3) concerns the expansion of the real line and uses the predicate for the natural numbers. The deduction for integer-quantified sentences by analysis of that proof is the observation in §1.2 of the first source, not a four-block conclusion of Theorem B.
- Version of the first source read for the located steps: arXiv:1805.03624v7, the version published in *Logical Methods in Computer Science* (pages 4:1–4:34), PDF SHA-256 77e003265e0106f39c98cfb22b7b9f0222aaf05b1a3784605288fcbbcfebf9bf.
