# Diagonal-free cylindric algebras

Let $n \ge 3$. The *$n$-dimensional diagonal-free cylindric algebras* are the [Boolean algebras with operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md) $\mathfrak{A} = (A, +, \cdot, -, 0, 1, c_0, \dots, c_{n-1})$ for the modal signature $\{0, \dots, n-1\}$, with join $+$, meet $\cdot$, complement $-$, least element $0$, greatest element $1$ and, for each $i < n$, an operator $c_i$ (the $i$th *cylindrification*, the operator $\Diamond_i$ of the signature), such that, for all $i, j < n$, the $n$-modal formulas

$$
\Box_i p_0 \to p_0, \qquad p_0 \to \Box_i \Diamond_i p_0, \qquad \Box_i p_0 \to \Box_i \Box_i p_0, \qquad \Box_i \Box_j p_0 \leftrightarrow \Box_j \Box_i p_0
$$

are [valid in](../../completeness-undecidability/bao-validity.md) $\mathfrak{A}$. The class of these algebras is written $\mathrm{Df}_n$.

Here $n$-modal formulas are the formulas of the modal signature $\{0, \dots, n-1\}$ as on [Normal polymodal logic](../../completeness-undecidability/normal-polymodal-logic.md), with boxes $\Box_0, \dots, \Box_{n-1}$ indexed from $0$ as in the sources and $\Diamond_i = \neg\Box_i\neg$; that each $c_i$ is an operator means $c_i 0 = 0$ and $c_i(x + y) = c_i x + c_i y$ for all $x, y \in A$.

## Remarks

The source's claims beyond the statement above. Maddux takes the definitions of the classes of cylindric algebras he uses from Henkin, Monk and Tarski, *Cylindric algebras. Part I* (Maddux, p. 311).

## Depends on

- [Boolean algebra with unary modal operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md)
- [Modal validity in a Boolean algebra with operators](../../completeness-undecidability/bao-validity.md)
- [Normal polymodal logic](../../completeness-undecidability/normal-polymodal-logic.md)

## Proof depends on

None.

## Sources

- A. Kurucz, "S5 × S5 × S5 lacks the finite model property", in F. Wolter, H. Wansing, M. de Rijke and M. Zakharyaschev (eds.), *Advances in Modal Logic, Volume 3*, World Scientific, 2002, pp. 321–328; read as the [author's copy](https://kuag19.github.io/homepage/s5nofmp.pdf), 7 pp., which does not carry the volume's page numbers; locators refer to that copy: Section 1, pp. 1–2 (the axioms (3) and (4)), and Section 2, p. 3 ($n$-modal algebras, validity, and diagonal-free cylindric algebras).
- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: p. 311 (the reference for the definitions).
