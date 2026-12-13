# Diagonal-free cylindric algebras

Let $n \ge 3$. An *$n$-dimensional diagonal-free cylindric algebra* is a [Boolean algebra with operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md) $\mathfrak{A} = (A, +, \cdot, -, 0, 1, c_0, \dots, c_{n-1})$ for the modal signature $\{0, \dots, n-1\}$, with join $+$, meet $\cdot$, complement $-$, least element $0$, greatest element $1$ and, for each $i < n$, an operator $c_i$ (the $i$th *cylindrification*, the operator $\Diamond_i$ of the signature), such that, for all $i, j < n$, the $n$-modal formulas

$$
\Box_i p_0 \to p_0, \qquad p_0 \to \Box_i \Diamond_i p_0, \qquad \Box_i p_0 \to \Box_i \Box_i p_0, \qquad \Box_i \Box_j p_0 \leftrightarrow \Box_j \Box_i p_0
$$

are [valid in](../../completeness-undecidability/bao-validity.md) $\mathfrak{A}$. The class of these algebras is written $\mathrm{Df}_n$.

Here $n$-modal formulas are the formulas of the modal signature $\{0, \dots, n-1\}$ as on [Normal polymodal logic](../../completeness-undecidability/normal-polymodal-logic.md), with boxes $\Box_0, \dots, \Box_{n-1}$ indexed from $0$ as in the sources and $\Diamond_i = \neg\Box_i\neg$; that each $c_i$ is an operator means $c_i 0 = 0$ and $c_i(x + y) = c_i x + c_i y$ for all $x, y \in A$.

## Remarks

Kurucz states: "In other words, an $n$-dimensional diagonal-free cylindric algebra is an $n$-modal algebra where (3)–(4) of the previous section hold." (p. 3), where (3) is "the S5-axioms for $\Box_i$: $\Box_i p \to p$, $p \to \Box_i \Diamond_i p$, $\Box_i p \to \Box_i \Box_i p$;" (p. 1) and (4) is "$\Box_i \Box_j p \leftrightarrow \Box_j \Box_i p$." (p. 2), both "for all $i, j < n$" (p. 1), and: "From now on, we always let $n \ge 3$." (p. 2). Of $n$-modal algebras he states: "an $n$-modal algebra is a Boolean algebra with $n$ unary normal operators, that is, a structure $\mathfrak{A} = \langle A, +^{\mathfrak{A}}, \cdot^{\mathfrak{A}}, -^{\mathfrak{A}}, 1^{\mathfrak{A}}, 0^{\mathfrak{A}}, \Diamond_i^{\mathfrak{A}}\rangle_{i < n}$, where $\langle A, +^{\mathfrak{A}}, \cdot^{\mathfrak{A}}, -^{\mathfrak{A}}, 1^{\mathfrak{A}}, 0^{\mathfrak{A}}\rangle$ is a Boolean algebra and, for all $a, b \in A$, $i < n$, $\Diamond_i^{\mathfrak{A}}(a + b) = \Diamond_i^{\mathfrak{A}} a + \Diamond_i^{\mathfrak{A}} b$ and $\Diamond_i^{\mathfrak{A}} 0^{\mathfrak{A}} = 0^{\mathfrak{A}}$." (p. 3), and: "We say that $\varphi$ is valid or holds in algebra $\mathfrak{A}$ (in symbols: $\mathfrak{A} \models \varphi$) if $\varphi$ is true in all algebraic models of form $\langle \mathfrak{A}, \upsilon\rangle$." (p. 3).

Maddux refers to Henkin, Monk and Tarski for the definitions: "($\mathrm{CA}_\alpha$ and $\mathrm{RCA}_\beta$ are the classes of $\alpha$-dimensional cylindric algebras and representable $\beta$-dimensional cylindric algebras. See [4] for definitions.)" (Maddux, p. 311).

## Depends on

- [Boolean algebra with unary modal operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md)
- [Modal validity in a Boolean algebra with operators](../../completeness-undecidability/bao-validity.md)
- [Normal polymodal logic](../../completeness-undecidability/normal-polymodal-logic.md)

## Proof depends on

None.

## Sources

- A. Kurucz, "S5 × S5 × S5 lacks the finite model property", in F. Wolter, H. Wansing, M. de Rijke and M. Zakharyaschev (eds.), *Advances in Modal Logic, Volume 3*, World Scientific, 2002, pp. 321–328; read as the [author's copy](https://kuag19.github.io/homepage/s5nofmp.pdf), 7 pp., which does not carry the volume's page numbers; locators and quotes refer to that copy: Section 1, pp. 1–2 (the axioms (3) and (4)), and Section 2, p. 3 ($n$-modal algebras, validity, and diagonal-free cylindric algebras).
- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: p. 311 (the reference for the definitions).
