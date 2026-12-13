# A formula is valid in an n-frame exactly when it is valid in the algebra of all subsets of the frame

Let $\mathcal{F} = (W, R_0, \dots, R_{n-1})$ be an $n$-frame. Its *complex algebra* $\mathfrak{A}(\mathcal{F})$ is the [Boolean algebra with operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md) for the modal signature $\{0, \dots, n-1\}$ whose Boolean algebra is the algebra of all subsets of $W$, under union, intersection and complement relative to $W$, and whose operators are given by

$$
\Diamond_i X = \{w \in W : w \mathrel{R_i} u \text{ for some } u \in X\} \qquad (X \subseteq W,\ i < n).
$$

Then an $n$-modal formula is valid in $\mathcal{F}$ if and only if it is [valid](../../completeness-undecidability/bao-validity.md) in $\mathfrak{A}(\mathcal{F})$.

Here $n$-frames, $n$-modal formulas and validity in a frame are as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md), with relations and boxes indexed from $0$.

## Remarks

Kurucz states: "To obtain $\mathrm{Alg}\,\mathbf{S5}^n$, observe that every Kripke frame $\mathfrak{F} = \langle W, R_0, \dots, R_{n-1}\rangle$ for an $n$-modal logic gives rise to the $n$-modal algebra $\mathfrak{A}(\mathfrak{F})$ of all subsets of $W$ where, for every $X \subseteq W$, $i < n$, $\Diamond_i^{\mathfrak{A}(\mathfrak{F})} X = \{w \in W : \exists u \in X \text{ with } w R_i u\}$." and "It is easy to see that, in general, an $n$-modal formula is valid in a frame $\mathfrak{F}$ iff it is valid in the algebra $\mathfrak{A}(\mathfrak{F})$." (Kurucz 2002, p. 3). Kurucz's chapter on representable cylindric algebras gives the same equivalence for every relational structure and its full complex algebra, as the starting point of the duality between modal logic and Boolean algebras with operators (Kurucz, "Representable cylindric algebras and many-dimensional modal logics", Section 1, display (4), p. 3 of the author's copy).

## Depends on

- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [Boolean algebra with unary modal operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md)
- [Modal validity in a Boolean algebra with operators](../../completeness-undecidability/bao-validity.md)

## Proof depends on

None.

## Sources

- A. Kurucz, "S5 × S5 × S5 lacks the finite model property", in F. Wolter, H. Wansing, M. de Rijke and M. Zakharyaschev (eds.), *Advances in Modal Logic, Volume 3*, World Scientific, 2002, pp. 321–328; read as the [author's copy](https://kuag19.github.io/homepage/s5nofmp.pdf), 7 pp., which does not carry the volume's page numbers; locators and quotes refer to that copy: Section 2, p. 3.
- A. Kurucz, "Representable cylindric algebras and many-dimensional modal logics", in H. Andréka, M. Ferenczi and I. Németi (eds.), *Cylindric-like Algebras and Algebraic Logic*, Bolyai Society Mathematical Studies, Springer, 2013, pp. 185–203, [doi:10.1007/978-3-642-35025-2_9](https://doi.org/10.1007/978-3-642-35025-2_9); read as the [author's copy](https://kuag19.github.io/homepage/hmt.pdf), 19 pp., which does not carry the volume's page numbers; locators give the section and the page of that copy: Section 1, display (4), p. 3 of the copy.
