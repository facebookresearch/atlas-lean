# It is undecidable whether a finite n-frame is a frame for a set of n-modal formulas between Kⁿ and S5ⁿ, for n ≥ 3

Let $n \ge 3$ and let $L$ be a set of $n$-modal formulas with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$. Then it is undecidable whether a finite $n$-frame is a frame for $L$: there is no function $f : \mathbb{N} \to \mathbb{N}$ computed by a multi-stack machine, in the sense of [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), such that, for every $n$-frame $\mathcal{F} = (F, R_0, \dots, R_{n-1})$ with $F = \{0, \dots, m - 1\}$ for some $m \ge 1$, $f(\ulcorner \mathcal{F} \urcorner) = 1$ if and only if $\mathcal{F}$ is a frame for $L$.

Here $n$-modal formulas have the boxes $\Box_0, \dots, \Box_{n-1}$, indexed from $0$ as in the source; $n$-frames, validity in an $n$-frame and the product logics $\mathbf{K}^n$ and $\mathbf{S5}^n$ are as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md), and an $n$-frame is a *frame* for $L$ when every formula of $L$ is valid in it. The page assumes that such a frame is given by $m$ and the tables of its $n$ relations, coded by a natural number $\ulcorner \mathcal{F} \urcorner$ through a fixed coding computable in both directions: the code is computable from $m$ and the tables, and from a number one can compute whether it codes a frame and, if it does, the frame.

## Remarks

The source states: "Let $n \ge 3$ and let $L$ be any set of $n$-modal formulas with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$. Then the following hold." and "Theorem 2. It is undecidable whether a finite frame is a frame for $L$." (p. 2), with "$\mathcal{F}$ is a frame for a set $L$ of $n$-modal formulas if all formulas of $L$ are valid in $\mathcal{F}$." (p. 1). It states: "For any natural number $n \ge 3$ and any finite simple relation algebra $\mathfrak{A}$ (see Section 3 for definitions), we define (in a recursive way) a finite $n$-frame $\mathcal{F}_{\mathfrak{A},n}$ and a 3-modal formula $\varphi_{\mathfrak{A}}$, and prove the following lemmas." and "Now Theorems 1 and 2 follow straightforwardly from (∗) and Lemmas 5, 6." (p. 3).

Kurucz states, as Theorem 25, that for $n \ge 3$ and every $n$-modal logic $L$ (in the chapter, a normal modal logic) with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$ it is undecidable whether a finite $n$-frame is a frame for $L$ (Kurucz, Section 3.3, Handbook pp. 884–889, Theorem 25, p. 20 of the author's copy).

The source fixes no coding of frames; the page adds the assumption on the coding.

## Depends on

- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Representability of finite simple relation algebras is undecidable](representability-of-finite-simple-relation-algebras-is-undecidable.md)
- [The n-frame and the frame formula of a finite simple relation algebra](frame-and-formula-of-a-relation-algebra.md)
- [The n-frame of a finite simple relation algebra is a frame for a set of formulas between Kⁿ and S5ⁿ exactly when its negated frame formula is not in the set](frames-of-relation-algebras-and-logics-between-kn-and-s5n.md)
- [A finite simple relation algebra is representable exactly when its 3-frame is a p-morphic image of a universal product S5³-frame](representability-via-universal-product-frames.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 1, p. 1 (frames for a set of formulas), Theorem 2, p. 2, and its derivation from (∗) and Lemmas 5 and 6, p. 3.
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers; locators give the section with its page range in the Handbook, then the page of that copy: Section 3.3 (Handbook pp. 884–889), Theorem 25, p. 20 of the copy.
