# The equational theory of every variety between RDfₙ and Dfₙ is undecidable for n ≥ 3

Let $n \ge 3$ and let $\mathcal{V}$ be a [variety](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md) of $n$-modal algebras with

$$
\mathrm{RDf}_n \subseteq \mathcal{V} \subseteq \mathrm{Df}_n,
$$

where $\mathrm{Df}_n$ is the class of $n$-dimensional [diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md) and $\mathrm{RDf}_n$ the class of [representable](representable-diagonal-free-cylindric-algebras.md) ones. Then the *equational theory* of $\mathcal{V}$, the set of equations $s \approx t$ between terms built from the variables $v_0, v_1, \dots$ with $+$, $\cdot$, $-$, $0$, $1$ and $c_0, \dots, c_{n-1}$ that hold in every member of $\mathcal{V}$, is undecidable.

Here an equation holds in an algebra when its two sides take the same value under every assignment of elements of the algebra to the variables. The page assumes that terms are coded by natural numbers through a Gödel numbering under which the operation symbols are computable on codes and the set of codes is decidable, and that equations are coded by the codes of their pairs of sides under a computable pairing of natural numbers; a set of equations is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source's claims beyond the statement above. Maddux's theorem covers every variety $K$ with $\mathrm{RCA}_\alpha \subseteq K \subseteq \mathrm{CA}_\alpha$ or $\mathrm{RDf}_\alpha \subseteq K \subseteq \mathrm{Df}_\alpha$, for $3 \le \alpha < \omega$ (p. 313). His introduction presents the paper as the proof, announced in his reference [7], that the equational theory of $\mathrm{CA}_3$ is undecidable, by a method that works for every such variety of cylindric algebras and, since it does not use the diagonal elements, for the diagonal-free varieties as well (p. 311). The proof shows that his conditions (W0) and (W1) are each equivalent to the condition (R) stated on [Maddux’s equation of a finite set of semigroup equations](maddux-equation-of-semigroup-relations.md) (p. 313). Kurucz credits this paper with the first proof that $\mathbf{S5}^n$ is undecidable, given for diagonal-free cylindric algebras by a reduction of the word problem for semigroups (Kurucz, Section 3.4, Handbook pp. 889–910, the paragraph before Theorem 43, p. 42 of the author's copy). The page states the diagonal-free case, with $n$ for the dimension $\alpha$. The source fixes no coding of terms; the page adds the coding.

## Depends on

- [Diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md)
- [Representable diagonal-free cylindric algebras](representable-diagonal-free-cylindric-algebras.md)
- [Varieties of algebras](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Derivability from some fixed finite set of semigroup equations is undecidable](undecidable-derivability-from-semigroup-relations.md)
- [Derivability using the associative law is truth in all semigroups](derivability-is-truth-in-all-semigroups.md)
- [If a semigroup equation is derivable from finitely many others, Maddux’s equation holds in every diagonal-free cylindric algebra](derivable-equations-give-df-identities.md)
- [If an assignment into a semigroup satisfies finitely many semigroup equations but not another, Maddux’s equation fails in a full set algebra](underivable-equations-fail-in-set-algebras.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: p. 311 (the introduction) and pp. 313–315 (the theorem and its proof).
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers; locators give the section with its page range in the Handbook, then the page of that copy: Section 3.4 (Handbook pp. 889–910), p. 42 of the copy.
