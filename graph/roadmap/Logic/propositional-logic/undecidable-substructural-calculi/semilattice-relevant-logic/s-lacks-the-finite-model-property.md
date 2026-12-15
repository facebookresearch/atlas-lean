# The semilattice logic S in ∧, ∨ and → does not have the finite model property

Let $\mathcal{L}$ be the set of formulas built from the propositional letters by $\wedge$, $\vee$ and $\to$, and let $\mathsf{S} \subseteq \mathcal{L}$ be the [semilattice logic](../positive-relevant-logics-and-routley-meyer-frames.md), the set of formulas valid on every semilattice frame. A *finite semilattice frame* is a semilattice frame $(K, \sqcup, 0)$ whose carrier $K$ is a finite set. Then $\mathsf{S}$ does not have the finite model property: some formula of $\mathcal{L}$ that is not in $\mathsf{S}$ is valid on every finite semilattice frame.

The page assumes that the propositional letters are $p_0, p_1, \dots$, one for each natural number, and that "$\mathsf{S}$ has the finite model property" means that every formula of $\mathcal{L}$ that is not in $\mathsf{S}$ is refuted by some finite semilattice frame, that is, is not valid on it.

## Remarks

The source states: "**Corollary 6.3.** $\mathsf{S}$ *does not have the finite model property.*" (p. 24), and proves it: "$\mathsf{S}$ is recursively enumerable, and so is the class of finite semilattices. Therefore, if $\mathsf{S}$ had the finite model property, it would be co-recursively enumerable, and hence decidable." (p. 24). Of the recursive enumerability it states: "While $\mathsf{S}$ is known to be recursively enumerable and was axiomatized by Charlwood [5] and Fine [9], it has been an enduring open problem whether it is decidable." (p. 1); and of the other logics of its main theorem: "The logics $\mathsf{TWJ}^+$, $\mathsf{C}^+$, $\mathsf{T}^+$, $\mathsf{E}^+$, $\mathsf{R}^+$, and $\mathsf{SetFr}$ are, like $\mathsf{S}$, recursively enumerable, and so are their respective classes of finite frames. Hence Theorem 6.1 also entails that none of these logics has the finite model property." (p. 24). Its language is given in Definition 2.1: "The formulas $\varphi \in \mathcal{L}$ of the language $\mathcal{L}$ are given by the BNF-grammar $\varphi ::= p \mid \varphi \wedge \varphi \mid \varphi \vee \varphi \mid \varphi \to \varphi$, where $p \in \mathsf{Prop}$ for $\mathsf{Prop}$ a denumerable set of propositional letters." (p. 3). The source fixes no enumeration of the propositional letters and does not define the finite model property; the page adds the letters $p_0, p_1, \dots$ and the reading above.

## Depends on

- [Positive relevant logics and Routley–Meyer frames](../positive-relevant-logics-and-routley-meyer-frames.md)

## Proof depends on

- [The semilattice logic S in ∧, ∨ and → is undecidable](s-is-undecidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 1, p. 1 (the recursive enumerability of $\mathsf{S}$); Section 2.1, Definition 2.1, p. 3; and Section 6, Corollary 6.3, its proof and the remark after Theorem 6.4, p. 24.
