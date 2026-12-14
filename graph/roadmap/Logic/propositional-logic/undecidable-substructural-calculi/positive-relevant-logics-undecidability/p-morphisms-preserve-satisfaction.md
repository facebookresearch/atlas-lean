# P-morphisms preserve and reflect the satisfaction of positive formulas

A point and its image under a p-morphism satisfy the same formulas in $\wedge$, $\vee$ and $\to$, when the letters are interpreted on the source as the preimages of their interpretations on the target.

Let $K$ be a set with an operation $\cdot : K \times K \to \mathcal P(K)$, and let $V$ assign to each propositional letter $p_0, p_1, \dots$ an arbitrary subset $V(p) \subseteq K$. For $x \in K$ and a formula $\varphi$ of the language $\mathcal L$ of [positive relevant logic](../positive-relevant-logics-and-routley-meyer-frames.md), satisfaction $(K, \cdot, V), x \Vdash \varphi$ is given by the clauses of satisfaction in Routley–Meyer models:

- $x \Vdash p$ iff $x \in V(p)$;
- $x \Vdash \varphi \wedge \psi$ iff $x \Vdash \varphi$ and $x \Vdash \psi$, and $x \Vdash \varphi \vee \psi$ iff $x \Vdash \varphi$ or $x \Vdash \psi$;
- $x \Vdash \varphi \to \psi$ iff for all $y, z \in K$, if $y \Vdash \varphi$ and $z \in x \cdot y$, then $z \Vdash \psi$.

Let $f$ be a [p-morphism](p-morphisms.md) from $(K, \cdot)$ to $(K', \cdot')$, let $V'$ assign to each letter a subset of $K'$, and put $V(p) = f^{-1}[V'(p)]$ for each letter $p$. Then for every $x \in K$ and every $\varphi \in \mathcal L$,

$$
(K, \cdot, V), x \Vdash \varphi \quad \text{iff} \quad (K', \cdot', V'), f(x) \Vdash \varphi.
$$

## Remarks

The source states: "On such pairs $(K, \cdot)$, given any valuation $V : \mathsf{Prop} \to \mathcal P(K)$, the clauses of Definition 2.5 are well-defined. The following is then a standard result. **Fact 5.3.** *Let $f : (K, \cdot) \to (K', \cdot')$ be a p-morphism. For any valuation $V' : \mathsf{Prop} \to \mathcal P(K')$, setting $V(p) := f^{-1}[V'(p)]$ defines a structure $(K, \cdot, V)$ such that for all $x \in K$ and $\varphi \in \mathcal L$, $(K, \cdot, V), x \Vdash \varphi$ iff $(K', \cdot', V'), f(x) \Vdash \varphi$.*" (p. 21), where Definition 2.5 reads "$\mathfrak M, x \Vdash p$ iff $x \in V(p)$, $\mathfrak M, x \Vdash \varphi \wedge \psi$ iff $\mathfrak M, x \Vdash \varphi$ and $\mathfrak M, x \Vdash \psi$, $\mathfrak M, x \Vdash \varphi \vee \psi$ iff $\mathfrak M, x \Vdash \varphi$ or $\mathfrak M, x \Vdash \psi$, $\mathfrak M, x \Vdash \varphi \to \psi$ iff for all $y, z \in K$: if $\mathfrak M, y \Vdash \varphi$ and $x \cdot y \ni z$, then $\mathfrak M, z \Vdash \psi$." (p. 5).

## Depends on

- [Positive relevant logics and Routley–Meyer frames](../positive-relevant-logics-and-routley-meyer-frames.md)
- [P-morphisms between sets with a set-valued binary operation](p-morphisms.md)

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.2, Definition 2.5, p. 5; Section 5.2, the paragraph after Definition 5.2 and Fact 5.3, p. 21. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
