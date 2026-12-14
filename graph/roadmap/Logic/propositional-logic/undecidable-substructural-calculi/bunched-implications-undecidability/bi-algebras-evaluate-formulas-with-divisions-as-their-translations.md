# In a BI-algebra, a formula with the two divisions takes the value of its translation with the multiplicative implication

A formula built with meet, join, negation and the two divisions, evaluated in the disjointive distributive residuated lattice of a BI-algebra, has the value that the BI proposition obtained by writing both divisions as the multiplicative implication and negation as implication into $\bot$ has in the BI-algebra.

For a formula $\varphi$ of the language $\{\wedge, \vee, \neg, \backslash, /\}$ over the letters $p_0, p_1, \dots$ (the formulas of [disjointive associative models](satisfaction-in-disjointive-associative-models.md)), its *translation* $\varphi^*$ is the [BI proposition](../../../proof-theory/bunched-implications-foundations/formulas-and-bunches-of-bi.md) over the same letters defined by recursion on $\varphi$:

$$
p^* = p, \qquad (\neg\psi)^* = \psi^* \to \bot, \qquad (\psi \wedge \chi)^* = \psi^* \wedge \chi^*, \qquad (\psi \vee \chi)^* = \psi^* \vee \chi^*,
$$

$$
(\psi \backslash \chi)^* = \psi^* \mathrel{-\!\!\ast} \chi^*, \qquad (\chi / \psi)^* = \psi^* \mathrel{-\!\!\ast} \chi^*.
$$

Let $A = (A, \wedge, \vee, \to, \top, \bot, \ast, \mathrel{-\!\!\ast}, \mathrm I)$ be a [BI-algebra](../../../proof-theory/bunched-implications-foundations/bi-algebras.md), and let $A^\circ = (A, \wedge, \vee, \top, \bot, \neg, \ast, \backslash, /)$ with $\neg x = x \to \bot$, $x \backslash y = x \mathrel{-\!\!\ast} y$ and $y / x = x \mathrel{-\!\!\ast} y$, the disjointive distributive residuated lattice that [BI-algebras are exactly the commutative GBI-algebras](bi-algebras-are-commutative-gbi-algebras.md) and [GBI-algebras are disjointive distributive residuated lattices](gbi-algebras-are-disjointive-distributive-residuated-lattices.md) give. Then for every formula $\varphi$ of $\{\wedge, \vee, \neg, \backslash, /\}$ and every assignment $h$ of elements of $A$ to the letters, the value of $\varphi$ in $A^\circ$ under $h$ equals the interpretation $[\![\varphi^*]\!]_A$ of $\varphi^*$ in $A$ under $h$. When formulas and BI propositions are coded by natural numbers through codings computable in both directions, the map $\varphi \mapsto \varphi^*$ is computable on codes.

The page assumes the codings.

## Remarks

The source states: "As we will see, the tiling formulas $\phi_{\mathcal W}$ will actually use only the language $\{\wedge, \vee, \neg, \backslash, /\}$, which corresponds to $\{\wedge, \vee, \neg, \mathrel{-\!\!\ast}\}$ in the commutative setting." (p. 46:6), "Observe that if $\cdot$ is commutative, then $x\backslash y = y/x$, whence BI-algebras are precisely the commutative GBI-algebras." (p. 46:4) and "Observe that (G)BI-algebras (or their appropriate reducts, which we will conflate when harmless) are, in particular, disjointive distributive residuated lattices." (p. 46:5), with "In the case of BI, cf. (1), this means undecidability of deciding whether $\vdash \top \Rightarrow \varphi$ (or $\vdash \varnothing_+ \Rightarrow \varphi$), when the input $\varphi$ is a formula in the language $\{\top, \bot, \wedge, \vee, \neg, \mathrel{-\!\!\ast}\}$ (where $\neg\alpha := \alpha \to \bot$)." (p. 46:5). The page adds the explicit translation, its computability and the codings.

## Depends on

- [Formulas and bunches of BI](../../../proof-theory/bunched-implications-foundations/formulas-and-bunches-of-bi.md)
- [BI-algebras](../../../proof-theory/bunched-implications-foundations/bi-algebras.md)
- [Satisfaction and refutation in disjointive associative models](satisfaction-in-disjointive-associative-models.md)
- [BI-algebras are exactly the commutative GBI-algebras](bi-algebras-are-commutative-gbi-algebras.md)
- [GBI-algebras are disjointive distributive residuated lattices](gbi-algebras-are-disjointive-distributive-residuated-lattices.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 4 with the sentence after it (p. 46:4), the sentence after Definition 5 and the paragraph before Definition 6 (p. 46:5), and the paragraph after Theorem 11 (p. 46:6).
