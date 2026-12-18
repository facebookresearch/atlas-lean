# A disjointive associative frame and its complex algebra refute the same formulas

A formula built with meet, join, negation and the two divisions fails in a disjointive associative frame exactly when it fails in the frame's complex algebra, because valuations on the frame are the assignments into the complex algebra and the satisfaction set of a formula is its value there.

Let $\mathfrak F = (S, \circ, N)$ be a [disjointive associative frame](disjointive-associative-frames.md) with [complex algebra](complex-algebras-are-disjointive-distributive-residuated-lattices.md) $\mathfrak F^+$. A valuation $V : P \to \mathcal P(S)$ is an assignment of elements of $\mathfrak F^+$ to the letters, and it extends uniquely to a homomorphism $h_V$ from the formulas of the language $\{\wedge, \vee, \neg, \backslash, /\}$ to $\mathfrak F^+$; then $h_V(\varphi) = \|\varphi\|_{(\mathfrak F, V)}$ for every formula $\varphi$, the [satisfaction set](satisfaction-in-disjointive-associative-models.md) of $\varphi$ in the model $(\mathfrak F, V)$. Consequently, for every formula $\varphi$,

$$
\mathfrak F^+ \text{ refutes } \varphi \iff \mathfrak F \text{ refutes } \varphi,
$$

where $\mathfrak F^+$ refutes $\varphi$ when some assignment $h$ of elements of $\mathcal P(S)$ to the letters, extended to formulas through the operations of $\mathfrak F^+$, gives $h(\varphi) \ne S$, the greatest element.

## Remarks

The statement is part of Remark 17 of the source (p. 46:8), which matches the valuations on the frame with the homomorphisms of the formula algebra into the complex algebra and concludes that pointwise satisfaction mirrors satisfaction in the complex algebra. The source's refutation of $\varphi$ by an algebra $\mathbf A$, written $\mathbf A \nvDash \varphi$, means that $\top \le h(\varphi)$ fails for some homomorphism $h$ of the formula algebra into $\mathbf A$ (p. 46:4).

## Depends on

- [Disjointive associative frames and models](disjointive-associative-frames.md)
- [Satisfaction and refutation in disjointive associative models](satisfaction-in-disjointive-associative-models.md)
- [The complex algebra of a disjointive associative frame is a disjointive distributive residuated lattice](complex-algebras-are-disjointive-distributive-residuated-lattices.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, the paragraph after Remark 3 (p. 46:4); Section 3, Remark 17 (p. 46:8).
