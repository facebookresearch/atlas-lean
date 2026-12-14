# A formula refuted by a disjointive distributive residuated lattice fails in a disjointive associative frame

Every formula built with meet, join, negation and the two divisions that fails in some disjointive distributive residuated lattice also fails in some disjointive associative frame, namely the frame of prime filters of that lattice.

Let $A = (A, \wedge, \vee, \top, \bot, \neg, \cdot, \backslash, /)$ be a [disjointive distributive residuated lattice](disjointive-distributive-residuated-lattices.md) and $\varphi$ a formula of the language $\{\wedge, \vee, \neg, \backslash, /\}$ over the propositional letters. Suppose that $A$ refutes $\varphi$: some assignment $h$ of elements of $A$ to the letters, extended to formulas through the operations of $A$, gives $h(\varphi) \ne \top$. Then some [disjointive associative frame](disjointive-associative-frames.md) [refutes](satisfaction-in-disjointive-associative-models.md) $\varphi$.

## Remarks

The source states: "Lemma 18. If a formula in the language $\{\wedge, \vee, \neg, \backslash, /\}$ is refuted by a disjointive distributive residuated lattice, then it fails in a disjointive associative frame." (p. 46:8), and in its proof, "Now let $\varphi$ be a formula in the language $\{\wedge, \vee, \neg, \backslash, /\}$, and assume $\mathbf A \nvDash \varphi$, i.e., that there is a homomorphism $h$ from the formula algebra to $\mathbf A$ such that $h(\varphi) \ne \top$." (p. 46:20). The frame of the proof has as points the prime filters of the lattice reduct of $A$, "$X_{\mathbf A}$ is the set of prime filters of the lattice reduct of $\mathbf A$" (p. 46:19); the proof argues "since the function $A \ni a \mapsto \{x \in X_{\mathbf A} \mid a \in x\}$ is injective by the prime filter theorem" and "will apply Zorn's lemma to obtain the desired prime filter $v$" (p. 46:19).

## Depends on

- [Disjointive distributive residuated lattices](disjointive-distributive-residuated-lattices.md)
- [Disjointive associative frames and models](disjointive-associative-frames.md)
- [Satisfaction and refutation in disjointive associative models](satisfaction-in-disjointive-associative-models.md)

## Proof depends on

- [Prime ideal theorem for distributive lattices](../../../../Order/lattices-boolean-algebras/prime-ideal-theorem-for-distributive-lattices.md)
- [Zorn's lemma](../../../../Order/ordered-sets/zorns-lemma.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 3, Lemma 18 (p. 46:8); Section 5, the restated Lemma 18 with its proof and footnote 5 (pp. 46:19–46:20).
