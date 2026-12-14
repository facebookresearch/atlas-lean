# BI-algebras are exactly the commutative GBI-algebras

A BI-algebra becomes a GBI-algebra with commutative multiplication when its multiplicative implication serves as both divisions, and every GBI-algebra with commutative multiplication arises in this way from a BI-algebra.

Let $(A, \wedge, \vee, \to, \top, \bot, \ast, \mathrel{-\!\!\ast}, 1)$ be a [BI-algebra](../../../proof-theory/bunched-implications-foundations/bi-algebras.md), whose residuation reads $x \ast y \le z$ if and only if $y \le x \mathrel{-\!\!\ast} z$. Put $x \backslash y = x \mathrel{-\!\!\ast} y$ and $y / x = x \mathrel{-\!\!\ast} y$ for $x, y \in A$. Then $(A, \wedge, \vee, \to, \top, \bot, \ast, \backslash, /, 1)$ is a [GBI-algebra](gbi-algebras.md) whose multiplication $\ast$ is commutative.

Conversely, let $(A, \wedge, \vee, \to, \top, \bot, \cdot, \backslash, /, 1)$ be a GBI-algebra with $x \cdot y = y \cdot x$ for all $x, y \in A$. Then $x \backslash y = y / x$ for all $x, y \in A$, and $(A, \wedge, \vee, \to, \top, \bot, \cdot, \backslash, 1)$, with $\backslash$ as multiplicative implication, is a BI-algebra.

## Remarks

The source states: "Observe that if $\cdot$ is commutative, then $x\backslash y = y/x$, whence BI-algebras are precisely the commutative GBI-algebras." (p. 46:4), after defining "A BI-algebra is an algebra of the form $\mathbf A = (A, \wedge, \vee, \to, \top, \bot, \ast, \mathrel{-\!\!\ast}, 1)$ where $(A, \wedge, \vee, \to, \top, \bot)$ is a Heyting algebra, $(A, \ast, 1)$ is a commutative monoid, and $\ast$ is residuated by $\mathrel{-\!\!\ast}$; that is, for all $x, y, z \in A$, $x \ast y \le z$ iff $y \le x \mathrel{-\!\!\ast} z$" (Definition 2, p. 46:3). The page adds the explicit identification of $\mathrel{-\!\!\ast}$ with $\backslash$ and, arguments exchanged, with $/$.

## Depends on

- [BI-algebras](../../../proof-theory/bunched-implications-foundations/bi-algebras.md)
- [GBI-algebras](gbi-algebras.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2 (p. 46:3) and Definition 4 with the sentence after it (p. 46:4).
