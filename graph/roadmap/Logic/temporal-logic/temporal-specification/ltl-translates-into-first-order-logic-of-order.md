# LTL translates into first-order logic of order

Let $\Sigma$ be a finite alphabet and $v$ a valuation of atoms on its letters. For every LTL [formula](../linear-temporal-logic/formula.md) $\varphi$, built from atoms with $\top$, $\neg$, $\wedge$, next $\mathbf{X}$ and until $\mathbf{U}$, there is a formula $\varphi^*(x)$ of [first-order logic of order](first-order-logic-of-order-over-infinite-words.md) over $\Sigma$ with one free variable, its [first-order translation](to-fo.md), such that for every $\omega$-word $w$ over $\Sigma$ and every position $k$, $\varphi$ [holds at position $k$ of $w$](../linear-temporal-logic/satisfies-at.md) under $v$ if and only if $w \models \varphi^*(k)$. The translation is compositional; for instance $(\varphi\, \mathbf{U}\, \psi)^*(x) = \exists y\, (x \le y \wedge \psi^*(y) \wedge \forall z\, (x \le z < y \to \varphi^*(z)))$, and an atom $p$ becomes the disjunction of $P_a(x)$ over the letters $a$ at which $v$ makes $p$ true.

## Sources

- A. Rabinovich, "A proof of Kamp's theorem", *Logical Methods in Computer Science* 10(1):14, 2014, Sections 2.1–2.3 and Theorem 2.1(1) (numbering of arXiv:1401.2580v3), <https://arxiv.org/abs/1401.2580>, stated there for the temporal logic with strict until and since over all chains; the formulation here, with atoms read through the letters, next and non-strict until over ω-words, is derived here.
