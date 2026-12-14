# The algebra of sets of finite sets of natural numbers is the complex algebra of the union frame

The finite sets of natural numbers, composed by union and with complementation as the disjointive operation, form a disjointive associative frame whose complex algebra is the algebra $\mathcal P_\omega(\mathbb N)^+$ with Boolean complement as negation and the multiplicative implication as both divisions.

Let $\mathcal P_\omega(\mathbb N)$ be the set of finite sets of natural numbers, and define $\circ : \mathcal P_\omega(\mathbb N) \times \mathcal P_\omega(\mathbb N) \to \mathcal P(\mathcal P_\omega(\mathbb N))$ and $N : \mathcal P(\mathcal P_\omega(\mathbb N)) \to \mathcal P(\mathcal P_\omega(\mathbb N))$ by

$$
s \circ t = \{s \cup t\}, \qquad N(X) = X^c = \mathcal P_\omega(\mathbb N) \setminus X,
$$

so that $u \in s \circ t$ exactly when $u = s \cup t$. Then the *union frame* $(\mathcal P_\omega(\mathbb N), \cup, {}^c) = (\mathcal P_\omega(\mathbb N), \circ, N)$ is a [disjointive associative frame](disjointive-associative-frames.md), and its [complex algebra](complex-algebras-are-disjointive-distributive-residuated-lattices.md) is

$$
\big(\mathcal P(\mathcal P_\omega(\mathbb N)), \cap, \cup, \mathcal P_\omega(\mathbb N), \varnothing, \neg, \ast, \backslash, /\big), \qquad \neg X = X \to \varnothing, \quad X \backslash Y = X \mathrel{-\!\!\ast} Y, \quad Y / X = X \mathrel{-\!\!\ast} Y,
$$

where $\to$, $\ast$ and $\mathrel{-\!\!\ast}$ are the operations of the algebra $\mathcal P_\omega(\mathbb N)^+$ of [sets of finite sets of natural numbers](finite-union-algebra.md).

## Remarks

The source states: "In particular, the algebra $\mathcal P_\omega(\mathbb N)^+$ of Remark 3 arises as the complex algebra of the disjointive associative frame $(\mathcal P_\omega(\mathbb N), \cup, {}^c)$, where $\circ$ is defined as $\cup$ and $N$ is the complementation operation ${}^c$, so $u \in s \circ t \iff u = s \cup t$, and $N(X) = X^c$." (Remark 17, p. 46:8). The page states the identification for the reduct of $\mathcal P_\omega(\mathbb N)^+$ in the signature of the complex algebra, as the source's "(or their appropriate reducts, which we will conflate when harmless)" (p. 46:5) indicates.

## Depends on

- [The algebra of sets of finite sets of natural numbers under union](finite-union-algebra.md)
- [Disjointive associative frames and models](disjointive-associative-frames.md)
- [The complex algebra of a disjointive associative frame is a disjointive distributive residuated lattice](complex-algebras-are-disjointive-distributive-residuated-lattices.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, the sentence after Definition 5 (p. 46:5); Section 3, Remark 17 (p. 46:8).
