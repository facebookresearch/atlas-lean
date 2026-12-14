# The complex algebra of a disjointive associative frame is a disjointive distributive residuated lattice

The subsets of a disjointive associative frame, with intersection, union, the frame's disjointive operation as negation, composition of sets as multiplication and its two residuals, form a disjointive distributive residuated lattice, the complex algebra of the frame.

Let $\mathfrak F = (S, \circ, N)$ be a [disjointive associative frame](disjointive-associative-frames.md). Its *complex algebra* is

$$
\mathfrak F^+ = \big(\mathcal P(S), \cap, \cup, S, \varnothing, \neg, \cdot, \backslash, /\big),
$$

where, for $X, Y \subseteq S$,

$$
X \cdot Y = X \circ Y, \qquad X \backslash Y = \{z \in S : X \circ z \subseteq Y\}, \qquad Y / X = \{z \in S : z \circ X \subseteq Y\}, \qquad \neg X = N(X).
$$

Then $\mathfrak F^+$ is a [disjointive distributive residuated lattice](disjointive-distributive-residuated-lattices.md).

## Remarks

The source states: "Observe that if $\mathfrak F = (S, \circ, N)$ is a disjointive associative frame, then $\mathfrak F^+ := (\mathcal P(S), \cap, \cup, S, \varnothing, \neg, \cdot, \backslash, /)$ is a disjointive distributive residuated lattice, where $X \cdot Y := X \circ Y$, $X\backslash Y := \{z \mid X \circ z \subseteq Y\}$, $Y/X := \{z \mid z \circ X \subseteq Y\}$, and $\neg X := N(X)$ (see, e.g., Section 3.4.10 of [10])" and "we call this the complex algebra of $\mathfrak F$" (Remark 17, p. 46:8), where "[10] Nikolaos Galatos, Peter Jipsen, Tomasz Kowalski, and Hiroakira Ono. Residuated Lattices: An Algebraic Glimpse at Substructural Logics. Number 151 in Studies in Logic and the Foundations of Mathematics. Elsevier, 2007." (p. 46:22).

## Depends on

- [Disjointive associative frames and models](disjointive-associative-frames.md)
- [Disjointive distributive residuated lattices](disjointive-distributive-residuated-lattices.md)

## Proof depends on

- [Diamond assoc](../../../modal-logic/undecidable-modal-logics/diamond-assoc.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 3, Remark 17 (p. 46:8); the references (p. 46:22).
