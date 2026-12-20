# The algebra of sets of finite sets of natural numbers under union

The algebra $\mathcal P_\omega(\mathbb N)^+$ is defined on the sets of finite sets of natural numbers: the Boolean operations of the powerset, with pointwise union as multiplication, its residual, and the set containing only the empty set as unit.

Write $\mathcal P_\omega(\mathbb N) = \{X \subseteq \mathbb N : X \text{ is finite}\}$ for the set of all finite subsets of $\mathbb N$. The algebra

$$
\mathcal P_\omega(\mathbb N)^+ = \big(\mathcal P(\mathcal P_\omega(\mathbb N)), \cap, \cup, \to, \mathcal P_\omega(\mathbb N), \varnothing, \ast, \mathrel{-\!\!\ast}, \{\varnothing\}\big)
$$

has as universe the set of all sets $X \subseteq \mathcal P_\omega(\mathbb N)$, with intersection, union, greatest element $\mathcal P_\omega(\mathbb N)$, least element $\varnothing$, unit $\{\varnothing\}$, and, for $X, Y \subseteq \mathcal P_\omega(\mathbb N)$,

$$
X \to Y = X^c \cup Y, \qquad X \ast Y = \{x \cup y : x \in X,\ y \in Y\}, \qquad X \mathrel{-\!\!\ast} Y = \{z \in \mathcal P_\omega(\mathbb N) : z \cup x \in Y \text{ for all } x \in X\},
$$

where $X^c = \mathcal P_\omega(\mathbb N) \setminus X$.

## Remarks

The definition is that of Remark 3 of the source (pp. 46:3–46:4), which calls $\to$ the Boolean implication, $\ast$ pointwise union and $\mathrel{-\!\!\ast}$ the residual of $\ast$ (p. 46:4).

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Remark 3 (pp. 46:3–46:4).
