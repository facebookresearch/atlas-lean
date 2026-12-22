# Disjointive distributive residuated lattices

A disjointive distributive residuated lattice is defined as a bounded distributive lattice with an associative multiplication residuated on both sides by two divisions and with a unary operation whose meet with its argument is always the least element.

An algebra $(A, \wedge, \vee, \top, \bot, \neg, \cdot, \backslash, /)$ is a *disjointive distributive residuated lattice* if

1. $(A, \wedge, \vee, \top, \bot)$ is a bounded distributive lattice: $\wedge$ and $\vee$ are the meet and join of a lattice order $\le$ on $A$ (with $x \le y$ exactly when $x \wedge y = x$), each distributes over the other, $\top$ is the greatest element and $\bot$ the least element;
2. $(A, \cdot)$ is a semigroup: $(x \cdot y) \cdot z = x \cdot (y \cdot z)$ for all $x, y, z \in A$; no unit element is required;
3. $\backslash$ and $/$ residuate $\cdot$: for all $x, y, z \in A$,

    $$
    x \cdot y \le z \iff y \le x \backslash z \iff x \le z / y;
    $$

4. $\neg$ is *disjointive*: $x \wedge \neg x = \bot$ for all $x \in A$.

## Remarks

The definition is Definition 5 of the source (p. 46:5), which explains the name: the equation $x \wedge \neg x = \bot$ mirrors the disjointness of a set and its complement, and the source calls it the disjointive equation (p. 46:5). The residuation law is the one that Definition 4 states for GBI-algebras (p. 46:4).

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 4 (p. 46:4) and Definition 5 with the paragraph before it (pp. 46:4–46:5).
