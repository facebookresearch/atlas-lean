# Crelle's formula for the circumradius of a tetrahedron

Let $p_0, p_1, p_2, p_3 \in \mathbb{R}^3$ be affinely independent, the vertices of a tetrahedron with volume $V > 0$ and circumradius $R$ (the radius of the sphere through the four vertices). Let $a = \lVert p_0 - p_1 \rVert$, $b = \lVert p_0 - p_2 \rVert$, $c = \lVert p_0 - p_3 \rVert$ be the lengths of the three edges at $p_0$ and $A = \lVert p_2 - p_3 \rVert$, $B = \lVert p_1 - p_3 \rVert$, $C = \lVert p_1 - p_2 \rVert$ those of the opposite edges. Then the product

$$
\Pi = (aA + bB + cC)(aA + bB - cC)(aA - bB + cC)(-aA + bB + cC)
$$

is positive and

$$
24\, V R = \sqrt{\Pi} .
$$

The same Heron-type product occurs in Todhunter's semiperimeter form: with $2\sigma=aA+bB+cC$, the formula is $36V^2R^2=\sigma(\sigma-aA)(\sigma-bB)(\sigma-cC)$.

## Expansion

- Derive the formula from the Cayley–Menger formulas for the circumradius and the volume, using the identity $\det D = -\Pi$ for the $4\times4$ matrix $D$ of squared distances (derived; stated in neither Crelle nor Todhunter).

## Depends on

None. The statement uses only the edge lengths, the volume and the circumradius of a tetrahedron; the Cayley–Menger results enter only the proof.

## Proof depends on

- [Circumradius of a simplex from its edge lengths](../../area-and-volume/simplex-volumes-and-cayley-menger/cayley-menger-circumradius.md): $R^2 = -\det D / (2\operatorname{CM})$, where $D$ is the matrix of squared edge lengths.
- [Cayley–Menger formula for the volume of a simplex](../../area-and-volume/simplex-volumes-and-cayley-menger/cayley-menger-volume-formula.md): $\operatorname{CM} = 288\, V^2$ for $n = 3$.

## Sources

- A. L. Crelle, *Einige Bemerkungen über die dreiseitige Pyramide*, in [*Sammlung mathematischer Aufsätze und Bemerkungen* 1](https://archive.org/details/sammlungmathemat01crel), Maurer, Berlin, 1821: §87 (p. 112) pairs the opposite edges as $(a,d)$, $(b,e)$ and $(c,f)$; formula (186) (p. 117) is $R=\sqrt{(ad+be+cf)(ad+be-cf)(ad-be+cf)(be+cf-ad)}/(24P)$, with $P$ the volume.
- I. Todhunter, [*Spherical Trigonometry*](https://archive.org/details/sphericaltrigono00todhrich), 4th ed., Macmillan, London, 1878, Art. 163 (p. 122), with the opposite-edge labels of Arts. 160–161: $36V^2r^2=\sigma(\sigma-aa')(\sigma-bb')(\sigma-cc')$, where $2\sigma=aa'+bb'+cc'$. Multiplication by $16$ gives the displayed formula squared.
