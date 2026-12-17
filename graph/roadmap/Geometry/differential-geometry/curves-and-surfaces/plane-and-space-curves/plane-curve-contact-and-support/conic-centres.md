# Curvature centres of real plane conics

The normals to a noncircular ellipse do not all focus at two fixed points. Each point of the ellipse has its own curvature centre, and following these centres produces a curve with four cusps. Here a *focal point based at a curve point* means the critical image of the normal map at that base, not a focus in the distance-sum description of a conic. Use standard oriented Euclidean coordinates; the parameter in each formula increases as written.

## Expansion

- For $c(t)=(A\cos t,B\sin t)$ with $A\ge B>0$ and $t\in\mathbb R$, set $D=A^2\sin^2 t+B^2\cos^2 t$. Derive the signed curvature $AB/D^{3/2}$ and the centre $((A^2-B^2)\cos^3 t/A,(B^2-A^2)\sin^3 t/B)$.
- For $A>B$, identify the centre path as a scaled astroid and show that its four ordinary cusps are based at the axis endpoints, the only points of stationary curvature. For $A=B$, the circle focal-point lemma gives a constant centre path rather than four isolated cusps; verify that curvature is stationary at every point of the circle.
- For $A,B>0$, $\epsilon\in\{-1,1\}$ and $t\in\mathbb R$, use $c(t)=(\epsilon A\cosh t,B\sinh t)$ and $D=A^2\sinh^2 t+B^2\cosh^2 t$. Derive the signed curvature $-\epsilon AB/D^{3/2}$ and the centre $(\epsilon(A^2+B^2)\cosh^3 t/A,-(A^2+B^2)\sinh^3 t/B)$. Show that each branch has just one stationary-curvature parameter, $t=0$, and that the centre path has a cusp there.
- For the graph $(x,ax^2)$ with $a\in\mathbb R\setminus\{0\}$ and $x\in\mathbb R$ increasing, derive the signed curvature $2a/(1+4a^2x^2)^{3/2}$ and the centre $(-4a^2x^3,1/(2a)+3ax^2)$. Show that the centre path has one cusp, based at the vertex, and is regular everywhere else.
- Establish that signed curvature is nonzero at every finite parameter of all these conics, so the centre at each base is finite even where the centre path is singular. Show that reversing traversal negates both the signed curvature and the left unit normal, leaving the centre at each base unchanged.

## Depends on

- [Offsets and the path of curvature centres](offsets-and-centres.md)

## Proof depends on

- [Signed Curvature eq det2](../plane-curves-tangent-angles-and-congruence/signed-curvature-eq-det2.md)
- [The focal point of a circle is its centre](circle-focal-point.md)

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, Orsay M1, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=324), §8.3, Proposition 8.9, pp. 322–324 and Ex. E.92, p. 324; see also the correction of E.92 on pp. 358–359 for a local graph parametrisation of the central conics. The exercise asks for the curvature and focal points; the explicit loci above result from substituting the indicated parametrisations in the curvature-centre formula.
