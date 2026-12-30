# Distinguished triangles of spectra

Let $h\mathrm{Sp}$ be the homotopy category of spectra. For a spectrum $X$, let $\Sigma X$ be the suspension, computed in $\mathrm{Sp}$ as the pushout of two maps from $X$ to zero objects. For spectra $X,Y,Z$ and morphisms $f\colon X\to Y$, $g\colon Y\to Z$, and $\partial\colon Z\to\Sigma X$ in $h\mathrm{Sp}$, call the triangle $X\xrightarrow{f}Y\xrightarrow{g}Z\xrightarrow{\partial}\Sigma X$ **distinguished** if it is isomorphic in $h\mathrm{Sp}$ to the image of a diagram of the following form:

$$
\begin{array}{ccccc}
X_0 &\xrightarrow{\widetilde f}&Y_0&\longrightarrow&0_a\\
\downarrow&&\downarrow&&\downarrow\\
0_b&\longrightarrow&Q&\longrightarrow&S .
\end{array}
$$

Here $X_0,Y_0$ are spectra, $\widetilde f$ is a map of spectra, $0_a,0_b$ are zero objects, and both squares are pushouts in $\mathrm{Sp}$. The left square identifies $Q$ with $\operatorname{cofib}(\widetilde f)=Y_0\amalg_{X_0}0_b$. Pasting the two squares identifies $S$ with $\Sigma X_0$, with the zero objects taken in the positions shown. The triangle in $h\mathrm{Sp}$ uses the classes of $\widetilde f$ and $Y_0\to Q$, and its last map is the class of $Q\to S$ followed by this identification. An isomorphism of triangles consists of commuting isomorphisms of the first three objects, using the suspension of the first isomorphism on the fourth object.

For a fixed first morphism in $h\mathrm{Sp}$, two such completions are isomorphic by an isomorphism that is the identity on the first two objects. Indeed, representatives of the same morphism are homotopic, and such a homotopy induces compatible equivalences of the two pushouts. This does not assert uniqueness of the isomorphism in $h\mathrm{Sp}$.

## Depends on

- [The category of spectra](../spectra.md)
- [Stability of the infinity-category of spectra](stable-infinity-category-sp.md)

## Remarks

The cited version of *Higher Algebra* is an unpublished manuscript.

## Sources

- J. Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definition 1.1.2.11 (p. 26) and the proofs of TR1 and TR4 in Theorem 1.1.2.14 (pp. 27 and 29).
