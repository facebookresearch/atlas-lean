# Octahedral cofiber triangle for spectra

Let $f\colon X\to Y$ and $g\colon Y\to Z$ be composable morphisms in the homotopy category $h\mathrm{Sp}$ of spectra, and write $\Sigma$ for suspension. Suppose the following three triangles are distinguished:

$$
\begin{aligned}
X&\xrightarrow{f}Y\xrightarrow{u}A\xrightarrow{d_f}\Sigma X,\\
Y&\xrightarrow{g}Z\xrightarrow{v}C\xrightarrow{d_g}\Sigma Y,\\
X&\xrightarrow{g\circ f}Z\xrightarrow{w}B\xrightarrow{d_{gf}}\Sigma X.
\end{aligned}
$$

There exist morphisms $\phi\colon A\to B$, $\psi\colon B\to C$, and $\theta\colon C\to\Sigma A$ such that $A\xrightarrow{\phi}B\xrightarrow{\psi}C\xrightarrow{\theta}\Sigma A$ is distinguished and

$$
\begin{aligned}
\phi\circ u&=w\circ g, & \psi\circ w&=v,\\
d_{gf}\circ\phi&=d_f, & d_g\circ\psi&=(\Sigma f)\circ d_{gf},\\
\theta&=(\Sigma u)\circ d_g.
\end{aligned}
$$

Thus the comparison triangles commute with both the cofiber maps and the connecting maps, as required by the octahedral axiom.

## Proof sketch

Choose composable representatives in $\mathrm{Sp}$, a coherent composite, and zero objects $0_a,0_b$. For the pushout models, first put $A=Y\amalg_X0_a$ and then form $B=Z\amalg_Y A$; pasting identifies $B$ with $Z\amalg_X0_a$. Finally form $C=B\amalg_A0_b$. The preceding square and this last square paste to identify $C$ with $Z\amalg_Y0_b$. Hence $C$ is both the cofiber of $g$ and the cofiber of the induced map $A\to B$, giving the fourth triangle.

The first two identities come from the pushout squares. The connecting maps are natural for the cofiber diagrams: use the squares from $f$ to $g\circ f$, from $g\circ f$ to $g$, and from $g$ to $A\to B$, respectively, for the last three identities. In the last square the maps on the first two objects are $u\colon Y\to A$ and $w\colon Z\to B$, and the map on cofibers is the identification of the two models of $C$. Transport this construction along the isomorphisms from the pushout models to the three specified triangles, chosen to be the identity on their first two objects.

## Depends on

- [Distinguished triangles of spectra](distinguished-triangles-of-spectra.md)

## Proof depends on

- [Distinguished triangles of spectra](distinguished-triangles-of-spectra.md)
- [Stability of the infinity-category of spectra](stable-infinity-category-sp.md)

## Remarks

The cited version of *Higher Algebra* is an unpublished manuscript.

## Sources

- J. Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definition 1.1.2.5 (TR4, p. 23), Definition 1.1.2.11 (p. 26), and the proof of TR4 in Theorem 1.1.2.14 (pp. 29–30).
