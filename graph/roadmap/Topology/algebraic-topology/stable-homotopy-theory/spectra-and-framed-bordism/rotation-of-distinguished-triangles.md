# Rotation of distinguished triangles of spectra

Let $X,Y,Z$ be spectra. In their homotopy category $h\mathrm{Sp}$, let $f\colon X\to Y$, $g\colon Y\to Z$, and $\partial\colon Z\to\Sigma X$ be morphisms, where $\Sigma$ is suspension. Then

$$
X\xrightarrow{f}Y\xrightarrow{g}Z\xrightarrow{\partial}\Sigma X
$$

is distinguished if and only if

$$
Y\xrightarrow{g}Z\xrightarrow{\partial}\Sigma X\xrightarrow{-\Sigma f}\Sigma Y
$$

is distinguished. The minus sign is the additive inverse in $[\Sigma X,\Sigma Y]$, the abelian group of homotopy classes of maps from $\Sigma X$ to $\Sigma Y$.

## Proof sketch

For the forward implication, represent the first triangle by its two pushout squares. Denote the cofiber by $Q$ and the last pushout by $S\simeq\Sigma X$. Form a third pushout $T$ below the right-hand square:

$$
\begin{array}{ccccc}
X&\longrightarrow&Y&\longrightarrow&0_a\\
\downarrow&&\downarrow&&\downarrow\\
0_b&\longrightarrow&Q&\longrightarrow&S\\
&&\downarrow&&\downarrow\\
&&0_c&\longrightarrow&T .
\end{array}
$$

Here $0_a,0_b,0_c$ are zero objects. Pasting vertically on the right identifies $T$ with $\Sigma Y$ and the map $S\to T$ with $\Sigma f$: the two outer suspension squares are related by $f$ and the corresponding maps of zero objects. To read off the distinguished triangle beginning $Y\to Q$, transpose the two right-hand squares and place them side by side. This exchanges the two zero legs in the identification of $T$ with $\Sigma Y$. For any spectrum $V$, exchanging the legs of $0\amalg_Y0$ acts on $[\Sigma Y,V]\cong\pi_1(\operatorname{Map}_{\mathrm{Sp}}(Y,V),0)$ by reversing loops based at the zero map. The last arrow for the rotated triangle is therefore $-\Sigma f$.

For the converse, choose a distinguished completion $\tau_0$ of $f$, and denote the original triangle by $\tau$. Write $R$ for the signed rotation in the statement. If $R\tau$ is distinguished, applying the forward implication twice shows that $R^3\tau$ is distinguished, as is $R^3\tau_0$. Both begin with $-\Sigma f$, so their completions are isomorphic. Three rotations apply $\Sigma$ and negate all three arrows. Cancelling the signs and using that $\Sigma$ is an equivalence gives an isomorphism $\tau\cong\tau_0$, proving the converse.

## Depends on

- [Distinguished triangles of spectra](distinguished-triangles-of-spectra.md)
- [Additivity of the homotopy category of spectra](additivity-homotopy-category-spectra.md)

## Proof depends on

- [Distinguished triangles of spectra](distinguished-triangles-of-spectra.md)
- [Additivity of the homotopy category of spectra](additivity-homotopy-category-spectra.md)
- [Stability of the infinity-category of spectra](stable-infinity-category-sp.md)

## Remarks

The cited version of *Higher Algebra* is an unpublished manuscript.

## Sources

- J. Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definition 1.1.2.5 (TR2, p. 22), Lemma 1.1.2.10 (pp. 25–26), Lemma 1.1.2.13 (p. 27), and Theorem 1.1.2.14 (pp. 27–30).
