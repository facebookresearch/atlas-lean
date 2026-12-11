# Correspondence characterization of Gromov–Hausdorff distance

The Gromov–Hausdorff distance between two nonempty bounded metric spaces equals half the infimum of the metric distortion over all correspondences between them.

Let $(X, d_X)$ and $(Y, d_Y)$ be nonempty bounded metric spaces. A *correspondence* between $X$ and $Y$ is a subset $R \subseteq X \times Y$ whose coordinate projections onto $X$ and $Y$ are both surjective. The *distortion* of $R$ is

$$\operatorname{dis}(R) = \sup_{(x, y), (x', y') \in R} \bigl|d_X(x, x') - d_Y(y, y')\bigr|.$$

Let $d_{\mathrm{GH}}(X, Y)$ denote the Gromov–Hausdorff distance, defined as the infimum of the Hausdorff distance $d_H^Z(\varphi(X), \psi(Y))$ over all metric spaces $(Z, d_Z)$ and isometric embeddings $\varphi \colon X \hookrightarrow Z$, $\psi \colon Y \hookrightarrow Z$. Then

$$d_{\mathrm{GH}}(X, Y) = \frac{1}{2} \inf_{R \in \mathcal{C}(X, Y)} \operatorname{dis}(R),$$

where $\mathcal{C}(X, Y)$ is the collection of all correspondences between $X$ and $Y$. In particular, for any two nonempty bounded subsets $X, Y$ of a common metric space $(Z, d_Z)$, $d_{\mathrm{GH}}(X, Y) \le d_H^Z(X, Y)$, and if a correspondence $R = \{(x_i, y_i)\}$ pairs points of $X$ and $Y$ within distance $\varepsilon$ in $Z$, then $\operatorname{dis}(R) \le 2\varepsilon$ and $d_{\mathrm{GH}}(X, Y) \le \varepsilon$.

## Depends on

- [Pointed Gromov–Hausdorff convergence with strict distortion](../../../../Geometry/metric-geometry/pointed-gromov-hausdorff-convergence/pointed-ghconverges-iff-dis-lt.md)

## Proof depends on

- [Pointed Gromov–Hausdorff convergence with strict distortion](../../../../Geometry/metric-geometry/pointed-gromov-hausdorff-convergence/pointed-ghconverges-iff-dis-lt.md)

## Sources

- D. Burago, Y. Burago, and S. Ivanov, [*A Course in Metric Geometry*](https://doi.org/10.1090/gsm/033), Graduate Studies in Mathematics 33, American Mathematical Society, 2001, Chapter 7, §7.3.3, Theorem 7.3.25 (p. 257).
- F. Chazal, V. de Silva, and S. Oudot, [Persistence stability for geometric complexes](https://doi.org/10.1007/s10711-013-9937-z), *Geometriae Dedicata* 173 (2014), 193–214, §4.2.
