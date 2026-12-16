# Mod-p Adams resolution of a spectrum

A mod-$p$ Adams resolution of a bounded-below finite-type spectrum $Y$ is a tower of spectra $\cdots \to Y_{s+1} \to Y_s \to \cdots \to Y_0 = Y$ equipped with cofiber sequences $Y_{s+1} \to Y_s \to K_s$ such that each $K_s$ is a wedge of suspensions of $H\mathbb{F}_p$ and each map $H^*(K_s; \mathbb{F}_p) \to H^*(Y_s; \mathbb{F}_p)$ is surjective.

Let $p$ be a prime and let $Y \in \mathrm{Sp}$ be a bounded-below spectrum of finite type (meaning $\pi_k(Y) = 0$ for $k \ll 0$ and $H^n(Y; \mathbb{F}_p)$ is a finite-dimensional $\mathbb{F}_p$-vector space for each $n \in \mathbb{Z}$). A **mod-$p$ Adams resolution** of $Y$ consists of:

1. A sequence of spectra $Y_0, Y_1, Y_2, \dots$ with $Y_0 = Y$ and maps $i_s \colon Y_{s+1} \to Y_s$ for every $s \ge 0$.
2. For each $s \ge 0$, a generalized mod-$p$ Eilenberg–MacLane spectrum $K_s \simeq \bigvee_{\alpha} \Sigma^{n_\alpha} H\mathbb{F}_p$ (a finite-type wedge of shifts of $H\mathbb{F}_p$) fitting into a fiber/cofiber sequence in $\mathrm{Sp}$:

$$
Y_{s+1} \xrightarrow{\;i_s\;} Y_s \xrightarrow{\;g_s\;} K_s \xrightarrow{\;\partial_s\;} \Sigma Y_{s+1}.
$$

3. For every $s \ge 0$, the induced map $g_s^* \colon H^*(K_s; \mathbb{F}_p) \to H^*(Y_s; \mathbb{F}_p)$ is surjective (equivalently $i_s^* = 0$ in mod-$p$ cohomology).

Setting $F_s = H^*(\Sigma^s K_s; \mathbb{F}_p)$ yields a free graded $\mathcal{A}_p$-module resolution

$$
0 \longleftarrow H^*(Y; \mathbb{F}_p) \longleftarrow F_0 \longleftarrow F_1 \longleftarrow F_2 \longleftarrow \cdots
$$

of $H^*(Y; \mathbb{F}_p)$. The canonical (cobar) Adams resolution chooses $K_s = H\mathbb{F}_p \wedge Y_s$ with $g_s = \eta \wedge \mathrm{id}_{Y_s}$ using the unit $\eta \colon \mathbb{S} \to H\mathbb{F}_p$, and $Y_{s+1} = \overline{H\mathbb{F}_p} \wedge Y_s$ where $\overline{H\mathbb{F}_p} = \operatorname{fib}(\mathbb{S} \to H\mathbb{F}_p)$.

## Depends on

- [The category of spectra](../spectra-and-the-stable-homotopy-category/spectra.md)
- [Triangulated structure on the stable homotopy category](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md)
- [Eilenberg–MacLane spectra](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [The mod-p Steenrod algebra](steenrod-algebra.md)

## Proof depends on

- [Triangulated structure on the stable homotopy category](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md)
- [Eilenberg–MacLane spectra](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [Serre–Cartan admissible basis of the Steenrod algebra](serre-cartan-admissible-basis.md)

## Sources

- J. F. Adams, [“On the structure and applications of the Steenrod algebra”](https://doi.org/10.1007/BF02564578), *Commentarii Mathematici Helvetici* **32** (1958), 180–214, Section 2.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1.
