# Reeb graph and functional distortion distance

The Reeb graph of a continuous real-valued function $f \colon X \to \mathbb{R}$ collapses each connected component of each level set $f^{-1}(t)$ to a single point, and two constructible Reeb graphs are compared via the functional distortion distance $d_{\mathrm{FD}}$ and Reeb interleaving distance $d_I^{\mathrm{Reeb}}$.

Let $X$ be a topological space and $f \colon X \to \mathbb{R}$ a continuous function (to obtain a finite geometric graph, assume $X$ is a compact triangulable space and $f$ is a constructible / Morse-type function, such as a piecewise-linear function on a finite simplicial complex). Define an equivalence relation $\sim_f$ on $X$ by declaring $x \sim_f y$ if $f(x) = f(y)$ and $x, y$ lie in the same connected component of the level set $f^{-1}(f(x))$. The *Reeb graph* of $(X, f)$ is the quotient space $R_f(X) = X / {\sim_f}$ equipped with the quotient topology and the induced continuous height function $\bar{f} \colon R_f(X) \to \mathbb{R}$.

Given two constructible Reeb graphs $(R_1, f_1)$ and $(R_2, f_2)$ with induced path-height pseudometrics $d_{f_i}(u, v) = \inf_{\gamma} (\max f_i(\gamma) - \min f_i(\gamma))$ over continuous paths $\gamma$ joining $u$ and $v$ in $R_i$, the *functional distortion distance* is

$$d_{\mathrm{FD}}\bigl((R_1, f_1), (R_2, f_2)\bigr) = \inf_{\phi, \psi} \max\!\left\{\frac{1}{2} D(\phi, \psi),\; \|f_1 - f_2 \circ \phi\|_\infty,\; \|f_2 - f_1 \circ \psi\|_\infty\right\},$$

where the infimum ranges over all continuous maps $\phi \colon R_1 \to R_2$ and $\psi \colon R_2 \to R_1$, and $D(\phi, \psi)$ is the distortion of the correspondence $C(\phi, \psi) = \{(u, \phi(u)) : u \in R_1\} \cup \{(\psi(v), v) : v \in R_2\}$ with respect to $d_{f_1}$ and $d_{f_2}$. Identifying each constructible Reeb graph $(R, f)$ with its cosheaf $I \mapsto \pi_0(f^{-1}(I))$ over open intervals $I \subseteq \mathbb{R}$ defines the *Reeb interleaving distance* $d_I^{\mathrm{Reeb}}$ (via $\varepsilon$-thickening $I \mapsto I^\varepsilon$). For constructible Reeb graphs on compact triangulable spaces, $d_I^{\mathrm{Reeb}} \le d_{\mathrm{FD}} \le 3\, d_I^{\mathrm{Reeb}}$ (Bauer–Munch–Wang 2015, Theorem 16) and $d_{\mathrm{FD}}(R_f(X), R_g(X)) \le \|f - g\|_\infty$ (Bauer–Ge–Wang 2014, Theorem 4.1).

## Depends on

- [Correspondence characterization of Gromov–Hausdorff distance](../persistence-stability-and-filtrations/gromov-hausdorff-correspondence-characterization.md)

## Proof depends on

- [Correspondence characterization of Gromov–Hausdorff distance](../persistence-stability-and-filtrations/gromov-hausdorff-correspondence-characterization.md)

## Sources

- U. Bauer, X. Ge, and Y. Wang, [Measuring distance between Reeb graphs](https://doi.org/10.1145/2582112.2582169), *Proceedings of the 30th Annual Symposium on Computational Geometry (SoCG 2014)*, ACM, 2014, §2–§4, Definition 3.1 and Theorem 4.1.
- U. Bauer, E. Munch, and Y. Wang, [Strong equivalence of the interleaving and functional distortion metrics for Reeb graphs](https://doi.org/10.4230/LIPIcs.SOCG.2015.461), *31st International Symposium on Computational Geometry (SoCG 2015)*, LIPIcs 34, 2015, 461–475, Theorem 16.
