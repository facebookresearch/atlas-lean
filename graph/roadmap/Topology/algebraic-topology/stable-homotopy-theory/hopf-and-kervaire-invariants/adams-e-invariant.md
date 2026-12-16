# Adams complex and real e-invariants

For $m \ge 1$, Adams's complex $e$-invariant $e_{\mathbb{C}} \colon \pi_{2m-1}^s \to \mathbb{Q}/\mathbb{Z}$ measures the Chern-character extension class in $\widetilde{K}^0(C_f)$. For $m = 2k$, its real refinement $e_{\mathbb{R}} \colon \pi_{4k-1}^s \to \mathbb{Q}/\mathbb{Z}$ detects $\operatorname{im}(J_{4k-1})$ via $\pm B_{2k}/(4k) \pmod{\mathbb{Z}}$.

Fix an integer $m \ge 1$ and represent $\alpha \in \pi_{2m-1}^s$ by a based map $f \colon S^{2n+2m-1} \to S^{2n}$ for $n \gg 0$, with mapping cone $C_f = S^{2n} \cup_f e^{2n+2m}$. Because $\widetilde{K}^1(S^{2q}) = 0$, the cofiber sequence $S^{2n} \to C_f \to S^{2n+2m}$ yields a short exact sequence of free abelian groups (rank $1$, rank $2$, and rank $1$, respectively):

$$
0 \longrightarrow \widetilde{K}^0(S^{2n+2m}) \longrightarrow \widetilde{K}^0(C_f) \longrightarrow \widetilde{K}^0(S^{2n}) \longrightarrow 0.
$$

Let $b \in \widetilde{K}^0(C_f)$ be the image of the Bott generator of $\widetilde{K}^0(S^{2n+2m})$ and choose a lift $a \in \widetilde{K}^0(C_f)$ of the Bott generator of $\widetilde{K}^0(S^{2n})$. Applying the Chern character $\operatorname{ch} \colon \widetilde{K}^0(C_f) \to \widetilde{H}^{\mathrm{even}}(C_f; \mathbb{Q})$ gives $\operatorname{ch}(b) = y$ and $\operatorname{ch}(a) = x + r\, y$ for canonical integral cohomology generators $x \in H^{2n}(C_f; \mathbb{Z})$, $y \in H^{2n+2m}(C_f; \mathbb{Z})$, and a rational number $r \in \mathbb{Q}$. Changing the lift $a$ by an integer multiple of $b$ shifts $r$ by an integer, so

$$
e_{\mathbb{C}}(\alpha) = r \bmod \mathbb{Z} \in \mathbb{Q}/\mathbb{Z}
$$

is a well-defined homomorphism $e_{\mathbb{C}} \colon \pi_{2m-1}^s \to \mathbb{Q}/\mathbb{Z}$. For $m = 2k$ ($k \ge 1$), choosing the bottom sphere dimension $2n \equiv 0 \pmod 8$ and using real $K$-theory $\widetilde{KO}^0(C_f)$ yields Adams's **real $e$-invariant** $e_{\mathbb{R}} \colon \pi_{4k-1}^s \to \mathbb{Q}/\mathbb{Z}$, satisfying $e_{\mathbb{R}} = e_{\mathbb{C}}$ when $k$ is even and $2\, e_{\mathbb{R}} = e_{\mathbb{C}}$ when $k$ is odd (reflecting that complexification $\widetilde{KO}^0(S^{4k}) \to \widetilde{K}^0(S^{4k})$ is multiplication by $2$ for $k$ odd and an isomorphism for $k$ even).

## Depends on

- [Complex topological $K$-theory in degree zero](../complex-k-theory.md)
- [Complex Bott periodicity](../bott-periodicity.md)
- [Comparison of suspension-colimit and spectrum homotopy groups](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/stabilization-colimit-spectrum-homotopy.md)

## Proof depends on

- [Complex topological $K$-theory in degree zero](../complex-k-theory.md)
- [Complex Bott periodicity](../bott-periodicity.md)
- [Comparison of suspension-colimit and spectrum homotopy groups](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/stabilization-colimit-spectrum-homotopy.md)

## Sources

- J. F. Adams, [“On the groups $J(X)$ — IV”](https://doi.org/10.1016/0040-9383(66)90004-8), *Topology* **5** (1966), 21–71, Section 7, Definition 7.1 and Proposition 7.14.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 1, Section 1.1, and Chapter 5.
