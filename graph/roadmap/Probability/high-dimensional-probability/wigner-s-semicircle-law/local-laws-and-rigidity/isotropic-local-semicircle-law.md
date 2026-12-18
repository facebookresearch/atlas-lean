# Isotropic local semicircle law

For a generalized Wigner matrix $H$ and any deterministic unit vectors $\mathbf{v}, \mathbf{w} \in \mathbb{C}^N$, the bilinear resolvent form $\langle \mathbf{v}, (G(z) - m_{\mathrm{sc}}(z) I) \mathbf{w} \rangle$ satisfies the same optimal local bound as the entrywise law down to $\operatorname{Im} z \ge N^{-1+\gamma}$.

Let $H$ be an $N \times N$ generalized Wigner matrix ($N \ge 2$) satisfying the doubly stochastic variance bounds $c_1 N^{-1} \le s_{ij} \le C_1 N^{-1}$ and uniform moment bounds $\mathbb{E}|\sqrt{N}\, h_{ij}|^p \le C_p$ for all $p \ge 1$. Fix $\gamma \in (0, 1)$, $E_0 \ge 2$, and $\eta_0 > 0$, and let $\mathbf{S}(\gamma) = \{z = E + i\eta : |E| \le E_0,\; N^{-1+\gamma} \le \eta \le \eta_0\}$. Then for all deterministic vectors $\mathbf{v}, \mathbf{w} \in \mathbb{C}^N$ with $\|\mathbf{v}\|_2 = \|\mathbf{w}\|_2 = 1$, uniformly in $z = E + i\eta \in \mathbf{S}(\gamma)$ and in $\mathbf{v}, \mathbf{w}$,

$$
\bigl|\langle \mathbf{v}, G(z) \mathbf{w} \rangle - m_{\mathrm{sc}}(z)\, \langle \mathbf{v}, \mathbf{w} \rangle\bigr| \prec \sqrt{\frac{\operatorname{Im} m_{\mathrm{sc}}(z)}{N\eta}} + \frac{1}{N\eta},
$$

where $\langle \mathbf{v}, \mathbf{w} \rangle = \sum_{i=1}^N \overline{v_i} w_i$ is the standard inner product on $\mathbb{C}^N$. Taking $\mathbf{v} = \mathbf{e}_i$ and $\mathbf{w} = \mathbf{e}_j$ recovers the entrywise local semicircle law.

## Depends on

- [Generalized Wigner matrices and stochastic domination](generalized-wigner-matrix-and-stochastic-domination.md)
- [Entrywise and averaged local semicircle law](entrywise-and-averaged-local-semicircle-law.md)

## Proof depends on

- [Generalized Wigner matrices and stochastic domination](generalized-wigner-matrix-and-stochastic-domination.md)
- [Resolvent Schur complement formula and Ward identity](resolvent-schur-complement-and-ward-identity.md)
- [Large-deviation bounds and fluctuation averaging for resolvent errors](fluctuation-averaging-for-resolvent-quadratic-forms.md)
- [Entrywise and averaged local semicircle law](entrywise-and-averaged-local-semicircle-law.md)

## Sources

- A. Bloemendal, L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *Isotropic local laws for sample covariance and generalized Wigner matrices*, Electron. J. Probab. 19 (2014), no. 33, 1–53, [DOI](https://doi.org/10.1214/EJP.v19-3054), Section 2.2, Theorem 2.12.
- A. Knowles and J. Yin, *The isotropic semicircle law and deformation of Wigner matrices*, Comm. Pure Appl. Math. 66 (2013), no. 11, 1663–1749, [DOI](https://doi.org/10.1002/cpa.21450), Section 2, Theorem 2.2.
