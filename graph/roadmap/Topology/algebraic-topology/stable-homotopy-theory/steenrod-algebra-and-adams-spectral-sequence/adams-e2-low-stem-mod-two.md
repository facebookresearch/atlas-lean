# Low-stem mod-2 Adams E2-page through stem five

In stems $t - s \le 5$, $\operatorname{Ext}_{\mathcal{A}_2}^{s,t}(\mathbb{F}_2, \mathbb{F}_2)$ is spanned by $h_0^s$ ($t-s=0$), $h_1$ ($t-s=1$), $h_1^2$ ($t-s=2$), and $h_2, h_0 h_2, h_0^2 h_2 = h_1^3$ ($t-s=3$), and vanishes in stems $4$ and $5$. Thus $E_2^{s,t} = E_\infty^{s,t}$ for all $t - s \le 3$.

Computing the cohomology of the cobar complex $C^*(\mathcal{A}_*)$ (or a minimal free $\mathcal{A}_2$-resolution of $\mathbb{F}_2$) yields the complete table of $\operatorname{Ext}_{\mathcal{A}_2}^{s,t}(\mathbb{F}_2, \mathbb{F}_2)$ for stems $0 \le t - s \le 5$:

1. **Stem $t - s = 0$:** $\operatorname{Ext}_{\mathcal{A}_2}^{s, s}(\mathbb{F}_2, \mathbb{F}_2) = \mathbb{F}_2\{h_0^s\}$ for every $s \ge 0$.
2. **Stem $t - s = 1$:** $\operatorname{Ext}_{\mathcal{A}_2}^{1, 2}(\mathbb{F}_2, \mathbb{F}_2) = \mathbb{F}_2\{h_1\}$, and $0$ for all $s \neq 1$ (in particular $h_0 h_1 = 0$ at $s = 2$).
3. **Stem $t - s = 2$:** $\operatorname{Ext}_{\mathcal{A}_2}^{2, 4}(\mathbb{F}_2, \mathbb{F}_2) = \mathbb{F}_2\{h_1^2\}$, and $0$ for all $s \neq 2$.
4. **Stem $t - s = 3$:** $\operatorname{Ext}_{\mathcal{A}_2}^{1, 4} = \mathbb{F}_2\{h_2\}$, $\operatorname{Ext}_{\mathcal{A}_2}^{2, 5} = \mathbb{F}_2\{h_0 h_2\}$, $\operatorname{Ext}_{\mathcal{A}_2}^{3, 6} = \mathbb{F}_2\{h_0^2 h_2\} = \mathbb{F}_2\{h_1^3\}$, and $\operatorname{Ext}_{\mathcal{A}_2}^{s, s+3} = 0$ for $s = 0$ and all $s \ge 4$ (in particular $h_0^3 h_2 = 0$).
5. **Stems $t - s = 4$ and $t - s = 5$:** $\operatorname{Ext}_{\mathcal{A}_2}^{s, s+4}(\mathbb{F}_2, \mathbb{F}_2) = 0$ and $\operatorname{Ext}_{\mathcal{A}_2}^{s, s+5}(\mathbb{F}_2, \mathbb{F}_2) = 0$ for every $s \ge 0$.

Since every differential $d_r \colon E_r^{s,t} \to E_r^{s+r, t+r-1}$ ($r \ge 2$) decreases stem $t - s$ by $1$ and increases filtration $s$ by $r \ge 2$:

$$
E_2^{s,t} = E_\infty^{s,t} \qquad \text{for all } s \ge 0 \text{ and all } 0 \le t - s \le 3,
$$

because stem $4$ vanishes (blocking all differentials into stem $3$), stem $3$ has $s \ge 1$ while stem $2$ is nonzero only at $s = 2 < 1 + 2$ (blocking all differentials from stem $3$ to stem $2$), stem $2$ is nonzero only at $s = 2$ while stem $1$ is nonzero only at $s = 1$ (blocking differentials from stem $2$ to stem $1$), and for the first $r \ge 2$ where $d_r(h_1)$ could be nonzero, $d_r(h_1) = \lambda h_0^{r+1} \in E_r^{r+1, r+1}$ ($\lambda \in \mathbb{F}_2$) satisfies $0 = d_r(h_0 h_1) = d_r(h_0) h_1 + h_0 d_r(h_1) = \lambda h_0^{r+2}$, so injectivity of $h_0$ on stem $0$ forces $\lambda = 0$.

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Low-degree Adams E2 relations from Adem identities](adams-h0-h1-vanishing-adem-relation.md)
- [Convergence and vanishing line of the Adams spectral sequence](adams-spectral-sequence-convergence.md)

## Proof depends on

- [Milnor dual Steenrod algebra](milnor-dual-steenrod-algebra.md)
- [Low-degree Adams E2 relations from Adem identities](adams-h0-h1-vanishing-adem-relation.md)
- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Convergence and vanishing line of the Adams spectral sequence](adams-spectral-sequence-convergence.md)

## Sources

- J. F. Adams, [“On the structure and applications of the Steenrod algebra”](https://doi.org/10.1007/BF02564578), *Commentarii Mathematici Helvetici* **32** (1958), 180–214, Section 3 and Table I.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 3, Sections 3.1–3.2, and Appendix 3.
