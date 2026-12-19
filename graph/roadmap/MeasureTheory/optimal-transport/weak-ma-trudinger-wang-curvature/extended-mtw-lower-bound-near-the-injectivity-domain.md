# A lower bound for extended MTW near the injectivity domain

**Lemma (Figalli–Gallouët–Rifford, Lemma 3.2).** Let $(M,g)$ be a smooth compact Riemannian manifold of dimension at least two. For $x\in M$, let $I_x$ be the velocities whose geodesics from $x$ minimize past time one, and write $\langle\cdot,\cdot\rangle_x$ and $\|\cdot\|_x$ for the tangent inner product and norm. Assume that $D(\exp_x)_{rv}$ is invertible for every $x$, every $v\in\partial I_x$, and every $r\in[0,1]$, where $\exp_x$ is the Riemannian exponential. Also assume weak MTW: the MTW tensor of half the squared Riemannian distance is nonnegative at each $v\in I_x$ on every orthogonal pair $\xi,\eta\in T_xM$.

For $v,w\in T_xM$, let $\rho_x(v,w)=\|v-w\|_x$ when $\langle v,w\rangle_x=\|v\|_x\|w\|_x$, and $\rho_x(v,w)=\|v\|_x+\|w\|_x$ otherwise. Put $\rho_x(v,I_x)=\inf_{w\in I_x}\rho_x(v,w)$. For sufficiently small $\mu>0$, the extended tensor $\widehat S$ is defined on the neighborhoods $\rho_x(v,I_x)\le\mu$. There are constants $C,D>0$ independent of $x$ such that for every $v$ in these neighborhoods and every $\xi,\eta\in T_xM$,

$$\widehat S_{x,v}(\xi,\eta)\ge -C|\langle\xi,\eta\rangle_x|\,\|\xi\|_x\|\eta\|_x-D\rho_x(v,I_x)\,\|\xi\|_x^2\|\eta\|_x^2.$$

## Depends on

- [Nonfocality at the tangent cut locus](nonfocality-at-the-tangent-cut-locus.md)
- [The extended Ma–Trudinger–Wang tensor](extended-mtw-tensor.md)

## Sources

- A. Figalli, Th. Gallouët and L. Rifford, *On the convexity of injectivity domains on nonfocal manifolds*, SIAM Journal on Mathematical Analysis 47 (2015), 969–1000, <https://doi.org/10.1137/140961821>. [Author's copy](https://people.math.ethz.ch/~afigalli/papers-pdf/On-the-convexity-of-injectivity-domains-on-nonfocal-manifolds.pdf), §1, Definition 1.1 and Remark 1.6 (pp. 2–3); §2, radial distance (p. 4); §3, choice of the neighborhood and Lemma 3.2 with its proof (pp. 7–9).
