# The extended Ma–Trudinger–Wang tensor

**Definition (Figalli–Gallouët–Rifford, §3, equation (3.1) and the formula following it).** Let $(M,g)$ be a smooth compact Riemannian manifold of dimension at least two. Fix $x\in M$ and $v\in T_xM$ such that $D(\exp_x)_{rv}$ is invertible for every $r\in[0,1]$, where $\exp_x$ is the Riemannian exponential. Put $y=\exp_x(v)$. Near $(x,y)$, use the local inverse of $(x',v')\mapsto(x',\exp_{x'}(v'))$ that sends $(x,y)$ to $(x,v)$. Write $u(x',y')\in T_{x'}M$ for its velocity component and set

$$\widehat c_{x,v}(x',y')=\tfrac12\|u(x',y')\|_{x'}^2,$$

where $\|\cdot\|_{x'}$ is the Riemannian norm. For $\xi,\eta\in T_xM$, the extended MTW tensor on this branch is

$$\widehat S_{x,v}(\xi,\eta)=-\tfrac32\left.\partial_s^2\partial_t^2\widehat c_{x,v}\bigl(\exp_x(t\xi),\exp_x(v+s\eta)\bigr)\right|_{s=t=0}.$$

If the geodesic with initial velocity $v$ is minimizing past time one, the branch cost agrees locally with half the squared Riemannian distance, so this definition agrees there with the ordinary MTW tensor.

## Depends on

- [Nonfocality at the tangent cut locus](nonfocality-at-the-tangent-cut-locus.md)

## Sources

- A. Figalli, Th. Gallouët and L. Rifford, *On the convexity of injectivity domains on nonfocal manifolds*, SIAM Journal on Mathematical Analysis 47 (2015), 969–1000, <https://doi.org/10.1137/140961821>. [Author's copy](https://people.math.ethz.ch/~afigalli/papers-pdf/On-the-convexity-of-injectivity-domains-on-nonfocal-manifolds.pdf), §3, equation (3.1) and the following paragraph (p. 8); attribution to the first and third authors' earlier work is given immediately before (3.1).
