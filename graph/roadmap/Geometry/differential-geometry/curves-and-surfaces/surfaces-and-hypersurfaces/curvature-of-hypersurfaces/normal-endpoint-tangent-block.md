# The tangent block of the normal endpoint differential

**Lemma (Paulin, proof of Proposition 8.9, p. 323).** Let $M$ be a smooth embedded submanifold without boundary of dimension $d$ in $\mathbb R^m$, with $1\le d<m$. Write $\langle\cdot,\cdot\rangle$ for the Euclidean inner product. The normal bundle $\nu M$ consists of pairs $(q,v)$ with $q\in M$ and $v\in(T_qM)^\perp$. Define the normal endpoint map $E:\nu M\to\mathbb R^m$ by $E(q,v)=q+v$.

Fix $(p,w)\in\nu M$. Choose a local parametrization $\phi:U\to M$ with $U\subset\mathbb R^d$ open, $0\in U$, and $\phi(0)=p$. Write $x=(x_1,\ldots,x_d)$ and $\partial_i=\partial/\partial x_i$. Choose the coordinates so that $(\partial_1\phi(0),\ldots,\partial_d\phi(0))$ is an orthonormal basis of $T_pM$. Define the symmetric $d\times d$ matrix $B_w$ by $(B_w)_{ij}=\langle w,\partial_i\partial_j\phi(0)\rangle$ for $1\le i,j\le d$. Then $dE_{(p,w)}$ and $I_d-B_w$ have the same nullity, where $I_d$ is the $d\times d$ identity matrix.

## Proof

After shrinking $U$, choose smooth vectors $n_1(x),\ldots,n_{m-d}(x)$ forming an orthonormal basis of $(T_{\phi(x)}M)^\perp$ at each $x\in U$. Let $t=(t_1,\ldots,t_{m-d})\in\mathbb R^{m-d}$ be the varying fiber coordinates. In the coordinates $(x,t)$ on $\nu M$ given by $(\phi(x),\sum_{\alpha=1}^{m-d}t_\alpha n_\alpha(x))$, the endpoint map is

$$
\Psi(x,t)=\phi(x)+\sum_{\alpha=1}^{m-d}t_\alpha n_\alpha(x).
$$

Let $t^0=(t^0_1,\ldots,t^0_{m-d})$ be the fixed coordinates of $w$, so $w=\sum_{\alpha=1}^{m-d}t^0_\alpha n_\alpha(0)$. Thus $(0,t^0)$ represents $(p,w)$. Differentiating $\langle n_\alpha(x),\partial_j\phi(x)\rangle=0$ with respect to $x_i$ gives

$$
\langle\partial_i n_\alpha(0),\partial_j\phi(0)\rangle=-\langle n_\alpha(0),\partial_i\partial_j\phi(0)\rangle.
$$

Consequently the coefficient along $\partial_j\phi(0)$ of the tangent projection of $\partial_i\Psi(0,t^0)$ is $\delta_{ji}-(B_w)_{ji}$, where $\delta_{ji}$ is the Kronecker delta. Here the coefficients are taken in the orthonormal tangent basis above, and equality of mixed partials makes $B_w$ symmetric. The tangent projection of the base derivative therefore has matrix $I_d-B_w$.

The fiber derivatives at $(0,t^0)$ are $n_1(0),\ldots,n_{m-d}(0)$, an orthonormal basis of $(T_pM)^\perp$. They contribute nothing to the tangent projection. Thus if $(a,b)\in\mathbb R^d\times\mathbb R^{m-d}$ lies in $\ker d\Psi_{(0,t^0)}$, then $(I_d-B_w)a=0$. Conversely, for each such $a$, the image of $(a,0)$ under $d\Psi_{(0,t^0)}$ is normal, and there is exactly one $b$ whose image under the fiber derivative cancels it. The projection $(a,b)\mapsto a$ therefore gives a linear isomorphism from the coordinate kernel of $dE_{(p,w)}$ onto $\ker(I_d-B_w)$.

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=323), §8.2.1, pp. 311–312 (normal bundle and endpoint map); §8.3, proof of Proposition 8.9, equation (48) and the tangent-block calculation, p. 323.
